/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.ExchangeCondition
public import TauCeti.LinearAlgebra.RootSystem.Finite.SimpleSystem

/-!
# The Coxeter presentation of a finite reflection group by a simple system

Let `P` be a finite reduced root pairing over a linearly ordered field `R`, with no
crystallographic hypothesis, so that its Weyl group may be any finite real reflection group, such
as `H₃`, `H₄` or a dihedral group. Let `f` be a linear functional vanishing on no root, with
positive system `RootPairing.positiveSystem P f` and simple system `RootPairing.simpleSystem P f`.
This file proves that the Weyl group, with the reflections in the simple roots as generators, is a
Coxeter system, following Humphreys, *Reflection Groups and Coxeter Groups*, §§1.6–1.9.

The Coxeter matrix `RootPairing.simpleSystemCoxeterMatrix P f` has as entry at two simple roots the
order of the product of their reflections. These orders satisfy the Coxeter relations, so the
abstract Coxeter group of this matrix maps onto the Weyl group, which the simple reflections
generate (`RootPairing.weylGroup_eq_closure_simpleSystem`). The map is injective by the
characterization of Coxeter systems by the exchange condition (`CoxeterSystem.ofExchange`), with
the least length of a word in the simple reflections as length function. The exchange condition
comes from the **deletion lemma**: if a word `s₁ ⋯ sᵣ` sends the simple root `αⱼ` to a negative
root, then, at the last letter `sᵢ` for which `sᵢ₊₁ ⋯ sᵣ αⱼ` is still positive, that root is `αᵢ`,
since `sᵢ` keeps every other positive root positive; so `sᵢ` is the conjugate of `sⱼ` by
`sᵢ₊₁ ⋯ sᵣ`, and deleting the letter `sᵢ` spells `s₁ ⋯ sᵣ sⱼ`.

The same argument shows that `w sⱼ` is shorter than `w` exactly when `w αⱼ` is negative, and that
the Coxeter length of `w` is the number of positive roots it sends to negative roots.

The structure of the proof is that of `TauCeti.weylCoxeterSystem`, the crystallographic case for a
`RootPairing.Base`, where the integrality of the base supplies heights; here the cone of the simple
roots and the positivity of `f` play their role.

## Main definitions

* `RootPairing.simpleSystemCoxeterMatrix`: the Coxeter matrix of the orders of the products of two
  simple reflections.
* `RootPairing.simpleSystemCoxeterSystem`: the Weyl group as a Coxeter system for this matrix, with
  the simple reflections as generators.

## Main results

* `RootPairing.simpleSystemCoxeterSystem_simple`: the simple reflections of the Coxeter system are
  the reflections in the simple roots.
* `RootPairing.isRightDescent_simpleSystemCoxeterSystem_iff`: `sⱼ` is a right descent of `w`
  exactly when `w αⱼ` is a negative root.
* `RootPairing.length_simpleSystemCoxeterSystem_eq`: the Coxeter length of `w` is the number of
  positive roots that `w` sends to negative roots.
* `RootPairing.isReflection_simpleSystemCoxeterSystem_iff`: the reflections of the Coxeter system
  are exactly the reflections in the roots.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics 29 (1990), §§1.6–1.9.
-/

public section

open Set

namespace RootPairing

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (f : Module.Dual R M) [P.IsReduced]

/-- The Coxeter matrix of the simple system of `f`: its entry at two simple roots is the order of
the product of their reflections. -/
noncomputable def simpleSystemCoxeterMatrix : CoxeterMatrix (P.simpleSystem f) where
  M i j := orderOf (weylGroup.ofIdx P i * weylGroup.ofIdx P j)
  isSymm := Matrix.IsSymm.ext fun i j => by
    rw [← orderOf_inv, mul_inv_rev, weylGroup.ofIdx_inv_eq, weylGroup.ofIdx_inv_eq]
  diagonal i := by simp
  off_diagonal i j hij := by
    rw [Ne, orderOf_eq_one_iff, mul_eq_one_iff_eq_inv, weylGroup.ofIdx_inv_eq,
      ofIdx_eq_ofIdx_iff_of_mem_positiveSystem (simpleSystem_subset_positiveSystem P f i.property)
        (simpleSystem_subset_positiveSystem P f j.property)]
    exact fun h => hij (Subtype.ext h)

/-- The entry of the Coxeter matrix of a simple system at two simple roots is the order of the
product of their reflections. -/
@[simp]
lemma simpleSystemCoxeterMatrix_apply (i j : P.simpleSystem f) :
    P.simpleSystemCoxeterMatrix f i j = orderOf (weylGroup.ofIdx P i * weylGroup.ofIdx P j) :=
  (rfl)

/-- The homomorphism from the Coxeter group of a simple system to the Weyl group, sending each
abstract generator to the reflection in its simple root. -/
private noncomputable def simpleSystemCoxeterHom :
    (P.simpleSystemCoxeterMatrix f).Group →* P.weylGroup :=
  (P.simpleSystemCoxeterMatrix f).toCoxeterSystem.lift
    ⟨fun i => weylGroup.ofIdx P i, fun i j => by simp [pow_orderOf_eq_one]⟩

private lemma simpleSystemCoxeterHom_simple (i : P.simpleSystem f) :
    simpleSystemCoxeterHom P f ((P.simpleSystemCoxeterMatrix f).simple i) =
      weylGroup.ofIdx P i := by
  rw [← CoxeterMatrix.toCoxeterSystem_simple]
  exact (P.simpleSystemCoxeterMatrix f).toCoxeterSystem.lift_apply_simple _ i

private lemma simpleSystemCoxeterHom_wordProd (ω : List (P.simpleSystem f)) :
    simpleSystemCoxeterHom P f ((P.simpleSystemCoxeterMatrix f).toCoxeterSystem.wordProd ω) =
      (ω.map fun i : P.simpleSystem f => weylGroup.ofIdx P i).prod := by
  simp [CoxeterSystem.wordProd, map_list_prod, Function.comp_def, simpleSystemCoxeterHom_simple]

/-- The least length of a word in the simple reflections spelling an element of the Weyl group. -/
private noncomputable def simpleWordLength (g : P.weylGroup) : ℕ :=
  sInf {n | ∃ ω : List (P.simpleSystem f),
    simpleSystemCoxeterHom P f ((P.simpleSystemCoxeterMatrix f).toCoxeterSystem.wordProd ω) = g ∧
      ω.length = n}

variable {P f} [Finite ι]

/-- **The deletion lemma.** If a word in the simple reflections sends the simple root `αⱼ` to a
negative root, then deleting one of its letters spells the product of the word with `sⱼ`. -/
private lemma exists_eraseIdx_prod_eq_mul_ofIdx (hf : ∀ k, f (P.root k) ≠ 0)
    (ω : List (P.simpleSystem f)) (j : P.simpleSystem f)
    (h : f (P.root (P.weylGroupToPerm
      (ω.map fun i : P.simpleSystem f => weylGroup.ofIdx P i).prod j)) < 0) :
    ∃ k < ω.length, ((ω.eraseIdx k).map fun i : P.simpleSystem f => weylGroup.ofIdx P i).prod =
      (ω.map fun i : P.simpleSystem f => weylGroup.ofIdx P i).prod * weylGroup.ofIdx P j := by
  induction ω with
  | nil => exact absurd ((mem_positiveSystem P f).mp
    (simpleSystem_subset_positiveSystem P f j.property)) (by simpa using h.le)
  | cons a ω ih =>
    set w := (ω.map fun i : P.simpleSystem f => weylGroup.ofIdx P i).prod
    simp only [List.map_cons, List.prod_cons, List.length_cons] at h ⊢
    by_cases hw : f (P.root (P.weylGroupToPerm w j)) < 0
    · obtain ⟨k, hk, hprod⟩ := ih hw
      refine ⟨k + 1, by omega, ?_⟩
      rw [List.eraseIdx_cons_succ, List.map_cons, List.prod_cons, hprod, mul_assoc]
    -- Otherwise `w αⱼ` is positive and `sₐ w αⱼ` is negative, so `w αⱼ = αₐ`.
    have hpos : P.weylGroupToPerm w j ∈ P.positiveSystem f :=
      (mem_positiveSystem P f).mpr ((not_lt.mp hw).lt_of_ne' (hf _))
    rw [weylGroupToPerm_ofIdx_mul_apply] at h
    have ha : P.weylGroupToPerm w j = a := by
      by_contra hne
      exact ((mem_positiveSystem P f).mp
        (reflectionPerm_mem_positiveSystem hf a.property hpos hne)).not_gt h
    refine ⟨0, by omega, ?_⟩
    rw [List.eraseIdx_cons_zero, ← ha, weylGroup.ofIdx_weylGroupToPerm_eq_conj,
      inv_mul_cancel_right, mul_assoc, weylGroup.ofIdx_mul_self, mul_one]

/-- Every element of the Weyl group is spelled by a word in the simple reflections. -/
private lemma simpleSystemCoxeterHom_surjective (hf : ∀ k, f (P.root k) ≠ 0) :
    Function.Surjective (simpleSystemCoxeterHom P f) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, weylGroup_eq_closure_simpleSystem hf,
    Subgroup.closure_le]
  rintro - ⟨i, hi, rfl⟩
  exact ⟨(P.simpleSystemCoxeterMatrix f).toCoxeterSystem.simple ⟨i, hi⟩,
    simpleSystemCoxeterHom_simple P f ⟨i, hi⟩⟩

private lemma isLeast_simpleWordLength (hf : ∀ k, f (P.root k) ≠ 0) (g : P.weylGroup) :
    IsLeast {n | ∃ ω : List (P.simpleSystem f),
      simpleSystemCoxeterHom P f ((P.simpleSystemCoxeterMatrix f).toCoxeterSystem.wordProd ω) = g ∧
        ω.length = n} (simpleWordLength P f g) := by
  obtain ⟨x, rfl⟩ := simpleSystemCoxeterHom_surjective hf g
  obtain ⟨ω, rfl⟩ := (P.simpleSystemCoxeterMatrix f).toCoxeterSystem.wordProd_surjective x
  exact ⟨Nat.sInf_mem ⟨_, ω, rfl, rfl⟩, fun n hn => Nat.sInf_le hn⟩

/-- If `w αⱼ` is a positive root, then `w sⱼ` is longer than `w`. -/
private lemma simpleWordLength_lt_mul_ofIdx (hf : ∀ k, f (P.root k) ≠ 0) (w : P.weylGroup)
    (j : P.simpleSystem f) (h : 0 < f (P.root (P.weylGroupToPerm w j))) :
    simpleWordLength P f w < simpleWordLength P f (w * weylGroup.ofIdx P j) := by
  -- A shortest word for `w sⱼ` sends `αⱼ` to `-w αⱼ`, so a letter can be deleted to spell `w`.
  obtain ⟨⟨ω, hω, hlen⟩, -⟩ := isLeast_simpleWordLength hf (w * weylGroup.ofIdx P j)
  rw [simpleSystemCoxeterHom_wordProd] at hω
  have hneg : f (P.root (P.weylGroupToPerm
      (ω.map fun i : P.simpleSystem f => weylGroup.ofIdx P i).prod j)) < 0 := by
    rw [hω, weylGroupToPerm_mul_ofIdx_apply, weylGroupToPerm_reflectionPerm_self,
      root_reflectionPerm, reflection_apply_self, map_neg]
    exact neg_neg_of_pos h
  obtain ⟨k, hk, hprod⟩ := exists_eraseIdx_prod_eq_mul_ofIdx hf ω j hneg
  rw [hω, mul_assoc, weylGroup.ofIdx_mul_self, mul_one] at hprod
  have hle := (isLeast_simpleWordLength hf w).2
    ⟨ω.eraseIdx k, by rw [simpleSystemCoxeterHom_wordProd, hprod], rfl⟩
  rw [List.length_eraseIdx_of_lt hk] at hle
  omega

/-- **The exchange condition** for the simple reflections: if `sᵢ` does not lengthen a shortest
word, deleting one of its letters spells the product of the word with `sᵢ`. -/
private lemma exchange_simpleSystemCoxeterHom (hf : ∀ k, f (P.root k) ≠ 0)
    (ω : List (P.simpleSystem f)) (i : P.simpleSystem f)
    (hω : simpleWordLength P f
      (simpleSystemCoxeterHom P f ((P.simpleSystemCoxeterMatrix f).toCoxeterSystem.wordProd ω)) =
        ω.length)
    (hle : simpleWordLength P f
      (simpleSystemCoxeterHom P f ((P.simpleSystemCoxeterMatrix f).toCoxeterSystem.wordProd ω *
        (P.simpleSystemCoxeterMatrix f).toCoxeterSystem.simple i)) ≤ ω.length) :
    ∃ k < ω.length,
      simpleSystemCoxeterHom P f
          ((P.simpleSystemCoxeterMatrix f).toCoxeterSystem.wordProd (ω.eraseIdx k)) =
        simpleSystemCoxeterHom P f ((P.simpleSystemCoxeterMatrix f).toCoxeterSystem.wordProd ω *
          (P.simpleSystemCoxeterMatrix f).toCoxeterSystem.simple i) := by
  rw [map_mul, CoxeterMatrix.toCoxeterSystem_simple, simpleSystemCoxeterHom_simple] at hle ⊢
  rw [simpleSystemCoxeterHom_wordProd] at hω hle ⊢
  simp only [simpleSystemCoxeterHom_wordProd]
  refine exists_eraseIdx_prod_eq_mul_ofIdx hf ω i ((not_lt.mp fun h => ?_).lt_of_ne (hf _))
  exact (simpleWordLength_lt_mul_ofIdx hf _ i h).not_ge (hω ▸ hle)

variable (P) in
/-- **The Weyl group of a finite reduced root pairing over an ordered field is a Coxeter system**
for the orders of the products of its simple reflections, for the simple system of a linear
functional vanishing on no root. -/
noncomputable def simpleSystemCoxeterSystem (hf : ∀ k, f (P.root k) ≠ 0) :
    CoxeterSystem (P.simpleSystemCoxeterMatrix f) P.weylGroup :=
  (P.simpleSystemCoxeterMatrix f).toCoxeterSystem.ofExchange (simpleSystemCoxeterHom P f)
    (simpleWordLength P f)
    (fun i j => by
      rw [CoxeterMatrix.toCoxeterSystem_simple, simpleSystemCoxeterHom_simple,
        simpleSystemCoxeterHom_simple, simpleSystemCoxeterMatrix_apply])
    (isLeast_simpleWordLength hf) (exchange_simpleSystemCoxeterHom hf)

variable (hf : ∀ k, f (P.root k) ≠ 0)

/-- The simple reflections of the Coxeter system of a simple system are the reflections in the
simple roots. -/
@[simp]
theorem simpleSystemCoxeterSystem_simple (i : P.simpleSystem f) :
    (P.simpleSystemCoxeterSystem hf).simple i = weylGroup.ofIdx P i := by
  rw [simpleSystemCoxeterSystem, CoxeterSystem.ofExchange_simple,
    CoxeterMatrix.toCoxeterSystem_simple, simpleSystemCoxeterHom_simple]

/-- A word for the Coxeter system of a simple system spells the product of the reflections in its
simple roots. -/
@[simp]
theorem simpleSystemCoxeterSystem_wordProd (ω : List (P.simpleSystem f)) :
    (P.simpleSystemCoxeterSystem hf).wordProd ω =
      (ω.map fun i : P.simpleSystem f => weylGroup.ofIdx P i).prod := by
  rw [simpleSystemCoxeterSystem, CoxeterSystem.ofExchange_wordProd,
    simpleSystemCoxeterHom_wordProd]

private lemma length_lt_length_mul_ofIdx (w : P.weylGroup) (j : P.simpleSystem f)
    (h : 0 < f (P.root (P.weylGroupToPerm w j))) :
    (P.simpleSystemCoxeterSystem hf).length w <
      (P.simpleSystemCoxeterSystem hf).length (w * weylGroup.ofIdx P j) := by
  simp only [simpleSystemCoxeterSystem, CoxeterSystem.length_ofExchange]
  exact simpleWordLength_lt_mul_ofIdx hf w j h

/-- **Descents are negative roots.** The simple reflection `sⱼ` is a right descent of `w`, that is,
`w sⱼ` is shorter than `w`, exactly when `w` sends the simple root `αⱼ` to a negative root. -/
theorem isRightDescent_simpleSystemCoxeterSystem_iff (w : P.weylGroup) (j : P.simpleSystem f) :
    (P.simpleSystemCoxeterSystem hf).IsRightDescent w j ↔
      f (P.root (P.weylGroupToPerm w j)) < 0 := by
  rw [CoxeterSystem.IsRightDescent, simpleSystemCoxeterSystem_simple]
  refine ⟨fun hdesc => (not_lt.mp fun h => ?_).lt_of_ne (hf _), fun h => ?_⟩
  · exact hdesc.not_gt (length_lt_length_mul_ofIdx hf w j h)
  · -- `w sⱼ` sends `αⱼ` to `-w αⱼ`, a positive root, so `w = (w sⱼ) sⱼ` is longer.
    have := length_lt_length_mul_ofIdx hf (w * weylGroup.ofIdx P j) j (by
      rw [weylGroupToPerm_mul_ofIdx_apply, weylGroupToPerm_reflectionPerm_self,
        root_reflectionPerm, reflection_apply_self, map_neg]
      exact neg_pos.mpr h)
    rwa [mul_assoc, weylGroup.ofIdx_mul_self, mul_one] at this

/-- Multiplying `w` on the right by a simple reflection `sⱼ` with `w αⱼ` positive adds the simple
root `αⱼ` to the positive roots that `w` sends to negative roots, transported by `sⱼ`. -/
private lemma setOf_mul_ofIdx_eq_insert (hf : ∀ k, f (P.root k) ≠ 0) (w : P.weylGroup)
    (j : P.simpleSystem f)
    (h : 0 < f (P.root (P.weylGroupToPerm w j))) :
    {i ∈ P.positiveSystem f | P.weylGroupToPerm (w * weylGroup.ofIdx P j) i ∉ P.positiveSystem f} =
      insert (j : ι) (P.reflectionPerm j ⁻¹'
        {i ∈ P.positiveSystem f | P.weylGroupToPerm w i ∉ P.positiveSystem f}) := by
  have hneg : P.weylGroupToPerm w (P.reflectionPerm j j) ∉ P.positiveSystem f := by
    rw [mem_positiveSystem, weylGroupToPerm_reflectionPerm_self, root_reflectionPerm,
      reflection_apply_self, map_neg, not_lt, neg_nonpos]
    exact h.le
  ext i
  simp only [mem_sep_iff, mem_insert_iff, mem_preimage, weylGroupToPerm_mul_ofIdx_apply]
  by_cases hij : i = j
  · subst hij
    exact iff_of_true ⟨simpleSystem_subset_positiveSystem P f j.property, hneg⟩ (.inl rfl)
  refine ⟨fun ⟨hi, hwi⟩ => .inr ⟨reflectionPerm_mem_positiveSystem hf j.property hi hij, hwi⟩, ?_⟩
  rintro (rfl | ⟨hi, hwi⟩)
  · exact (hij rfl).elim
  refine ⟨?_, hwi⟩
  -- `sⱼ i` is positive and is not `j`, since `w j` is positive, so `i = sⱼ (sⱼ i)` is positive.
  have hne : P.reflectionPerm j i ≠ j := by
    rintro hji
    rw [hji] at hwi
    exact hwi ((mem_positiveSystem P f).mpr h)
  simpa using reflectionPerm_mem_positiveSystem hf j.property hi hne

private lemma ncard_mul_ofIdx (hf : ∀ k, f (P.root k) ≠ 0) (w : P.weylGroup)
    (j : P.simpleSystem f)
    (h : 0 < f (P.root (P.weylGroupToPerm w j))) :
    {i ∈ P.positiveSystem f |
        P.weylGroupToPerm (w * weylGroup.ofIdx P j) i ∉ P.positiveSystem f}.ncard =
      {i ∈ P.positiveSystem f | P.weylGroupToPerm w i ∉ P.positiveSystem f}.ncard + 1 := by
  rw [setOf_mul_ofIdx_eq_insert hf w j h, ncard_insert_of_notMem,
    ncard_preimage_of_injective_subset_range
    (P.reflectionPerm j).injective (by simp)]
  rintro ⟨hj, -⟩
  exact (reflectionPerm_self_mem_positiveSystem_iff.mp hj).not_gt
    ((mem_positiveSystem P f).mp (simpleSystem_subset_positiveSystem P f j.property))

/-- **Length equals inversions.** The Coxeter length of `w` is the number of positive roots that
`w` sends to negative roots. -/
theorem length_simpleSystemCoxeterSystem_eq (w : P.weylGroup) :
    (P.simpleSystemCoxeterSystem hf).length w =
      {i ∈ P.positiveSystem f | P.weylGroupToPerm w i ∉ P.positiveSystem f}.ncard := by
  induction w using (P.simpleSystemCoxeterSystem hf).simple_induction_right with
  | one =>
    rw [CoxeterSystem.length_one, eq_comm, ncard_eq_zero]
    ext i
    simp [mem_positiveSystem]
  | mul_simple_right w j ih =>
    rw [simpleSystemCoxeterSystem_simple]
    rcases (hf (P.weylGroupToPerm w j)).lt_or_gt with h | h
    · -- `w αⱼ` is negative, so the statement for `w` is the one for `w sⱼ` with `w sⱼ αⱼ > 0`.
      have h' : 0 < f (P.root (P.weylGroupToPerm (w * weylGroup.ofIdx P j) j)) := by
        rw [weylGroupToPerm_mul_ofIdx_apply, weylGroupToPerm_reflectionPerm_self,
          root_reflectionPerm, reflection_apply_self, map_neg]
        exact neg_pos.mpr h
      have hn := ncard_mul_ofIdx hf _ j h'
      have hl := (isRightDescent_simpleSystemCoxeterSystem_iff hf w j).mpr h
      rw [CoxeterSystem.IsRightDescent, simpleSystemCoxeterSystem_simple] at hl
      rw [mul_assoc, weylGroup.ofIdx_mul_self, mul_one] at hn
      have := (P.simpleSystemCoxeterSystem hf).length_mul_simple w j
      rw [simpleSystemCoxeterSystem_simple] at this
      omega
    · have hl := mt (isRightDescent_simpleSystemCoxeterSystem_iff hf w j).mp h.not_gt
      rw [CoxeterSystem.IsRightDescent, simpleSystemCoxeterSystem_simple] at hl
      have := (P.simpleSystemCoxeterSystem hf).length_mul_simple w j
      rw [simpleSystemCoxeterSystem_simple] at this
      have hn := ncard_mul_ofIdx hf w j h
      omega

/-- **The reflections of the Coxeter system of a simple system are the root reflections.** Every
conjugate of a simple reflection is the reflection in the transported simple root, and every root
is carried to a simple root by the Weyl group. -/
theorem isReflection_simpleSystemCoxeterSystem_iff {w : P.weylGroup} :
    (P.simpleSystemCoxeterSystem hf).IsReflection w ↔ ∃ i : ι, w = weylGroup.ofIdx P i := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, j, rfl⟩
    exact ⟨P.weylGroupToPerm u j, by
      rw [simpleSystemCoxeterSystem_simple, weylGroup.ofIdx_weylGroupToPerm_eq_conj]⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨u, -, hu⟩ := exists_weylGroupToPerm_mem_simpleSystem hf i
    refine ⟨u⁻¹, ⟨_, hu⟩, ?_⟩
    rw [simpleSystemCoxeterSystem_simple, weylGroup.ofIdx_weylGroupToPerm_eq_conj]
    group

end RootPairing
