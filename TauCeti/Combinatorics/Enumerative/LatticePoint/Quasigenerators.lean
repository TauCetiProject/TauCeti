/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.Combinatorics.Enumerative.LatticePoint.Parallelepiped

/-!
# Quasigenerators of a simplicial monoid

A family `α` of vectors of natural numbers is a family of *quasigenerators* of a set
`F ⊆ (ι → ℕ)` when the `αₖ` are linearly independent
over `ℚ` and `F` is the simplicial monoid `M(α)` of the family.
Linear independence makes `M(α)` the set of lattice points of the simplicial
cone spanned by the `αₖ`, so a family of quasigenerators is a choice of one nonzero lattice point
on each extreme ray (edge) of that cone, up to the positive rational rescaling that replaces a
lattice point by another lattice point of the same ray.

The main result is that this choice is unique up to reindexing and positive rational rescaling:
any two finite families of quasigenerators of the same set have the same cardinality, and after a
bijection of the index types each member of one family is a positive rational multiple of the
corresponding member of the other. Consequently the interior `M⁺(α)` of a finite family of
quasigenerators depends only on `F`, and not on the chosen family of quasigenerators.

## Main definitions

* `TauCeti.IsQuasigenerators F α`: `α` is a family of quasigenerators of `F`.

## Main results

* `TauCeti.IsQuasigenerators.existsUnique_pos_smul`: each member of a finite family of
  quasigenerators is a positive rational multiple of a unique member of any other finite family of
  quasigenerators of the same set.
* `TauCeti.IsQuasigenerators.exists_equiv_pos_smul`: quasigenerators are unique up to reindexing
  and positive rational rescaling.
* `TauCeti.IsQuasigenerators.of_equiv_pos_smul`: conversely, reindexing and positive rational
  rescaling of quasigenerators gives quasigenerators of the same set.
* `TauCeti.IsQuasigenerators.simplicialInterior_eq`: the interior of a simplicial monoid depends
  only on the monoid.
* `TauCeti.isQuasigenerators_univ_single`: the unit vectors are quasigenerators of `ℕ^ι`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5.
-/

public section

open Finset

namespace TauCeti

variable {ι κ κ' : Type*} {F : Set (ι → ℕ)}
variable {α : κ → ι → ℕ} {β : κ' → ι → ℕ}

/-- The family `α : κ → ι → ℕ`, indexed by `κ`, is a family of *quasigenerators* of the set
`F ⊆ (ι → ℕ)` of vectors of natural numbers if the members of `α` are linearly independent over
`ℚ` and `F` is the simplicial monoid of `α`. The definition itself does not require `κ` to be
finite; the uniqueness results below assume finite index types. -/
structure IsQuasigenerators (F : Set (ι → ℕ)) (α : κ → ι → ℕ) : Prop where
  /-- The quasigenerators `α k`, viewed as vectors with rational coordinates, are linearly
  independent over `ℚ`. -/
  linearIndependent : LinearIndependent ℚ fun k i => (α k i : ℚ)
  /-- The set `F` of which `α` is a family of quasigenerators is the simplicial monoid of `α`. -/
  eq_simplicialMonoid : F = simplicialMonoid α

/-- A family is a family of quasigenerators of `F` if and only if it is linearly independent over
`ℚ` and `F` is its simplicial monoid. -/
theorem isQuasigenerators_iff :
    IsQuasigenerators F α ↔
      LinearIndependent ℚ (fun k i => (α k i : ℚ)) ∧ F = simplicialMonoid α :=
  ⟨fun h => ⟨h.linearIndependent, h.eq_simplicialMonoid⟩, fun h => ⟨h.1, h.2⟩⟩

/-- A linearly independent family is a family of quasigenerators of its simplicial monoid. -/
theorem isQuasigenerators_simplicialMonoid
    (hα : LinearIndependent ℚ fun k i => (α k i : ℚ)) :
    IsQuasigenerators (simplicialMonoid α : Set (ι → ℕ)) α :=
  ⟨hα, rfl⟩

namespace IsQuasigenerators

/-- If `α` is a family of quasigenerators of `F`, then its member `α k` is nonzero for every
index `k`. -/
theorem ne_zero (hα : IsQuasigenerators F α) (k : κ) : α k ≠ 0 := by
  intro h
  exact hα.linearIndependent.ne_zero k (funext fun i => by simp [h])

/-- If `α` is a family of quasigenerators of `F`, then its member `α k` belongs to `F` for every
index `k`. -/
theorem apply_mem (hα : IsQuasigenerators F α) (k : κ) : α k ∈ F := by
  rw [hα.eq_simplicialMonoid]
  exact apply_mem_simplicialMonoid α k

end IsQuasigenerators

/-! ### Rational combinations and spans -/

variable [Finite κ] [Finite κ']

omit [Finite κ] [Finite κ'] in
/-- Each member of a family of quasigenerators is a nonnegative rational combination of any finite
family of quasigenerators of the same set. -/
theorem IsQuasigenerators.exists_nonneg_coeff [Fintype κ']
    (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) (k : κ) :
    ∃ b : κ' → ℚ, (∀ j, 0 ≤ b j) ∧ ∀ i, (α k i : ℚ) = ∑ j, b j * β j i :=
  by
  have hmem : α k ∈ (simplicialMonoid β : Set (ι → ℕ)) := by
    rw [← hβ.eq_simplicialMonoid]
    exact hα.apply_mem k
  rw [coe_simplicialMonoid] at hmem
  exact mem_ratCombinations.1 hmem

omit [Finite κ] in
/-- The rational span of one family of quasigenerators is contained in the span of any finite
family of quasigenerators of the same set. -/
theorem IsQuasigenerators.span_le_span
    (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) :
    Submodule.span ℚ (Set.range fun k i => (α k i : ℚ)) ≤
      Submodule.span ℚ (Set.range fun j i => (β j i : ℚ)) := by
  have := Fintype.ofFinite κ'
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, rfl⟩
  obtain ⟨b, -, hb⟩ := hα.exists_nonneg_coeff hβ k
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨b, funext fun i => ?_⟩
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hb i).symm

/-- The rational span of a finite family of quasigenerators depends only on the set: two finite
families of quasigenerators of the same set have the same rational span. -/
theorem IsQuasigenerators.span_eq (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) :
    Submodule.span ℚ (Set.range fun k i => (α k i : ℚ)) =
      Submodule.span ℚ (Set.range fun j i => (β j i : ℚ)) :=
  le_antisymm (hα.span_le_span hβ) (hβ.span_le_span hα)

/-- Two finite families of quasigenerators of the same set have the same cardinality. -/
theorem IsQuasigenerators.card_eq (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) :
    Nat.card κ = Nat.card κ' := by
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← finrank_span_eq_card hα.linearIndependent,
    ← finrank_span_eq_card hβ.linearIndependent, hα.span_eq hβ]

/-! ### Each quasigenerator lies on a unique ray of the other family -/


omit [Finite κ] [Finite κ'] in
/-- Substituting nonnegative combinations of two finite families of quasigenerators recovers each
quasigenerator as a combination of itself with coefficient `1`. -/
private theorem exists_coeff_subst [Fintype κ] [Fintype κ']
    (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) (k : κ) :
    ∃ A : κ' → ℚ, ∃ B : κ' → κ → ℚ,
      (∀ j, 0 ≤ A j) ∧ (∀ j m, 0 ≤ B j m) ∧
        (∀ i, (α k i : ℚ) = ∑ j, A j * β j i) ∧
          (∀ j i, (β j i : ℚ) = ∑ m, B j m * α m i) ∧
            (∑ j, A j * B j k = 1) ∧ ∀ m, m ≠ k → ∑ j, A j * B j m = 0 := by
  classical
  obtain ⟨A, hA, hAeq⟩ := hα.exists_nonneg_coeff hβ k
  have hB (j : κ') := hβ.exists_nonneg_coeff hα j
  choose B hBnn hBeq using hB
  have hsubst (i : ι) : (α k i : ℚ) = ∑ m, (∑ j, A j * B j m) * α m i := by
    calc
      (α k i : ℚ) = ∑ j, A j * β j i := hAeq i
      _ = ∑ j, A j * ∑ m, B j m * α m i := by simp_rw [hBeq]
      _ = ∑ j, ∑ m, A j * (B j m * α m i) := by simp_rw [mul_sum]
      _ = ∑ m, ∑ j, A j * B j m * α m i := by
        rw [sum_comm]
        simp_rw [mul_assoc]
      _ = ∑ m, (∑ j, A j * B j m) * α m i := by simp_rw [sum_mul]
  have hc : (fun m => ∑ j, A j * B j m) = Pi.single k 1 := by
    refine hα.linearIndependent.fintypeLinearCombination_injective ?_
    ext i
    simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hsubst i]
    simp [Pi.single_apply]
  refine ⟨A, B, hA, hBnn, hAeq, hBeq, by simpa using congrFun hc k, fun m hm => ?_⟩
  simpa [hm] using congrFun hc m

/-- Each member of a finite family of quasigenerators is a positive rational multiple of some
member of any other finite family of quasigenerators of the same set. -/
private theorem exists_pos_mul
    (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) (k : κ) :
    ∃ j, ∃ q : ℚ, 0 < q ∧ (∀ i, (α k i : ℚ) = q * β j i) ∧
      ∀ i, (β j i : ℚ) = q⁻¹ * α k i := by
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  obtain ⟨A, B, hA, hBnn, -, hBeq, hdiag, hoff⟩ := exists_coeff_subst hα hβ k
  obtain ⟨j, hj⟩ : ∃ j, 0 < A j := by
    by_contra hnone
    push Not at hnone
    have hsum0 : ∑ j, A j * B j k = 0 :=
      sum_eq_zero fun j _ => by
        have : A j = 0 := le_antisymm (hnone j) (hA j)
        simp [this]
    simp [hsum0] at hdiag
  have hBj (j : κ') (hAj : 0 < A j) (m : κ) (hm : m ≠ k) : B j m = 0 := by
    have hzero := hoff m hm
    have hterm : A j * B j m = 0 := by
      refine le_antisymm ?_ (mul_nonneg (hA j) (hBnn j m))
      have := single_le_sum (fun t _ => mul_nonneg (hA t) (hBnn t m)) (mem_univ j)
      rwa [hzero] at this
    exact (mul_eq_zero.1 hterm).resolve_left hAj.ne'
  have hBjk : 0 < B j k := by
    refine (hBnn j k).lt_of_ne ?_
    intro h0
    have hβ0 : (fun i => (β j i : ℚ)) = 0 := by
      ext i
      rw [hBeq j i]
      refine sum_eq_zero fun m _ => ?_
      by_cases hm : m = k
      · simp [hm, ← h0]
      · simp [hBj j hj m hm]
    exact hβ.linearIndependent.ne_zero j hβ0
  have hβj (i : ι) : (β j i : ℚ) = B j k * α k i := by
    rw [hBeq j i]
    refine (sum_eq_single k (fun m _ hm => by simp [hBj j hj m hm]) (by simp)).trans ?_
    simp
  refine ⟨j, (B j k)⁻¹, inv_pos.2 hBjk, fun i => ?_, fun i => ?_⟩
  · exact (eq_inv_smul_iff₀ hBjk.ne').2 (hβj i).symm
  · rw [hβj i]
    exact congrArg (· * (α k i : ℚ)) (inv_inv _).symm

/-- Let `α` and `β` be finite families of quasigenerators of the same set `F`. For each index `k`,
the member `α k` is a positive rational multiple of `β j` for exactly one index `j`. -/
theorem IsQuasigenerators.existsUnique_pos_smul
    (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) (k : κ) :
    ∃! j, ∃ q : ℚ, 0 < q ∧ (fun i => (α k i : ℚ)) = q • fun i => (β j i : ℚ) := by
  obtain ⟨j, q, hq, hmul, hβj⟩ := exists_pos_mul hα hβ k
  refine ⟨j, ⟨q, hq, funext fun i => by simp [hmul i]⟩, ?_⟩
  rintro j' ⟨q', _, hqeq⟩
  refine (hβ.linearIndependent.eq_of_smul_apply_eq_smul_apply (1 : ℚ) (q⁻¹ * q')
      j j' one_ne_zero ?_).symm
  ext i
  have hi := congrFun hqeq i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  simp [hβj i, hi, mul_assoc]

/-- **Uniqueness of quasigenerators.** If `α` and `β` are two finite families of quasigenerators of
the same set `F`, there is a bijection `e` between their index sets and positive rational numbers
`q k` such that `α k = q k • β (e k)` for every `k`, as vectors with
rational coordinates. -/
theorem IsQuasigenerators.exists_equiv_pos_smul
    (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) :
    ∃ e : κ ≃ κ', ∃ q : κ → ℚ, (∀ k, 0 < q k) ∧
      ∀ k, (fun i => (α k i : ℚ)) = q k • fun i => (β (e k) i : ℚ) := by
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  classical
  choose f hf using fun k => (hα.existsUnique_pos_smul hβ k).exists
  choose q hq using hf
  have hinj : Function.Injective f := by
    have hinv (k : κ) :
        ∃ p : ℚ, 0 < p ∧ (fun i => (β (f k) i : ℚ)) = p • fun i => (α k i : ℚ) := by
      exact ⟨(q k)⁻¹, inv_pos.2 (hq k).1, (eq_inv_smul_iff₀ (hq k).1.ne').2 (hq k).2.symm⟩
    intro k k' hkk'
    have hk' := hinv k'
    rw [← hkk'] at hk'
    exact (hβ.existsUnique_pos_smul hα (f k)).unique (hinv k) hk'
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2
      ⟨hinj, by simpa [Nat.card_eq_fintype_card] using hα.card_eq hβ⟩
  exact ⟨Equiv.ofBijective f hbij, q, fun k => (hq k).1, fun k => (hq k).2⟩


omit [Finite κ] [Finite κ'] in
/-- If `α` and `β` are finite families of quasigenerators of the same set `F`, then their interiors
`M⁺(α)` and `M⁺(β)` are equal: the interior depends only on `F`. -/
theorem IsQuasigenerators.simplicialInterior_eq [Fintype κ] [Fintype κ']
    (hα : IsQuasigenerators F α) (hβ : IsQuasigenerators F β) :
    simplicialInterior α = simplicialInterior β := by
  obtain ⟨e, q, hq, h⟩ := hα.exists_equiv_pos_smul hβ
  exact simplicialInterior_eq_of_equiv_pos_smul e hq h

omit [Finite κ] [Finite κ'] in
/-- Reindexing a family of quasigenerators of `F` and rescaling each member by a positive rational
number gives again a family of quasigenerators of `F`. The rescaling equation forces each
coefficient to be positive because the original family has no zero vector. -/
theorem IsQuasigenerators.of_equiv_pos_smul (hα : IsQuasigenerators F α) (e : κ ≃ κ')
    {q : κ → ℚ} (h : ∀ k, (fun i => (α k i : ℚ)) = q k • fun i => (β (e k) i : ℚ)) :
    IsQuasigenerators F β := by
  have hq (k : κ) : 0 < q k := by
    have hi : ∃ i, α k i ≠ 0 := by
      by_contra! hzero
      exact hα.ne_zero k (funext hzero)
    obtain ⟨i, hi⟩ := hi
    have hpos : (0 : ℚ) < α k i := by exact_mod_cast Nat.pos_of_ne_zero hi
    have heq : (α k i : ℚ) = q k * (β (e k) i : ℚ) := by
      simpa using congrFun (h k) i
    exact pos_of_mul_pos_left (heq ▸ hpos) (Nat.cast_nonneg _)
  refine ⟨?_, ?_⟩
  · have hinv (k : κ) :
        (fun i => (β (e k) i : ℚ)) = (q k)⁻¹ • fun i => (α k i : ℚ) :=
      (eq_inv_smul_iff₀ (hq k).ne').2 (h k).symm
    have hβ := (hα.linearIndependent.units_smul fun k =>
      Units.mk0 (q k)⁻¹ (inv_ne_zero (hq k).ne')).comp e.symm e.symm.injective
    convert hβ using 1
    ext j i
    have hj := congrFun (hinv (e.symm j)) i
    simp only [Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] at hj
    simp [hj, Units.smul_def]
  · rw [hα.eq_simplicialMonoid, simplicialMonoid_eq_of_equiv_pos_smul e hq h]
end TauCeti

/-! ### The unit vectors -/

namespace TauCeti

variable {ι : Type*}

/-- For a finite coordinate type `ι`, the unit vectors `Pi.single k 1`, each having `1` in
coordinate `k` and `0` elsewhere, are quasigenerators of all of `ℕ^ι`. -/
theorem isQuasigenerators_univ_single [Finite ι] [DecidableEq ι] :
    IsQuasigenerators (Set.univ : Set (ι → ℕ))
      fun k : ι => (Pi.single k (1 : ℕ) : ι → ℕ) := by
  refine ⟨?_, by simp⟩
  have h :
      (fun k : ι => fun i => ((Pi.single k (1 : ℕ) : ι → ℕ) i : ℚ)) =
        fun k => (Pi.single k (1 : ℚ) : ι → ℚ) := by
    ext k i
    simp [Pi.single_apply]
  rw [h]
  exact Pi.linearIndependent_single_one ι ℚ

end TauCeti
