/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient

import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Inversions.DominantChamber
import TauCeti.LinearAlgebra.RootSystem.Inversions.Flip
import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
import TauCeti.LinearAlgebra.RootSystem.Weyl.Face
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative

/-!
# Root signs at the orbit weights of a dominant weight

Let `λ` be a dominant weight for a base of a finite crystallographic reduced root system, with
stabilizer the standard parabolic subgroup `W_λ` of its walls
(`RootPairing.parabolic_wallIndices_eq_stabilizer`). Each orbit weight is `w λ` for a unique
minimal representative `w` of its coset in `W / W_λ`
(`TauCeti.existsUnique_isMinimalCosetRep_smul_eq`). This file counts the positive roots by the sign
of their pairing with `w λ`:

* exactly `ℓ(w)` positive roots pair negatively with `w λ`;
* exactly `N_λ - ℓ(w)` pair positively, where `N_λ` is the number of positive roots not orthogonal
  to `λ`, that is, the positive roots outside the root subsystem of the stabilizer.

The first count holds because the negatively pairing positive roots are exactly the inversions of
`w⁻¹` (`TauCeti.setOf_isPos_and_coroot'_smul_neg_eq_inversions_inv`). Every inversion `β` of `w⁻¹`
pairs nonpositively with `w λ`; if it paired to zero, `s_β` would fix `w λ`, so `s_β w` would be a
shorter element of the coset `w W_λ`. This characterizes minimality
(`TauCeti.isMinimalCosetRep_iff_forall_mem_inversions_inv_coroot'_smul_ne_zero`). The second count
uses that the number of positive roots not orthogonal to a weight is invariant under the Weyl group
(`TauCeti.ncard_setOf_isPos_and_coroot'_smul_ne_zero`), since root negation exchanges the positive
roots pairing positively with the negative roots pairing negatively. The roots orthogonal to `λ`,
which on a chamber wall form a nonempty subsystem, are excluded from both counts.

Conversely, for an arbitrary weight `x` the positive roots pairing negatively with `x` are the
inversions of a unique Weyl-group element `w`
(`TauCeti.existsUnique_inversions_eq_setOf_isPos_and_coroot'_neg`), and `w x` is dominant. This
`w` is the shortest element carrying `x` into the dominant chamber. The same holds for a coweight
and the roots pairing negatively with it
(`TauCeti.existsUnique_inversions_eq_setOf_isPos_and_root'_neg`).

In the Morse theory of a height function `f_X = ⟨·, X⟩` on a coadjoint orbit, the critical point
at `w λ` has index twice the number of positive roots `β` with `⟨X, β^∨⟩ ⟨w λ, β^∨⟩ > 0`. For `X`
in the open dominant chamber that number is `N_λ - ℓ(w)`, and for `X` in the open antidominant
chamber it is `ℓ(w)`
(`TauCeti.ncard_setOf_isPos_and_mul_coroot'_smul_pos_add_length_of_mem_openDominantChamber`,
`TauCeti.ncard_setOf_isPos_and_mul_coroot'_smul_pos_of_neg_mem_openDominantChamber`). The
statements here are about root pairings only; for a compact Lie group they are applied to the root
system of a maximal torus.

## Main results

* `TauCeti.isMinimalCosetRep_iff_forall_mem_inversions_inv_coroot'_smul_ne_zero`: `w` is minimal in
  `w W_λ` exactly when no inversion of `w⁻¹` is orthogonal to `w λ`.
* `TauCeti.isMinimalCosetRep_iff_forall_mem_inversions_root'_ne_zero`: the same criterion for the
  stabilizer of a dominant coweight, in terms of the inversions of `w`.
* `TauCeti.setOf_isPos_and_coroot'_smul_neg_eq_inversions_inv`: for minimal `w`, the positive
  roots pairing negatively with `w λ` are the inversions of `w⁻¹`.
* `TauCeti.ncard_setOf_isPos_and_coroot'_smul_neg`: there are `ℓ(w)` of them.
* `TauCeti.ncard_setOf_isPos_and_coroot'_smul_pos_add_length`: for minimal `w`, the number of
  positive roots pairing positively with `w λ`, plus `ℓ(w)`, is `N_λ`.
* `TauCeti.existsUnique_inversions_eq_setOf_isPos_and_coroot'_neg` and
  `TauCeti.existsUnique_inversions_eq_setOf_isPos_and_root'_neg`: **the positive roots pairing
  negatively with a given weight, or coweight, are the inversions of a unique Weyl-group element.**
* `TauCeti.inversions_eq_setOf_isPos_and_coroot'_neg_iff` and
  `TauCeti.inversions_eq_setOf_isPos_and_root'_neg_iff`:
  this element is characterized by carrying the weight, or coweight, into the dominant chamber
  without inverting a root orthogonal to it.
* `TauCeti.ncard_setOf_isPos_and_mul_coroot'_smul_pos_add_length_of_mem_openDominantChamber` and
  `TauCeti.ncard_setOf_isPos_and_mul_coroot'_smul_pos_of_neg_mem_openDominantChamber`: the index
  counts for `X` in the open dominant and antidominant chambers.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Section 2.4.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Sections 1.7 and 1.10.
-/

public section

namespace TauCeti

open RootPairing Set

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : _root_.RootPairing ι R M N} {b : P.Base}
  [LinearOrder R] [IsStrictOrderedRing R] [Finite ι]

/-! ### Minimal coset representatives -/

variable [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced] {lam : M}

/-- **Minimal coset representatives are detected by their inversions.** For a dominant weight `λ`,
a Weyl-group element `w` is the minimal representative of its coset `w W_λ` exactly when no
inversion of `w⁻¹` is orthogonal to `w λ`. If an inversion `β` were orthogonal to `w λ`, then
`s_β w` would be a shorter element of the same coset. -/
theorem isMinimalCosetRep_iff_forall_mem_inversions_inv_coroot'_smul_ne_zero
    (hlam : lam ∈ dominantChamber P b) {w : P.weylGroup} :
    (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w ↔
      ∀ i ∈ inversions P b w⁻¹, P.coroot' i (w • lam) ≠ 0 := by
  refine ⟨fun hw i hi hzero ↦ ?_, fun h ↦ ?_⟩
  · -- The reflection `s_β` fixes `w λ`, so `s_β w` lies in the coset of `w`, but it is shorter.
    have hmem : w⁻¹ * (RootPairing.weylGroup.ofIdx P i * w) ∈
        (weylCoxeterSystem P b).parabolic (P.wallIndices b lam) := by
      rw [inv_mul_mem_parabolic_wallIndices_iff hlam, mul_smul,
        ofIdx_smul_eq_self_of_coroot'_eq_zero hzero]
    have hle := (weylCoxeterSystem P b).length_mul_of_isMinimalCosetRep hw hmem
    have hlt := (ncard_inversions_ofIdx_mul_lt_iff P b w ((mem_inversions P b _ i).mp hi).1).mpr hi
    rw [mul_inv_cancel_left, length_weylCoxeterSystem_eq, length_weylCoxeterSystem_eq] at hle
    omega
  · -- A wall reflection `s_j` fixes `λ`, so every inversion of `w⁻¹` pairs negatively with
    -- `(w s_j) λ = w λ` and is an inversion of `(w s_j)⁻¹`; hence `s_j` does not shorten `w`.
    rw [CoxeterSystem.isMinimalCosetRep_iff]
    intro j hj hdesc
    rw [CoxeterSystem.IsRightDescent, length_weylCoxeterSystem_eq, length_weylCoxeterSystem_eq,
      ← ncard_inversions_inv P b (w * _), ← ncard_inversions_inv P b w] at hdesc
    refine hdesc.not_ge (ncard_le_ncard fun i hi ↦
      mem_inversions_inv_of_coroot'_smul_neg P b hlam ((mem_inversions P b _ i).mp hi).1 ?_)
    rw [mul_smul, MulAction.mem_stabilizer_iff.mp ((P.parabolic_wallIndices_eq_stabilizer b
      hlam).le ((weylCoxeterSystem P b).simple_mem_parabolic hj))]
    exact (coroot'_smul_nonpos_of_mem_inversions_inv P b hlam hi).lt_of_ne (h i hi)

omit [P.flip.IsReduced] in
/-- **Minimal coset representatives for the stabilizer of a coweight.** Let `x` be a dominant
coweight and let `I` be the set of the simple roots vanishing on `x`. A Weyl-group element `w` is
minimal in its coset `w W_I` exactly when no inversion of `w` vanishes on `x`. -/
theorem isMinimalCosetRep_iff_forall_mem_inversions_root'_ne_zero {x : N}
    (hx : x ∈ dominantChamber P.flip b.flip) {w : P.weylGroup} :
    (weylCoxeterSystem P b).IsMinimalCosetRep {i | P.root' i x = 0} w ↔
      ∀ i ∈ inversions P b w, P.root' i x ≠ 0 := by
  simp only [CoxeterSystem.isMinimalCosetRep_iff, isRightDescent_weylCoxeterSystem_iff, not_not,
    mem_inversions]
  refine ⟨fun hw i hi h0 ↦ hi.2 (isPos_weylGroupToPerm_of_mem_leviRoots hw hi.1
    ((root'_eq_zero_iff_mem_leviRoots hx i).mp h0)), fun h i hi ↦ ?_⟩
  by_contra hneg
  exact h i ⟨b.isPos_of_mem_support i.property, hneg⟩ hi

/-- **The positive roots pairing negatively with an orbit weight are the inversions of the inverse
of its minimal coset representative.** -/
theorem setOf_isPos_and_coroot'_smul_neg_eq_inversions_inv (hlam : lam ∈ dominantChamber P b)
    {w : P.weylGroup} (hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w) :
    {i | b.IsPos i ∧ P.coroot' i (w • lam) < 0} = inversions P b w⁻¹ := by
  have h := (isMinimalCosetRep_iff_forall_mem_inversions_inv_coroot'_smul_ne_zero hlam).mp hw
  ext i
  refine ⟨fun hi ↦ mem_inversions_inv_of_coroot'_smul_neg P b hlam hi.1 hi.2, fun hi ↦
    ⟨((mem_inversions P b _ i).mp hi).1,
      (coroot'_smul_nonpos_of_mem_inversions_inv P b hlam hi).lt_of_ne (h i hi)⟩⟩

/-- **Length formula on `W / W_λ`, negative side.** For a dominant weight `λ` and the minimal
representative `w` of a coset of its stabilizer, exactly `ℓ(w)` positive roots pair negatively with
`w λ`. -/
theorem ncard_setOf_isPos_and_coroot'_smul_neg (hlam : lam ∈ dominantChamber P b)
    {w : P.weylGroup} (hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w) :
    {i | b.IsPos i ∧ P.coroot' i (w • lam) < 0}.ncard = (weylCoxeterSystem P b).length w := by
  rw [setOf_isPos_and_coroot'_smul_neg_eq_inversions_inv hlam hw, ncard_inversions_inv,
    length_weylCoxeterSystem_eq]

/-- **Length formula on `W / W_λ`, positive side.** For a dominant weight `λ` and the minimal
representative `w` of a coset of its stabilizer, the number of positive roots pairing positively
with `w λ`, plus `ℓ(w)`, is the number of positive roots not orthogonal to `λ`. The roots of the
stabilizer, orthogonal to `λ`, are not counted. -/
theorem ncard_setOf_isPos_and_coroot'_smul_pos_add_length (hlam : lam ∈ dominantChamber P b)
    {w : P.weylGroup} (hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w) :
    {i | b.IsPos i ∧ 0 < P.coroot' i (w • lam)}.ncard + (weylCoxeterSystem P b).length w =
      {i | b.IsPos i ∧ P.coroot' i lam ≠ 0}.ncard := by
  rw [← ncard_setOf_isPos_and_coroot'_smul_ne_zero P b w,
    ncard_setOf_isPos_and_coroot'_ne_zero_eq_add, ncard_setOf_isPos_and_coroot'_smul_neg hlam hw,
    add_comm]

/-- **Index count for a height in the open dominant chamber.** For `X` in the open dominant chamber,
a dominant weight `λ` and the minimal representative `w` of a coset of its stabilizer, the number of
positive roots `β` with `⟨X, β^∨⟩ ⟨w λ, β^∨⟩ > 0`, plus `ℓ(w)`, is the number of positive roots not
orthogonal to `λ`. -/
theorem ncard_setOf_isPos_and_mul_coroot'_smul_pos_add_length_of_mem_openDominantChamber
    (hlam : lam ∈ dominantChamber P b)
    {w : P.weylGroup} (hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w)
    {X : M} (hX : X ∈ openDominantChamber P b) :
    {i | b.IsPos i ∧ 0 < P.coroot' i X * P.coroot' i (w • lam)}.ncard +
        (weylCoxeterSystem P b).length w =
      {i | b.IsPos i ∧ P.coroot' i lam ≠ 0}.ncard := by
  rw [← ncard_setOf_isPos_and_coroot'_smul_pos_add_length hlam hw]
  congr 2
  ext i
  refine and_congr_right fun hi ↦ mul_pos_iff_of_pos_left ?_
  exact coroot'_pos_of_mem_posRoots P b hX ((mem_posRoots P b i).mpr hi)

/-- **Index count for a height in the open antidominant chamber.** For `-X` in the open dominant
chamber, a dominant weight `λ` and the minimal representative `w` of a coset of its stabilizer,
exactly `ℓ(w)` positive roots `β` have `⟨X, β^∨⟩ ⟨w λ, β^∨⟩ > 0`. -/
theorem ncard_setOf_isPos_and_mul_coroot'_smul_pos_of_neg_mem_openDominantChamber
    (hlam : lam ∈ dominantChamber P b)
    {w : P.weylGroup} (hw : (weylCoxeterSystem P b).IsMinimalCosetRep (P.wallIndices b lam) w)
    {X : M} (hX : -X ∈ openDominantChamber P b) :
    {i | b.IsPos i ∧ 0 < P.coroot' i X * P.coroot' i (w • lam)}.ncard =
      (weylCoxeterSystem P b).length w := by
  rw [← ncard_setOf_isPos_and_coroot'_smul_neg hlam hw]
  congr 1
  ext i
  refine and_congr_right fun hi ↦ ?_
  have h := mul_pos_iff_of_pos_left (b := -P.coroot' i (w • lam))
    (coroot'_pos_of_mem_posRoots P b hX ((mem_posRoots P b i).mpr hi))
  rwa [map_neg, neg_mul_neg, neg_pos] at h

/-! ### The element carrying a weight into the dominant chamber -/

section ToDominant

omit [P.IsReduced] [P.flip.IsReduced]

/-- **The inversions of `w` are the positive roots pairing negatively with the weight `x`** exactly
when `w x` is dominant and no inversion of `w` is orthogonal to `x`. -/
theorem inversions_eq_setOf_isPos_and_coroot'_neg_iff {w : P.weylGroup} {x : M} :
    inversions P b w = {i | b.IsPos i ∧ P.coroot' i x < 0} ↔
      w • x ∈ dominantChamber P b ∧ ∀ i ∈ inversions P b w, P.coroot' i x ≠ 0 := by
  let := P.indexNeg
  refine ⟨fun h ↦ ⟨(mem_dominantChamber P b _).mpr fun i hi ↦ ?_, fun i hi ↦ (h.le hi).2.ne⟩,
    fun ⟨hdom, hne⟩ ↦ ?_⟩
  · -- Write the simple root as `w αⱼ`. If `αⱼ` is negative, then `-αⱼ` is an inversion of `w`.
    obtain ⟨j, rfl⟩ := (P.weylGroupToPerm w).surjective i
    have hpos := b.isPos_of_mem_support hi
    rw [coroot'_weylGroupToPerm_smul]
    by_contra! hj
    by_cases hj' : b.IsPos j
    · exact ((mem_inversions P b w j).mp (h.ge ⟨hj', hj⟩)).2 hpos
    · have hmem : -j ∈ inversions P b w := by
        rw [mem_inversions, P.weylGroupToPerm_neg, Base.IsPos.neg_iff_not, Base.IsPos.neg_iff_not,
          not_not]
        exact ⟨hj', hpos⟩
      have hneg := (h.le hmem).2
      rw [P.indexNeg_neg, coroot'_reflectionPerm_self, LinearMap.neg_apply] at hneg
      linarith
  · have := b.isReduced
    have := b.flip.isReduced
    have hmin := (isMinimalCosetRep_iff_forall_mem_inversions_inv_coroot'_smul_ne_zero hdom
      (w := w⁻¹)).mpr (by simpa only [inv_inv, inv_smul_smul] using hne)
    simpa only [inv_inv, inv_smul_smul] using
      (setOf_isPos_and_coroot'_smul_neg_eq_inversions_inv hdom hmin).symm

variable (P b) in
/-- **For every weight `x` there is a unique Weyl-group element whose inversions are the positive
roots pairing negatively with `x`.** It carries `x` into the dominant chamber, by
`TauCeti.inversions_eq_setOf_isPos_and_coroot'_neg_iff`. -/
theorem existsUnique_inversions_eq_setOf_isPos_and_coroot'_neg (x : M) :
    ∃! w : P.weylGroup, inversions P b w = {i | b.IsPos i ∧ P.coroot' i x < 0} := by
  have := b.isReduced
  have := b.flip.isReduced
  obtain ⟨u, hu⟩ := P.dominantRepresentative_mem_orbit b x
  have hdom := P.dominantRepresentative_mem_dominantChamber b x
  rw [← hu] at hdom
  -- The minimal representative `v` with `v (u x) = x` has the required inverse.
  obtain ⟨v, ⟨hv, hvx⟩, -⟩ := existsUnique_isMinimalCosetRep_smul_eq hdom u⁻¹
  have hinv := setOf_isPos_and_coroot'_smul_neg_eq_inversions_inv hdom hv
  simp only [hvx, inv_smul_smul] at hinv
  refine ⟨v⁻¹, hinv.symm, fun w hw ↦ inversionsFinset_injective P b (Finset.ext fun i ↦ ?_)⟩
  rw [mem_inversionsFinset, mem_inversionsFinset, ← hinv]
  exact Set.ext_iff.mp hw i

/-- **The inversions of `w` are the positive roots pairing negatively with the coweight `x`**
exactly when `w x` is dominant and no inversion of `w` is orthogonal to `x`. -/
theorem inversions_eq_setOf_isPos_and_root'_neg_iff {w : P.weylGroup} {x : N} :
    inversions P b w = {i | b.IsPos i ∧ P.root' i x < 0} ↔
      (w : P.Aut).coweightEquiv.symm x ∈ dominantChamber P.flip b.flip ∧
        ∀ i ∈ inversions P b w, P.root' i x ≠ 0 := by
  have := b.isReduced
  have := b.flip.isReduced
  simpa only [inversions_weylGroupFlipEquiv, Base.isPos_flip_iff, weylGroupFlipEquiv_smul,
    ← P.flip.flip_root', RootPairing.flip_flip] using
    inversions_eq_setOf_isPos_and_coroot'_neg_iff (b := b.flip) (w := P.weylGroupFlipEquiv w)
      (x := x)

variable (P b) in
/-- **For every coweight `x` there is a unique Weyl-group element whose inversions are the positive
roots pairing negatively with `x`.** It carries `x` into the dominant chamber, by
`TauCeti.inversions_eq_setOf_isPos_and_root'_neg_iff`. -/
theorem existsUnique_inversions_eq_setOf_isPos_and_root'_neg (x : N) :
    ∃! w : P.weylGroup, inversions P b w = {i | b.IsPos i ∧ P.root' i x < 0} := by
  have := b.isReduced
  have := b.flip.isReduced
  simpa only [P.weylGroupFlipEquiv.bijective.existsUnique_iff, inversions_weylGroupFlipEquiv,
    Base.isPos_flip_iff, ← P.flip.flip_root', RootPairing.flip_flip] using
    existsUnique_inversions_eq_setOf_isPos_and_coroot'_neg P.flip b.flip x

end ToDominant

end TauCeti
