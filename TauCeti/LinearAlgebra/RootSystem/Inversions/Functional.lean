/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Inversions.Basic
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction

/-!
# Inversions and dominant functionals

Let `P` be a finite crystallographic root pairing with a base `b`, and let `f` be an additive map
from the weight space to a linearly ordered group `A`. The map `f` is *dominant* if it is
nonnegative on the simple roots. This file shows that `f` has a dominant conjugate under the Weyl
group, and a preferred element `w` with `f ∘ w⁻¹` dominant: the one whose inversions are the
positive roots on which `f` is negative. The dominant conjugate is shown to be unique if `A` is a
module over the coefficient ring and `f` is linear; for this a partial order on `A` is enough.

For `A` the coefficient ring, the functionals are the coweights, and on the dual root pairing they
are the weights; `TauCeti/LinearAlgebra/RootSystem/Weyl/MinimalCosetRep.lean` states these cases.
For a root datum over `ℤ` and `A = ℝ`, the functionals are the real coweights.

## Main results

* `RootPairing.existsUnique_inversions_eq_setOf_isPos_and_map_root_neg`: the positive roots on which
  `f` is negative are the inversions of a unique Weyl-group element.
* `RootPairing.inversions_eq_setOf_isPos_and_map_root_neg_iff`: this element `w` is characterized by
  `f ∘ w⁻¹` being dominant and `f` not vanishing on an inversion of `w`.
* `RootPairing.map_smul_eq_of_forall_nonneg` and
  `RootPairing.eq_of_forall_nonneg_of_forall_map_smul_eq`: a dominant linear functional is the only
  dominant one in its Weyl orbit. For a root datum,
  `RootPairing.eq_of_forall_nonneg_of_forall_map_ofMul_ofAdd_smul_eq` states this for additive maps
  on the characters `Multiplicative M` of a torus, such as real cocharacters.

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Sections 1.7, 1.10 and 1.12.
-/

public section

namespace RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
  {A : Type*} [AddCommGroup A]

/-- If `f` is nonpositive on the inversions of `w`, then a root on which `f` is negative and which
`w` makes positive is positive. -/
theorem isPos_of_map_root_neg [Preorder A] [IsOrderedAddMonoid A] {b : P.Base} {f : M →+ A}
    {w : P.weylGroup} (hw : ∀ i ∈ inversions P b w, f (P.root i) ≤ 0) {i : ι}
    (hi : b.IsPos (P.weylGroupToPerm w i)) (hfi : f (P.root i) < 0) : b.IsPos i := by
  let := P.indexNeg
  by_contra hi'
  -- Otherwise the root `-αᵢ` is an inversion of `w`.
  have hneg := hw (-i) (by
    rw [mem_inversions, P.weylGroupToPerm_neg, Base.IsPos.neg_iff_not, Base.IsPos.neg_iff_not,
      not_not]
    exact ⟨hi', hi⟩)
  rw [P.indexNeg_neg, root_reflectionPerm_self, map_neg, neg_nonpos] at hneg
  exact hneg.not_gt hfi

section LinearOrder

variable [LinearOrder A] [IsOrderedAddMonoid A]

/-- If the inversions of `w` are the positive roots negative for `f`, then `f ∘ w⁻¹` is nonnegative
on the positive roots. -/
theorem map_inv_smul_root_nonneg_of_inversions_eq {b : P.Base} {f : M →+ A} {w : P.weylGroup}
    (hw : inversions P b w = {i | b.IsPos i ∧ f (P.root i) < 0}) {i : ι} (hi : b.IsPos i) :
    0 ≤ f (w⁻¹ • P.root i) := by
  obtain ⟨j, rfl⟩ := (P.weylGroupToPerm w).surjective i
  rw [← weylGroup_apply_root, inv_smul_smul]
  by_contra! hj
  exact ((mem_inversions P b w j).mp
    (hw.ge ⟨isPos_of_map_root_neg (fun k hk ↦ (hw.le hk).2.le) hi hj, hj⟩)).2 hi

/-- **The inversions of `w` are the positive roots negative for the additive map `f`** exactly when
`f ∘ w⁻¹` is nonnegative on the simple roots and `f` vanishes on no inversion of `w`. -/
theorem inversions_eq_setOf_isPos_and_map_root_neg_iff {b : P.Base} {f : M →+ A}
    {w : P.weylGroup} :
    inversions P b w = {i | b.IsPos i ∧ f (P.root i) < 0} ↔
      (∀ i ∈ b.support, 0 ≤ f (w⁻¹ • P.root i)) ∧ ∀ i ∈ inversions P b w, f (P.root i) ≠ 0 := by
  let := P.indexNeg
  refine ⟨fun h ↦ ⟨fun i hi ↦ map_inv_smul_root_nonneg_of_inversions_eq h
    (b.isPos_of_mem_support hi), fun i hi ↦ (h.le hi).2.ne⟩, fun ⟨hdom, hne⟩ ↦ Set.ext fun i ↦ ?_⟩
  -- If `w` makes a root positive, then `f` is nonnegative on it, because `f ∘ w⁻¹` is dominant.
  have hnonneg {j : ι} (hj : b.IsPos (P.weylGroupToPerm w j)) : 0 ≤ f (P.root j) := by
    have := map_nonneg_of_mem_posRootCone (f.comp (DistribSMul.toAddMonoidHom M w⁻¹)) hdom
      (root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b _).mpr hj))
    rwa [← weylGroup_apply_root, AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply,
      inv_smul_smul] at this
  rw [mem_inversions, Set.mem_ofPred_eq]
  refine and_congr_right fun hi ↦ ⟨fun hwi ↦ ?_, fun hfi hwi ↦ (hnonneg hwi).not_gt hfi⟩
  -- For an inversion `αᵢ` of `w`, this applies to the root `-αᵢ`.
  have := hnonneg (j := -i) (by rwa [P.weylGroupToPerm_neg, Base.IsPos.neg_iff_not])
  rw [P.indexNeg_neg, root_reflectionPerm_self, map_neg, neg_nonneg] at this
  exact this.lt_of_ne (hne i ((mem_inversions P b w i).mpr ⟨hi, hwi⟩))

/-- **The positive roots negative for an additive map `f` are the inversions of a unique Weyl-group
element.** The values of `f` lie in any linearly ordered group. -/
theorem existsUnique_inversions_eq_setOf_isPos_and_map_root_neg [Finite ι] [IsDomain R]
    [P.IsCrystallographic] (b : P.Base) (f : M →+ A) :
    ∃! w : P.weylGroup, inversions P b w = {i | b.IsPos i ∧ f (P.root i) < 0} := by
  have := b.isReduced
  have := P.finite_weylGroup_of_isCrystallographic
  -- Take `w` with the most inversions among the elements all of whose inversions are negative.
  obtain ⟨w, hw, hmax⟩ := Set.exists_max_image
    {w : P.weylGroup | inversions P b w ⊆ {i | b.IsPos i ∧ f (P.root i) < 0}}
    (fun w ↦ (inversions P b w).ncard) (Set.toFinite _) ⟨1, by simp⟩
  have hdom (j : ι) (hj : j ∈ b.support) : 0 ≤ f (w⁻¹ • P.root j) := by
    obtain ⟨i, rfl⟩ := (P.weylGroupToPerm w).surjective j
    rw [← weylGroup_apply_root, inv_smul_smul]
    by_contra! hfi
    have hpos := b.isPos_of_mem_support hj
    have hi := isPos_of_map_root_neg (fun k hk ↦ (hw hk).2.le) hpos hfi
    -- Otherwise the reflection in `αⱼ = w αᵢ` adds the inversion `αᵢ` to those of `w`.
    refine (hmax (weylGroup.ofIdx P (P.weylGroupToPerm w i) * w) fun k hk ↦ ?_).not_gt
      ((lt_ncard_inversions_ofIdx_mul_iff P b w hpos).mpr (by simp [hi]))
    rw [mem_inversions, map_mul, Equiv.Perm.mul_apply, weylGroupToPerm_ofIdx_apply] at hk
    by_cases hwk : b.IsPos (P.weylGroupToPerm w k)
    · obtain rfl : k = i := (P.weylGroupToPerm w).injective <| by_contra fun hne ↦
        hk.2 (hwk.reflectionPerm hj hne)
      exact ⟨hi, hfi⟩
    · exact hw ((mem_inversions P b w k).mpr ⟨hk.1, hwk⟩)
  have hw' := inversions_eq_setOf_isPos_and_map_root_neg_iff.mpr
    ⟨hdom, fun i hi ↦ (hw hi).2.ne⟩
  refine ⟨w, hw', fun v hv ↦ inversionsFinset_injective P b (Finset.coe_injective ?_)⟩
  rw [coe_inversionsFinset, coe_inversionsFinset, hv, hw']

end LinearOrder

variable [Finite ι] [IsDomain R] [P.IsCrystallographic] [PartialOrder A] [IsOrderedAddMonoid A]
  [Module R A]

/-- **A dominant functional is the only dominant functional in its Weyl orbit.** If `f` and `f ∘ w`
are nonnegative on the simple roots, then they are equal. -/
theorem map_smul_eq_of_forall_nonneg {b : P.Base} {f : M →ₗ[R] A}
    (hf : ∀ i ∈ b.support, 0 ≤ f (P.root i)) (w : P.weylGroup)
    (hw : ∀ i ∈ b.support, 0 ≤ f (w • P.root i)) (x : M) : f (w • x) = f x := by
  have := b.isReduced
  induction w using P.weylGroup_induction_on_mul_ofIdx b generalizing x with
  | one => rw [one_smul]
  | mul_ofIdx v i hi hvpos ih =>
    -- The root `v αᵢ` is positive and `v sᵢ αᵢ` is its negative, so `f` vanishes on it.
    have h0 : f (P.root (P.weylGroupToPerm v i)) = 0 := by
      refine le_antisymm ?_ (map_nonneg_of_mem_posRootCone f.toAddMonoidHom hf
        (root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b _).mpr hvpos)))
      have := hw i hi
      rwa [weylGroup_apply_root, root_weylGroupToPerm_mul_ofIdx_self, map_neg, neg_nonneg] at this
    have hfv (y : M) : f ((v * weylGroup.ofIdx P i) • y) = f (v • y) := by
      have := congrArg f (P.sub_mul_ofIdx_smul v i y)
      rwa [map_add, map_smul, h0, smul_zero, add_zero, map_sub, map_sub, sub_right_inj] at this
    rw [hfv, ih fun j hj ↦ hfv (P.root j) ▸ hw j hj]

/-- **Dominant functionals in one Weyl orbit are equal.** Two functionals that are nonnegative on
the simple roots and conjugate under the Weyl group are equal. -/
theorem eq_of_forall_nonneg_of_forall_map_smul_eq {b : P.Base} {f f' : M →ₗ[R] A}
    (hf : ∀ i ∈ b.support, 0 ≤ f (P.root i)) (hf' : ∀ i ∈ b.support, 0 ≤ f' (P.root i))
    {w : P.weylGroup} (hw : ∀ x, f' (w • x) = f x) : f = f' :=
  LinearMap.ext fun x ↦ (hw x).symm.trans <|
    map_smul_eq_of_forall_nonneg hf' w (fun i hi ↦ (hf i hi).trans_eq (hw _).symm) x

/-- **Dominant additive maps on the characters in one Weyl orbit are equal.** Let `P` be a root
datum on `M`. Two additive maps on the character group `Multiplicative M`, such as real
cocharacters, that are nonnegative on the simple roots and conjugate under the Weyl group are
equal. -/
theorem eq_of_forall_nonneg_of_forall_map_ofMul_ofAdd_smul_eq {P : RootDatum ι M N} {b : P.Base}
    {ν ν' : Additive (Multiplicative M) →+ A}
    (hν : ∀ i ∈ b.support, 0 ≤ ν (.ofMul (.ofAdd (P.root i))))
    (hν' : ∀ i ∈ b.support, 0 ≤ ν' (.ofMul (.ofAdd (P.root i)))) {w : P.weylGroup}
    (hw : ∀ m, ν' (.ofMul (.ofAdd (w • m))) = ν (.ofMul (.ofAdd m))) : ν = ν' := by
  -- Read `ν` and `ν'` as integral functionals on `M`.
  let e : M →+ Additive (Multiplicative M) := (AddEquiv.additiveMultiplicative M).symm
  have h := eq_of_forall_nonneg_of_forall_map_smul_eq (f := (ν.comp e).toIntLinearMap)
    (f' := (ν'.comp e).toIntLinearMap) (by simpa [e] using hν) (by simpa [e] using hν')
    (by simpa [e] using hw)
  exact AddMonoidHom.ext fun χ ↦ by simpa [e] using LinearMap.congr_fun h χ.toMul.toAdd

end RootPairing
