/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.Inversions.Hom
import TauCeti.LinearAlgebra.RootSystem.Positive.Reduction
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Inversions

/-!
# The dot action on the weight lattice of a root datum

Let `P` be a root pairing with a base `b` and weight space `M`. The Weyl vector `ρ` need not lie in
`M`, for example for the root datum of `PGL₂`. But `ρ - w ρ` is a sum of roots for every `w` in the
Weyl group, so the dot action `w ⬝ x = w(x + ρ) - ρ = w x - (ρ - w ρ)` is defined on `M`
(`RootPairing.latticeDotAction`). When `2` is invertible it is `TauCeti.dotAction`
(`RootPairing.latticeDotAction_eq_dotAction`).

## Main results

* `RootPairing.two_smul_latticeDotAction_add`: `2 (w ⬝ x) + 2ρ = w (2x + 2ρ)`.
* `RootPairing.latticeDotAction_mul`: this is an action of the Weyl group.
* `RootPairing.rootLE_latticeDotAction_smul`: `w ⬝ x ≤ w x` in the order by sums of simple roots.
* `RootPairing.latticeDotAction_ofIdx_eq_sub`: the dot action of the reflection in a root `β` is
  `x ↦ x - (⟨x, β^∨⟩ + ht(β^∨)) β`.
* `RootPairing.coroot'_weylGroupToPerm_latticeDotAction_add_height_flip`: for a crystallographic
  root pairing over a domain, the Weyl group permutes the numbers `⟨x, β^∨⟩ + ht(β^∨)`, which are
  `⟨x + ρ, β^∨⟩` when `ρ` exists. `RootPairing.coroot'_latticeDotAction_ofIdx_add_height_flip` is
  the case of a reflection.
* `RootPairing.coroot'_latticeDotAction_ofIdx`: a simple reflection `sᵢ` sends `⟨x, αᵢ^∨⟩` to
  `-⟨x, αᵢ^∨⟩ - 2`.
* `RootPairing.latticeDotAction_ofIdx_eq_self_iff_coroot'_add_height_flip_eq_zero`: the reflection
  in a root `β`, simple or not, fixes `x` exactly when `⟨x, β^∨⟩ + ht(β^∨) = 0`.
* `RootPairing.latticeDotAction_ofIdx_eq_self_iff`: a simple reflection fixes `x` exactly when `x`
  pairs to `-1` with its coroot.
* `RootPairing.setOf_isPos_and_coroot'_latticeDotAction_ofIdx_add_height_flip_neg_eq_image`:
  over a domain with an additive preorder, if the number at a simple root `αᵢ` is not positive,
  `sᵢ` removes `αᵢ`, if present, from the positive roots with negative number and reflects the rest.
* `RootPairing.coroot'_add_height_flip_ne_zero_of_latticeDotAction_mem_dominantChamber`: over a
  partially ordered domain, if `w ⬝ x` is dominant, then every `⟨x, β^∨⟩ + ht(β^∨)` is nonzero.
* `RootPairing.inversions_eq_of_latticeDotAction_mem_dominantChamber`: in the same setting the
  inversions of `w` are the positive roots where this number is negative.
* `RootPairing.coroot'_latticeDotAction_longestElement_add_height_flip_neg`: for a reduced pairing
  over a partially ordered domain, these numbers at `w₀ ⬝ x` are negative on all positive roots
  when `x` is dominant.
* `RootPairing.eq_one_of_latticeDotAction_mem_dominantChamber`: the dot orbit of a dominant weight
  meets the dominant weights only once, and freely.
* `RootPairing.Hom.weightMap_latticeDotAction`: the weight map of a morphism sending simple roots to
  simple roots intertwines the dot actions, for a finite anisotropic source over a domain of
  characteristic zero.
* `RootPairing.exists_latticeDotAction_mem_dominantChamber_or`: for a root datum over `ℤ`, every
  weight has a dot translate which is dominant or lies on the wall of a simple reflection.
* `RootPairing.existsUnique_latticeDotAction_mem_dominantChamber_iff`: over `ℤ`, the numbers
  `⟨x, β^∨⟩ + ht(β^∨)` are all nonzero if and only if there is a unique `w` in the Weyl group
  with `w ⬝ x` dominant.
* `RootPairing.eq_zero_of_forall_coeff_latticeDotAction`: an element of `ℤ[M]` which is alternating
  for the dot action and vanishes at the dominant weights is `0`. This is the counterpart, without
  `ρ`, of `TauCeti.IsDotAlternating.coeff_eq_zero_of_forall_mem_openDotDominantChamber` in
  `TauCeti.LinearAlgebra.RootSystem.Weyl.Alternating`, and its proof follows the one there.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Ch. VI, §1, no. 10.
-/

public section

noncomputable section

namespace RootPairing

open AddMonoidAlgebra Set TauCeti

/-! ### The dot action on the weight lattice -/

section DotAction

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] (b : P.Base)

/-- **The dot action of the Weyl group without the Weyl vector**: `w ⬝ x = w x - (ρ - w ρ)`, where
`ρ - w ρ = ∑_{β > 0, w⁻¹ β < 0} β` is a weight even when `ρ` is not. When `2` is invertible it is
`TauCeti.dotAction` (`RootPairing.latticeDotAction_eq_dotAction`). -/
def latticeDotAction (w : P.weylGroup) (x : M) : M :=
  w • x - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i

/-- The defining formula of `RootPairing.latticeDotAction`. -/
theorem latticeDotAction_def (w : P.weylGroup) (x : M) :
    latticeDotAction P b w x = w • x - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i := (rfl)

@[simp]
theorem latticeDotAction_one (x : M) : latticeDotAction P b 1 x = x := by
  simp [latticeDotAction_def, inversionsFinset_one]

/-- The dot action is affine, with linear part the action of the Weyl group. -/
theorem latticeDotAction_add (w : P.weylGroup) (x y : M) :
    latticeDotAction P b w (x + y) = latticeDotAction P b w x + w • y := by
  rw [latticeDotAction_def, latticeDotAction_def, smul_add]
  abel

/-- `2 (w ⬝ x) + 2ρ = w (2x + 2ρ)`: the dot action is the linear action, shifted by `ρ`. -/
@[simp]
theorem two_smul_latticeDotAction_add (w : P.weylGroup) (x : M) :
    (2 : R) • latticeDotAction P b w x + twoWeylVector P b =
      w • ((2 : R) • x + twoWeylVector P b) := by
  have h := smul_twoWeylVector_sub_twoWeylVector P b w
  rw [neg_smul] at h
  rw [latticeDotAction_def, smul_add, smul_comm w (2 : R) x, smul_sub, sub_eq_iff_eq_add.mp h]
  abel

/-- **The weight `w (2ρ) - 2ρ` is even**: its half is `w ⬝ 0`. -/
theorem two_smul_latticeDotAction_zero (w : P.weylGroup) :
    (2 : R) • latticeDotAction P b w 0 = w • twoWeylVector P b - twoWeylVector P b := by
  simp [eq_sub_iff_add_eq]

/-- `2 ⟨w ⬝ 0, y⟩ = ⟨w (2ρ), y⟩ - ⟨2ρ, y⟩` for every coweight `y`. -/
theorem two_mul_toLinearMap_latticeDotAction_zero (w : P.weylGroup) (y : N) :
    2 * P.toLinearMap (latticeDotAction P b w 0) y =
      P.toLinearMap (w • twoWeylVector P b) y - P.toLinearMap (twoWeylVector P b) y := by
  simpa using congr(P.toLinearMap $(two_smul_latticeDotAction_zero P b w) y)

/-- When `2` is invertible, so that `ρ` is a weight, this is the dot action `w(x + ρ) - ρ`. -/
theorem latticeDotAction_eq_dotAction [Invertible (2 : R)] (w : P.weylGroup) (x : M) :
    latticeDotAction P b w x = dotAction P b w x := by
  rw [latticeDotAction_def, dotAction_eq_smul_sub_sum]

/-- The dot action is an action: it turns multiplication in the Weyl group into composition. -/
@[simp]
theorem latticeDotAction_mul (v w : P.weylGroup) (x : M) :
    latticeDotAction P b (v * w) x = latticeDotAction P b v (latticeDotAction P b w x) := by
  simp only [latticeDotAction_def, sum_root_inversionsFinset_mul, mul_smul, smul_sub]
  abel

@[simp]
theorem latticeDotAction_inv_latticeDotAction (w : P.weylGroup) (x : M) :
    latticeDotAction P b w⁻¹ (latticeDotAction P b w x) = x := by
  rw [← latticeDotAction_mul, inv_mul_cancel, latticeDotAction_one]

@[simp]
theorem latticeDotAction_latticeDotAction_inv (w : P.weylGroup) (x : M) :
    latticeDotAction P b w (latticeDotAction P b w⁻¹ x) = x := by
  rw [← latticeDotAction_mul, mul_inv_cancel, latticeDotAction_one]

/-- The translate `w ⬝ x` for the dot action lies below `w x`, in the order by sums of simple roots,
since `w x - w ⬝ x` is a sum of positive roots. -/
theorem rootLE_latticeDotAction_smul (w : P.weylGroup) (x : M) :
    P.rootLE b (latticeDotAction P b w x) (w • x) := by
  rw [rootLE_iff_sub_mem_posRootCone, latticeDotAction_def, sub_sub_cancel]
  exact sum_root_mem_posRootCone_of_subset P b (inversionsFinset_subset_posRootsFinset P b _)

section Domain

variable [IsDomain R] [P.IsCrystallographic]

/-- **The Weyl group permutes the numbers `⟨x, β^∨⟩ + ht(β^∨)`**: the number of `w ⬝ x` at `w β` is
the number of `x` at `β`. When `ρ` exists, `⟨x, β^∨⟩ + ht(β^∨) = ⟨x + ρ, β^∨⟩`.

This is not a `simp` lemma: `simp` unfolds `RootPairing.weylGroupToPerm` on its left-hand side. -/
theorem coroot'_weylGroupToPerm_latticeDotAction_add_height_flip (w : P.weylGroup) (i : ι) (x : M) :
    P.coroot' (P.weylGroupToPerm w i) (latticeDotAction P b w x) +
      (b.flip.height (P.weylGroupToPerm w i) : R) = P.coroot' i x + (b.flip.height i : R) := by
  have h := P.coroot'_weylGroupToPerm_smul w i ((2 : R) • x + twoWeylVector P b)
  rw [← two_smul_latticeDotAction_add, coroot'_two_smul_add_twoWeylVector,
    coroot'_two_smul_add_twoWeylVector] at h
  exact mul_left_cancel₀ two_ne_zero h

/-- The dot action of the reflection in a root `α`, simple or not, moves the numbers
`⟨x, β^∨⟩ + ht(β^∨)` by this reflection: the number of `s_α ⬝ x` at `β` is the number of `x` at
`s_α β`. -/
theorem coroot'_latticeDotAction_ofIdx_add_height_flip (i j : ι) (x : M) :
    P.coroot' j (latticeDotAction P b (weylGroup.ofIdx P i) x) + (b.flip.height j : R) =
      P.coroot' (P.reflectionPerm i j) x + (b.flip.height (P.reflectionPerm i j) : R) := by
  have h := coroot'_weylGroupToPerm_latticeDotAction_add_height_flip P b (weylGroup.ofIdx P i)
    (P.reflectionPerm i j) x
  rwa [weylGroupToPerm_ofIdx_apply, P.reflectionPerm_self] at h

/-- The dot action of a simple reflection is `sᵢ ⬝ x = sᵢ x - αᵢ`. -/
theorem latticeDotAction_ofIdx {i : ι} (hi : i ∈ b.support) (x : M) :
    latticeDotAction P b (weylGroup.ofIdx P i) x = P.reflection i x - P.root i := by
  have := b.isReduced
  simp [latticeDotAction_def, inversionsFinset_ofIdx P b hi, weylGroup.ofIdx_smul,
    Equiv.reflection_smul]

/-- The dot action of the reflection in a root `β`, simple or not, is
`s_β ⬝ x = x - (⟨x, β^∨⟩ + ht(β^∨)) β`. When `ρ` exists, `ht(β^∨) = ⟨ρ, β^∨⟩`. -/
theorem latticeDotAction_ofIdx_eq_sub (i : ι) (x : M) :
    latticeDotAction P b (weylGroup.ofIdx P i) x =
      x - (P.coroot' i x + (b.flip.height i : R)) • P.root i := by
  have h := two_smul_latticeDotAction_add P b (weylGroup.ofIdx P i) x
  rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, reflection_apply,
    coroot'_two_smul_add_twoWeylVector] at h
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  apply smul_right_injective M (two_ne_zero (α := R))
  dsimp only
  rw [eq_sub_iff_add_eq.mpr h]
  module

/-- The dot action of a simple reflection replaces the value `d` at its own coroot by `-d - 2`. -/
theorem coroot'_latticeDotAction_ofIdx {i : ι} (hi : i ∈ b.support) (x : M) :
    P.coroot' i (latticeDotAction P b (weylGroup.ofIdx P i) x) = -P.coroot' i x - 2 := by
  rw [latticeDotAction_ofIdx P b hi, map_sub, coroot'_reflection_self, root_coroot'_eq_pairing,
    pairing_same]

/-- The reflection in a root `β`, simple or not, fixes a weight `x` for the dot action exactly when
`⟨x, β^∨⟩ + ht(β^∨) = 0`. For a simple root this is
`RootPairing.latticeDotAction_ofIdx_eq_self_iff`. -/
theorem latticeDotAction_ofIdx_eq_self_iff_coroot'_add_height_flip_eq_zero {i : ι} {x : M} :
    latticeDotAction P b (weylGroup.ofIdx P i) x = x ↔
      P.coroot' i x + (b.flip.height i : R) = 0 := by
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  rw [latticeDotAction_ofIdx_eq_sub, sub_eq_self, smul_eq_zero_iff_left (P.ne_zero i)]

/-- The simple reflection `sᵢ` fixes a weight `x` for the dot action exactly when
`⟨x, αᵢ^∨⟩ = -1`. -/
theorem latticeDotAction_ofIdx_eq_self_iff {i : ι} (hi : i ∈ b.support) {x : M} :
    latticeDotAction P b (weylGroup.ofIdx P i) x = x ↔ P.coroot' i x = -1 := by
  rw [latticeDotAction_ofIdx_eq_self_iff_coroot'_add_height_flip_eq_zero,
    b.flip.height_one_of_mem_support hi, Int.cast_one, add_eq_zero_iff_eq_neg]

section Preorder

variable {P b} [Preorder R] [IsOrderedAddMonoid R]

/-- **A simple dot reflection at a number that is not positive removes its root, if present,
from the positive roots with negative number and reflects the others.** If `αᵢ` is simple with
`¬ 0 < ⟨x, αᵢ^∨⟩ + 1`, and `Φ(x)` is the set of the positive roots `β` with
`⟨x, β^∨⟩ + ht(β^∨) < 0`, then `Φ(sᵢ ⬝ x) = sᵢ (Φ(x) \ {αᵢ})`. -/
theorem setOf_isPos_and_coroot'_latticeDotAction_ofIdx_add_height_flip_neg_eq_image
    {i : ι} (hi : i ∈ b.support)
    {x : M} (hx : ¬ 0 < P.coroot' i x + 1) :
    {j | b.IsPos j ∧ P.coroot' j (latticeDotAction P b (weylGroup.ofIdx P i) x) +
        (b.flip.height j : R) < 0} =
      P.reflectionPerm i ''
        ({j | b.IsPos j ∧ P.coroot' j x + (b.flip.height j : R) < 0} \ {i}) := by
  simp only [coroot'_latticeDotAction_ofIdx_add_height_flip]
  refine setOf_isPos_and_reflectionPerm_eq_image
    (p := fun j ↦ P.coroot' j x + (b.flip.height j : R) < 0) hi ?_
  simpa only [Base.coroot'_add_height_flip_reflectionPerm_self,
    b.flip.height_one_of_mem_support hi, Int.cast_one, lt_iff_le_not_ge,
    neg_nonpos, neg_nonneg] using hx

/-- **A simple dot reflection at a negative number removes one negative number.** If `αᵢ` is a
simple root with `⟨x, αᵢ^∨⟩ + 1 < 0`, then `⟨·, β^∨⟩ + ht(β^∨)` is negative for one positive root
`β` fewer at `sᵢ ⬝ x` than at `x`. -/
theorem ncard_setOf_isPos_and_coroot'_latticeDotAction_ofIdx_add_height_flip_neg_add_one {i : ι}
    (hi : i ∈ b.support) {x : M} (hx : P.coroot' i x + 1 < 0) :
    {j | b.IsPos j ∧ P.coroot' j (latticeDotAction P b (weylGroup.ofIdx P i) x) +
        (b.flip.height j : R) < 0}.ncard + 1 =
      {j | b.IsPos j ∧ P.coroot' j x + (b.flip.height j : R) < 0}.ncard := by
  simp only [coroot'_latticeDotAction_ofIdx_add_height_flip]
  refine ncard_setOf_isPos_and_reflectionPerm_add_one
    (p := fun j ↦ P.coroot' j x + (b.flip.height j : R) < 0) hi ?_ ?_
  · rwa [b.flip.height_one_of_mem_support hi, Int.cast_one]
  · simpa only [Base.coroot'_add_height_flip_reflectionPerm_self,
      b.flip.height_one_of_mem_support hi, Int.cast_one, lt_iff_le_not_ge,
      neg_nonpos, neg_nonneg] using hx.not_gt

end Preorder

variable {P b} [PartialOrder R] [IsOrderedAddMonoid R] [ZeroLEOneClass R]

/-- **A weight with a dominant dot translate is regular**: if `w ⬝ x` is dominant for some `w` in
the Weyl group, then none of the numbers `⟨x, β^∨⟩ + ht(β^∨)` is zero. -/
theorem coroot'_add_height_flip_ne_zero_of_latticeDotAction_mem_dominantChamber {w : P.weylGroup}
    {x : M} (hw : latticeDotAction P b w x ∈ dominantChamber P b) (i : ι) :
    P.coroot' i x + (b.flip.height i : R) ≠ 0 := by
  rw [← coroot'_weylGroupToPerm_latticeDotAction_add_height_flip P b w]
  exact coroot'_add_height_flip_ne_zero_of_mem_dominantChamber hw _

/-- **If `w ⬝ x` is dominant, the inversions of `w` are the positive roots `β` with
`⟨x, β^∨⟩ + ht(β^∨) < 0`.** -/
theorem inversions_eq_of_latticeDotAction_mem_dominantChamber {w : P.weylGroup} {x : M}
    (hw : latticeDotAction P b w x ∈ dominantChamber P b) :
    inversions P b w = {i | b.IsPos i ∧ P.coroot' i x + (b.flip.height i : R) < 0} := by
  ext i
  rw [mem_inversions, mem_ofPred_eq, ← coroot'_add_height_flip_neg_iff_of_mem_dominantChamber hw,
    coroot'_weylGroupToPerm_latticeDotAction_add_height_flip]

/-- For a dominant weight `x` of a reduced root pairing and the longest element `w₀`, all the
numbers `⟨w₀ ⬝ x, β^∨⟩ + ht(β^∨)` with `β` positive are negative. -/
theorem coroot'_latticeDotAction_longestElement_add_height_flip_neg [P.IsReduced] {x : M}
    (hx : x ∈ dominantChamber P b) {i : ι} (hi : b.IsPos i) :
    P.coroot' i (latticeDotAction P b (longestElement P b) x) + (b.flip.height i : R) < 0 := by
  obtain ⟨j, rfl⟩ := (P.weylGroupToPerm (longestElement P b)).surjective i
  rw [coroot'_weylGroupToPerm_latticeDotAction_add_height_flip,
    coroot'_add_height_flip_neg_iff_of_mem_dominantChamber hx]
  exact (isPos_weylGroupToPerm_longestElement_iff P b j).mp hi

end Domain

/-- **The dot orbit of a dominant weight meets the dominant weights only once, and freely.** -/
theorem eq_one_of_latticeDotAction_mem_dominantChamber [LinearOrder R] [IsStrictOrderedRing R]
    [P.IsCrystallographic] [P.IsReduced] {w : P.weylGroup} {x : M} (hx : x ∈ dominantChamber P b)
    (hwx : latticeDotAction P b w x ∈ dominantChamber P b) : w = 1 := by
  have key {y : M} (hy : y ∈ dominantChamber P b) :
      (2 : R) • y + twoWeylVector P b ∈ openDominantChamber P b := by
    refine (mem_openDominantChamber P b _).mpr fun i hi ↦ ?_
    rw [map_add, map_smul, coroot'_twoWeylVector P b hi, smul_eq_mul]
    linarith [(mem_dominantChamber P b y).mp hy i hi]
  have : Module.IsReflexive R M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive R N := .of_isPerfPair P.flip.toLinearMap
  refine eq_one_of_smul_mem_dominantChamber P b w (key hx) ?_
  rw [← two_smul_latticeDotAction_add]
  exact openDominantChamber_subset_dominantChamber _ _ (key hwx)

/-- **The weight map of a morphism of root pairings intertwines the dot actions**, if it sends
simple roots to simple roots: `f (w ⬝ x) = w' ⬝ f x`, where `w'` is the image of `w` under
`RootPairing.Hom.weylGroupEquiv`. The source is finite and anisotropic, over a domain of
characteristic zero. -/
theorem Hom.weightMap_latticeDotAction {ι ι₂ M₂ N₂ : Type*} [Fintype ι] [Finite ι₂] [IsDomain R]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂] {P : RootPairing ι R M N}
    {Q : RootPairing ι₂ R M₂ N₂} [P.IsAnisotropic] {b : P.Base} {b' : Q.Base} (f : P.Hom Q)
    (hb : ∀ i ∈ b.support, f.indexEquiv i ∈ b'.support) (w : P.weylGroup) (x : M) :
    f.weightMap (latticeDotAction P b w x) =
      latticeDotAction Q b' (f.weylGroupEquiv w) (f.weightMap x) := by
  rw [latticeDotAction_def, latticeDotAction_def, map_sub, f.weightMap_sum_root_inversionsFinset hb,
    f.weylGroupEquiv_smul_weightMap, map_inv]

end DotAction

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) [Finite ι]
  (b : P.Base) [P.IsReduced]

/-- **Every weight has a dot translate which is dominant or lies on the wall of a simple
reflection.** -/
theorem exists_latticeDotAction_mem_dominantChamber_or (x : M) :
    ∃ w : P.weylGroup, latticeDotAction P b w x ∈ dominantChamber P b ∨
      ∃ i ∈ b.support, P.coroot' i (latticeDotAction P b w x) = -1 := by
  have := P.finite_weylGroup_of_base b
  obtain ⟨w, hw⟩ :=
    exists_mem_dominantChamber_of_finite_weylGroup P b ((2 : ℤ) • x + twoWeylVector P b)
  rw [← two_smul_latticeDotAction_add] at hw
  refine ⟨w, or_iff_not_imp_left.mpr fun h ↦ ?_⟩
  obtain ⟨i, hi, hlt⟩ : ∃ i ∈ b.support, P.coroot' i (latticeDotAction P b w x) < 0 := by
    simpa [mem_dominantChamber] using h
  have h2 := (mem_dominantChamber P b _).mp hw i hi
  rw [map_add, map_zsmul, coroot'_twoWeylVector P b hi, smul_eq_mul] at h2
  exact ⟨i, hi, by omega⟩

omit [P.IsReduced] in
variable {P b} in
/-- **A weight is regular for the dot action if and only if there is a unique element of the Weyl
group that carries it to a dominant weight.** Here `x` is regular if `⟨x, β^∨⟩ + ht(β^∨) ≠ 0` for
every root `β`. -/
theorem existsUnique_latticeDotAction_mem_dominantChamber_iff {x : M} :
    (∃! w : P.weylGroup, latticeDotAction P b w x ∈ dominantChamber P b) ↔
      ∀ i, P.coroot' i x + b.flip.height i ≠ 0 := by
  have := b.isReduced
  refine ⟨fun ⟨w, hw, _⟩ i ↦ ?_, fun hx ↦ ?_⟩
  · simpa only [Int.cast_id] using
      coroot'_add_height_flip_ne_zero_of_latticeDotAction_mem_dominantChamber hw i
  obtain ⟨w, hw | ⟨i, hi, hw⟩⟩ := P.exists_latticeDotAction_mem_dominantChamber_or b x
  · refine ⟨w, hw, fun v hv ↦ ?_⟩
    refine mul_inv_eq_one.mp (eq_one_of_latticeDotAction_mem_dominantChamber P b hw ?_)
    rwa [latticeDotAction_mul, latticeDotAction_inv_latticeDotAction]
  · obtain ⟨j, rfl⟩ := (P.weylGroupToPerm w).surjective i
    refine absurd ?_ (hx j)
    have h := coroot'_weylGroupToPerm_latticeDotAction_add_height_flip P b w j x
    rw [hw, b.flip.height_one_of_mem_support hi] at h
    simpa using h.symm

/-- An element whose coefficients transform by the sign under the dot action, and vanish at the
dominant weights, is `0`. The version for a root system over a ring in which `2` is invertible is
`TauCeti.IsDotAlternating.coeff_eq_zero_of_forall_mem_openDotDominantChamber`. -/
theorem eq_zero_of_forall_coeff_latticeDotAction {f : AddMonoidAlgebra ℤ M}
    (hf : ∀ (w : P.weylGroup) (x : M),
      f.coeff (latticeDotAction P b w x) = (weylSign P b w : ℤ) * f.coeff x)
    (h : ∀ ν ∈ dominantChamber P b, f.coeff ν = 0) : f = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x ↦ ?_)
  obtain ⟨w, hw⟩ := P.exists_latticeDotAction_mem_dominantChamber_or b x
  suffices h0 : f.coeff (latticeDotAction P b w x) = 0 by
    rw [hf, mul_eq_zero] at h0
    exact h0.resolve_left (Units.ne_zero _)
  obtain hw | ⟨i, hi, hw⟩ := hw
  · exact h _ hw
  · have := hf (weylGroup.ofIdx P i) (latticeDotAction P b w x)
    rw [(latticeDotAction_ofIdx_eq_self_iff P b hi).mpr hw, weylSign_ofIdx, Units.val_neg,
      Units.val_one] at this
    omega

end RootPairing
