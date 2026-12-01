/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Inclusion
public import TauCeti.Analysis.Holder.OpenSet.Zero
import TauCeti.Analysis.Holder.OpenSet.Closure

/-!
# Compactness of the Hölder inclusions on open sets

Let `Ω` be a totally bounded convex open set of a real normed space `E`, such as a bounded convex
open set of a finite-dimensional space, for instance the open unit disc. Let `F` be a proper normed
space, such as a finite-dimensional one, and `α < 1`. This file proves that the inclusion
`C^{1,α}(Ω, F) → C^{0,α}(Ω, F)` (`TauCeti.CkHolderSpaceOn.inclusionSuccL`) is a compact operator
(`TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionSuccL`). It also proves that on a totally
bounded open set `Ω` the inclusion `C^{0,α}(Ω, F) → C^{0,β}(Ω, F)` of a smaller exponent `β < α`
is compact (`TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionL`), by the Arzelà–Ascoli
compactness of the Hölder inclusion of bounded functions
(`TauCeti.HolderSpace.isCompactOperator_inclusionL_of_totallyBounded`).

On a convex set an element `f` of `C^{1,α}(Ω)` is Lipschitz on `Ω` with constant `‖f‖`
(`TauCeti.CkHolderSpaceOn.lipschitzOnWith_extend`), so the inclusion factors through the space
`C^{0,1}(Ω)` of bounded Lipschitz functions on `Ω`. The inclusion `C^{0,1}(Ω) → C^{0,α}(Ω)` is
compact on the totally bounded space `Ω`
(`TauCeti.HolderSpace.isCompactOperator_inclusionL_of_totallyBounded`).

This is what makes a zero-order term a compact perturbation of a first-order operator in Hölder
spaces: multiplication by a coefficient `B ∈ C^{0,α}(Ω, F →L[ℝ] F)` is bounded on `C^{0,α}(Ω, F)`,
so `u ↦ B u` is compact from `C^{1,α}(Ω, F)` to `C^{0,α}(Ω, F)`, and adding it to a Fredholm
operator keeps the Fredholm property and the index.

The hypotheses on `Ω` and `F` cannot be dropped. For an infinite-dimensional `F` the constant maps
with values in the unit sphere of `F` form a bounded set of `C^{1,α}(Ω, F)`, whose distances in
`C^{0,α}(Ω, F)` are those of their values, so by Riesz's lemma it contains a sequence with no
convergent subsequence. On `Ω = ℝ` the translates of one bump function supported in `[0, 1]` by the
integers form a bounded set of `C^{1,α}(ℝ)` whose elements are at supremum distance at least the
height of the bump from each other.

## Main declarations

* `TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionSuccL`: the inclusion
  `C^{1,α}(Ω, F) → C^{0,α}(Ω, F)` is compact.
* `TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionL`: on a totally bounded open set, the
  inclusion `C^{0,α}(Ω, F) → C^{0,β}(Ω, F)` is compact for `β < α`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 6.33.
-/

public section

noncomputable section

namespace TauCeti.CkHolderSpaceOn

open Set TopologicalSpace
open scoped NNReal

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a convex open set, an element `f` of `C^{1,α}(Ω)` is `‖f‖`-Lipschitz as a function on `Ω`.
-/
private theorem lipschitzWith_toBoundedContinuousFunction (hconv : Convex ℝ (Ω : Set E))
    (f : CkHolderSpaceOn 1 α Ω F) : LipschitzWith ‖f‖₊ f.toBoundedContinuousFunction := by
  intro x y
  simpa using (f.lipschitzOnWith_extend hconv).to_restrict x y

/-- On a convex open set, an element of `C^{1,α}(Ω)` as a bounded Lipschitz function on `Ω`, an
element of `C^{0,1}(Ω)`. -/
private def toLipschitz (hconv : Convex ℝ (Ω : Set E)) (f : CkHolderSpaceOn 1 α Ω F) :
    HolderSpace 1 Ω F :=
  HolderSpace.ofBoundedContinuousFunction f.toBoundedContinuousFunction
    (holderWith_one.2 (lipschitzWith_toBoundedContinuousFunction hconv f)).memHolder

private theorem toLipschitz_apply (hconv : Convex ℝ (Ω : Set E)) (f : CkHolderSpaceOn 1 α Ω F)
    (x : Ω) : toLipschitz hconv f x = f x := by
  rw [toLipschitz, HolderSpace.ofBoundedContinuousFunction_apply, coe_toBoundedContinuousFunction]

/-- On a convex open set, the inclusion `C^{1,α}(Ω) → C^{0,1}(Ω)`, of norm at most `2`. -/
private def toLipschitzL (hconv : Convex ℝ (Ω : Set E)) :
    CkHolderSpaceOn 1 α Ω F →L[ℝ] HolderSpace 1 Ω F :=
  LinearMap.mkContinuous
    { toFun := toLipschitz hconv
      map_add' f g := HolderSpace.ext fun x ↦ by simp [toLipschitz_apply]
      map_smul' c f := HolderSpace.ext fun x ↦ by simp [toLipschitz_apply] } 2 fun f ↦ by
    have hK : HolderWith ‖f‖₊ 1 (toLipschitz hconv f) := fun x y ↦ by
      rw [toLipschitz_apply, toLipschitz_apply]
      simpa using holderWith_one.2 (lipschitzWith_toBoundedContinuousFunction hconv f) x y
    refine (HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg f) (fun x ↦ ?_) hK).trans_eq
      ?_
    · rw [toLipschitz_apply]
      exact f.norm_apply_le x
    · rw [coe_nnNorm]
      ring

/-- The inclusion `toLipschitzL` does not change values. -/
private theorem toLipschitzL_apply (hconv : Convex ℝ (Ω : Set E)) (f : CkHolderSpaceOn 1 α Ω F)
    (x : Ω) : toLipschitzL hconv f x = f x := by
  simp [toLipschitzL, toLipschitz_apply]

/-- **Compactness of `C^{1,α}(Ω) → C^{0,α}(Ω)`.** On a totally bounded convex open set `Ω`, with
values in a proper space and for `α < 1`, the inclusion `C^{1,α}(Ω, F) → C^{0,α}(Ω, F)` is a compact
operator. -/
theorem isCompactOperator_inclusionSuccL [ProperSpace F] (hΩ : TotallyBounded (Ω : Set E))
    (hconv : Convex ℝ (Ω : Set E)) (hα : α < 1) :
    IsCompactOperator (inclusionSuccL (k := 0) (F := F) hconv hα.le) := by
  have hΩ' : TotallyBounded (univ : Set Ω) := by
    have h := totallyBounded_preimage (isUniformInducing_val (Ω : Set E)) hΩ
    rwa [Subtype.coe_preimage_self] at h
  -- The inclusion is `C^{1,α}(Ω) → C^{0,1}(Ω) → C^{0,α}(Ω)`, read back in `C^{0,α}(Ω)`.
  have h : inclusionSuccL (k := 0) (F := F) hconv hα.le =
      (zeroEquivHolderSpace.symm.toLinearIsometry.toContinuousLinearMap ∘L
        HolderSpace.inclusionL (X := Ω) (Y := F) (show α ≤ 1 from hα.le) ∘L toLipschitzL hconv) :=
    ContinuousLinearMap.ext fun f ↦ ext fun x ↦ by simp [toLipschitzL_apply]
  rw [h, ContinuousLinearMap.coe_comp]
  exact ((HolderSpace.isCompactOperator_inclusionL_of_totallyBounded hΩ' hα).comp_clm
    (toLipschitzL hconv)).clm_comp _

/-- **Compactness of `C^{0,α}(Ω) → C^{0,β}(Ω)`.** On a totally bounded open set `Ω`, with values
in a proper space, the inclusion `C^{0,α}(Ω, F) → C^{0,β}(Ω, F)` is a compact operator for every
`β < α`. -/
theorem isCompactOperator_inclusionL [ProperSpace F] (hΩ : TotallyBounded (Ω : Set E))
    {β : ℝ≥0} (hβα : β < α) :
    IsCompactOperator (inclusionL (k := 0) (Ω := Ω) (F := F) hβα.le) := by
  have hΩ' : TotallyBounded (univ : Set Ω) := by
    have h := totallyBounded_preimage (isUniformInducing_val (Ω : Set E)) hΩ
    rwa [Subtype.coe_preimage_self] at h
  -- The inclusion is the Hölder inclusion of bounded functions on `Ω`, read in `C^{0,·}(Ω)`.
  have h : inclusionL (k := 0) (Ω := Ω) (F := F) hβα.le =
      (zeroEquivHolderSpace.symm.toLinearIsometry.toContinuousLinearMap ∘L
        HolderSpace.inclusionL (X := Ω) (Y := F) hβα.le ∘L
          zeroEquivHolderSpace.toLinearIsometry.toContinuousLinearMap) :=
    ContinuousLinearMap.ext fun f ↦ ext fun x ↦ by simp
  rw [h, ContinuousLinearMap.coe_comp]
  exact ((HolderSpace.isCompactOperator_inclusionL_of_totallyBounded hΩ' hβα).comp_clm _).clm_comp _

end TauCeti.CkHolderSpaceOn
