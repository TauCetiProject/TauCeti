/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.WeakLp.Basic
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso

/-!
# Pullback on weak Lebesgue spaces

For every real `p`, composition with a measure-preserving map is a linear isometry
on weak `Lᵖ` with its interpolation norm. An isomorphism modulo null sets thus induces a linear
isometric equivalence. The measure spaces need not be finite or atomless.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Proposition 6.7 and Corollary 6.9.
  <https://resolver.tudelft.nl/uuid:fbb37593-56dd-46ce-af07-92689af74d77>
* Adapted from the author's Apache-2.0 Lean formalization.
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/tree/d21e468561467f1c8944006c718fea52ce016e4b>
-/

public noncomputable section

open Filter MeasureTheory
open scoped ENNReal

open TauCeti TauCeti.WeakLp TauCeti.CompatibleCouple

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ}
  {T : α → β}

namespace MeasureTheory.MeasurePreserving

private theorem exists_weakLpPullback (hT : MeasurePreserving T μ ν) :
    ∃ P : WeakLp E p ν →L[ℝ] WeakLp E p μ, ∀ u,
      ⇑(toAEEqFun (P u)) =ᵐ[μ] (toAEEqFun u) ∘ T := by
  let C := lebesgue ℝ E ν 1 ∞
  let D := lebesgue ℝ E μ 1 ∞
  let I₀ : Lp E 1 ν →L[ℝ] Lp E 1 μ := (Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap
  let I₁ : Lp E ∞ ν →L[ℝ] Lp E ∞ μ := (Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap
  have hI (x : C.inter) : D.fstToSum (I₀ (C.interFst x)) = D.sndToSum (I₁ (C.interSnd x)) := by
    refine lebesgue_fstToSum_eq_sndToSum I₀ I₁ (fun f g hfg ↦ ?_) x
    exact (Lp.coeFn_compMeasurePreserving f hT).trans
      ((hT.quasiMeasurePreserving.ae_eq_comp hfg).trans (Lp.coeFn_compMeasurePreserving g hT).symm)
  let I := (C.sumLift (D.fstToSum.comp I₀) (D.sndToSum.comp I₁) hI).toLinearMap
  have h₀ (x : Lp E 1 ν) : I (C.fstToSum x) = D.fstToSum (I₀ x) :=
    C.sumLift_fstToSum _ _ hI x
  have h₁ (x : Lp E ∞ ν) : I (C.sndToSum x) = D.sndToSum (I₁ x) :=
    C.sumLift_sndToSum _ _ hI x
  refine ⟨KMethodSpace.map I h₀ h₁, fun u ↦ ?_⟩
  obtain ⟨f, g, hfg⟩ := C.exists_fstToSum_add_sndToSum_eq (KMethodSpace.toSumₗ u)
  rw [toAEEqFun_apply, toAEEqFun_apply, KMethodSpace.toSumₗ_map, ← hfg, map_add I, h₀, h₁,
    lebesgue_one_top_sumSpaceEmbed_fstToSum_add_sndToSum,
    lebesgue_one_top_sumSpaceEmbed_fstToSum_add_sndToSum, map_add, map_add,
    L1AddLinfty.toAEEqFun_fstToSum, L1AddLinfty.toAEEqFun_sndToSum,
    L1AddLinfty.toAEEqFun_fstToSum, L1AddLinfty.toAEEqFun_sndToSum]
  exact (AEEqFun.coeFn_add _ _).trans
    (((Lp.coeFn_compMeasurePreserving f hT).add (Lp.coeFn_compMeasurePreserving g hT)).trans
      (hT.quasiMeasurePreserving.ae_eq_comp (AEEqFun.coeFn_add _ _)).symm)

/-- Pullback along a measure-preserving map is a linear isometry on weak Lebesgue spaces. -/
def weakLpPullback (hT : MeasurePreserving T μ ν) : WeakLp E p ν →ₗᵢ[ℝ] WeakLp E p μ := by
  let P := (hT.exists_weakLpPullback (E := E) (p := p)).choose
  have hP := (hT.exists_weakLpPullback (E := E) (p := p)).choose_spec
  refine ⟨P.toLinearMap, fun u ↦ ?_⟩
  have he : ‖P u‖ₑ = ‖u‖ₑ := by
    simp only [eNorm_eq_iSup_integratedDecreasingRearrangement,
      Measure.integratedDecreasingRearrangement_apply]
    have hae : (fun x ↦ ‖toAEEqFun (P u) x‖ₑ) =ᵐ[μ] (fun x ↦ ‖toAEEqFun u (T x)‖ₑ) :=
      (hP u).fun_comp eNorm
    rw [μ.decreasingRearrangement_congr_ae hae]
    have hcomp : μ.decreasingRearrangement (fun x ↦ ‖toAEEqFun u (T x)‖ₑ) =
        ν.decreasingRearrangement (fun y ↦ ‖toAEEqFun u y‖ₑ) :=
      μ.decreasingRearrangement_comp_measurePreserving hT
        (toAEEqFun u).aestronglyMeasurable.eNorm
    rw [hcomp]
  simpa using congrArg ENNReal.toReal he

/-- The pullback is given by composition almost everywhere. -/
theorem coeFn_weakLpPullback (hT : MeasurePreserving T μ ν) (u : WeakLp E p ν) :
    ⇑(toAEEqFun (hT.weakLpPullback u)) =ᵐ[μ] (toAEEqFun u) ∘ T :=
  (hT.exists_weakLpPullback (E := E) (p := p)).choose_spec u

/-- Pulling back twice along almost everywhere inverse maps recovers the original element. -/
theorem weakLpPullback_comp_inverse (hT : MeasurePreserving T μ ν) {U : β → α}
    (hU : MeasurePreserving U ν μ) (hinv : U ∘ T =ᵐ[μ] id) (u : WeakLp E p μ) :
    hT.weakLpPullback (hU.weakLpPullback u) = u := by
  apply toAEEqFun_injective
  apply AEEqFun.ext
  exact (hT.coeFn_weakLpPullback _).trans
    ((hT.quasiMeasurePreserving.ae_eq_comp (hU.coeFn_weakLpPullback u)).trans
      (hinv.fun_comp (⇑(toAEEqFun u))))

end MeasureTheory.MeasurePreserving

namespace TauCeti.WeakLp

/-- A mod-zero isomorphism of measure spaces induces an isometric equivalence of weak `Lᵖ`. -/
def linearIsometryEquivOfMod0MeasureIso (e : Mod0MeasureIso α β μ ν) :
    WeakLp E p μ ≃ₗᵢ[ℝ] WeakLp E p ν :=
  LinearIsometryEquiv.ofSurjective e.measurePreserving_invFun.weakLpPullback
    (Function.LeftInverse.surjective (g := e.measurePreserving.weakLpPullback)
      (e.measurePreserving_invFun.weakLpPullback_comp_inverse e.measurePreserving e.right_inv_ae))

@[simp]
theorem linearIsometryEquivOfMod0MeasureIso_apply (e : Mod0MeasureIso α β μ ν)
    (u : WeakLp E p μ) :
    linearIsometryEquivOfMod0MeasureIso e u = e.measurePreserving_invFun.weakLpPullback u :=
  by simp [linearIsometryEquivOfMod0MeasureIso]

@[simp]
theorem linearIsometryEquivOfMod0MeasureIso_symm_apply (e : Mod0MeasureIso α β μ ν)
    (u : WeakLp E p ν) :
    (linearIsometryEquivOfMod0MeasureIso e).symm u = e.measurePreserving.weakLpPullback u := by
  apply (linearIsometryEquivOfMod0MeasureIso e).injective
  rw [LinearIsometryEquiv.apply_symm_apply, linearIsometryEquivOfMod0MeasureIso_apply]
  exact (e.measurePreserving_invFun.weakLpPullback_comp_inverse e.measurePreserving
    e.right_inv_ae u).symm

end TauCeti.WeakLp
