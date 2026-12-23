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

private def weakLpMap (hT : MeasurePreserving T μ ν) : WeakLp E p ν →L[ℝ] WeakLp E p μ :=
  KMethodSpace.map (lebesgueSumCompMeasurePreserving hT).toLinearMap
    (T₀ := (Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap)
    (T₁ := (Lp.compMeasurePreservingₗᵢ ℝ T hT).toContinuousLinearMap)
    (lebesgueSumCompMeasurePreserving_fstToSum hT) (lebesgueSumCompMeasurePreserving_sndToSum hT)

private theorem coeFn_weakLpMap (hT : MeasurePreserving T μ ν) (u : WeakLp E p ν) :
    ⇑(toAEEqFun (hT.weakLpMap u)) =ᵐ[μ] (toAEEqFun u) ∘ T := by
  have hmap : KMethodSpace.toSumₗ (hT.weakLpMap u) =
      lebesgueSumCompMeasurePreserving hT (KMethodSpace.toSumₗ u) :=
    KMethodSpace.toSumₗ_map _ _ _ u
  obtain ⟨f, g, hfg⟩ :=
    (lebesgue ℝ E ν 1 ∞).exists_fstToSum_add_sndToSum_eq (KMethodSpace.toSumₗ u)
  rw [toAEEqFun_apply, toAEEqFun_apply, hmap, ← hfg, map_add,
    lebesgueSumCompMeasurePreserving_fstToSum, lebesgueSumCompMeasurePreserving_sndToSum,
    lebesgue_one_top_sumSpaceEmbed_fstToSum_add_sndToSum,
    lebesgue_one_top_sumSpaceEmbed_fstToSum_add_sndToSum, map_add, map_add,
    L1AddLinfty.toAEEqFun_fstToSum, L1AddLinfty.toAEEqFun_sndToSum,
    L1AddLinfty.toAEEqFun_fstToSum, L1AddLinfty.toAEEqFun_sndToSum]
  exact (AEEqFun.coeFn_add _ _).trans
    (((Lp.coeFn_compMeasurePreserving f hT).add (Lp.coeFn_compMeasurePreserving g hT)).trans
      (hT.quasiMeasurePreserving.ae_eq_comp (AEEqFun.coeFn_add _ _)).symm)

private theorem norm_weakLpMap (hT : MeasurePreserving T μ ν) (u : WeakLp E p ν) :
    ‖hT.weakLpMap u‖ = ‖u‖ := by
  have he : ‖hT.weakLpMap u‖ₑ = ‖u‖ₑ := by
    simp only [eNorm_eq_iSup_integratedDecreasingRearrangement,
      Measure.integratedDecreasingRearrangement_apply]
    have hcomp : μ.decreasingRearrangement (fun x ↦ ‖toAEEqFun u (T x)‖ₑ) =
        ν.decreasingRearrangement (fun y ↦ ‖toAEEqFun u y‖ₑ) :=
      μ.decreasingRearrangement_comp_measurePreserving hT
        (toAEEqFun u).aestronglyMeasurable.eNorm
    have hae : (fun x ↦ ‖toAEEqFun (hT.weakLpMap u) x‖ₑ) =ᵐ[μ] (fun x ↦ ‖toAEEqFun u (T x)‖ₑ) :=
      (hT.coeFn_weakLpMap u).fun_comp eNorm
    rw [μ.decreasingRearrangement_congr_ae hae, hcomp]
  simpa using congrArg ENNReal.toReal he

/-- Composition with a measure-preserving map is a linear isometry on weak Lebesgue spaces. -/
def weakLpCompMeasurePreservingₗᵢ (hT : MeasurePreserving T μ ν) :
    WeakLp E p ν →ₗᵢ[ℝ] WeakLp E p μ :=
  ⟨hT.weakLpMap.toLinearMap, hT.norm_weakLpMap⟩

/-- The isometry induced by `T` is composition with `T` almost everywhere. -/
theorem coeFn_weakLpCompMeasurePreservingₗᵢ (hT : MeasurePreserving T μ ν) (u : WeakLp E p ν) :
    ⇑(toAEEqFun (hT.weakLpCompMeasurePreservingₗᵢ u)) =ᵐ[μ] (toAEEqFun u) ∘ T :=
  hT.coeFn_weakLpMap u

@[simp]
theorem toAEEqFun_weakLpCompMeasurePreservingₗᵢ (hT : MeasurePreserving T μ ν)
    (u : WeakLp E p ν) :
    toAEEqFun (hT.weakLpCompMeasurePreservingₗᵢ u) =
      (toAEEqFun u).compMeasurePreserving T hT :=
  AEEqFun.ext ((hT.coeFn_weakLpCompMeasurePreservingₗᵢ u).trans
    (AEEqFun.coeFn_compMeasurePreserving _ hT).symm)

/-- If `U ∘ T` is the identity almost everywhere, then composition with `T` is a left inverse of
composition with `U`. -/
theorem leftInverse_weakLpCompMeasurePreservingₗᵢ (hT : MeasurePreserving T μ ν) {U : β → α}
    (hU : MeasurePreserving U ν μ) (hinv : U ∘ T =ᵐ[μ] id) :
    Function.LeftInverse (hT.weakLpCompMeasurePreservingₗᵢ (E := E) (p := p))
      hU.weakLpCompMeasurePreservingₗᵢ := fun u ↦ by
  ext
  rw [toAEEqFun_weakLpCompMeasurePreservingₗᵢ, toAEEqFun_weakLpCompMeasurePreservingₗᵢ,
    ← AEEqFun.compMeasurePreserving_comp,
    AEEqFun.compMeasurePreserving_congr _ _ measurable_id hinv, AEEqFun.compMeasurePreserving_id]

end MeasureTheory.MeasurePreserving

namespace TauCeti.WeakLp

/-- A mod-zero isomorphism of measure spaces induces an isometric equivalence of weak `Lᵖ`. -/
def linearIsometryEquivOfMod0MeasureIso (e : Mod0MeasureIso α β μ ν) :
    WeakLp E p μ ≃ₗᵢ[ℝ] WeakLp E p ν :=
  LinearIsometryEquiv.ofSurjective e.measurePreserving_invFun.weakLpCompMeasurePreservingₗᵢ
    (e.measurePreserving_invFun.leftInverse_weakLpCompMeasurePreservingₗᵢ e.measurePreserving
      e.right_inv_ae).surjective

@[simp]
theorem linearIsometryEquivOfMod0MeasureIso_apply (e : Mod0MeasureIso α β μ ν)
    (u : WeakLp E p μ) :
    linearIsometryEquivOfMod0MeasureIso e u =
      e.measurePreserving_invFun.weakLpCompMeasurePreservingₗᵢ u := by
  simp [linearIsometryEquivOfMod0MeasureIso]

@[simp]
theorem linearIsometryEquivOfMod0MeasureIso_symm_apply (e : Mod0MeasureIso α β μ ν)
    (u : WeakLp E p ν) :
    (linearIsometryEquivOfMod0MeasureIso e).symm u =
      e.measurePreserving.weakLpCompMeasurePreservingₗᵢ u := by
  apply (linearIsometryEquivOfMod0MeasureIso e).injective
  rw [LinearIsometryEquiv.apply_symm_apply, linearIsometryEquivOfMod0MeasureIso_apply]
  exact (e.measurePreserving_invFun.leftInverse_weakLpCompMeasurePreservingₗᵢ
    e.measurePreserving e.right_inv_ae u).symm

end TauCeti.WeakLp
