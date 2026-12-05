/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.ClosedDisc
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# Ambient tangent coordinates on the bordered unit disc

The derivative of the inclusion into the complex plane is complex multiplication by the
derivative of the inverse Cayley chart at every point, including the unit circle. This gives
a smooth trivialization of the tangent bundle whose fibres intertwine the native complex
structure with multiplication by `I`.
-/

public noncomputable section

open Bundle Complex Function Set TauCeti
open scoped Complex.UnitDisc ContDiff Manifold

namespace Complex.UnitClosedDisc

local notation "ID" => closedUpperHalfPlaneModel
local notation "IC" => 𝓘(ℝ, ℂ)

/-- The scalar derivative of the inverse preferred Cayley chart at the chart image of `x`. -/
def cayleyTangentFactor (x : 𝕔𝔻) : ℂ :=
  -2 * chartCenter x * I / ((extChartAt ID x x) + I) ^ 2

theorem cayleyTangentFactor_def (x : 𝕔𝔻) :
    cayleyTangentFactor x = -2 * chartCenter x * I / (extChartAt ID x x + I) ^ 2 :=
  (rfl)

private theorem add_I_extChartAt_ne_zero (x : 𝕔𝔻) : extChartAt ID x x + I ≠ 0 := by
  apply add_I_ne_zero_of_im_nonneg
  have h : extChartAt ID x x ∈ range ID := mem_range_self _
  simpa only [range_closedUpperHalfPlaneModel, mem_ofPred_eq] using h

/-- The preferred inverse chart has nowhere-zero derivative on the closed unit disc. -/
theorem cayleyTangentFactor_ne_zero (x : 𝕔𝔻) : cayleyTangentFactor x ≠ 0 := by
  have hc : chartCenter x ≠ 0 := norm_ne_zero_iff.1 ((norm_chartCenter x).trans_ne one_ne_zero)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) I_ne_zero)
    (pow_ne_zero 2 (add_I_extChartAt_ne_zero x))

private theorem writtenInExtChartAt_coe_eqOn_inverseCayley (x : 𝕔𝔻) :
    EqOn (writtenInExtChartAt ID IC x ((↑) : 𝕔𝔻 → ℂ))
      (fun w ↦ chartCenter x * (I - w) / (w + I)) (range ID) := by
  intro w hw
  have h : 0 ≤ w.im := by simpa only [range_closedUpperHalfPlaneModel, mem_ofPred_eq] using hw
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
    extChartAt_coe_symm, chartAt_eq, comp_apply, coe_cayleyChart_symm_apply,
    coe_closedUpperHalfPlaneModel_symm_of_im_nonneg h]

/-- Reading a tangent vector in the ambient complex plane multiplies its preferred Cayley
coordinate by the inverse chart derivative. -/
def ambientTangentEquiv (x : 𝕔𝔻) : ℂ ≃L[ℂ] ℂ :=
  (LinearEquiv.smulOfNeZero ℂ ℂ (cayleyTangentFactor x)
    (cayleyTangentFactor_ne_zero x)).toContinuousLinearEquiv

@[simp]
theorem ambientTangentEquiv_apply (x : 𝕔𝔻) (v : ℂ) :
    ambientTangentEquiv x v = cayleyTangentFactor x * v :=
  (rfl)

/-- The inverse tangent reading divides by the inverse Cayley derivative. -/
@[simp]
theorem ambientTangentEquiv_symm_apply (x : 𝕔𝔻) (v : ℂ) :
    (ambientTangentEquiv x).symm v = (cayleyTangentFactor x)⁻¹ * v :=
  (rfl)

/-- The complex-linear ambient reading is the derivative of the actual disc inclusion, including
at its boundary points. -/
theorem hasMFDerivAt_coe (x : 𝕔𝔻) :
    HasMFDerivAt ID IC ((↑) : 𝕔𝔻 → ℂ) x
      ((ambientTangentEquiv x).restrictScalars ℝ).toContinuousLinearMap := by
  have hx : extChartAt ID x x ∈ range ID := mem_range_self _
  have hc := writtenInExtChartAt_coe_eqOn_inverseCayley x
  have hd := (hasDerivAt_mul_I_sub_div_add_I (chartCenter x)
    (add_I_extChartAt_ne_zero x)).hasFDerivAt.restrictScalars ℝ
  have hd' := hd.hasFDerivWithinAt.congr hc (hc hx)
  refine ⟨continuous_coe.continuousAt, ?_⟩
  convert hd' using 1
  ext v
  -- The tangent-to-model casts and real scalar restriction keep the vector unchanged.
  -- In model coordinates the scalar derivative is multiplication on the right.
  change ambientTangentEquiv x v = v * cayleyTangentFactor x
  rw [ambientTangentEquiv_apply, mul_comm]

/-- Manifold differentiation of the inclusion reads the vector in the ambient complex plane. -/
theorem mvfderiv_coe_apply (x : 𝕔𝔻) (v : TangentSpace ID x) :
    mvfderiv ID ((↑) : 𝕔𝔻 → ℂ) x v = ambientTangentEquiv x v := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    (hasMFDerivAt_coe x).mfderiv]
  exact ContinuousLinearEquiv.restrictScalars_apply ℝ (ambientTangentEquiv x) (v : ℂ)

/-- The tangent reading intertwines the intrinsic almost complex structure and ambient
multiplication by `I`. -/
theorem ambientTangentEquiv_ofBorderedHolomorphic (x : 𝕔𝔻) (v : TangentSpace ID x) :
    ambientTangentEquiv x (SmoothAlmostComplexStructure.ofBorderedHolomorphic 𝕔𝔻 x v) =
      I * ambientTangentEquiv x v := by
  let u : ℂ := v
  have hJ : (SmoothAlmostComplexStructure.ofBorderedHolomorphic 𝕔𝔻 x v : ℂ) = I • u :=
    SmoothAlmostComplexStructure.ofBorderedHolomorphic_apply x u
  have hmul : ambientTangentEquiv x (I • u) = I * ambientTangentEquiv x u :=
    ((ambientTangentEquiv x).map_smul I u).trans (smul_eq_mul _ _)
  exact (congrArg (ambientTangentEquiv x) hJ).trans hmul

private def ambientTangentRealEquiv (x : 𝕔𝔻) :
    TangentSpace ID x ≃L[ℝ] Trivial 𝕔𝔻 ℂ x :=
  (ambientTangentEquiv x).restrictScalars ℝ

private theorem contMDiff_ambientTangentHom {n : ℕ∞ω} :
    ContMDiff ID (closedUpperHalfPlaneModel.prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) n
      (fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ)
        (E := fun z : 𝕔𝔻 ↦ TangentSpace ID z →L[ℝ] Trivial 𝕔𝔻 ℂ z)
        x (ambientTangentRealEquiv x).toContinuousLinearMap) := by
  apply (contMDiff_coe (n := n + 1)).contMDiff_totalSpaceMk_mvfderiv.congr
  intro x
  congr 1
  ext v
  exact (mvfderiv_coe_apply x v).symm

/-- The actual derivative of the inclusion trivializes the tangent bundle of the bordered disc. -/
def ambientTangentBundleDiffeomorph :
    TangentBundle ID 𝕔𝔻 ≃ₘ^∞⟮closedUpperHalfPlaneModel.tangent,
      closedUpperHalfPlaneModel.prod IC⟯ TotalSpace ℂ (Trivial 𝕔𝔻 ℂ) :=
  bundleDiffeomorphOfHom ambientTangentRealEquiv contMDiff_ambientTangentHom

@[simp]
theorem ambientTangentBundleDiffeomorph_apply (p : TangentBundle ID 𝕔𝔻) :
    ambientTangentBundleDiffeomorph p = ⟨p.proj, ambientTangentEquiv p.proj p.snd⟩ :=
  bundleDiffeomorphOfHom_apply ambientTangentRealEquiv contMDiff_ambientTangentHom p

@[simp]
theorem ambientTangentBundleDiffeomorph_symm_apply (p : TotalSpace ℂ (Trivial 𝕔𝔻 ℂ)) :
    ambientTangentBundleDiffeomorph.symm p = ⟨p.proj, (ambientTangentEquiv p.proj).symm p.snd⟩ :=
  bundleDiffeomorphOfHom_symm_apply ambientTangentRealEquiv contMDiff_ambientTangentHom p

/-- The inverse ambient tangent trivialization preserves every regularity order,
including real analyticity. -/
theorem contMDiff_ambientTangentBundleDiffeomorph_symm {n : ℕ∞ω} :
    ContMDiff (closedUpperHalfPlaneModel.prod IC) closedUpperHalfPlaneModel.tangent n
      ambientTangentBundleDiffeomorph.symm :=
  ((bundleDiffeomorphOfHom ambientTangentRealEquiv
    (contMDiff_ambientTangentHom (n := n))).symm.contMDiff).congr fun p ↦ by
    rw [ambientTangentBundleDiffeomorph_symm_apply, bundleDiffeomorphOfHom_symm_apply]
    exact congrArg (TotalSpace.mk' ℂ (E := TangentSpace ID) p.proj)
      (ContinuousLinearEquiv.restrictScalars_symm_apply ℝ (ambientTangentEquiv p.proj) p.snd).symm

/-- The ambient tangent trivialization preserves every regularity order,
including real analyticity. -/
theorem contMDiff_ambientTangentBundleDiffeomorph {n : ℕ∞ω} :
    ContMDiff closedUpperHalfPlaneModel.tangent (closedUpperHalfPlaneModel.prod IC) n
      ambientTangentBundleDiffeomorph :=
  ((bundleDiffeomorphOfHom ambientTangentRealEquiv
    (contMDiff_ambientTangentHom (n := n))).contMDiff).congr fun p ↦ by
    rw [ambientTangentBundleDiffeomorph_apply, bundleDiffeomorphOfHom_apply]
    exact congrArg (TotalSpace.mk' ℂ (E := Trivial 𝕔𝔻 ℂ) p.proj)
      (ContinuousLinearEquiv.restrictScalars_apply ℝ (ambientTangentEquiv p.proj) p.snd).symm

/-- The intrinsic vector with ambient value `I * w`. At a circle point this is the
counterclockwise unit angular vector. -/
def angularTangent (w : 𝕔𝔻) : TangentSpace ID w :=
  (ambientTangentEquiv w).symm (I * (w : ℂ))

@[simp]
theorem ambientTangentEquiv_angularTangent (w : 𝕔𝔻) :
    ambientTangentEquiv w (angularTangent w) = I * (w : ℂ) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

end Complex.UnitClosedDisc
