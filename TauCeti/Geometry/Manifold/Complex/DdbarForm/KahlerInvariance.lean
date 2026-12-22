/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Smoothing
public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Real
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.ContinuousLinearMap
import TauCeti.Geometry.Manifold.Complex.DdbarForm.DC
import TauCeti.Geometry.Manifold.DeRham.Integration.WedgePow
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Family
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Kähler invariance of mixed volumes

Let `X` be a compact oriented complex manifold, `χ` a closed smooth real two-form, `Θ` a closed
smooth real form and `φ` a real `C²` function. This file proves

`∫ (χ + i∂∂bar φ)^k ∧ Θ = ∫ χ^k ∧ Θ`

(`TauCeti.integralTopForm_wedgePow_add_ddbarForm_wedge`). For `Θ = ω^(n-k)`, with `ω` a Kähler
metric, the mixed volumes `∫ χ_φ^k ∧ ω^(n-k)` of `χ_φ = χ + i∂∂bar φ` do not depend on `φ`.

For smooth `φ` the form `i∂∂bar φ` is exact, so `(χ + i∂∂bar φ)^k ∧ Θ - χ^k ∧ Θ` is exact and its
integral vanishes by Stokes's theorem. For `φ` only `C²`, the form `i∂∂bar φ` is only continuous.
Smooth functions are dense in the `C²` functions for the weak Whitney topology, and the left side is
continuous in `φ` for this topology, because the coordinate expressions of `i∂∂bar φ` depend jointly
continuously on `φ` and the point (`TauCeti.continuousOn_inChartAt_ddbarForm`).

## Main results

* `TauCeti.iDelDelBar_ofFunction_val`, `TauCeti.exists_mem_exactForms_val_eq_ddbarForm`: for smooth
  `u`, the form `i∂∂bar u` is the operator `i∂∂bar` applied to `u`, and is exact.
* `TauCeti.continuousOn_inChartAt_ddbarForm`: joint continuity of `i∂∂bar u` in `u` and the point.
* `TauCeti.integralTopForm_wedgePow_add_ddbarForm_wedge`: invariance of `∫ χ_φ^k ∧ Θ`.
* `TauCeti.integralTopForm_wedgePow_add_ddbarForm`: invariance of `∫ χ_φ^k`.

## References

* B. Guo, D. H. Phong, and F. Tong, *On L∞ estimates for complex Monge–Ampère equations*,
  Ann. of Math. 198 (2023), [arXiv:2106.02224v1](https://arxiv.org/abs/2106.02224v1).
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

/-- For a smooth real function `u`, the form `i∂∂bar u` is the smooth form `i∂∂bar` of the
`0`-form of `u`. -/
theorem iDelDelBar_ofFunction_val (u : C^∞⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯) :
    ((ofComplexManifold E X).iDelDelBar (SmoothForm.ofFunction u)).val = ddbarForm E u := by
  funext x
  refine _root_.ContinuousAlternatingMap.ext fun a ↦ ?_
  have ha : a = ![a 0, a 1] := by
    funext i
    fin_cases i <;> rfl
  have h := ddbarForm_apply_eq_I_smul_del_delBar_apply (u := u)
    (SmoothForm.mapCoeff ofRealCLM (SmoothForm.ofFunction u)) (fun y ↦ by simp) x (a 0) (a 1)
  rw [ha, iDelDelBar_apply, SmoothForm.mapCoeff_val_apply]
  exact (congrArg re h).symm.trans (ofReal_re _)

/-- For a smooth real function `u`, the form `i∂∂bar u` underlies an exact smooth form. -/
theorem exists_mem_exactForms_val_eq_ddbarForm {u : X → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u) :
    ∃ α ∈ exactForms 𝓘(ℝ, E) X 2, α.val = ddbarForm E u :=
  ⟨_, iDelDelBar_mem_exactForms_ofComplexManifold (SmoothForm.ofFunction ⟨u, hu⟩),
    iDelDelBar_ofFunction_val ⟨u, hu⟩⟩

section Continuity

/-- The wedge powers of a two-form on a normed space depend continuously on the form. -/
private theorem continuous_wedgePow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :
    Continuous fun ψ : V [⋀^Fin 2]→L[ℝ] ℝ ↦ ψ.wedgePow k := by
  induction k with
  | zero =>
    have h (ψ : V [⋀^Fin 2]→L[ℝ] ℝ) : ψ.wedgePow 0 = (0 : V [⋀^Fin 2]→L[ℝ] ℝ).wedgePow 0 := by
      ext v
      rw [ContinuousAlternatingMap.wedgePow_zero_apply,
        ContinuousAlternatingMap.wedgePow_zero_apply]
    exact continuous_const.congr fun ψ ↦ (h ψ).symm
  | succ k ih =>
    simp only [ContinuousAlternatingMap.wedgePow_succ,
      ← ContinuousAlternatingMap.pairedWedgeCLM_apply]
    exact (ContinuousAlternatingMap.pairedWedgeCLM
      (ContinuousLinearMap.mul ℝ ℝ)).continuous₂.comp (ih.prodMk continuous_id)

omit [IsManifold 𝓘(ℂ, E) ∞ X] in
/-- The coordinate expression of the wedge power of a two-form is the wedge power of its coordinate
expression. -/
private theorem inChartAt_wedgePow (ψ : RoughForm 𝓘(ℝ, E) X ℝ 2) (k : ℕ) (x₀ : X) (z : E) :
    RoughForm.inChartAt (fun x ↦ (ψ x).wedgePow k) x₀ z = (ψ.inChartAt x₀ z).wedgePow k := by
  induction k with
  | zero =>
    ext v
    refine (RoughForm.inChartAt_apply _ _ _ _).trans ?_
    exact (ContinuousAlternatingMap.wedgePow_zero_apply _ _).trans
      (ContinuousAlternatingMap.wedgePow_zero_apply _ _).symm
  | succ k ih =>
    have h : (fun x ↦ (ψ x).wedgePow (k + 1)) =
        RoughForm.wedgeWith (ContinuousLinearMap.mul ℝ ℝ) (fun x ↦ (ψ x).wedgePow k) ψ := by
      funext x
      rw [RoughForm.wedgeWith_apply', ContinuousAlternatingMap.wedgePow_succ]
    refine (congrArg (fun φ : RoughForm 𝓘(ℝ, E) X ℝ (2 * k + 2) ↦ φ.inChartAt x₀ z) h).trans ?_
    rw [RoughForm.inChartAt_wedgeWith, ih, ContinuousAlternatingMap.wedgePow_succ]

variable [FiniteDimensional ℂ E]

/-- The coordinate expression of `i∂∂bar u` depends jointly continuously on the `C²` function `u`,
for the weak Whitney topology, and on the point of the chart target. -/
theorem continuousOn_inChartAt_ddbarForm (x₀ : X) :
    ContinuousOn (fun q : C^2⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯ × E ↦ (ddbarForm E q.1).inChartAt x₀ q.2)
      (univ ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := by
  have : IsManifold 𝓘(ℂ, E) 2 X := IsManifold.of_le (n := ∞) (by simp)
  set T := (extChartAt 𝓘(ℝ, E) x₀).target with hT
  have hTo : IsOpen T := isOpen_extChartAt_target x₀
  -- `i∂∂bar u` is a continuous function `L` of the second iterated derivative.
  let c : (E [×2]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E (E [×1]→L[ℝ] ℝ) (E →L[ℝ] ℝ)
      (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ E) ℝ).toContinuousLinearEquiv :
      (E [×2]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E [×1]→L[ℝ] ℝ)
  let j : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  let L : (E [×2]→L[ℝ] ℝ) → E [⋀^Fin 2]→L[ℝ] ℝ := fun A ↦
    ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
      ((4 : ℝ)⁻¹ • ((c A).comp j - ((c A).flip.comp j).flip))
  have hL : Continuous L := by
    have hflip := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous
    refine (ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ).continuous.comp
      (Continuous.const_smul (.sub (c.continuous.clm_comp continuous_const) ?_) (4 : ℝ)⁻¹)
    exact hflip.comp ((hflip.comp c.continuous).clm_comp continuous_const)
  have hLeq (u : C^2⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯) {z : E} (hz : z ∈ T) :
      (ddbarForm E u).inChartAt x₀ z =
        L (iteratedFDerivWithin ℝ 2 (u ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) T z) := by
    rw [inChartAt_ddbarForm x₀ (by simpa [hT] using hz) (u.contMDiff _),
      iteratedFDerivWithin_of_isOpen 2 hTo hz]
    refine congrArg (ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ) ?_
    ext v w
    have hc (a b : E) : c (iteratedFDeriv ℝ 2 (u ∘ (chartAt E x₀).symm) z) a b =
        fderiv ℝ (fderiv ℝ (u ∘ (chartAt E x₀).symm)) z a b := by
      simpa [c] using iteratedFDeriv_two_apply (u ∘ (chartAt E x₀).symm) z ![a, b]
    have he : (u ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) = u ∘ (chartAt E x₀).symm := by
      ext
      simp
    rw [he, imLeviFormCLM_apply, im_leviForm_apply]
    simp [hc, j]
    ring
  rintro ⟨u₀, z₀⟩ ⟨-, hz₀⟩
  have h := ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt (f₀ := u₀)
    (y := u₀ ((extChartAt 𝓘(ℝ, E) x₀).symm z₀)) hz₀ (by simp) (m := 2) le_rfl
  have h' := (hL.tendsto _).comp h
  rw [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h'
  rw [hLeq u₀ hz₀]
  refine h'.congr' ?_
  filter_upwards [prod_mem_prod univ_mem self_mem_nhdsWithin] with q hq
  exact (hLeq q.1 hq.2).symm

end Continuity

variable [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X]

/-- The invariance of `∫ χ_φ^k ∧ Θ` for smooth `φ`, where `χ_φ - χ` is exact. -/
private theorem integralTopForm_wedgePow_add_ddbarForm_wedge_of_smooth {k m : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) X (Fin (2 * k + m))) {χ : SmoothForm 𝓘(ℝ, E) X ℝ 2}
    (hχ : χ ∈ closedForms 𝓘(ℝ, E) X 2) {Θ : SmoothForm 𝓘(ℝ, E) X ℝ m}
    (hΘ : Θ ∈ closedForms 𝓘(ℝ, E) X m) {φ : X → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) :
    integralTopForm o (RoughForm.wedge (fun x ↦ ((χ.val + ddbarForm E φ) x).wedgePow k) Θ.val) =
      integralTopForm o (SmoothForm.wedge (χ.wedgePow k) Θ).val := by
  obtain ⟨α, hα, hαφ⟩ := exists_mem_exactForms_val_eq_ddbarForm hφ
  have hpow : (fun x ↦ ((χ.val + ddbarForm E φ) x).wedgePow k) = ((χ + α).wedgePow k).val := by
    funext x
    rw [SmoothForm.wedgePow_apply, ← hαφ]
    rfl
  have hex : (χ + α).wedgePow k - χ.wedgePow k ∈ exactForms 𝓘(ℝ, E) X (2 * k) :=
    SmoothForm.wedgePow_sub_wedgePow_mem_exactForms
      (add_mem hχ (exactForms_le_closedForms _ 2 hα)) (by simpa using hα) k
  have h₀ := integralTopForm_eq_zero_of_mem_exactForms o
    (SmoothForm.wedge_mem_exactForms_of_left_mem hex hΘ)
  rw [map_sub, LinearMap.sub_apply, ← SmoothForm.integralTopFormₗ_apply, map_sub,
    SmoothForm.integralTopFormₗ_apply, SmoothForm.integralTopFormₗ_apply, sub_eq_zero] at h₀
  rw [hpow, ← h₀, SmoothForm.coe_wedge]

/-- **Kähler invariance of mixed volumes.** On a compact oriented complex manifold, a closed real
two-form `χ`, a closed real form `Θ` and a real `C²` function `φ` satisfy
`∫ (χ + i∂∂bar φ)^k ∧ Θ = ∫ χ^k ∧ Θ`. -/
theorem integralTopForm_wedgePow_add_ddbarForm_wedge {k m : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) X (Fin (2 * k + m))) {χ : SmoothForm 𝓘(ℝ, E) X ℝ 2}
    (hχ : χ ∈ closedForms 𝓘(ℝ, E) X 2) {Θ : SmoothForm 𝓘(ℝ, E) X ℝ m}
    (hΘ : Θ ∈ closedForms 𝓘(ℝ, E) X m) {φ : X → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ) :
    integralTopForm o (RoughForm.wedge (fun x ↦ ((χ.val + ddbarForm E φ) x).wedgePow k) Θ.val) =
      integralTopForm o (SmoothForm.wedge (χ.wedgePow k) Θ).val := by
  have hcont : Continuous fun u : C^2⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯ ↦ integralTopForm o
      (RoughForm.wedge (fun x ↦ ((χ.val + ddbarForm E u) x).wedgePow k) Θ.val) := by
    refine continuous_integralTopForm_of_continuousOn_inChartAt o isCompact_univ
      (fun _ ↦ subset_univ _) fun x₀ ↦ ?_
    simp only [RoughForm.wedge_def, RoughForm.inChartAt_wedgeWith, inChartAt_wedgePow,
      RoughForm.inChartAt_add, ← ContinuousAlternatingMap.pairedWedgeCLM_apply]
    have hfix {l : ℕ} (β : SmoothForm 𝓘(ℝ, E) X ℝ l) :
        ContinuousOn (fun q : C^2⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯ × E ↦ RoughForm.inChartAt β.val x₀ q.2)
          (univ ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) :=
      (β.isSmoothForm.continuousOn_inChartAt x₀).comp continuousOn_snd fun _ hq ↦ hq.2
    exact (ContinuousAlternatingMap.pairedWedgeCLM
      (ContinuousLinearMap.mul ℝ ℝ)).continuous₂.comp_continuousOn
        (((continuous_wedgePow k).comp_continuousOn
          ((hfix χ).add (continuousOn_inChartAt_ddbarForm x₀))).prodMk (hfix Θ))
  have hsub : {u : C^2⟮𝓘(ℝ, E), X; 𝓘(ℝ), ℝ⟯ | ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u} ⊆
      {u | integralTopForm o
        (RoughForm.wedge (fun x ↦ ((χ.val + ddbarForm E u) x).wedgePow k) Θ.val) =
          integralTopForm o (SmoothForm.wedge (χ.wedgePow k) Θ).val} := fun u hu ↦
    integralTopForm_wedgePow_add_ddbarForm_wedge_of_smooth o hχ hΘ hu
  exact (isClosed_eq hcont continuous_const).closure_subset_iff.2 hsub
    (ContMDiffMap.dense_setOf_contMDiff (N := 2) ⟨φ, hφ⟩)

/-- **Kähler invariance of the volume.** On a compact oriented complex manifold, for a closed real
two-form `χ` and a real `C²` function `φ`, `∫ (χ + i∂∂bar φ)^k = ∫ χ^k`. -/
theorem integralTopForm_wedgePow_add_ddbarForm {k : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) X (Fin (2 * k))) {χ : SmoothForm 𝓘(ℝ, E) X ℝ 2}
    (hχ : χ ∈ closedForms 𝓘(ℝ, E) X 2) {φ : X → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ) :
    integralTopForm o (fun x ↦ ((χ.val + ddbarForm E φ) x).wedgePow k) =
      integralTopForm o (χ.wedgePow k).val := by
  -- The case `Θ = 1` of the general statement.
  have h := integralTopForm_wedgePow_add_ddbarForm_wedge (k := k) (m := 0) o hχ
    (SmoothForm.wedgePow_mem_closedForms hχ 0) hφ
  have h₁ (ψ : RoughForm 𝓘(ℝ, E) X ℝ (2 * k)) :
      ψ.wedge (RoughForm.ofFunction 𝓘(ℝ, E) fun _ ↦ (1 : ℝ)) = ψ := by
    rw [RoughForm.wedge_ofFunction]
    exact funext fun x ↦ one_smul ℝ (ψ x)
  rw [SmoothForm.coe_wedge, SmoothForm.wedgePow_zero] at h
  exact ((congrArg (integralTopForm o) (h₁ _)).symm.trans h).trans
    (congrArg (integralTopForm o) (h₁ _))

end TauCeti
