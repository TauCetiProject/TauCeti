/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
import Mathlib.Analysis.InnerProductSpace.TwoDim
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart

/-!
# Hamiltonian perturbations on a Riemann surface

Let `S` be a Riemann surface, a complex manifold modelled on `ℂ`, and let `(M, ω)` be a manifold
with a two-form. A Hamiltonian perturbation on `S` with values in functions on `M` is a one-form
`K` on `S` whose value at each point of `S` is a function on `M`: at `z ∈ S` and `x ∈ M`, a real
linear form `K(z, x)` on the tangent space `T_z S`. As for any manifold in Mathlib, `T_z S` is `ℂ`,
in the coordinates of the preferred chart at `z`, so `K : S → M → ℂ →L[ℝ] ℝ`. Such data arise on
the punctured spheres of Floer theory, whose perturbations equal `H(t) dt` in the cylindrical
coordinates of the ends; there no single coordinate covers the whole domain.

The Floer equation `(du - X_K)^{0,1} = 0` and the curvature
`R_K = ∂ₛK_t - ∂ₜK_s - {K_s, K_t}` are defined in local coordinates `z = s + i t`. This file reads
them in every holomorphic chart `e` of `S` and shows that the readings fit together, so that the
equation is a condition on `u : S → M` and `R_K ds ∧ dt` is a two-form on `S` with values in
functions on `M`.

* **The perturbation in a chart.** In a holomorphic chart `e`, the perturbation reads as the datum
  `ζ ↦ K(e⁻¹ ζ) ∘ d(e⁻¹)_ζ` on `ℂ` (`TauCeti.Floer.perturbationInChart`), with components
  `K_s` and `K_t` its values on `1` and `i`. If `τ = e' ∘ e⁻¹` is the transition to a second
  holomorphic chart `e'`, the reading in `e` is the reading in `e'` at `τ ζ` precomposed with
  multiplication by `τ'(ζ)` (`TauCeti.Floer.perturbationInChart_apply_eq_apply_deriv_mul`): it is
  the pullback of the reading in `e'` along `τ` (`TauCeti.Floer.perturbationPullback`).
* **The curvature is a two-form.** The curvature read in `e`
  (`TauCeti.SmoothTwoForm.hamiltonianCurvatureInChart`) is `|τ'(ζ)|²` times the curvature read in
  `e'` at `τ ζ` (`TauCeti.SmoothTwoForm.hamiltonianCurvatureInChart_eq_normSq_mul`), and
  `|τ'|²` is the Jacobian determinant of `τ`. Equivalently, the two-forms `R_K^e ds ∧ dt` agree on
  overlaps. So `R_K` is a well-defined two-form on `S`
  (`TauCeti.SmoothTwoForm.hamiltonianCurvatureForm`), the curvature read in the preferred chart of
  each point times the area form `(v, w) ↦ Im (conj v * w)` of its tangent space, and in every
  holomorphic chart `e` it is `R_K^e ds ∧ dt`
  (`TauCeti.SmoothTwoForm.hamiltonianCurvatureForm_mfderiv_symm_apply`).
* **The equation is independent of the chart.** A map `u : S → M` solves the Floer equation for
  domain-dependent almost complex structures `J(z, x)` at `z` in the chart `e`
  (`TauCeti.SmoothTwoForm.IsFloerAtInChart`) exactly when it solves it in any other holomorphic
  chart at `z` (`TauCeti.SmoothTwoForm.isFloerAtInChart_iff`). This is the naturality of the
  perturbed derivative under the holomorphic change of coordinates `τ`. So the Floer equation on
  `S` (`TauCeti.SmoothTwoForm.IsFloerAt`), the equation in the preferred chart, may be read in
  any holomorphic chart (`TauCeti.SmoothTwoForm.isFloerAt_iff_isFloerAtInChart`).

The coordinate-change laws on `ℂ` that these globalize are
`TauCeti.SmoothTwoForm.hamiltonianCurvature_perturbationPullback` and
`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_perturbationPullback`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition,
  Section 8.1, on Hamiltonian perturbations on Riemann surfaces, their curvature and the
  inhomogeneous Cauchy–Riemann equation.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Section 8e, on perturbation one-forms
  with values in Hamiltonian functions and their curvature.
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped Manifold
open TauCeti.Complex (realChart realChart_apply)

namespace TauCeti

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Floer

variable {M : Type*}

/-- A Hamiltonian perturbation `K` on a Riemann surface `S`, read in a chart `e`: at `ζ` in the
chart target and `x ∈ M`, the form `K(e⁻¹ ζ, x) ∘ d(e⁻¹)_ζ` on `ℂ`. Its values on `1` and `i` are
the components `K_s` and `K_t` of `K = K_s ds + K_t dt` in the coordinate `ζ = s + i t`. -/
def perturbationInChart (K : S → M → ℂ →L[ℝ] ℝ) (e : OpenPartialHomeomorph S ℂ) (ζ : ℂ)
    (x : M) : ℂ →L[ℝ] ℝ :=
  (K (e.symm ζ) x).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm ζ)

theorem perturbationInChart_apply (K : S → M → ℂ →L[ℝ] ℝ) (e : OpenPartialHomeomorph S ℂ)
    (ζ : ℂ) (x : M) (v : ℂ) :
    perturbationInChart K e ζ x v = K (e.symm ζ) x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm ζ v) :=
  (rfl)

variable {K : S → M → ℂ →L[ℝ] ℝ} {e e' : OpenPartialHomeomorph S ℂ}

/-- **Changing the chart.** If `ζ` lies in the source of the transition `τ = e' ∘ e⁻¹` between
holomorphic charts, the perturbation read in `e` at `ζ` is the perturbation read in `e'` at `τ ζ`
precomposed with multiplication by `τ'(ζ)`. -/
theorem perturbationInChart_apply_eq_apply_deriv_mul (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) {ζ : ℂ}
    (hζ : ζ ∈ (e.symm.trans e').source) (x : M) (v : ℂ) :
    perturbationInChart K e ζ x v =
      perturbationInChart K e' (e.symm.trans e' ζ) x (deriv (e.symm.trans e') ζ * v) := by
  have hζ' : ζ ∈ e.target ∧ e.symm ζ ∈ e'.source := by simpa using hζ
  have hτζ : e.symm.trans e' ζ ∈ e'.target := by simpa using e'.map_source hζ'.2
  have hτ : HasDerivAt (e.symm.trans e') (deriv (e.symm.trans e') ζ) ζ :=
    hasDerivAt_symm_trans he he' hζ
  -- The inverse of `e` is the inverse of `e'` after the transition, so by the chain rule its
  -- differential is that of `e'⁻¹` after multiplication by `τ'(ζ)`.
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm ζ v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e'.symm (e.symm.trans e' ζ) (fderiv ℝ (e.symm.trans e') ζ v) :=
    DFunLike.congr_fun (e.mfderiv_symm_eq_mfderiv_symm_comp_fderiv_symm_trans hζ
      (mdifferentiableAt_symm_of_mem_maximalAtlas
        (IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero 1 one_ne_zero he') hτζ)
      (hτ.differentiableAt.restrictScalars ℝ)) v
  have hτv : fderiv ℝ (e.symm.trans e') ζ v = deriv (e.symm.trans e') ζ * v := by
    rw [(hτ.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [mul_comm]
  have hx : e.symm ζ = e'.symm (e.symm.trans e' ζ) := by simp [e'.left_inv hζ'.2]
  rw [perturbationInChart_apply, perturbationInChart_apply, hd, hτv, ← hx]

/-- The components of the perturbation read in `e`, in the real coordinates `ℝ × ℝ` of `ℂ`, are
the pullbacks along the transition `τ = e' ∘ e⁻¹` of the components of the perturbation read in
`e'`, at every point of the source of `τ`. -/
theorem perturbationInChart_eq_perturbationPullback
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    {w : ℝ × ℝ} (hw : Complex.equivRealProdCLM.symm w ∈ (e.symm.trans e').source) (v : ℝ × ℝ)
    (x : M) :
    perturbationInChart K e (Complex.equivRealProdCLM.symm w) x
        (Complex.equivRealProdCLM.symm v) =
      perturbationPullback (realChart (e.symm.trans e'))
        (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y Complex.I)
        v w x := by
  rw [perturbationPullback_realChart (P := perturbationInChart K e')
    (f := e.symm.trans e') (hasDerivAt_symm_trans he he' hw),
    perturbationInChart_apply_eq_apply_deriv_mul he he' hw, OpenPartialHomeomorph.coe_trans]

/-- Near every point of the source of the transition `τ = e' ∘ e⁻¹`, the components of the
perturbation read in `e` are the pullbacks along `τ` of the components read in `e'`. -/
theorem perturbationInChart_eventuallyEq_perturbationPullback
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    {w : ℝ × ℝ} (hw : Complex.equivRealProdCLM.symm w ∈ (e.symm.trans e').source) (v : ℝ × ℝ) :
    (fun z y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm z) y
        (Complex.equivRealProdCLM.symm v)) =ᶠ[𝓝 w]
      perturbationPullback (realChart (e.symm.trans e'))
        (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y Complex.I) v := by
  have hopen : (Complex.equivRealProdCLM.symm ⁻¹' (e.symm.trans e').source) ∈ 𝓝 w :=
    ((e.symm.trans e').open_source.preimage Complex.equivRealProdCLM.symm.continuous).mem_nhds hw
  filter_upwards [hopen] with z hz
  funext y
  exact perturbationInChart_eq_perturbationPullback he he' hz v y

/-- The two components of `perturbationInChart_eventuallyEq_perturbationPullback`, on the vectors
`1` and `i`. -/
private theorem components_eventuallyEq_perturbationPullback
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    {w : ℝ × ℝ} (hw : Complex.equivRealProdCLM.symm w ∈ (e.symm.trans e').source) :
    (fun z y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm z) y 1) =ᶠ[𝓝 w]
        perturbationPullback (realChart (e.symm.trans e'))
          (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y Complex.I)
          stdComplexLineReal ∧
      (fun z y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm z) y Complex.I) =ᶠ[𝓝 w]
        perturbationPullback (realChart (e.symm.trans e'))
          (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm z) y Complex.I)
          stdComplexLineImag := by
  have h1 : Complex.equivRealProdCLM.symm stdComplexLineReal = 1 := by
    apply Complex.ext <;> simp [stdComplexLineReal]
  have hI : Complex.equivRealProdCLM.symm stdComplexLineImag = Complex.I := by
    apply Complex.ext <;> simp [stdComplexLineImag]
  have hs := perturbationInChart_eventuallyEq_perturbationPullback (K := K) he he' hw
    stdComplexLineReal
  have ht := perturbationInChart_eventuallyEq_perturbationPullback (K := K) he he' hw
    stdComplexLineImag
  rw [h1] at hs
  rw [hI] at ht
  exact ⟨hs, ht⟩

end Floer

namespace SmoothTwoForm

open Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- The curvature `R_K = ∂ₛK_t - ∂ₜK_s - {K_s, K_t}` of a Hamiltonian perturbation `K` on a Riemann
surface, read in the chart `e` at the coordinate `ζ = s + i t`: the curvature
`TauCeti.SmoothTwoForm.hamiltonianCurvature` of the components of the perturbation read in `e`. -/
def hamiltonianCurvatureInChart (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ)
    (e : OpenPartialHomeomorph S ℂ) (ζ : ℂ) (x : M) : ℝ :=
  ω.hamiltonianCurvature
    (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y 1)
    (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y Complex.I)
    (Complex.equivRealProdCLM ζ) x

theorem hamiltonianCurvatureInChart_def (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ)
    (e : OpenPartialHomeomorph S ℂ) (ζ : ℂ) (x : M) :
    ω.hamiltonianCurvatureInChart K e ζ x =
      ω.hamiltonianCurvature
        (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y 1)
        (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y Complex.I)
        (Complex.equivRealProdCLM ζ) x :=
  (rfl)

variable {K : S → M → ℂ →L[ℝ] ℝ} {e e' : OpenPartialHomeomorph S ℂ} {z : S}

/-- **The curvature transforms as a two-form.** If `ζ` lies in the source of the transition
`τ = e' ∘ e⁻¹` between holomorphic charts, and the perturbation read in `e'` is `C¹` jointly in the
domain and target points at `(τ ζ, x)`, then the curvature read in `e` at `ζ` is `|τ'(ζ)|²` times
the curvature read in `e'` at `τ ζ`. Since `|τ'(ζ)|²` is the Jacobian determinant of `τ`, the
two-forms `R_K ds ∧ dt` read in the two charts agree. -/
theorem hamiltonianCurvatureInChart_eq_normSq_mul (ω : SmoothTwoForm I M)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    {ζ : ℂ} (hζ : ζ ∈ (e.symm.trans e').source) {x : M}
    (hK : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ perturbationInChart K e' p.1 p.2) (e.symm.trans e' ζ, x)) :
    ω.hamiltonianCurvatureInChart K e ζ x =
      Complex.normSq (deriv (e.symm.trans e') ζ) *
        ω.hamiltonianCurvatureInChart K e' (e.symm.trans e' ζ) x := by
  set τ := e.symm.trans e'
  set w := Complex.equivRealProdCLM ζ
  have hwζ : Complex.equivRealProdCLM.symm w = ζ := Complex.equivRealProdCLM.symm_apply_apply ζ
  have hw : Complex.equivRealProdCLM.symm w ∈ τ.source := by rw [hwζ]; exact hζ
  have hτw : HasDerivAt τ (deriv τ ζ) (Complex.equivRealProdCLM.symm w) := by
    rw [hwζ]; exact hasDerivAt_symm_trans he he' hζ
  -- The transition is `C²` over `ℝ` in real coordinates.
  have hτ2 : ContDiffAt ℝ 2 (realChart τ) w := by
    refine TauCeti.Complex.contDiffAt_realChart ?_
    rw [hwζ]
    exact contDiffAt_symm_trans_of_mem_maximalAtlas
      (IsManifold.mem_maximalAtlas_of_ne_zero one_ne_zero he)
      (IsManifold.mem_maximalAtlas_of_ne_zero one_ne_zero he') hζ
  have hφw : realChart τ w = Complex.equivRealProdCLM (τ ζ) :=
    TauCeti.Complex.realChart_equivRealProdCLM τ ζ
  have hK' : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ perturbationInChart K e' p.1 p.2)
      (Complex.equivRealProdCLM.symm (realChart τ w), x) := by
    rw [hφw, Complex.equivRealProdCLM.symm_apply_apply]
    exact hK
  -- Near `w`, the components read in `e` are the pullbacks along `τ` of those read in `e'`.
  obtain ⟨hs, ht⟩ := components_eventuallyEq_perturbationPullback (K := K) he he' hw
  rw [hamiltonianCurvatureInChart_def, ω.hamiltonianCurvature_congr_of_eventuallyEq hs ht,
    ω.hamiltonianCurvature_perturbationPullback hτ2
      (differentiableAt_domain_of_contMDiffAt hK' one_ne_zero 1)
      (differentiableAt_domain_of_contMDiffAt hK' one_ne_zero Complex.I)
      (mdifferentiableAt_target_of_contMDiffAt hK' one_ne_zero 1)
      (mdifferentiableAt_target_of_contMDiffAt hK' one_ne_zero Complex.I),
    TauCeti.Complex.det_fderiv_realChart hτw, hφw, ← hamiltonianCurvatureInChart_def]

/-! ### The curvature two-form -/

attribute [local instance] Complex.finrank_real_complex_fact

/-- The curvature two-form `R_K ds ∧ dt` of a Hamiltonian perturbation `K` on a Riemann surface, at
`z ∈ S` and `x ∈ M`: on tangent vectors `v, w ∈ T_z S = ℂ`, given in the coordinates of the
preferred chart `c` at `z`, the curvature read in `c` at `c z` times the area form
`Im (conj v * w)` (`Complex.areaForm`). It reads as `R_K ds ∧ dt` in every holomorphic chart
(`TauCeti.SmoothTwoForm.hamiltonianCurvatureForm_mfderiv_symm_apply`). -/
def hamiltonianCurvatureForm (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ) (z : S) (x : M) :
    ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ :=
  ω.hamiltonianCurvatureInChart K (chartAt ℂ z) (chartAt ℂ z z) x • Complex.orientation.areaForm

theorem hamiltonianCurvatureForm_apply (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ) (z : S)
    (x : M) (v w : ℂ) :
    ω.hamiltonianCurvatureForm K z x v w =
      ω.hamiltonianCurvatureInChart K (chartAt ℂ z) (chartAt ℂ z z) x *
        (starRingEnd ℂ v * w).im := by
  rw [hamiltonianCurvatureForm, LinearMap.smul_apply, LinearMap.smul_apply, Complex.areaForm,
    smul_eq_mul]

/-- **The curvature two-form in a holomorphic chart.** Let `e` be a holomorphic chart at `z` in
which the perturbation is `C¹` jointly in the domain and target points at `(e z, x)`. On the
images under `d(e⁻¹)_{e z}` of tangent vectors `a, b` of the chart, the curvature two-form at `z`
is the curvature read in `e` times the area `Im (ā b)`: the two-form reads as `R_K^e ds ∧ dt` in
`e`. -/
theorem hamiltonianCurvatureForm_mfderiv_symm_apply [IsManifold 𝓘(ℂ) 1 S]
    (ω : SmoothTwoForm I M) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (hz : z ∈ e.source)
    {x : M} (hK : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) 1
      (fun p : ℂ × M ↦ perturbationInChart K e p.1 p.2) (e z, x)) (a b : ℂ) :
    ω.hamiltonianCurvatureForm K z x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e z) a)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (e z) b) =
      ω.hamiltonianCurvatureInChart K e (e z) x * (starRingEnd ℂ a * b).im := by
  set c := chartAt ℂ z
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S := IsManifold.chart_mem_maximalAtlas z
  have hcz : c z ∈ (c.symm.trans e).source :=
    c.toPartialEquiv.mem_symm_trans_source (mem_chart_source ℂ z) hz
  have hσz : c.symm.trans e (c z) = e z := by simp [c.left_inv (mem_chart_source ℂ z)]
  -- The curvature read in the preferred chart is `|σ'|²` times the curvature read in `e`, for the
  -- transition `σ` from the preferred chart to `e`, whose derivative inverts that of `σ⁻¹`.
  have hR := ω.hamiltonianCurvatureInChart_eq_normSq_mul hc he hcz (K := K)
    (by rw [hσz]; exact hK)
  rw [hσz, OpenPartialHomeomorph.coe_trans] at hR
  have hinv := deriv_comp_symm_mul_deriv_comp_symm he hc hz (mem_chart_source ℂ z)
  rw [mfderiv_symm_apply_eq_deriv_chartAt_comp_symm_mul he hz a,
    mfderiv_symm_apply_eq_deriv_chartAt_comp_symm_mul he hz b, hamiltonianCurvatureForm_apply, hR]
  set σ' := deriv (e ∘ c.symm) (c z)
  set τ' := deriv (c ∘ e.symm) (e z)
  have hn : Complex.normSq σ' * Complex.normSq τ' = 1 := by
    rw [← Complex.normSq_mul, hinv, Complex.normSq_one]
  have harea : (starRingEnd ℂ (τ' * a) * (τ' * b)).im =
      Complex.normSq τ' * (starRingEnd ℂ a * b).im := by
    simp only [map_mul, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  rw [harea]
  linear_combination (ω.hamiltonianCurvatureInChart K e (e z) x * (starRingEnd ℂ a * b).im) * hn

/-! ### The Floer equation in holomorphic charts -/

/-- The Floer equation `(du - X_K)^{0,1} = 0` for a map `u : S → M` at `z`, read in the chart `e`
of `S`: the perturbed derivative `du - X_K` of the coordinate expression `u ∘ e⁻¹`, for the
components of the perturbation read in `e`, is complex linear at `e z` for the structure
`J(z, u z)`. -/
def IsFloerAtInChart (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ)
    (J : S → (x : M) → AlmostComplexStructure (TangentSpace I x)) (u : S → M)
    (e : OpenPartialHomeomorph S ℂ) (z : S) : Prop :=
  IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
    (ω.perturbedMFDeriv
      (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y 1)
      (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y Complex.I)
      (u ∘ e.symm ∘ Complex.equivRealProdCLM.symm)
      (Complex.equivRealProdCLM (e z))).toLinearMap

theorem isFloerAtInChart_def (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ)
    (J : S → (x : M) → AlmostComplexStructure (TangentSpace I x)) (u : S → M)
    (e : OpenPartialHomeomorph S ℂ) (z : S) :
    ω.IsFloerAtInChart K J u e z ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y 1)
          (fun w y ↦ perturbationInChart K e (Complex.equivRealProdCLM.symm w) y Complex.I)
          (u ∘ e.symm ∘ Complex.equivRealProdCLM.symm)
          (Complex.equivRealProdCLM (e z))).toLinearMap :=
  Iff.rfl

variable {J : S → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : S → M}

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- The coordinate expression in real coordinates of a map `u` differentiable at `z`, read in a
holomorphic chart `e` at `z`, is differentiable at the coordinates of `z`. -/
private theorem mdifferentiableAt_comp_symm_comp_symm (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    (hz : z ∈ e.source) (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u ∘ e.symm ∘ Complex.equivRealProdCLM.symm)
      (Complex.equivRealProdCLM (e z)) := by
  have hez : Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (e z)) = e z :=
    Complex.equivRealProdCLM.symm_apply_apply (e z)
  have hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm
      (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (e z))) := by
    rw [hez]
    exact mdifferentiableAt_symm_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero 1 one_ne_zero he)
      (e.map_source hz)
  have hu' : MDifferentiableAt 𝓘(ℝ, ℂ) I u
      (e.symm (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (e z)))) := by
    rwa [hez, e.left_inv hz]
  exact hu'.comp (f := e.symm ∘ Complex.equivRealProdCLM.symm) _ (hs.comp _
    Complex.equivRealProdCLM.symm.differentiableAt.mdifferentiableAt)

omit [ChartedSpace ℂ S] in
/-- Near every point of the source of the transition `τ = e' ∘ e⁻¹`, the coordinate expression in
real coordinates of a map read in `e` is its coordinate expression read in `e'` after `τ`. -/
private theorem comp_symm_comp_symm_eventuallyEq {X : Type*} (u : S → X) {w : ℝ × ℝ}
    (hw : Complex.equivRealProdCLM.symm w ∈ (e.symm.trans e').source) :
    (u ∘ e.symm ∘ Complex.equivRealProdCLM.symm) =ᶠ[𝓝 w]
      (u ∘ e'.symm ∘ Complex.equivRealProdCLM.symm) ∘ realChart (e.symm.trans e') := by
  have hopen : (Complex.equivRealProdCLM.symm ⁻¹' (e.symm.trans e').source) ∈ 𝓝 w :=
    ((e.symm.trans e').open_source.preimage Complex.equivRealProdCLM.symm.continuous).mem_nhds hw
  filter_upwards [hopen] with v hv
  have hv' : Complex.equivRealProdCLM.symm v ∈ e.target ∧
      e.symm (Complex.equivRealProdCLM.symm v) ∈ e'.source := by simpa using hv
  simp only [Function.comp_apply, realChart_apply, ContinuousLinearEquiv.symm_apply_apply,
    OpenPartialHomeomorph.coe_trans]
  rw [e'.left_inv hv'.2]

/-- One direction of `TauCeti.SmoothTwoForm.isFloerAtInChart_iff`. -/
private theorem IsFloerAtInChart.of_isFloerAtInChart (ω : SmoothTwoForm I M)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    (hz : z ∈ e.source) (hz' : z ∈ e'.source) (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z)
    (hK : MDifferentiableAt I 𝓘(ℝ, ℂ →L[ℝ] ℝ) (K z) (u z))
    (h : ω.IsFloerAtInChart K J u e' z) : ω.IsFloerAtInChart K J u e z := by
  set τ := e.symm.trans e'
  set w := Complex.equivRealProdCLM (e z)
  have hez : e.symm (e z) = z := e.left_inv hz
  have hwζ : Complex.equivRealProdCLM.symm w = e z :=
    Complex.equivRealProdCLM.symm_apply_apply (e z)
  have hw : Complex.equivRealProdCLM.symm w ∈ τ.source := by
    rw [hwζ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨e.map_source hz, ?_⟩
    rw [Set.mem_preimage, hez]
    exact hz'
  have hτ : HasDerivAt τ (deriv τ (e z)) (Complex.equivRealProdCLM.symm w) := by
    rw [hwζ]
    exact hasDerivAt_symm_trans he he' (hwζ ▸ hw)
  have hφw : realChart τ w = Complex.equivRealProdCLM (e' z) := by
    rw [TauCeti.Complex.realChart_equivRealProdCLM]
    simp [τ, hez]
  have hez' : Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (e' z)) = e' z :=
    Complex.equivRealProdCLM.symm_apply_apply (e' z)
  -- The regularity needed by the naturality of the perturbed derivative, at `e' z`.
  have hu' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u ∘ e'.symm ∘ Complex.equivRealProdCLM.symm)
      (realChart τ w) := by
    rw [hφw]
    exact mdifferentiableAt_comp_symm_comp_symm he' hz' hu
  have hKv : ∀ v : ℂ, MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm (realChart τ w)) y v)
      ((u ∘ e'.symm ∘ Complex.equivRealProdCLM.symm) (realChart τ w)) := fun v ↦ by
    simp only [hφw, hez', comp_apply, e'.left_inv hz', perturbationInChart_apply]
    exact hK.clm_apply mdifferentiableAt_const
  have h' : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv
        (fun w y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm w) y 1)
        (fun w y ↦ perturbationInChart K e' (Complex.equivRealProdCLM.symm w) y Complex.I)
        (u ∘ e'.symm ∘ Complex.equivRealProdCLM.symm) (realChart τ w)).toLinearMap := by
    rw [hφw]
    exact h
  have key := ω.isComplexLinearMap_perturbedMFDeriv_perturbationPullback
    (TauCeti.Complex.hasFDerivAt_realChart hτ).differentiableAt hu' (hKv 1) (hKv Complex.I)
    (isComplexLinearMap_fderiv_realChart hτ) h'
  obtain ⟨hs, ht⟩ := components_eventuallyEq_perturbationPullback (K := K) he he' hw
  rw [IsFloerAtInChart, ω.perturbedMFDeriv_congr_perturbation _ hs.eq_of_nhds ht.eq_of_nhds,
    ω.perturbedMFDeriv_congr_of_eventuallyEq _ _ (comp_symm_comp_symm_eventuallyEq u hw)]
  exact key

/-- **The Floer equation does not depend on the holomorphic chart.** At a point `z` in the
sources of two holomorphic charts `e` and `e'`, a map `u`, differentiable at `z`, solves the Floer
equation read in `e` exactly when it solves the equation read in `e'`, provided the perturbation at
`z` is differentiable in the target point at `u z`. -/
theorem isFloerAtInChart_iff (ω : SmoothTwoForm I M)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    (hz : z ∈ e.source) (hz' : z ∈ e'.source) (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z)
    (hK : MDifferentiableAt I 𝓘(ℝ, ℂ →L[ℝ] ℝ) (K z) (u z)) :
    ω.IsFloerAtInChart K J u e z ↔ ω.IsFloerAtInChart K J u e' z :=
  ⟨IsFloerAtInChart.of_isFloerAtInChart ω he' he hz' hz hu hK,
    IsFloerAtInChart.of_isFloerAtInChart ω he he' hz hz' hu hK⟩

/-- The Floer equation `(du - X_K)^{0,1} = 0` for a map `u : S → M` at a point `z` of a Riemann
surface: the equation read in the preferred chart at `z`. By
`TauCeti.SmoothTwoForm.isFloerAt_iff_isFloerAtInChart` it may be read in any holomorphic chart at
`z`. -/
def IsFloerAt (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ)
    (J : S → (x : M) → AlmostComplexStructure (TangentSpace I x)) (u : S → M) (z : S) : Prop :=
  ω.IsFloerAtInChart K J u (chartAt ℂ z) z

theorem isFloerAt_def (ω : SmoothTwoForm I M) (K : S → M → ℂ →L[ℝ] ℝ)
    (J : S → (x : M) → AlmostComplexStructure (TangentSpace I x)) (u : S → M) (z : S) :
    ω.IsFloerAt K J u z ↔ ω.IsFloerAtInChart K J u (chartAt ℂ z) z :=
  Iff.rfl

/-- The Floer equation on a Riemann surface may be read in any holomorphic chart at the point. -/
theorem isFloerAt_iff_isFloerAtInChart [IsManifold 𝓘(ℂ) 1 S] (ω : SmoothTwoForm I M)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S) (hz : z ∈ e.source)
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z)
    (hK : MDifferentiableAt I 𝓘(ℝ, ℂ →L[ℝ] ℝ) (K z) (u z)) :
    ω.IsFloerAt K J u z ↔ ω.IsFloerAtInChart K J u e z :=
  isFloerAtInChart_iff ω (IsManifold.chart_mem_maximalAtlas z) he (mem_chart_source ℂ z) hz hu hK

end SmoothTwoForm

end TauCeti
