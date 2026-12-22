/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Curl
public import TauCeti.Analysis.PDE.Incompressible.Vorticity.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Pairing planar fields with curls of test functions

Let `E` be an oriented Euclidean plane with quarter turn `J`. The curl `-J ∇χ` of a scalar test
function `χ` (`Orientation.curlCLM`) is a solenoidal test field
(`Orientation.curlCLM_mem_solenoidalSubmodule`), and pairing a velocity field `v`
with weak derivative `V` against it extracts the weak scalar vorticity `ω = -trace (J V)`
(`Orientation.weakScalarVorticity`):

* `-J v` has weak divergence `ω` (`Orientation.hasWeakDivergenceOn_neg_rightAngleRotation`), so
  `∫ ⟪v, -J ∇χ⟫ = ∫ ω χ` (`Orientation.integral_inner_curlCLM`), since
  `⟪v, -J ∇χ⟫ = -⟪-J v, ∇χ⟫`;
* `∫ ⟪V, D(-J ∇χ)⟫_HS = -∫ ω Δχ` (`Orientation.integral_hilbertSchmidtInner_fderiv_curlCLM`),
  since the curl commutes with the Laplacian;
* `∫ ⟪v, D(-J ∇χ) (v)⟫ = ∫ ω ⟪v, ∇χ⟫` for a solenoidal `v ∈ L² ∩ L⁴` with `V ∈ L²`
  (`Orientation.integral_inner_fderiv_curlCLM_apply`). By the antisymmetry of the convective form
  this is `-∫ ⟪(v · ∇) v, -J ∇χ⟫`, and `V = V† + ω J` splits the convective term into the gradient
  `V† v = ½ ∇‖v‖²`, which pairs to zero with the solenoidal field `-J ∇χ`, and the Lamb vector
  `ω J v`, which gives `ω ⟪v, ∇χ⟫`.

These are the spatial terms of the weak vorticity equation in the plane.

## References

* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 2 (the vorticity-stream formulation in two dimensions).
-/

public section

open MeasureTheory TopologicalSpace ContinuousLinearMap Module TauCeti
open scoped ENNReal InnerProductSpace Gradient Distributions LineDeriv

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  (o : Orientation ℝ E (Fin 2))

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

local notation "J" => (o.rightAngleRotation : E →L[ℝ] E)

/-- The weak scalar vorticity of an `Lᵖ` derivative field lies in `Lᵖ`. -/
theorem _root_.MeasureTheory.MemLp.weakScalarVorticity [MeasurableSpace E] {μ : Measure E}
    {p : ℝ≥0∞} {U : E → E →L[ℝ] E} (hU : MemLp U p μ) : MemLp (o.weakScalarVorticity U) p μ := by
  have h := ((traceCLM ℝ E).comp (compL ℝ E E E J)).comp_memLp' hU
  convert h.neg using 1
  funext x
  simp [weakScalarVorticity_def, traceCLM_apply]

/-! ### Pairings with the curl -/

variable {Ω : Opens E} [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {v : E → E}
  {V : E → E →L[ℝ] E}

/-- **The weak scalar vorticity is the weak divergence of `-J v`.** A field `v` with weak
derivative `V` on `Ω` has vorticity `ω = -trace (J V)` in the sense of distributions: `-J v` has
weak divergence `ω` on `Ω`. This is the weak form of `Orientation.scalarVorticity`. -/
theorem hasWeakDivergenceOn_neg_rightAngleRotation (hv : HasWeakFDerivOn μ Ω v V) :
    HasWeakDivergenceOn μ Ω (fun x ↦ -J (v x)) (o.weakScalarVorticity V) := by
  rw [funext (o.weakScalarVorticity_def V)]
  simpa using (hv.clm_comp (-J)).hasWeakDivergenceOn

/-- **Pairing with a curl.** A field `v` with weak derivative `V` on `Ω` satisfies
`∫ ⟪v, -J ∇χ⟫ = ∫ ω χ` for every test function `χ` on `Ω`, where `ω = -trace (J V)` is its weak
scalar vorticity. -/
theorem integral_inner_curlCLM (hv : HasWeakFDerivOn μ Ω v V) (χ : 𝓓(Ω, ℝ)) :
    ∫ x, ⟪v x, o.curlCLM χ x⟫_ℝ ∂μ = ∫ x, o.weakScalarVorticity V x * χ x ∂μ := by
  have h :=
    (o.hasWeakDivergenceOn_neg_rightAngleRotation hv).integral_inner_gradient_eq_neg_integral_mul χ
  -- `⟪v, -J ∇χ⟫ = -⟪-J v, ∇χ⟫`, since `J` is skew-adjoint.
  have hpt (x : E) : ⟪v x, o.curlCLM χ x⟫_ℝ = -⟪-J (v x), ∇ (χ : E → ℝ) x⟫_ℝ := by
    simp [o.inner_rightAngleRotation_swap]
  simp_rw [hpt, integral_neg, h, neg_neg, mul_comm]

/-- **The viscous term against a curl.** A field `v` with weak derivative `V` on `Ω` satisfies
`∫ ⟪V, D(-J ∇χ)⟫_HS = -∫ ω Δχ` for every test function `χ` on `Ω`, where `ω = -trace (J V)`. -/
theorem integral_hilbertSchmidtInner_fderiv_curlCLM (hv : HasWeakFDerivOn μ Ω v V)
    (χ : 𝓓(Ω, ℝ)) :
    ∫ x, (V x).hilbertSchmidtInner (fderiv ℝ (o.curlCLM χ : E → E) x) ∂μ =
      -∫ x, o.weakScalarVorticity V x * LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ) χ x ∂μ := by
  rw [hv.integral_hilbertSchmidtInner_fderiv_eq_neg_integral_inner_laplacianCLM,
    laplacianCLM_curlCLM, o.integral_inner_curlCLM hv]

/-- **The convective term against a curl.** A divergence-free field `v ∈ L² ∩ L⁴` with weak
derivative `V ∈ L²` on the whole space satisfies `∫ ⟪v, D(-J ∇χ) (v)⟫ = ∫ ω ⟪v, ∇χ⟫` for every
test function `χ`, where `ω = -trace (J V)`. Since `v` is divergence-free, this is the weak form
of `-v · ∇ω`, that is, `∫ (v · ∇ω) χ = -∫ ω ⟪v, ∇χ⟫`. -/
theorem integral_inner_fderiv_curlCLM_apply [μ.IsAddHaarMeasure] (hsol : IsSolenoidalOn μ ⊤ v)
    (hv : HasWeakFDerivOn μ ⊤ v V) (hv2 : MemLp v 2 μ) (hv4 : MemLp v 4 μ) (hV2 : MemLp V 2 μ)
    (χ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, ⟪v x, fderiv ℝ (o.curlCLM χ : E → E) x (v x)⟫_ℝ ∂μ =
      ∫ x, o.weakScalarVorticity V x * ⟪v x, ∇ (χ : E → ℝ) x⟫_ℝ ∂μ := by
  set ψ := o.curlCLM χ
  set ω := o.weakScalarVorticity V with hω
  have hanti := hsol.integral_inner_apply_eq_neg_integral_inner_fderiv_apply hv hv4 hv4 hV2 ψ
  -- `⟪V v, ψ⟫ = ⟪v, V ψ⟫ - ω ⟪v, ∇χ⟫`, since `V = V† + ω J` and `⟪J v, -J ∇χ⟫ = -⟪v, ∇χ⟫`.
  have hdec (x : E) : ⟪V x (v x), ψ x⟫_ℝ = ⟪v x, V x (ψ x)⟫_ℝ - ω x * ⟪v x, ∇ (χ : E → ℝ) x⟫_ℝ := by
    have hV : V x = adjoint (V x) + ω x • J := by
      rw [← sub_eq_iff_eq_add', o.sub_adjoint_eq_neg_trace_smul_rightAngleRotation, hω,
        weakScalarVorticity_def]
    conv_lhs => rw [hV]
    simp [ψ, inner_add_left, adjoint_inner_left, sub_eq_add_neg, add_comm]
  -- `∫ ⟪v, V ψ⟫ = ∫ ⟪(ψ · ∇) v, v⟫ = 0`, since `ψ` is solenoidal and bounded.
  have hzero : ∫ x, ⟪v x, V x (ψ x)⟫_ℝ ∂μ = 0 := by
    have h := ((TestFunction.mem_solenoidalSubmodule_iff_isSolenoidalOn (μ := μ)).1
      (o.curlCLM_mem_solenoidalSubmodule χ)).integral_inner_apply_self_eq_zero_of_memLp_top hv
        ψ.memLp_top hv2 hV2
    simpa only [real_inner_comm] using h
  have hVψ : MemLp (fun x ↦ V x (ψ x)) 2 μ :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).memLp_of_bilin 2 hV2 ψ.memLp_top
  have hg2 : MemLp (fun x ↦ ⟪v x, ∇ (χ : E → ℝ) x⟫_ℝ) 2 μ := by
    simpa only [TestFunction.gradientCLM_apply, innerSL_apply_apply ℝ] using
      (innerSL ℝ).memLp_of_bilin (μ := μ) 2 hv2
        (TestFunction.gradientCLM χ : 𝓓((⊤ : Opens E), E)).memLp_top
  have hint : Integrable (fun x ↦ ω x * ⟪v x, ∇ (χ : E → ℝ) x⟫_ℝ) μ :=
    (hV2.weakScalarVorticity o).integrable_mul hg2
  simp_rw [hdec] at hanti
  rw [integral_sub (hv2.integrable_inner hVψ) hint, hzero, zero_sub, neg_inj] at hanti
  exact hanti.symm

end Orientation
