/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Gradient
public import TauCeti.Analysis.PDE.Incompressible.Vorticity.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Pairing planar fields with curls of test functions

Let `E` be an oriented Euclidean plane with quarter turn `J`. The curl `-J ∇χ` of a scalar test
function `χ` (`Orientation.curlCLM`) is a solenoidal test field, and pairing a velocity field `v`
with weak derivative `V` against it extracts the weak scalar vorticity `ω = -trace (J V)`
(`Orientation.weakScalarVorticity`):

* `∫ ⟪v, -J ∇χ⟫ = ∫ ω χ` (`Orientation.integral_inner_curlCLM`), since `⟪v, -J ∇χ⟫ = ⟪J v, ∇χ⟫`
  and the divergence of `J v` is `trace (J V) = -ω`;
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

/-! ### The curl of a scalar test function -/

variable {Ω : Opens E}

/-- The **curl** `-J ∇χ` of a scalar test function `χ` on an oriented plane, where `J` is the
quarter turn, as a continuous linear map into the test vector fields. In a positively oriented
orthonormal frame `(e₁, e₂)` it is the field `∂₂χ e₁ - ∂₁χ e₂`, that is
`TestFunction.curlCLM e₁ e₂ χ`. -/
noncomputable def curlCLM : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, E) :=
  TestFunction.postcompCLM (-J) ∘L TestFunction.gradientCLM

/-- The curl of a test function at a point. -/
@[simp]
theorem curlCLM_apply (χ : 𝓓(Ω, ℝ)) (x : E) :
    o.curlCLM χ x = -o.rightAngleRotation (∇ (χ : E → ℝ) x) := by
  simp [curlCLM, TestFunction.postcompCLM_apply]

/-- Directional derivatives commute with the curl. -/
theorem lineDerivOp_curlCLM (w : E) (χ : 𝓓(Ω, ℝ)) : ∂_{w} (o.curlCLM χ) = o.curlCLM (∂_{w} χ) := by
  have hg : ∂_{w} (TestFunction.gradientCLM χ : 𝓓(Ω, E)) = TestFunction.gradientCLM (∂_{w} χ) := by
    ext x
    rw [TestFunction.lineDerivOp_apply_eq_fderiv, TestFunction.gradientCLM_apply,
      TestFunction.fderiv_gradient_apply, TestFunction.gradientCLM_apply]
  rw [curlCLM, coe_comp, Function.comp_apply, Function.comp_apply,
    TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_postcompCLM,
    ← TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, hg]

/-- The Laplacian commutes with the curl. -/
theorem laplacianCLM_curlCLM (χ : 𝓓(Ω, ℝ)) :
    LineDeriv.laplacianCLM ℝ E 𝓓(Ω, E) (o.curlCLM χ) =
      o.curlCLM (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ) χ) := by
  simp [LineDeriv.laplacianCLM_eq_sum (stdOrthonormalBasis ℝ E), lineDerivOp_curlCLM]

/-- The curl `-J ∇χ` of a test function is solenoidal, since `-J` is skew-adjoint
(`ContDiffOn.isSolenoidalOn_apply_gradient`). -/
theorem curlCLM_mem_solenoidalSubmodule [MeasurableSpace E] [BorelSpace E] (χ : 𝓓(Ω, ℝ)) :
    o.curlCLM χ ∈ TestFunction.solenoidalSubmodule Ω := by
  rw [TestFunction.mem_solenoidalSubmodule_iff_isSolenoidalOn (μ := (volume : Measure E))]
  have hχ : ContDiffOn ℝ 2 (χ : E → ℝ) (Ω : Set E) := (χ.contDiff.of_le (by simp)).contDiffOn
  have h := hχ.isSolenoidalOn_apply_gradient (μ := volume) (S := -J)
    fun y z ↦ by simp [o.inner_rightAngleRotation_swap']
  exact h.congr_ae (.of_forall fun x ↦ by simp)

/-! ### Pairings with the curl -/

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {v : E → E} {V : E → E →L[ℝ] E}

/-- **Pairing with a curl.** A field `v` with weak derivative `V` on `Ω` satisfies
`∫ ⟪v, -J ∇χ⟫ = ∫ ω χ` for every test function `χ` on `Ω`, where `ω = -trace (J V)` is its weak
scalar vorticity. -/
theorem integral_inner_curlCLM (hv : HasWeakFDerivOn μ Ω v V) (χ : 𝓓(Ω, ℝ)) :
    ∫ x, ⟪v x, o.curlCLM χ x⟫_ℝ ∂μ = ∫ x, o.weakScalarVorticity V x * χ x ∂μ := by
  have h := (hv.clm_comp J).integral_inner_gradient_eq_neg_integral_smul_trace χ
  -- `⟪v, -J ∇χ⟫ = ⟪∇χ, J v⟫`, since `J` is skew-adjoint.
  have hpt (x : E) : ⟪v x, o.curlCLM χ x⟫_ℝ = ⟪∇ (χ : E → ℝ) x, J (v x)⟫_ℝ := by
    simp [o.inner_rightAngleRotation_swap, real_inner_comm]
  simp_rw [hpt]
  rw [h, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [weakScalarVorticity_def, mul_comm]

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
test function `χ`, where `ω = -trace (J V)`: this is the weak form of `v · ∇ω`. Indeed
`V = V† + ω J`, and `V† v = ½ ∇‖v‖²` pairs to zero with the solenoidal field `-J ∇χ`. -/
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
