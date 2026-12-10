/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
public import Mathlib.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.Distribution.TestFunction.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear

/-!
# The weak vorticity equation in the plane

Let `E` be an oriented Euclidean plane with quarter turn `J`. The scalar vorticity of a velocity
field `u` with weak derivative `∇u` is `ω = -trace (J ∇u)`, which is `∂₁u₂ - ∂₂u₁` in every
positively oriented orthonormal frame (`Orientation.scalarVorticity_eq_inner_sub_inner` for `C¹`
fields). This file shows that the vorticity of a weak solution of the Navier–Stokes equations with
no force satisfies the vorticity equation

`∂ₜω + u · ∇ω = νΔω`

weakly (`TauCeti.IsNavierStokesWeakSolution.hasWeakLineDerivOn_integral_vorticity_mul`): for every
scalar test function `χ`, the function `t ↦ ∫ ω(t) χ` has weak derivative
`ν ∫ ω(t) Δχ + ∫ ω(t) ⟪u(t), ∇χ⟫` on the interval of existence. No regularity beyond the energy
class is needed: `ω(t)` lies in `L²` at almost every time.

## The argument

The rotated gradient `ψ = -J ∇χ` of a test function is a solenoidal test field, and testing the
weak formulation of the velocity equation against it gives the vorticity equation:

* `∫ ⟪u, -J ∇χ⟫ = ∫ ω χ`, since `⟪u, -J ∇χ⟫ = ⟪J u, ∇χ⟫` and the divergence of `J u` is
  `trace (J ∇u) = -ω`;
* `∫ ⟪∇u, D(-J ∇χ)⟫_HS = -∫ ω Δχ`, by the previous identity applied to the derivatives of `u`;
* `∫ ⟪u, D(-J ∇χ) (u)⟫ = ∫ ω ⟪u, ∇χ⟫`. By the antisymmetry of the convective form this is
  `-∫ ⟪(u · ∇) u, -J ∇χ⟫`, and `∇u = (∇u)† + ω J` splits the convective term into the gradient
  `(∇u)† u = ½ ∇‖u‖²`, which pairs to zero with the solenoidal field `-J ∇χ`, and the Lamb vector
  `ω J u`, which gives `ω ⟪u, ∇χ⟫`. Ladyzhenskaya's inequality puts `u` in `L⁴`.

## References

* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 2 (the vorticity-stream formulation in two dimensions).
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, American Mathematical Society, 2022, Theorem 4.5
  (the two-dimensional theory on `ℝ²`).
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap Module Set SolenoidalW1p
open scoped ENNReal InnerProductSpace Gradient Distributions LineDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2))

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

local notation "J" => (o.rightAngleRotation : E →L[ℝ] E)

/-- The rotated gradient `-J ∇χ` of a scalar test function, a solenoidal test field. -/
private noncomputable def perpGradient (χ : 𝓓((⊤ : Opens E), ℝ)) : 𝓓((⊤ : Opens E), E) :=
  TestFunction.postcompCLM (-J) (TestFunction.gradientCLM χ)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem perpGradient_apply (χ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    perpGradient o χ x = -J (∇ (χ : E → ℝ) x) := by
  simp [perpGradient, TestFunction.postcompCLM_apply]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_perpGradient (χ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    fderiv ℝ (perpGradient o χ : E → E) x = (-J).comp (fderiv ℝ (∇ (χ : E → ℝ)) x) := by
  have hd : DifferentiableAt ℝ (∇ (χ : E → ℝ)) x := by
    simpa using (TestFunction.gradientCLM χ : 𝓓((⊤ : Opens E), E)).contDiff.differentiable
      (by simp) x
  have hfun : (perpGradient o χ : E → E) = fun y ↦ (-J) (∇ (χ : E → ℝ) y) :=
    funext (perpGradient_apply o χ)
  rw [hfun]
  exact ((-J).hasFDerivAt.comp x hd.hasFDerivAt).fderiv

omit [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_perpGradient_apply (χ : 𝓓((⊤ : Opens E), ℝ)) (x w : E) :
    fderiv ℝ (perpGradient o χ : E → E) x w = perpGradient o (∂_{w} χ) x := by
  rw [fderiv_perpGradient, comp_apply, TestFunction.fderiv_gradient_apply, perpGradient_apply]
  exact neg_apply _ _

/-- The rotated gradient `-J ∇χ` is divergence-free, since `-J` is skew-adjoint
(`TauCeti.ContDiffOn.isSolenoidalOn_apply_gradient`). -/
private theorem perpGradient_mem_solenoidalSubmodule (χ : 𝓓((⊤ : Opens E), ℝ)) :
    perpGradient o χ ∈ TestFunction.solenoidalSubmodule ⊤ := by
  rw [TestFunction.mem_solenoidalSubmodule_iff_isSolenoidalOn (μ := (volume : Measure E))]
  have hχ : ContDiffOn ℝ 2 (χ : E → ℝ) ((⊤ : Opens E) : Set E) :=
    (χ.contDiff.of_le (by simp)).contDiffOn
  have h := hχ.isSolenoidalOn_apply_gradient (μ := volume) (S := -J)
    fun y z ↦ by simp [o.inner_rightAngleRotation_swap']
  exact h.congr_ae (.of_forall fun x ↦ (perpGradient_apply o χ x).symm)

variable {μ : Measure E}

/-- **Pairing with a rotated gradient.** A field `v` with weak derivative `V` satisfies
`∫ ⟪v, -J ∇χ⟫ = ∫ ω χ` for every test function `χ`, where `ω = -trace (J V)` is its scalar
vorticity. -/
private theorem integral_inner_perpGradient {v : E → E} {V : E → E →L[ℝ] E}
    (hv : HasWeakFDerivOn μ ⊤ v V) (χ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, ⟪v x, perpGradient o χ x⟫_ℝ ∂μ =
      ∫ x, -LinearMap.trace ℝ E (J ∘L V x : E →L[ℝ] E) * χ x ∂μ := by
  have h := (hv.clm_comp J).integral_inner_gradient_eq_neg_integral_smul_trace χ
  have hpt (x : E) : ⟪v x, perpGradient o χ x⟫_ℝ = ⟪∇ (χ : E → ℝ) x, J (v x)⟫_ℝ := by
    have hJ (y : E) : J y = o.rightAngleRotation y := rfl
    rw [perpGradient_apply, inner_neg_right, hJ, hJ, o.inner_rightAngleRotation_swap, neg_neg,
      real_inner_comm]
  simp_rw [hpt]
  rw [h, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul]
  ring

/-- **Pairing a derivative with a rotated gradient.** A field `v` with weak derivative `V` satisfies
`∫ ⟪V w, -J ∇χ⟫ = -∫ ω ∂_w χ` for every vector `w` and test function `χ`, where
`ω = -trace (J V)`. -/
private theorem integral_inner_apply_perpGradient {v : E → E} {V : E → E →L[ℝ] E}
    (hv : HasWeakFDerivOn μ ⊤ v V) (χ : 𝓓((⊤ : Opens E), ℝ)) (w : E) :
    ∫ x, ⟪V x w, perpGradient o χ x⟫_ℝ ∂μ =
      -∫ x, -LinearMap.trace ℝ E (J ∘L V x : E →L[ℝ] E) * (∂_{w} χ : 𝓓((⊤ : Opens E), ℝ)) x ∂μ := by
  have h := (hv.hasWeakLineDerivOn w).integral_inner_lineDeriv_eq_neg (perpGradient o χ)
  have hl (x : E) : lineDeriv ℝ (perpGradient o χ : E → E) x w = perpGradient o (∂_{w} χ) x := by
    rw [((perpGradient o χ).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
      fderiv_perpGradient_apply]
  simp_rw [hl] at h
  calc ∫ x, ⟪V x w, perpGradient o χ x⟫_ℝ ∂μ = -∫ x, ⟪perpGradient o (∂_{w} χ) x, v x⟫_ℝ ∂μ := by
        rw [h, neg_neg]
        exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
    _ = _ := by
        rw [← integral_inner_perpGradient o hv]
        exact congrArg _ (integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _))

/-- **The viscous term against a rotated gradient.** A field `v` with weak derivative `V` satisfies
`∫ ⟪V, D(-J ∇χ)⟫_HS = -∫ ω Δχ` for every test function `χ`, where `ω = -trace (J V)`. -/
private theorem integral_hilbertSchmidtInner_fderiv_perpGradient {v : E → E}
    {V : E → E →L[ℝ] E} (hv : HasWeakFDerivOn μ ⊤ v V) (χ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, (V x).hilbertSchmidtInner (fderiv ℝ (perpGradient o χ : E → E) x) ∂μ =
      -∫ x, -LinearMap.trace ℝ E (J ∘L V x : E →L[ℝ] E) *
        (LineDeriv.laplacianCLM ℝ E 𝓓((⊤ : Opens E), ℝ) χ) x ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  set ω : E → ℝ := fun x ↦ -LinearMap.trace ℝ E (J ∘L V x : E →L[ℝ] E)
  have hω : LocallyIntegrableOn ω ⊤ μ := by
    have h := ((traceCLM ℝ E).comp (compL ℝ E E E J)).locallyIntegrableOn_comp
      hv.locallyIntegrableOn_deriv
    convert h.neg using 1
    funext x
    simp [ω, traceCLM_apply]
  have hfd (x : E) : (V x).hilbertSchmidtInner (fderiv ℝ (perpGradient o χ : E → E) x) =
      ∑ i, ⟪V x (b i), perpGradient o (∂_{b i} χ) x⟫_ℝ := by
    rw [hilbertSchmidtInner_eq_sum _ _ b]
    simp_rw [fderiv_perpGradient_apply]
  have hint (i : _) : Integrable (fun x ↦ ⟪V x (b i), perpGradient o (∂_{b i} χ) x⟫_ℝ) μ := by
    simpa only [real_inner_comm] using TestFunction.integrable_inner
      (hv.hasWeakLineDerivOn (b i)).locallyIntegrableOn_deriv (perpGradient o (∂_{b i} χ))
  have hint' (i : _) : Integrable
      (fun x ↦ ω x * (∂_{b i} (∂_{b i} χ) : 𝓓((⊤ : Opens E), ℝ)) x) μ := by
    simpa only [smul_eq_mul, mul_comm] using (∂_{b i} (∂_{b i} χ)).integrable_smul hω
  simp_rw [hfd]
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [integral_inner_apply_perpGradient o hv, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun i _ ↦ hint' i]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [LineDeriv.laplacianCLM_eq_sum b, Finset.mul_sum, ω]

/-- **The convective term against a rotated gradient.** A divergence-free field `v ∈ L² ∩ L⁴` with
weak derivative `V ∈ L²` satisfies `∫ ⟪v, D(-J ∇χ) (v)⟫ = ∫ ω ⟪v, ∇χ⟫` for every test function
`χ`, where `ω = -trace (J V)`: this is the weak form of `u · ∇ω`. Indeed
`V = V† + ω J`, and `V† v = ½ ∇‖v‖²` pairs to zero with the solenoidal field `-J ∇χ`. -/
private theorem integral_inner_fderiv_perpGradient_apply [μ.IsAddHaarMeasure] {v : E → E}
    {V : E → E →L[ℝ] E}
    (hsol : IsSolenoidalOn μ ⊤ v) (hv : HasWeakFDerivOn μ ⊤ v V) (hv2 : MemLp v 2 μ)
    (hv4 : MemLp v 4 μ) (hV2 : MemLp V 2 μ) (χ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x, ⟪v x, fderiv ℝ (perpGradient o χ : E → E) x (v x)⟫_ℝ ∂μ =
      ∫ x, -LinearMap.trace ℝ E (J ∘L V x : E →L[ℝ] E) * ⟪v x, ∇ (χ : E → ℝ) x⟫_ℝ ∂μ := by
  have : ENNReal.HolderTriple 2 2 1 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  set ψ := perpGradient o χ
  set ω : E → ℝ := fun x ↦ -LinearMap.trace ℝ E (J ∘L V x : E →L[ℝ] E)
  have hanti := hsol.integral_inner_apply_eq_neg_integral_inner_fderiv_apply hv hv4 hv4 hV2 ψ
  -- `⟪V v, ψ⟫ = ⟪v, V ψ⟫ - ω ⟪v, ∇χ⟫`, since `V = V† + ω J` and `⟪J v, -J ∇χ⟫ = -⟪v, ∇χ⟫`.
  have hdec (x : E) : ⟪V x (v x), ψ x⟫_ℝ = ⟪v x, V x (ψ x)⟫_ℝ - ω x * ⟪v x, ∇ (χ : E → ℝ) x⟫_ℝ := by
    have hV : V x = adjoint (V x) + ω x • J := by
      rw [← sub_eq_iff_eq_add', o.sub_adjoint_eq_neg_trace_smul_rightAngleRotation]
    have hJ (y z : E) : ⟪J y, J z⟫_ℝ = ⟪y, z⟫_ℝ := o.inner_comp_rightAngleRotation y z
    conv_lhs => rw [hV]
    rw [add_apply, smul_apply, inner_add_left, adjoint_inner_left, real_inner_smul_left,
      perpGradient_apply, inner_neg_right, hJ]
    ring
  -- `∫ ⟪v, V ψ⟫ = ∫ ⟪(ψ · ∇) v, v⟫ = 0`, since `ψ` is solenoidal and bounded.
  have hzero : ∫ x, ⟪v x, V x (ψ x)⟫_ℝ ∂μ = 0 := by
    have h := ((TestFunction.mem_solenoidalSubmodule_iff_isSolenoidalOn (μ := μ)).1
      (perpGradient_mem_solenoidalSubmodule o χ)).integral_inner_apply_self_eq_zero_of_memLp_top hv
        ψ.memLp_top hv2 hV2
    simpa only [real_inner_comm] using h
  have hω2 : MemLp ω 2 μ := by
    have h := ((traceCLM ℝ E).comp (compL ℝ E E E J)).comp_memLp' hV2
    convert h.neg using 1
    funext x
    simp [ω, traceCLM_apply]
  have hVψ : MemLp (fun x ↦ V x (ψ x)) 2 μ :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).memLp_of_bilin 2 hV2 ψ.memLp_top
  have hint₁ : Integrable (fun x ↦ ⟪v x, V x (ψ x)⟫_ℝ) μ :=
    memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hv2 hVψ)
  have hg2 : MemLp (fun x ↦ ⟪v x, ∇ (χ : E → ℝ) x⟫_ℝ) 2 μ := by
    have h := (innerSL ℝ).memLp_of_bilin (μ := μ) 2 hv2
      (TestFunction.gradientCLM χ : 𝓓((⊤ : Opens E), E)).memLp_top
    simp only [TestFunction.gradientCLM_apply] at h
    exact h
  have hint₂ : Integrable (fun x ↦ ω x * ⟪v x, ∇ (χ : E → ℝ) x⟫_ℝ) μ := hω2.integrable_mul hg2
  simp_rw [hdec] at hanti
  rw [integral_sub hint₁ hint₂, hzero, zero_sub, neg_inj] at hanti
  exact hanti.symm

/-- **The weak vorticity equation in the plane.** Let `E` be an oriented plane with quarter turn
`J`, let `ν ∈ ℝ`, and let `u` be a weak solution of the Navier–Stokes equations on `(a, b)` with no
force. Its scalar vorticity `ω(t) = -trace (J ∇u(t))`, which is `∂₁u₂ - ∂₂u₁` in a positively
oriented orthonormal frame, solves the vorticity equation `∂ₜω + u · ∇ω = νΔω` weakly: for every
test function `χ`, the function `t ↦ ∫ ω(t) χ` has the weak derivative
`ν ∫ ω(t) Δχ + ∫ ω(t) ⟪u(t), ∇χ⟫` on `(a, b)`. -/
theorem IsNavierStokesWeakSolution.hasWeakLineDerivOn_integral_vorticity_mul {ν a b : ℝ}
    {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)} (h : IsNavierStokesWeakSolution ν 0 u₀ a b u)
    (χ : 𝓓((⊤ : Opens E), ℝ)) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ∫ x, -LinearMap.trace ℝ E (J ∘L weakFDerivL E 2 volume (u t) x : E →L[ℝ] E) * χ x)
      (fun t ↦ ν * (∫ x, -LinearMap.trace ℝ E (J ∘L weakFDerivL E 2 volume (u t) x : E →L[ℝ] E) *
          (LineDeriv.laplacianCLM ℝ E 𝓓((⊤ : Opens E), ℝ) χ) x) +
        ∫ x, -LinearMap.trace ℝ E (J ∘L weakFDerivL E 2 volume (u t) x : E →L[ℝ] E) *
          ⟪(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x, ∇ (χ : E → ℝ) x⟫_ℝ) 1 := by
  refine ((h.hasWeakLineDerivOn _ (perpGradient_mem_solenoidalSubmodule o χ)).congr_ae
    (.of_forall fun t ↦ integral_inner_perpGradient o (hasWeakFDerivOn (u t)) χ)).congr_ae_deriv
    (.of_forall fun t ↦ ?_)
  -- In the plane `u(t) ∈ L⁴`, by Ladyzhenskaya's inequality.
  have hw := hasWeakFDerivOn (u t)
  have hw4 : MemLp (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) 4 := memLp_iff.2
    ((ENNReal.pow_lt_top_iff.1 ((hw.eLpNorm_four_sq_le_of_finrank_eq_two Fact.out (Lp.memLp _)
      (Lp.memLp _)).trans_lt (ENNReal.mul_lt_top (Lp.memLp _).eLpNorm_lt_top
        (Lp.memLp _).eLpNorm_lt_top))).resolve_right two_ne_zero)
  have hsol : IsSolenoidalOn volume ⊤
      ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) :=
    coeFn_prev_subtypeₗᵢ (u t) ▸ (u t).isSolenoidalOn
  have hf : ∫ x, ⟪(0 : ℝ → Lp E 2 (volume : Measure E)) t x, perpGradient o χ x⟫_ℝ = 0 := by
    simp
  dsimp only
  rw [hf, integral_hilbertSchmidtInner_fderiv_perpGradient o hw χ,
    integral_inner_fderiv_perpGradient_apply o hsol hw (Lp.memLp _) hw4 (Lp.memLp _) χ]
  simp only [neg_mul, integral_neg]
  ring

end TauCeti
