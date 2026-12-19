/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Chart
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic

/-!
# The coefficients of a real Cauchy–Riemann operator on a line bundle in a chart

Let `V` be a line bundle with model fibre `ℂ` over a Riemann surface `M`, a complex manifold
modelled on `ℂ`, let `A` be a finite bundle atlas of `V`, and let `D` be a real Cauchy–Riemann
operator on `V`. In chart `i` of `A` the operator reads as `∂bar sᵢ + Zᵢ sᵢ`
(`TauCeti.FiniteBundleAtlas.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder`).
The zeroth-order term takes values in the `(0,1)`-forms, `Zᵢ v ξ = conj ξ * Zᵢ v 1`, so it is
determined by the real linear map `v ↦ Zᵢ v 1`, which is `v ↦ ν i z * v + μ i z * conj v` for
complex coefficients `ν i z`, `μ i z`. The operator then reads `∂bar sᵢ + ν i sᵢ + μ i conj sᵢ`,
the form of a real Cauchy–Riemann operator in a holomorphic coordinate and a frame. For a smooth
operator the coefficients can be taken smooth on all of `ℂ`.

## Main results

* `TauCeti.FiniteBundleAtlas.chartZeroOrder_apply_apply_eq_conj_mul`: on the chart image,
  `Zᵢ v ξ = conj ξ * Zᵢ v 1`.
* `TauCeti.FiniteBundleAtlas.exists_contDiff_chartZeroOrder_apply_one_eq`: smooth coefficients
  `ν i`, `μ i` with `Zᵢ v 1 = ν i z * v + μ i z * conj v` on the chart image.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Appendix C.1 (real Cauchy–Riemann operators in local
  coordinates and frames).
-/

public section

noncomputable section

open Bundle Set Complex ComplexConjugate
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

namespace FiniteBundleAtlas

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ∞ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M ℂ V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}

/-- In chart `i` of a finite bundle atlas, the zeroth-order term of a real Cauchy–Riemann operator
takes values in the complex antilinear forms: on the chart image,
`Zᵢ v ξ = conj ξ * Zᵢ v 1`. -/
theorem chartZeroOrder_apply_apply_eq_conj_mul
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D) {i : Fin A.n} {z : ℂ}
    (hz : z ∈ A.image i) (v ξ : ℂ) :
    A.chartZeroOrder D i z v ξ = conj ξ * A.chartZeroOrder D i z v 1 := by
  rw [A.chartZeroOrder_apply_eq_coord_tangentHom hD hz]
  exact A.coord_tangentHom_apply_eq_conj_mul hz (hD.isZeroOneForm _ _) ξ

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ ℂ V] in
/-- **Smooth coefficients of the zeroth-order term.** For a smooth real Cauchy–Riemann operator,
there are smooth functions `ν i`, `μ i` on `ℂ` with which, on the image of chart `i`, the
zeroth-order term of chart `i` evaluated at `1` reads `Zᵢ v 1 = ν i z * v + μ i z * conj v`. -/
theorem exists_contDiff_chartZeroOrder_apply_one_eq
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ) :
    ∃ ν μ : Fin A.n → ℂ → ℂ, (∀ i, ContDiff ℝ ∞ (ν i) ∧ ContDiff ℝ ∞ (μ i)) ∧
      ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v := by
  have := A.t2Space
  -- In each chart, a cutoff equal to `1` near the closure of the chart image, supported where the
  -- zeroth-order term is smooth.
  have hU (i : Fin A.n) : IsOpen ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :=
    (A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet
  choose θ hθ hθ1 _ hθs _ using fun i ↦
    (A.isCompact_closure_image i).exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, ℂ) (hU i)
      (A.closure_image_subset_target_inter_preimage_baseSet i)
  have hZ (i : Fin A.n) (v : ℂ) : ContDiffOn ℝ ∞ (fun z ↦ A.chartZeroOrder D i z v 1)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :=
    ((A.contDiffOn_chartZeroOrder_of_univ hD hDs i).clm_apply contDiffOn_const).clm_apply
      contDiffOn_const
  let F (i : Fin A.n) (z : ℂ) : ℂ :=
    (A.chartZeroOrder D i z 1 1 - I * A.chartZeroOrder D i z I 1) / 2
  let G (i : Fin A.n) (z : ℂ) : ℂ :=
    (A.chartZeroOrder D i z 1 1 + I * A.chartZeroOrder D i z I 1) / 2
  have hcut (i : Fin A.n) {H : ℂ → ℂ}
      (hH : ContDiffOn ℝ ∞ H ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet)) :
      ContDiff ℝ ∞ fun z ↦ θ i z • H z :=
    (((contMDiff_iff_contDiff.1 (hθ i)).contDiffOn).smul hH).contDiff_of_tsupport_subset (hU i)
      ((tsupport_smul_subset_left (θ i) H).trans (hθs i))
  refine ⟨fun i z ↦ θ i z • F i z, fun i z ↦ θ i z • G i z, fun i ↦ ⟨hcut i ?_, hcut i ?_⟩,
    fun i z hz v ↦ ?_⟩
  · exact (((hZ i 1).sub (contDiffOn_const.mul (hZ i I))).div_const 2)
  · exact (((hZ i 1).add (contDiffOn_const.mul (hZ i I))).div_const 2)
  · have h1 : θ i z = 1 := (hθ1 i).self_of_nhdsSet z (subset_closure hz)
    simp only [h1, one_smul, F, G]
    -- The real linear map `v ↦ Zᵢ v 1` is the sum of its complex linear and antilinear parts.
    set L := (A.chartZeroOrder D i z).flip 1
    have hL := congrArg (· v) (fderiv_eq_wirtingerPartsCLM (⇑L) 0)
    simp only [L.fderiv, wirtingerPartsCLM_apply, wirtingerDeriv_apply, conjWirtingerDeriv_apply,
      smul_eq_mul, mul_one, L, ContinuousLinearMap.flip_apply] at hL
    linear_combination hL

end FiniteBundleAtlas

end TauCeti
