/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Chart.Basic
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Adjoint
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic

/-!
# The coefficients of a real Cauchy–Riemann operator in a chart

Over a Riemann surface `M`, a complex manifold modelled on `ℂ`, the zeroth-order term `Zᵢ` of a real
Cauchy–Riemann operator read in chart `i` of a finite bundle atlas takes values in the complex
antilinear forms: `Zᵢ v ξ = conj ξ • Zᵢ v 1`.

Let `V` be a line bundle with model fibre `ℂ` over a Riemann surface `M`, a complex manifold
modelled on `ℂ`, let `A` be a finite bundle atlas of `V`, and let `D` be a real Cauchy–Riemann
operator on `V`. In chart `i` of `A` the operator reads as `∂bar sᵢ + Zᵢ sᵢ`
(`TauCeti.FiniteBundleAtlas.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder`).
So the zeroth-order term is determined by the real linear map `v ↦ Zᵢ v 1`, which is
`v ↦ ν i z * v + μ i z * conj v` for complex coefficients `ν i z`, `μ i z`. The operator then reads
`∂bar sᵢ + ν i sᵢ + μ i conj sᵢ`, the form of a real Cauchy–Riemann operator in a holomorphic
coordinate and a frame. For a smooth operator the coefficients can be taken smooth on all of `ℂ`.
Under a change of chart they change as `g ν_j - ∂bar g = conj τ' (ν_i ∘ τ) g` and
`g μ_j = conj τ' (μ_i ∘ τ) conj g`, for the holomorphic chart transition `τ` and the coordinate
change `g` of `V`.

## Main results

* `TauCeti.FiniteBundleAtlas.chartZeroOrder_apply_apply_eq_conj_smul`: on the chart image,
  `Zᵢ v ξ = conj ξ • Zᵢ v 1`.
* `TauCeti.FiniteBundleAtlas.exists_contDiff_chartZeroOrder_apply_one_eq`: smooth coefficients
  `ν i`, `μ i` with `Zᵢ v 1 = ν i z * v + μ i z * conj v` on the chart image.
* `TauCeti.FiniteBundleAtlas.chartZeroOrder_coeff_change`: the transformation law of such
  coefficients under a change of chart.
* `TauCeti.FiniteBundleAtlas.conjWirtingerDeriv_coord_add_add_eq_zero_iff`: the equation `D s = 0`
  at a point, in a chart.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Appendix C.1 (real Cauchy–Riemann operators in local
  coordinates and frames).
-/

public section

noncomputable section

open Bundle Set Filter Complex ComplexConjugate
open ContinuousLinearMap (complexAntilinearPartL)
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

namespace FiniteBundleAtlas

open SmoothAlmostComplexStructure

section Antilinear

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle 1 F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}

/-- In chart `i` of a finite bundle atlas, the zeroth-order term of a real Cauchy–Riemann operator
takes values in the complex antilinear forms: on the chart image,
`Zᵢ v ξ = conj ξ • Zᵢ v 1`. -/
theorem chartZeroOrder_apply_apply_eq_conj_smul
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D) {i : Fin A.n} {z : ℂ}
    (hz : z ∈ A.image i) (v : F) (ξ : ℂ) :
    A.chartZeroOrder D i z v ξ = conj ξ • A.chartZeroOrder D i z v 1 := by
  rw [A.chartZeroOrder_apply_eq_coord_tangentHom hD hz]
  exact A.coord_tangentHom_apply_eq_conj_smul hz (hD.isZeroOneForm _ _) ξ

end Antilinear

section LineBundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ∞ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M ℂ V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}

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
  have hU (i : Fin A.n) : IsOpen ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :=
    (A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet
  have hZ (i : Fin A.n) (v : ℂ) : ContDiffOn ℝ ∞ (fun z ↦ A.chartZeroOrder D i z v 1)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :=
    ((A.contDiffOn_chartZeroOrder_of_univ hD hDs i).clm_apply contDiffOn_const).clm_apply
      contDiffOn_const
  -- In each chart, globally smooth functions agreeing near the closure of the chart image with
  -- the candidate coefficients, which are smooth where the zeroth-order term is.
  have hext (i : Fin A.n) {H : ℂ → ℂ}
      (hH : ContDiffOn ℝ ∞ H ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet)) :
      ∃ H' : ℂ → ℂ, ContDiff ℝ ∞ H' ∧ ∀ z ∈ A.image i, H' z = H z := by
    obtain ⟨H', hH', -, -, hH'K⟩ := hH.exists_contDiff_eventuallyEq_on_isClosed (n := ⊤)
      isClosed_closure (hU i) (A.closure_image_subset_target_inter_preimage_baseSet i)
    exact ⟨H', hH', fun z hz ↦ (hH'K z (subset_closure hz)).eq_of_nhds⟩
  choose ν hν hνeq using fun i ↦ hext i
    (((hZ i 1).sub (contDiffOn_const.mul (hZ i I))).div_const 2)
  choose μ hμ hμeq using fun i ↦ hext i
    (((hZ i 1).add (contDiffOn_const.mul (hZ i I))).div_const 2)
  refine ⟨ν, μ, fun i ↦ ⟨hν i, hμ i⟩, fun i z hz v ↦ ?_⟩
  rw [hνeq i z hz, hμeq i z hz]
  -- The real linear map `v ↦ Zᵢ v 1` is the sum of its complex linear and antilinear parts.
  set L := (A.chartZeroOrder D i z).flip 1
  have hL := congrArg (· v) (fderiv_eq_wirtingerPartsCLM (⇑L) 0)
  simp only [L.fderiv, wirtingerPartsCLM_apply, wirtingerDeriv_apply, conjWirtingerDeriv_apply,
    smul_eq_mul, mul_one, L, ContinuousLinearMap.flip_apply] at hL
  linear_combination hL

/-- **The coefficients change as those of a real Cauchy–Riemann operator**, written with the
coordinate change `h` from the trivialization of chart `i` to that of chart `j`, read in chart `j`
on the overlap, and the holomorphic chart transition `τ` from chart `j` to chart `i`:
`∂bar h + ν_j h = conj τ' (ν_i ∘ τ) h` and `μ_j conj h = conj τ' (μ_i ∘ τ) h`. -/
private theorem chartZeroOrder_coeff_change_inv
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    {ν μ : Fin A.n → ℂ → ℂ}
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {i j : Fin A.n} {z : ℂ} (hz : z ∈ A.overlap i j) :
    conjWirtingerDeriv (fun y ↦ (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm y) 1) z 1 +
        ν j z * (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm z) 1 =
      conj (deriv (A.transition i j) z) * ν i (A.transition i j z) *
        (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm z) 1 ∧
    μ j z * conj ((A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm z) 1) =
      conj (deriv (A.transition i j) z) * μ i (A.transition i j z) *
        (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm z) 1 := by
  set h : ℂ → ℂ := fun y ↦ (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm y) 1
  set τ := A.transition i j z
  set φ' := deriv (A.transition i j) z
  have hz' : z ∈ A.image j := A.overlap_subset_image i j hz
  have hτ : τ ∈ A.image i := A.overlap_subset_image j i (A.transition_mem_overlap hz)
  have hx := A.symm_mem_baseSet_inter_of_mem_overlap hz
  have hφ : fderiv ℝ (A.transition i j) z 1 = φ' := by
    rw [((A.hasDerivAt_transition hz).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [φ']
  -- `h z` is the coordinate change at `z`, by the definition of `h`.
  have hzdef : (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm z) 1 = h z := rfl
  -- The chart formula for the coefficients, evaluated at `1`, for the vector `v`.
  have key (v : ℂ) : conjWirtingerDeriv h z 1 * v + (ν j z * (h z * v) + μ j z * conj (h z * v)) =
      h z * (conj φ' * (ν i τ * v + μ i τ * conj v)) := by
    have hev : (fun y ↦ (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm y) v) =ᶠ[𝓝 z]
        v • h := by
      filter_upwards [(A.isOpen_overlap i j).mem_nhds hz] with y hy
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      exact Trivialization.coordChangeL_apply_eq_mul ℝ _ _
        (A.symm_mem_baseSet_inter_of_mem_overlap hy) v
    have hc := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1)
      (A.complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder hD hz v)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hc
    rw [hev.fderiv_eq, ← conjWirtingerDeriv_apply_eq_complexAntilinearPartL,
      conjWirtingerDeriv_const_smul, smul_apply, smul_eq_mul, hφ,
      A.chartZeroOrder_apply_apply_eq_conj_smul hD hτ, smul_eq_mul, hZ i τ hτ,
      Trivialization.coordChangeL_apply_eq_mul ℝ _ _ hx (conj φ' * _),
      Trivialization.coordChangeL_apply_eq_mul ℝ _ _ hx v, hZ j z hz', hzdef] at hc
    linear_combination hc
  have h1 := key 1
  have h2 := key I
  simp only [mul_one, map_one, map_mul, conj_I] at h1 h2
  rw [hzdef]
  set c := conjWirtingerDeriv h z 1
  -- `key 1` and `key I` read `L 1 + K 1 = 0` and `I * L 1 - I * K 1 = 0` for the complex linear
  -- part `L v = (c + ν_j h - h conj τ' ν_i) v` and the antilinear part
  -- `K v = (μ_j conj h - h conj τ' μ_i) conj v` of `key v`, so `(key 1 - I * key I) / 2` is the
  -- linear part and `(key 1 + I * key I) / 2` the antilinear one; the `I_sq` terms cancel `I ^ 2`.
  constructor
  · linear_combination (1 / 2 : ℂ) * h1 + (-I / 2) * h2 +
      ((c + ν j z * h z + h z * conj φ' * μ i τ - h z * conj φ' * ν i τ - μ j z * conj (h z)) /
        2) * I_sq
  · linear_combination (1 / 2 : ℂ) * h1 + (I / 2) * h2 -
      ((c + ν j z * h z + h z * conj φ' * μ i τ - h z * conj φ' * ν i τ - μ j z * conj (h z)) /
        2) * I_sq

/-- **The coefficients change as those of a real Cauchy–Riemann operator**, written with the
coordinate change `g` from the trivialization of chart `j` to that of chart `i`, read in chart `j`
on the overlap: `g ν_j - ∂bar g = conj τ' (ν_i ∘ τ) g` and `g μ_j = conj τ' (μ_i ∘ τ) conj g`.
This is the law for the inverse `g = h⁻¹` of the coordinate change `h` there, since
`g ∂bar h + h ∂bar g = ∂bar (g h) = 0`. -/
theorem chartZeroOrder_coeff_change
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    {ν μ : Fin A.n → ℂ → ℂ}
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {i j : Fin A.n} {z : ℂ} (hz : z ∈ A.overlap i j) :
    (A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm z) 1 * ν j z -
        conjWirtingerDeriv
          (fun y ↦ (A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm y) 1) z 1 =
      conj (deriv (A.transition i j) z) * ν i (A.transition i j z) *
        (A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm z) 1 ∧
    (A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm z) 1 * μ j z =
      conj (deriv (A.transition i j) z) * μ i (A.transition i j z) *
        conj ((A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm z) 1) := by
  set g : ℂ → ℂ := fun y ↦ (A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm y) 1
  set h : ℂ → ℂ := fun y ↦ (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm y) 1
  have hzt : z ∈ (A.chart j).target :=
    (A.image_subset_target_inter_preimage_baseSet j (A.overlap_subset_image i j hz)).1
  have hgd : DifferentiableAt ℝ g z :=
    A.differentiableAt_coordChangeL_apply hzt (A.symm_mem_baseSet_inter_of_mem_overlap hz).symm 1
  have hhd : DifferentiableAt ℝ h z :=
    A.differentiableAt_coordChangeL_apply hzt (A.symm_mem_baseSet_inter_of_mem_overlap hz) 1
  have hgh (y : ℂ) (hy : y ∈ A.overlap i j) : g y * h y = 1 :=
    Trivialization.coordChangeL_one_mul_coordChangeL_one ℝ _ _
      (A.symm_mem_baseSet_inter_of_mem_overlap hy)
  -- The product `g h` is constant near `z`, so `g ∂bar h + h ∂bar g = 0` there.
  have hP : g z * conjWirtingerDeriv h z 1 + h z * conjWirtingerDeriv g z 1 = 0 := by
    have hc : (fun y ↦ g y * h y) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
      Filter.eventually_of_mem ((A.isOpen_overlap i j).mem_nhds hz) hgh
    have := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) (conjWirtingerDeriv_fun_mul hgd hhd)
    simpa only [hc.conjWirtingerDeriv_eq,
      (differentiableAt_const (1 : ℂ)).conjWirtingerDeriv_eq_zero, zero_apply, add_apply,
      smul_apply, smul_eq_mul, eq_comm] using this
  have e1 := hgh z hz
  have e1c : conj (g z) * conj (h z) = 1 := by rw [← map_mul, e1, map_one]
  obtain ⟨hl1, hl2⟩ := A.chartZeroOrder_coeff_change_inv hD hZ hz
  -- `h z` and `g z` are the coordinate changes at `z`, by the definitions of `h` and `g`.
  have hhz : (A.triv i).coordChangeL ℝ (A.triv j) ((A.chart j).symm z) 1 = h z := rfl
  have hgz : (A.triv j).coordChangeL ℝ (A.triv i) ((A.chart j).symm z) 1 = g z := rfl
  rw [hhz] at hl1 hl2
  rw [hgz]
  constructor
  · linear_combination (g z) ^ 2 * hl1 - g z * hP -
      (g z * ν j z - conjWirtingerDeriv g z 1 -
        conj (deriv (A.transition i j) z) * ν i (A.transition i j z) * g z) * e1
  · linear_combination (g z * conj (g z)) * hl2 - g z * μ j z * e1c +
      conj (deriv (A.transition i j) z) * μ i (A.transition i j z) * conj (g z) * e1

/-- **The equation `D s = 0` in a chart.** Let `D` be a real Cauchy–Riemann operator on a
line bundle `V` with model fibre `ℂ` over a Riemann surface, whose zeroth-order term reads in chart
`i` as `Zᵢ v = (ν i z * v + μ i z * conj v) dzbar`. Let `s` be a section of `V` differentiable at a
point `x` of the domain of chart `i`, with reading `sᵢ = A.coord i s`. Then
`∂bar sᵢ + ν i sᵢ + μ i conj sᵢ = 0` at the chart point of `x` exactly when `D s` vanishes at
`x`. -/
theorem conjWirtingerDeriv_coord_add_add_eq_zero_iff
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D) {ν μ : Fin A.n → ℂ → ℂ}
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {s : Π x, V x} {x : M}
    (hs : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun x ↦ TotalSpace.mk' ℂ x (s x)) x)
    {i : Fin A.n} (hx : x ∈ A.dom i) :
    conjWirtingerDeriv (A.coord i s) (A.chart i x) 1 + ν i (A.chart i x) *
      A.coord i s (A.chart i x) + μ i (A.chart i x) * conj (A.coord i s (A.chart i x)) = 0 ↔
      D s x = 0 := by
  have hz : A.chart i x ∈ A.image i := A.mem_image.2 ⟨x, hx, rfl⟩
  have hsym : (A.chart i).symm (A.chart i x) = x :=
    (A.chart i).left_inv (A.dom_subset_chart_source i hx)
  -- By the chart formula, the left side is the value at `1` of the reading of `D s`.
  have hcf := A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz
    (by rwa [hsym])
  have h1 : conjWirtingerDeriv (A.coord i s) (A.chart i x) 1 + ν i (A.chart i x) *
      A.coord i s (A.chart i x) + μ i (A.chart i x) * conj (A.coord i s (A.chart i x)) =
      A.tangentHom.coord i (D s) (A.chart i x) 1 := by
    rw [hcf, add_apply, ← conjWirtingerDeriv_apply_eq_complexAntilinearPartL, hZ i _ hz,
      add_assoc]
  rw [h1]
  -- `D s x` is a `(0,1)`-form, so it vanishes exactly when its reading vanishes at `1`.
  exact A.coord_tangentHom_apply_one_eq_zero_iff i (hD.isZeroOneForm s x)
    (A.mem_tangentHom_triv_baseSet_iff.2
      ⟨A.dom_subset_chart_source i hx, A.dom_subset_baseSet i hx⟩)

end LineBundle

end FiniteBundleAtlas

end TauCeti
