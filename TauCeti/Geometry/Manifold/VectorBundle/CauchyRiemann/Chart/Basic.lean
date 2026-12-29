/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.CovariantDerivative
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Real Cauchy–Riemann operators read in the charts of a finite bundle atlas

Let `M` be a complex manifold modelled on `E`, let `V → M` be a complex vector bundle with
finite-dimensional model fibre `F`, smooth as a real vector bundle, and let `A` be a finite bundle
atlas of `V`. A real Cauchy–Riemann operator `D` on `V` is read in chart `i` through the preferred
trivializations of the tangent bundle and of `V` at the centre of the chart
(`TauCeti.FiniteBundleAtlas.coord_tangentHom`). This file computes that reading:

`(D s)ᵢ = ∂bar sᵢ + Zᵢ sᵢ`,

where `sᵢ = A.coord i s` is the reading of the section, `∂bar sᵢ` is the complex antilinear part of
its derivative, and `Zᵢ = A.chartZeroOrder D i` is the zeroth-order term of chart `i`, the reading
of `D` on the frame of chart `i`. It follows from the local frame formula
`TauCeti.IsRealCauchyRiemannOperator.eq_frameCauchyRiemannOperator_add_sum`, because the flat
covariant derivative of the frame of chart `i` reads as the derivative of the reading
(`TauCeti.FiniteBundleAtlas.inCoordinates_frameCovariantDerivative`). On the overlap of two
charts, the zeroth-order terms are related through the coordinate change `g` of `V` and the
derivative of the chart transition, up to `∂bar g`
(`TauCeti.FiniteBundleAtlas.complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder`).
For a real Cauchy–Riemann operator on a real manifold with any smooth almost complex structure,
sending smooth sections to smooth one-forms, the zeroth-order term of a chart is smooth, and
bounded on the closure of the image of the chart.

This is the chart calculus behind the realization of a smooth real Cauchy–Riemann operator as a
bounded operator between Sobolev spaces of sections, whose chart data are
`∂bar uᵢ + Zᵢ uᵢ` for the chart data `uᵢ` of a Sobolev section.

## Main results

* `TauCeti.FiniteBundleAtlas.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder`:
  the chart formula.
* `TauCeti.FiniteBundleAtlas.contDiffOn_coord_tangentHom`: for an operator of class `C^n` and
  `k ≤ n`, the reading of `D s` is `C^k` for a `C^(k+1)` section `s`.
* `TauCeti.FiniteBundleAtlas.chartZeroOrder_apply_eq_coord_tangentHom`: on the image of chart `i`,
  `Zᵢ v` is the reading of `D` on the section reading as the constant `v` in the trivialization of
  chart `i`, so it does not depend on the basis used to define it.
* `TauCeti.FiniteBundleAtlas.triv_apply_symm_eq_chartZeroOrder`: the same in the coordinates of
  a point of the domain of chart `i`, the value of `D` in a direction `η` on a section with
  constant fibre coordinate.
* `TauCeti.FiniteBundleAtlas.isZeroOneForm_iff_coord_tangentHom`: on the image of a chart, a
  one-form is a `(0,1)`-form exactly when its reading is complex antilinear.
* `TauCeti.FiniteBundleAtlas.chartZeroOrder_apply_I_smul`: the zeroth-order term `Zᵢ` takes values
  in complex antilinear maps.
* `TauCeti.FiniteBundleAtlas.chartZeroOrder_I_smul`: the zeroth-order term of a complex-linear
  real Cauchy–Riemann operator is complex linear on the chart image.
* `TauCeti.FiniteBundleAtlas.complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder`: the
  zeroth-order terms of two charts on their overlap.
* `TauCeti.FiniteBundleAtlas.exists_norm_complexAntilinearPartL_fderiv_coord_le`: a `C¹`
  section in the kernel of `D` satisfies a Cauchy–Riemann inequality `‖\bar∂ sᵢ‖ ≤ C ‖sᵢ‖` in
  each chart.
* `TauCeti.FiniteBundleAtlas.contDiffOn_chartZeroOrder`,
  `TauCeti.FiniteBundleAtlas.exists_norm_chartZeroOrder_apply_le`: smoothness and boundedness of
  the zeroth-order term of a smooth operator.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 and C.2.
-/

public section

noncomputable section

open Bundle Module Set
open ContinuousLinearMap (complexAntilinearPartL)
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

universe u

namespace TauCeti

namespace FiniteBundleAtlas

section Smooth

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
  {n : ℕ∞ω} [ENat.LEInfty n]

/-- **Smoothness of the zeroth-order term.** If a real Cauchy–Riemann operator is `C^n` on an open
set `u`, its zeroth-order term in chart `i` is `C^n` on the points of the chart target lying over
`u` and the base set of the trivialization of chart `i`. -/
theorem contDiffOn_chartZeroOrder (hD : IsRealCauchyRiemannOperator F j D) {u : Set M}
    (hDs : ContMDiffCovariantDerivativeOn F n D u) (hu : IsOpen u) (i : Fin A.n) :
    ContDiffOn ℝ n (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' ((A.triv i).baseSet ∩ u)) := by
  have ha : IsOpen ((A.chart i).source ∩ ((A.triv i).baseSet ∩ u)) :=
    (A.chart i).open_source.inter ((A.triv i).open_baseSet.inter hu)
  exact A.contDiffOn_chartZeroOrder_of_contMDiffCovariantDerivativeOn hu i
    (hD.contMDiffCovariantDerivativeOn_mono_of_isOpen hDs ha fun x hx ↦ hx.2.2)

/-- **Smoothness of the zeroth-order term near the chart image.** If a real Cauchy–Riemann
operator is `C^n` on `M`, its zeroth-order term in chart `i` is `C^n` on the open set of points of
the chart target lying over the base set of the trivialization of chart `i`, which contains the
chart image. -/
theorem contDiffOn_chartZeroOrder_of_univ (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F n D univ) (i : Fin A.n) :
    ContDiffOn ℝ n (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) := by
  simpa only [inter_univ] using A.contDiffOn_chartZeroOrder hD hDs isOpen_univ i

/-- The zeroth-order term in chart `i` of a real Cauchy–Riemann operator which is `C^n` on `M` is
`C^n` on the chart image. -/
theorem contDiffOn_chartZeroOrder_image (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F n D univ) (i : Fin A.n) :
    ContDiffOn ℝ n (A.chartZeroOrder D i) (A.image i) :=
  (A.contDiffOn_chartZeroOrder_of_univ hD hDs i).mono
    (A.image_subset_target_inter_preimage_baseSet i)

/-- **Boundedness of the zeroth-order term.** The zeroth-order term in chart `i` of a real
Cauchy–Riemann operator which is `C^n` on `M` is bounded on the closure of the image of chart `i`,
a compact subset of the open set where it is continuous. -/
theorem exists_norm_chartZeroOrder_apply_le (hD : IsRealCauchyRiemannOperator F j D)
    (hDs : ContMDiffCovariantDerivativeOn F n D univ) (i : Fin A.n) :
    ∃ C, ∀ z ∈ closure (A.image i : Set E), ∀ v, ‖A.chartZeroOrder D i z v‖ ≤ C * ‖v‖ :=
  A.exists_norm_chartZeroOrder_apply_le_of_continuousOn
    (A.contDiffOn_chartZeroOrder_of_univ hD hDs i).continuousOn

end Smooth

section ZeroOneForm

open SmoothAlmostComplexStructure

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  (A : FiniteBundleAtlas E M F V)

/-- On the image of a chart, a one-form is read as a complex antilinear map exactly when it is a
`(0,1)`-form at the corresponding point. -/
theorem isZeroOneForm_iff_coord_tangentHom (i : Fin A.n)
    (θ : ∀ x, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) {y : E} (hy : y ∈ A.image i) :
    (ofComplexManifold E M).IsZeroOneForm (θ ((A.chart i).symm y)) ↔
      ∀ v, A.tangentHom.coord i θ y (Complex.I • v) =
        -(Complex.I • A.tangentHom.coord i θ y v) := by
  rw [coord_tangentHom]
  exact isZeroOneForm_iff_inCoordinates
    (inTangentCoordinates_ofComplexManifold (A.dom_subset_chart_source i (A.symm_mem_dom hy)))
    (A.dom_subset_baseSet i (A.symm_mem_dom hy))

end ZeroOneForm

section Complex

open SmoothAlmostComplexStructure

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}

/-- **The chart formula.** In chart `i`, a real Cauchy–Riemann operator on a complex manifold
reads as `∂bar` of the reading of the section plus the zeroth-order term `chartZeroOrder`. -/
theorem coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D) {i : Fin A.n} {z : E}
    (hz : z ∈ A.image i) {s : Π x, V x}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun x ↦ TotalSpace.mk' F x (s x)) ((A.chart i).symm z)) :
    A.tangentHom.coord i (D s) z = complexAntilinearPartL (fderiv ℝ (A.coord i s) z) +
      A.chartZeroOrder D i z (A.coord i s z) := by
  have hxd : (A.chart i).symm z ∈ A.dom i := A.symm_mem_dom hz
  have hx : (A.chart i).symm z ∈ (A.triv i).baseSet := A.dom_subset_baseSet i hxd
  rw [coord_tangentHom, hD.eq_frameCauchyRiemannOperator_add_sum (finBasis ℝ F) hx hs,
    ← A.inCoordinates_frameCovariantDerivative (finBasis ℝ F) i hz hs,
    ← inCoordinates_zeroOnePart _
      (inTangentCoordinates_ofComplexManifold (A.dom_subset_chart_source i hxd)),
    ← Manifold.frameCauchyRiemannOperator_apply]
  ext v
  simp only [ContinuousLinearMap.inCoordinates, chartZeroOrder_apply, coord_tangentHom,
    ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    map_add, map_sum, map_smul, add_right_inj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(A.triv i).localFrameCoeff_eq_coeff hx, Basis.coord_apply, coord_def]

/-- **Regularity of the reading of `D s`.** Let `D` be a real Cauchy–Riemann operator of class `C^n`
and `k ≤ n`. For a `C^(k+1)` section `s`, the reading of `D s` in chart `i` is `C^k` on the image of
the chart: it is `∂bar u + Zᵢ u` for the `C^(k+1)` reading `u` of `s`. -/
theorem contDiffOn_coord_tangentHom [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {n : ℕ∞ω} [ENat.LEInfty n]
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D)
    (hDs : ContMDiffCovariantDerivativeOn F n D univ) {k : ℕ∞ω} (hk : k ≤ n) (i : Fin A.n)
    {s : Π x, V x}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (k + 1) fun x ↦ TotalSpace.mk' F x (s x)) :
    ContDiffOn ℝ k (A.tangentHom.coord i (D s)) (A.image i) := by
  have hk' : k + 1 ≤ ∞ := by
    simpa using add_le_add_left (hk.trans ENat.LEInfty.out) 1
  have : IsManifold 𝓘(ℝ, E) (k + 1) M := .of_le hk'
  have : ContMDiffVectorBundle (k + 1) F V 𝓘(ℝ, E) := .of_le hk'
  have hu := A.contDiffOn_coord_image hs i
  refine ContDiffOn.congr ((complexAntilinearPartL.contDiff.comp_contDiffOn
    (hu.fderiv_of_isOpen (A.image i).isOpen le_rfl)).add
      (((A.contDiffOn_chartZeroOrder_image hD hDs i).of_le hk).clm_apply (hu.of_le le_self_add)))
    fun z hz ↦ ?_
  exact A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz
    ((hs _).mdifferentiableAt (by simp))

/-- On the image of chart `i`, the zeroth-order term of chart `i` applied to `v` is the reading of
the operator on the section reading as the constant `v` in the trivialization of chart `i`. In
particular it does not depend on the basis of `F` used to define it. -/
theorem chartZeroOrder_apply_eq_coord_tangentHom
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D) {i : Fin A.n} {z : E}
    (hz : z ∈ A.image i) (v : F) :
    A.chartZeroOrder D i z v = A.tangentHom.coord i (D fun x ↦ (A.triv i).symm x v) z :=
  A.chartZeroOrder_apply_eq_coord_tangentHom_of_coord_tangentHom_eq complexAntilinearPartL hz
    (fun _ hs ↦ A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz hs) v

/-- **A real Cauchy–Riemann operator on a constant section.** On the section with constant fibre
coordinate `c` in the trivialization of chart `i`, the fibre coordinate of `D` in the direction `η`
is `Zᵢ c (dz η)`, for the zeroth-order term `Zᵢ` and the coordinate `z` of chart `i`. -/
theorem triv_apply_symm_eq_chartZeroOrder
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D) {i : Fin A.n} {y : M}
    (hy : y ∈ A.dom i) (c : F) (η : TangentSpace 𝓘(ℝ, E) y) :
    (A.triv i ⟨y, D (fun y ↦ (A.triv i).symm y c) y η⟩).2 =
      A.chartZeroOrder D i (A.chart i y) c (mvfderiv 𝓘(ℝ, E) (A.chart i) y η) := by
  have hz : A.chart i y ∈ A.image i := A.mem_image.2 ⟨y, hy, rfl⟩
  have hs := A.dom_subset_chart_source i hy
  classical
  let v : ∀ x, TangentSpace 𝓘(ℝ, E) x := Function.update 0 y η
  have hv : v y = η := Function.update_self ..
  have h := A.coord_tangentHom_apply i (D fun y ↦ (A.triv i).symm y c) v hz
  rw [← A.chartZeroOrder_apply_eq_coord_tangentHom hD hz, A.coord_chart _ hy, hv] at h
  rw [← h]
  congr 1
  -- Both sides are the reading of `η` in the tangent trivialization at the centre of the chart.
  have hb : y ∈ (A.tangent.triv i).baseSet := A.tangent.dom_subset_baseSet i hy
  have hη := mvfderiv_comp_chartAt_apply (g := id) hs differentiableAt_id η
  simp only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] at hη
  have hvη := A.tangent.coord_chart v (x := y) hy
  rw [hv, ← (A.tangent.triv i).continuousLinearMapAt_apply_of_mem ℝ hb η] at hvη
  -- The charts and trivializations of `A.tangent` are by definition those at the centres of `A`.
  exact hvη.trans hη.symm

omit [∀ x, ContinuousSMul ℂ (V x)] in
/-- **The zeroth-order term is a `(0,1)`-form.** On the image of chart `i`, the zeroth-order term
of a real Cauchy–Riemann operator takes values in complex antilinear maps. -/
theorem chartZeroOrder_apply_I_smul (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D)
    {i : Fin A.n} {z : E} (hz : z ∈ A.image i) (u : F) (v : E) :
    A.chartZeroOrder D i z u (Complex.I • v) = -(Complex.I • A.chartZeroOrder D i z u v) := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  rw [A.chartZeroOrder_apply_eq_coord_tangentHom hD hz]
  exact (A.isZeroOneForm_iff_coord_tangentHom i _ hz).1 (hD.isZeroOneForm _ _) v

/-- **The zeroth-order term of a complex-linear operator is complex linear.** On the image of
chart `i`, the zeroth-order term `Zᵢ` of a real Cauchy–Riemann operator commuting with
multiplication by `i` satisfies `Zᵢ (i • v) = i • Zᵢ v`. -/
theorem chartZeroOrder_I_smul (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D)
    (hDc : IsComplexLinearOperator F D) {i : Fin A.n} {z : E} (hz : z ∈ A.image i) (v : F) :
    A.chartZeroOrder D i z (Complex.I • v) = Complex.I • A.chartZeroOrder D i z v := by
  have hb := A.dom_subset_baseSet i (A.symm_mem_dom hz)
  -- Near the base point the section reading as `i • v` is `i` times the one reading as `v`.
  have hs : ∀ᶠ x in 𝓝 ((A.chart i).symm z),
      (Complex.I • fun x ↦ (A.triv i).symm x v) x = (A.triv i).symm x (Complex.I • v) := by
    filter_upwards [(A.triv i).open_baseSet.mem_nhds hb] with x hx
    rw [Pi.smul_apply, ← (A.triv i).symmₗ_apply (R := ℂ) hx,
      ← (A.triv i).symmₗ_apply (R := ℂ) hx, map_smul]
  have hD' := hDc.complex_I_smul (σ := fun x ↦ (A.triv i).symm x v) (x := (A.chart i).symm z)
    (Manifold.mdifferentiableAt_symm_of_mem_baseSet v hb)
  rw [hD.apply_eq_of_eventuallyEq (Manifold.mdifferentiableAt_symm_of_mem_baseSet _ hb) hs] at hD'
  rw [A.chartZeroOrder_apply_eq_coord_tangentHom hD hz,
    A.chartZeroOrder_apply_eq_coord_tangentHom hD hz, coord_tangentHom, coord_tangentHom, hD',
    ContinuousLinearMap.inCoordinates_smul]

/-- **Change of chart.** On the overlap of charts `i` and `i'`, let `g` be the coordinate change of
`V` from the trivialization of chart `i` to that of chart `i'`, read in chart `i'`, and let `τ` be
the chart transition. The zeroth-order terms of the two charts are related by
`∂bar (g v) + Z' (g v) = g ∘ Z v ∘ dτ`. -/
theorem complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D) {i i' : Fin A.n} {z : E}
    (hz : z ∈ A.overlap i i') (v : F) :
    complexAntilinearPartL (fderiv ℝ
        (fun y ↦ (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) v) z) +
      A.chartZeroOrder D i' z ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) v) =
    ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) : F →L[ℝ] F).comp
      ((A.chartZeroOrder D i (A.transition i i' z) v).comp (fderiv ℝ (A.transition i i') z)) :=
  A.map_fderiv_coordChangeL_add_chartZeroOrder complexAntilinearPartL
    (fun _ hz _ ↦ A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz)
    (fun _ hz _ ↦ A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz) hz v

/-- **A section in the kernel solves a Cauchy–Riemann inequality in each chart.** Let `D` be a real
Cauchy–Riemann operator of class `C^n` on a complex vector bundle `V` over a complex manifold. In
chart `i` of a finite bundle atlas, the reading `sᵢ` of a `C¹` section `s` with `D s = 0`
satisfies `‖\bar∂ sᵢ‖ ≤ C ‖sᵢ‖` on the chart image, where `\bar∂ sᵢ` is the complex antilinear
part of the derivative and `C ≥ 0` bounds the zeroth-order term of `D` in that chart: there
`\bar∂ sᵢ = -Zᵢ sᵢ` by the chart formula. -/
theorem exists_norm_complexAntilinearPartL_fderiv_coord_le [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {n : ℕ∞ω} [ENat.LEInfty n]
    (hD : IsRealCauchyRiemannOperator F (ofComplexManifold E M) D)
    (hDs : ContMDiffCovariantDerivativeOn F n D univ) (i : Fin A.n) {s : Π x, V x}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 1 fun x ↦ TotalSpace.mk' F x (s x))
    (hs0 : D s = 0) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ A.image i,
      ‖complexAntilinearPartL (fderiv ℝ (A.coord i s) y)‖ ≤ C * ‖A.coord i s y‖ := by
  obtain ⟨C, hC⟩ := A.exists_norm_chartZeroOrder_apply_le hD hDs i
  refine ⟨max C 0, le_max_right _ _, fun y hy ↦ ?_⟩
  have h := A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hy
    ((hs _).mdifferentiableAt one_ne_zero)
  -- The reading of the one-form `D s = 0` is zero.
  rw [hs0, A.tangentHom.coord_eq_zero (s := 0) (i := i) (by rwa [image_tangentHom]) rfl] at h
  rw [eq_neg_of_add_eq_zero_left h.symm, norm_neg]
  exact (hC y (subset_closure hy) _).trans (by gcongr; exact le_max_left _ _)

end Complex

end FiniteBundleAtlas

end TauCeti
