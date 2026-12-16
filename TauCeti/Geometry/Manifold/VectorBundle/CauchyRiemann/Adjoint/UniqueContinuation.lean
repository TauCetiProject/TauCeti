/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Adjoint
import TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation.VariableStructure
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.DiscreteSubset
import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Unique continuation for the formal adjoint of a real Cauchy–Riemann operator

Let `M` be a complex curve without boundary, `V → M` a complex vector bundle with
finite-dimensional model fibre `F`, smooth as a real vector bundle, with a finite bundle atlas `A`
(so `M` is compact and Hausdorff), a conformal metric on `TM` and a continuous real metric on `V`.
For a `C^n` real Cauchy–Riemann operator `D` on `V`, let `D*` be the operator built from `D`
and a smooth connection (`TauCeti.IsRealCauchyRiemannOperator.formalAdjoint`). The type of `η`
uses the complex structure of the atlas. The operator `D` may use any smooth almost complex
structure on the base, since this choice affects only the zeroth-order term of `D*`.
When `D` uses the structure of the atlas and is smooth, the smooth `(0,1)`-forms `η` with `D* η = 0`
for a smooth Hermitian metric and a metric connection
(`TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjoint`) represent the cokernel of `D`.
The following unique continuation results hold for all `C¹` solutions with any smooth connection
and a continuous fibre metric, even when `n = 0`.

* on a connected `M`, such an `η` vanishing on a nonempty open set vanishes identically
  (`TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_eqOn_zero_of_formalAdjoint_eq_zero`), and so does
  one whose reading in a chart of `A` vanishes to infinite order at a point
  (`TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_forall_isBigO_of_formalAdjoint_eq_zero`);
* near every point, such an `η` vanishes identically or has no other zero
  (`TauCeti.IsRealCauchyRiemannOperator.`
  `eventually_eq_zero_or_eventually_ne_zero_of_formalAdjoint_eq_zero`),
  so on a connected `M` a nonzero `η` has finitely many zeros
  (`TauCeti.IsRealCauchyRiemannOperator.finite_setOf_eq_zero_of_formalAdjoint_eq_zero`).

These are the two inputs from the cokernel side in McDuff–Salamon's proof of Riemann–Roch and of
the vanishing theorem on a line bundle (Theorem C.1.10): exactness of the sequence comparing the
cokernels before and after twisting at a point uses unique continuation for `D*`, and the zero
count of a nonzero element of `ker D*` needs its zeros to be finite in number.

**The equation in a chart.** In chart `i`, a `(0,1)`-form `η` is determined by the field
`r = ηᵢ(·)(1)` of its values at `1`, and `D*` reads
`(D* η)ᵢ = Kᵢ r - λᵢ⁻¹ (∂ₛ r - i ∂ₜ r)`, with `λᵢ > 0` the conformal factor of the metric and `Kᵢ`
a continuous zeroth-order term (`TauCeti.FiniteBundleAtlas.coord_formalAdjoint_eq`). So `D* η = 0`
reads

`∂ₛ r - i ∂ₜ r = λᵢ Kᵢ r`

(`TauCeti.FiniteBundleAtlas.fderiv_coord_apply_one_sub_I_smul_eq_of_formalAdjoint_eq_zero`). This is
a linear Cauchy–Riemann equation `∂ₛ r + J ∂ₜ r + C r = 0` for the constant complex structure
`J = -i` on `F`, so the Carleman similarity principle applies to `r` exactly as it applies to the
readings of sections in the kernel of `D`, for the complex structure `i`
(`TauCeti.eqOn_zero_of_contDiffOn_of_eqOn_zero_of_complexStructure`,
`TauCeti.eqOn_zero_of_contDiffOn_of_forall_isBigO_of_complexStructure`,
`TauCeti.eventually_eq_zero_or_eventually_ne_zero_of_contDiffOn_of_complexStructure`). Since a
`(0,1)`-form is complex antilinear, `η` vanishes at a point exactly when `r` vanishes there
(`TauCeti.FiniteBundleAtlas.coord_tangentHom_apply_one_eq_zero_iff`). In terms of the
complex-linear Wirtinger derivative `∂r`, the equation is the Cauchy–Riemann inequality
`‖∂r‖ ≤ (λᵢ ‖Kᵢ‖ / 2) ‖r‖` (`TauCeti.FiniteBundleAtlas.`
`norm_complexLinearPartL_fderiv_coord_apply_one_le_of_formalAdjoint_eq_zero`), the input of the
zero count for sections solving it
(`TauCeti.Topology.VectorBundle.Orientation.SectionIndex.AntiCauchyRiemann`).

## Main results

* `TauCeti.FiniteBundleAtlas.fderiv_coord_apply_one_sub_I_smul_eq_of_formalAdjoint_eq_zero`: the
  equation `∂ₛ r - i ∂ₜ r = λᵢ Kᵢ r` in a chart.
* `TauCeti.FiniteBundleAtlas.`
  `norm_complexLinearPartL_fderiv_coord_apply_one_le_of_formalAdjoint_eq_zero`: the equation as the
  inequality `‖∂r‖ ≤ (λᵢ ‖Kᵢ‖ / 2) ‖r‖`.
* `TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_eqOn_zero_of_formalAdjoint_eq_zero`: unique
  continuation from a nonempty open set.
* `TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_forall_isBigO_of_formalAdjoint_eq_zero`: unique
  continuation from a zero of infinite order in a chart.
* `TauCeti.IsRealCauchyRiemannOperator.`
  `eventually_eq_zero_or_eventually_ne_zero_of_formalAdjoint_eq_zero`
  and `TauCeti.IsRealCauchyRiemannOperator.finite_setOf_eq_zero_of_formalAdjoint_eq_zero`: isolated
  zeros, and finitely many of them on a connected surface.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Theorem 2.3.5 (the similarity principle), Appendix C.1 (the
  formal adjoint as an operator of `∂`-type) and Theorem C.1.10.
-/

public section

noncomputable section

open Bundle Filter Metric Module Set
open ContinuousLinearMap (antilinearOfOneL)
open scoped Manifold ContDiff Topology RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealAdjointUniqueContinuation : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [RiemannianBundle V] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  [∀ x, ContinuousSMul ℂ (V x)]
  (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) M} (hD : IsRealCauchyRiemannOperator F j D)
  (cov : _root_.CovariantDerivative 𝓘(ℝ, ℂ) F V)
  (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, ℂ) x),
    ⟪ofComplexManifold ℂ M x u, ofComplexManifold ℂ M x v⟫ = ⟪u, v⟫)
  {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}

/-! ### The equation in a chart -/

/-- **The adjoint equation in a chart.** For an orthogonal almost complex structure and a locally
antilinear form `η` with `D* η = 0` at the point, the reading `r z = ηᵢ(z)(1)` satisfies the
following identity wherever it is differentiable over the trivialization of one-forms,

`∂ₛ r(y) - i ∂ₜ r(y) = λᵢ(y) Kᵢ(y) (r y)`,

where `λᵢ` is the conformal factor of the metric (`TauCeti.FiniteBundleAtlas.chartConformalFactor`)
and `Kᵢ` the zeroth-order term of `D*` in chart `i`
(`TauCeti.FiniteBundleAtlas.chartZeroOneZeroOrder`). -/
theorem FiniteBundleAtlas.fderiv_coord_apply_one_sub_I_smul_eq_of_formalAdjoint_eq_zero
    (i : Fin A.n) {y : ℂ}
    (hy : y ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet)
    (hJ : ∀ u v : TangentSpace 𝓘(ℝ, ℂ) ((A.chart i).symm y),
      ⟪ofComplexManifold ℂ M _ u, ofComplexManifold ℂ M _ v⟫ = ⟪u, v⟫)
    (hη01 : ∀ᶠ x in 𝓝 ((A.chart i).symm y), (ofComplexManifold ℂ M).IsZeroOneForm (η x))
    (hη0 : hD.formalAdjoint cov η ((A.chart i).symm y) = 0)
    (hr : DifferentiableAt ℝ (fun z ↦ A.tangentHom.coord i η z 1) y) :
    fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) y 1 -
        Complex.I • fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) y Complex.I =
      A.chartConformalFactor i y •
        A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y (A.tangentHom.coord i η y 1) := by
  have h := A.coord_formalAdjoint_eq i hD cov hy hJ hη01 hr
  have hx := (A.mem_tangentHom_triv_baseSet_iff.1 hy.2).2
  rw [A.coord_eq_continuousLinearMapAt (i := i) hx, hη0, map_zero, eq_comm, sub_eq_zero] at h
  rw [h, smul_inv_smul₀ (A.chartConformalFactor_pos i hy.1).ne']

/-- **The adjoint equation as a Cauchy–Riemann inequality for `∂`.** For an orthogonal almost
complex structure and a locally antilinear form `η` with `D* η = 0` at the point, the reading
`r z = ηᵢ(z)(1)` satisfies the following estimate over the trivialization of one-forms
(the derivative defaults to zero at points of nondifferentiability),

`‖∂r(y)‖ ≤ (λᵢ(y) ‖Kᵢ(y)‖ / 2) ‖r y‖`,

where `∂r(y)` is the complex-linear part of the real derivative of `r`, `λᵢ` the conformal factor
and `Kᵢ` the zeroth-order term of `D*` in chart `i`. So `r` solves a Cauchy–Riemann inequality for
the complex-linear Wirtinger derivative `∂`, where the readings of the kernel of `D` solve one for
`\bar∂` (`TauCeti.FiniteBundleAtlas.exists_norm_complexAntilinearPartL_fderiv_coord_le`). -/
theorem FiniteBundleAtlas.norm_complexLinearPartL_fderiv_coord_apply_one_le_of_formalAdjoint_eq_zero
    (i : Fin A.n) {y : ℂ}
    (hy : y ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet)
    (hJ : ∀ u v : TangentSpace 𝓘(ℝ, ℂ) ((A.chart i).symm y),
      ⟪ofComplexManifold ℂ M _ u, ofComplexManifold ℂ M _ v⟫ = ⟪u, v⟫)
    (hη01 : ∀ᶠ x in 𝓝 ((A.chart i).symm y), (ofComplexManifold ℂ M).IsZeroOneForm (η x))
    (hη0 : hD.formalAdjoint cov η ((A.chart i).symm y) = 0) :
    ‖ContinuousLinearMap.complexLinearPartL (fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) y)‖ ≤
      A.chartConformalFactor i y * ‖A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y‖ / 2 *
        ‖A.tangentHom.coord i η y 1‖ := by
  have hlam : 0 < A.chartConformalFactor i y :=
    A.chartConformalFactor_pos i hy.1
  by_cases hr : DifferentiableAt ℝ (fun z ↦ A.tangentHom.coord i η z 1) y
  case neg =>
    rw [fderiv_zero_of_not_differentiableAt hr, map_zero, norm_zero]
    positivity
  set L := ContinuousLinearMap.complexLinearPartL
    (fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) y)
  have h1 : L 1 = (2⁻¹ : ℝ) • A.chartConformalFactor i y •
      A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y (A.tangentHom.coord i η y 1) := by
    simp only [L, ContinuousLinearMap.complexLinearPartL_apply,
      ContinuousLinearMap.complexLinearPart_apply, smul_eq_mul, mul_one]
    rw [A.fderiv_coord_apply_one_sub_I_smul_eq_of_formalAdjoint_eq_zero hD cov i hy hJ hη01 hη0 hr]
  rw [L.opNorm_eq_norm_apply_of_finrank_eq_one (finrank_self ℂ) (norm_one (α := ℂ)), h1,
    norm_smul, norm_smul, Real.norm_of_nonneg hlam.le, norm_inv, Real.norm_two]
  calc 2⁻¹ * (A.chartConformalFactor i y *
          ‖A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y (A.tangentHom.coord i η y 1)‖)
      ≤ 2⁻¹ * (A.chartConformalFactor i y *
          (‖A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y‖ *
            ‖A.tangentHom.coord i η y 1‖)) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

/-! ### The Carleman equation of a reading -/

/-- The coefficient `-λᵢ Kᵢ` of the equation `∂ₛ r - i ∂ₜ r - λᵢ Kᵢ r = 0` in chart `i`. -/
private def coeff (i : Fin A.n) (z : ℂ) : F →L[ℝ] F :=
  -(A.chartConformalFactor i z • A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) z)

private theorem coeff_apply (i : Fin A.n) (z : ℂ) (v : F) :
    coeff A hD cov i z v =
      -(A.chartConformalFactor i z • A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) z v) :=
  rfl

variable {n : ℕ∞ω} [ENat.LEInfty n] [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 0 F V]
  [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (hDs : ContMDiffCovariantDerivativeOn F n D univ)
  (hηs : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] F)) 1
    (fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] F) (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (η x)))
  (hη01 : ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (η x))
  (hη0 : ∀ x, hD.formalAdjoint cov η x = 0)

include hJ hDs hηs hη01 hη0

/-- **The Carleman equation in a chart.** On the overlap of the
chart target and the inverse image of the base set of the one-form trivialization, the
reading `r z = ηᵢ(z)(1)` of a `C¹` `(0,1)`-form `η` with `D* η = 0` is `C¹`
and solves `∂ₛ r + J ∂ₜ r + C r = 0` for the constant complex structure `J = -i` on `F` and the
continuous coefficient `C = -λᵢ Kᵢ`, which is measurable and locally bounded. -/
private theorem coord_equation (i : Fin A.n) :
    let U := (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet
    IsOpen U ∧ ContDiffOn ℝ 1 (fun z ↦ A.tangentHom.coord i η z 1) U ∧
      MeasureTheory.AEStronglyMeasurable (coeff A hD cov i)
        (MeasureTheory.volume.restrict U) ∧
      (∀ z ∈ U, ∃ K, ∀ᶠ w in 𝓝 z, ‖coeff A hD cov i w‖ ≤ K) ∧
      ∀ z ∈ U, fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) z 1 +
        (-ContinuousLinearMap.lsmul ℝ ℂ Complex.I : F →L[ℝ] F)
          (fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) z Complex.I) +
        coeff A hD cov i z (A.tangentHom.coord i η z 1) = 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  intro U
  have hU : IsOpen U :=
    (A.chart i).isOpen_inter_preimage_symm (A.tangentHom.triv i).open_baseSet
  have hr : ContDiffOn ℝ 1 (fun z ↦ A.tangentHom.coord i η z 1) U :=
    (A.tangentHom.contDiffOn_coord hηs i).clm_apply contDiffOn_const
  have hK := A.contDiffOn_chartZeroOneZeroOrder (n := 0) i hD cov isOpen_univ hDs bot_le
  rw [inter_univ] at hK
  have hC : ContinuousOn (coeff A hD cov i) U :=
    ((A.contDiffOn_chartConformalFactor (n := ∞) i).continuousOn.mono inter_subset_left).smul
      hK.continuousOn |>.neg
  refine ⟨hU, hr, hC.aestronglyMeasurable hU.measurableSet, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · exact (hC.continuousAt (hU.mem_nhds hw)).norm.tendsto.isBoundedUnder_le
  · have h := A.fderiv_coord_apply_one_sub_I_smul_eq_of_formalAdjoint_eq_zero hD cov i hw (hJ _)
      (Eventually.of_forall hη01) (hη0 _)
      ((hr.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hw))
    rw [_root_.neg_apply, ContinuousLinearMap.lsmul_apply, coeff_apply, ← h]
    abel

namespace IsRealCauchyRiemannOperator

/-! ### Isolated zeros -/

section

variable [T2Space M]

/-- **The zeros of a solution of the formal adjoint are isolated.** On a compact complex
curve, with a conformal metric and a smooth connection, a `C¹` `(0,1)`-form `η` with `D* η = 0`
either vanishes on a neighbourhood of a point, or has no zero on a punctured neighbourhood of
it. -/
theorem eventually_eq_zero_or_eventually_ne_zero_of_formalAdjoint_eq_zero
    [CompactSpace M] (x : M) :
    (∀ᶠ y in 𝓝 x, η y = 0) ∨ ∀ᶠ y in 𝓝[≠] x, η y ≠ 0 := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := F) (V := V)
  obtain ⟨i, hxi⟩ := A.exists_mem_dom x
  have hyi := A.image_subset_target_inter_preimage_baseSet_tangentHom i
    (A.mem_image.2 ⟨x, hxi, rfl⟩)
  obtain ⟨hU, hu, hCm, hCb, heq⟩ := coord_equation A hD cov hJ hDs hηs hη01 hη0 i
  -- On `F →L[ℝ] F`, `∘L` is `*` and `-id` is `-1`, so `(-i)² = i² = -1` closes `J ∘L J = -id`.
  have hdich := eventually_eq_zero_or_eventually_ne_zero_of_contDiffOn_of_complexStructure
    hU contDiffOn_const
    (fun _ _ ↦ (neg_mul_neg _ _).trans ContinuousLinearMap.lsmul_I_mul_lsmul_I) hu hCm hCb heq hyi
  -- Transfer both alternatives for the reading at `A.chart i x` back to `η` near `x`.
  have hxs := A.dom_subset_chart_source i hxi
  have hN : A.dom i ∈ 𝓝 x := (A.isOpen_dom i).mem_nhds hxi
  refine hdich.imp (fun h ↦ ?_) fun h ↦ ?_
  · filter_upwards [((A.chart i).continuousAt hxs).eventually h, hN] with x' hx' hx'N
    exact (A.coord_tangentHom_apply_one_eq_zero_iff i (hη01 x')
      (A.tangentHom.dom_subset_baseSet i hx'N)).1 hx'
  · filter_upwards [((A.chart i).tendsto_nhdsNE hxs).eventually h, nhdsWithin_le_nhds hN]
      with x' hx' hx'N
    exact fun h ↦ hx' ((A.coord_tangentHom_apply_one_eq_zero_iff i (hη01 x')
      (A.tangentHom.dom_subset_baseSet i hx'N)).2 h)

/-- **A nonzero solution of the formal adjoint has finitely many zeros.** On a compact
connected complex curve, with a conformal metric and a smooth connection, a `C¹` `(0,1)`-form
`η` with `D* η = 0` which is not identically zero vanishes at only finitely many points. -/
theorem finite_setOf_eq_zero_of_formalAdjoint_eq_zero [CompactSpace M]
    [ConnectedSpace M] (hne : ∃ x, η x ≠ 0) :
    {x | η x = 0}.Finite :=
  finite_setOf_eq_zero_of_forall_eventually
    (hD.eventually_eq_zero_or_eventually_ne_zero_of_formalAdjoint_eq_zero cov hJ hDs hηs hη01 hη0)
    hne

/-! ### Unique continuation -/

/-- **Unique continuation for the formal adjoint equation.** On a compact connected complex
curve, with a conformal metric and a smooth connection, a `C¹` `(0,1)`-form `η` with `D* η = 0`
that vanishes on a nonempty open set vanishes identically. -/
theorem eq_zero_of_eqOn_zero_of_formalAdjoint_eq_zero
    [CompactSpace M] [ConnectedSpace M] {U : Set M}
    (hU : IsOpen U) (hUne : U.Nonempty) (hηU : ∀ x ∈ U, η x = 0) : η = 0 := by
  obtain ⟨x₀, hx₀⟩ := hUne
  exact eq_zero_of_eventually_eq_zero_of_forall_eventually
    (hD.eventually_eq_zero_or_eventually_ne_zero_of_formalAdjoint_eq_zero cov hJ hDs hηs hη01 hη0)
    (eventually_of_mem (hU.mem_nhds hx₀) hηU)

end

/-- **Unique continuation from a zero of infinite order.** On a connected complex curve with
a conformal metric, let `A` be a finite bundle atlas and `η` a `C¹` `(0,1)`-form with
`D* η = 0`. If its reading at `1` vanishes to infinite order at a chart point over the base set
of the one-form trivialization, then `η` vanishes identically. -/
theorem eq_zero_of_forall_isBigO_of_formalAdjoint_eq_zero
    [ConnectedSpace M] {i : Fin A.n} {x₀ : M}
    (hx₀ : x₀ ∈ (A.tangentHom.triv i).baseSet)
    (h₀ : ∀ n : ℕ, (fun z ↦ A.tangentHom.coord i η z 1) =O[𝓝 (A.chart i x₀)]
      fun z ↦ (z - A.chart i x₀) ^ n) :
    η = 0 := by
  have hx := (A.mem_tangentHom_triv_baseSet_iff.1 hx₀).1
  obtain ⟨hU, hu, hCm, hCb, heq⟩ := coord_equation A hD cov hJ hDs hηs hη01 hη0 i
  obtain ⟨ρ, hρ, hρi⟩ := isOpen_iff.1 hU (A.chart i x₀)
    ⟨(A.chart i).map_source hx, by rwa [mem_preimage, (A.chart i).left_inv hx]⟩
  have hzero := eqOn_zero_of_contDiffOn_of_forall_isBigO_of_complexStructure isOpen_ball
    isPreconnected_ball contDiffOn_const
    (fun _ _ ↦ (neg_mul_neg _ _).trans ContinuousLinearMap.lsmul_I_mul_lsmul_I)
    (hu.mono hρi) (hCm.mono_set hρi) (fun z hz ↦ hCb z (hρi hz)) (fun z hz ↦ heq z (hρi hz))
    (mem_ball_self hρ) h₀
  have := A.t2Space
  have := A.compactSpace
  refine hD.eq_zero_of_eqOn_zero_of_formalAdjoint_eq_zero cov hJ hDs hηs hη01 hη0
    ((A.tangentHom.triv i).open_baseSet.inter ((A.chart i).isOpen_inter_preimage isOpen_ball))
    ⟨x₀, hx₀, hx, mem_ball_self hρ⟩ fun x ⟨hx', _, hxb⟩ ↦
      (A.coord_tangentHom_apply_one_eq_zero_iff i (hη01 x) hx').1 (hzero hxb)

end IsRealCauchyRiemannOperator

end TauCeti
