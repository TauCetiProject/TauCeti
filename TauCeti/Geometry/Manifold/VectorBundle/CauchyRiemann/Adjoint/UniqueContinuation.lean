/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Adjoint
import TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation.VariableStructure
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.Topology.DiscreteSubset
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Unique continuation for the formal adjoint of a real Cauchy–Riemann operator

Let `M` be a complex curve without boundary, `V → M` a complex vector bundle with
finite-dimensional model fibre `F`, smooth as a real vector bundle, with a finite bundle atlas `A`
(so `M` is compact), smooth metrics on `TM` and `V` for which `i` is orthogonal, and `D` a smooth
real Cauchy–Riemann operator on `V` with formal adjoint `D*`
(`TauCeti.IsRealCauchyRiemannOperator.formalAdjoint`, built from a smooth connection). For a metric
connection, the smooth `(0,1)`-forms `η` with `D* η = 0`
(`TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjoint`) are the cokernel of `D`. This file
proves for them, for any smooth connection, the unique continuation that the kernel of `D` has
(`TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_eqOn_zero`):

* on a connected `M`, such an `η` vanishing on a nonempty open set vanishes identically
  (`TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_eqOn_zero_of_mem_kerFormalAdjoint`), and so does
  one whose reading in a chart of `A` vanishes to infinite order at a point
  (`TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_forall_isBigO_of_mem_kerFormalAdjoint`);
* near every point, such an `η` vanishes identically or has no other zero
  (`TauCeti.IsRealCauchyRiemannOperator.`
  `eventually_eq_zero_or_eventually_ne_zero_of_mem_kerFormalAdjoint`),
  so on a connected `M` a nonzero `η` has finitely many zeros
  (`TauCeti.IsRealCauchyRiemannOperator.finite_setOf_eq_zero_of_mem_kerFormalAdjoint`).

These are the two inputs from the cokernel side in McDuff–Salamon's proof of Riemann–Roch and of
the vanishing theorem on a line bundle (Theorem C.1.10): exactness of the sequence comparing the
cokernels before and after twisting at a point uses unique continuation for `D*`, and the zero
count of a nonzero element of `ker D*` needs its zeros to be finite in number.

**The equation in a chart.** In chart `i`, a `(0,1)`-form `η` is determined by the field
`r = ηᵢ(·)(1)` of its values at `1`, and `D*` reads
`(D* η)ᵢ = Kᵢ r - λᵢ⁻¹ (∂ₛ r - i ∂ₜ r)`, with `λᵢ > 0` the conformal factor of the metric and `Kᵢ`
a smooth zeroth-order term (`TauCeti.FiniteBundleAtlas.coord_formalAdjoint_eq`). So `D* η = 0`
reads

`∂ₛ r - i ∂ₜ r = λᵢ Kᵢ r`

(`TauCeti.FiniteBundleAtlas.fderiv_coord_apply_one_sub_I_smul_eq_of_mem_kerFormalAdjoint`). This is
a linear Cauchy–Riemann equation `∂ₛ r + J ∂ₜ r + C r = 0` for the constant complex structure
`J = -i` on `F`, so the Carleman similarity principle applies to `r` exactly as it applies to the
readings of sections in the kernel of `D`, for the complex structure `i`
(`TauCeti.eqOn_zero_of_contDiffOn_of_eqOn_zero_of_complexStructure`,
`TauCeti.eqOn_zero_of_contDiffOn_of_forall_isBigO_of_complexStructure`,
`TauCeti.setOf_ne_zero_mem_codiscreteWithin_of_contDiffOn_of_complexStructure`). Since a
`(0,1)`-form is complex antilinear, `η` vanishes at a point exactly when `r` vanishes there
(`TauCeti.FiniteBundleAtlas.coord_tangentHom_eq_antilinearOfOneL`).

## Main results

* `TauCeti.FiniteBundleAtlas.fderiv_coord_apply_one_sub_I_smul_eq_of_mem_kerFormalAdjoint`: the
  equation `∂ₛ r - i ∂ₜ r = λᵢ Kᵢ r` in a chart.
* `TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_eqOn_zero_of_mem_kerFormalAdjoint`: unique
  continuation from a nonempty open set.
* `TauCeti.IsRealCauchyRiemannOperator.eq_zero_of_forall_isBigO_of_mem_kerFormalAdjoint`: unique
  continuation from a zero of infinite order in a chart.
* `TauCeti.IsRealCauchyRiemannOperator.`
  `eventually_eq_zero_or_eventually_ne_zero_of_mem_kerFormalAdjoint`
  and `TauCeti.IsRealCauchyRiemannOperator.finite_setOf_eq_zero_of_mem_kerFormalAdjoint`: isolated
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

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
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
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ F V]
  [∀ x, ContinuousSMul ℂ (V x)]
  (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (cov : _root_.CovariantDerivative 𝓘(ℝ, ℂ) F V)
  (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, ℂ) x),
    ⟪ofComplexManifold ℂ M x u, ofComplexManifold ℂ M x v⟫ = ⟪u, v⟫)
  {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}

/-! ### The equation in a chart -/

omit [T2Space M] [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ F V] in
include hJ in
/-- **The adjoint equation in a chart.** For an orthogonal almost complex structure and a smooth
`(0,1)`-form `η` with `D* η = 0`, the field `r z = ηᵢ(z)(1)` of the values at `1` of the readings
of `η` in chart `i` satisfies, at every point `y` of the chart image,

`∂ₛ r(y) - i ∂ₜ r(y) = λᵢ(y) Kᵢ(y) (r y)`,

where `λᵢ` is the conformal factor of the metric (`TauCeti.FiniteBundleAtlas.chartConformalFactor`)
and `Kᵢ` the zeroth-order term of `D*` in chart `i`
(`TauCeti.FiniteBundleAtlas.chartZeroOneZeroOrder`). -/
theorem FiniteBundleAtlas.fderiv_coord_apply_one_sub_I_smul_eq_of_mem_kerFormalAdjoint
    (hη : η ∈ hD.kerFormalAdjoint cov) (i : Fin A.n) {y : ℂ} (hy : y ∈ A.image i) :
    fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) y 1 -
        Complex.I • fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) y Complex.I =
      A.chartConformalFactor i y •
        A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y (A.tangentHom.coord i η y 1) := by
  obtain ⟨hηs, hη01, hη0⟩ := (hD.mem_kerFormalAdjoint cov).1 hη
  have h := A.coord_formalAdjoint_eq i hD cov hJ hηs hη01 hy
  have h0 : hD.formalAdjoint cov η = 0 := funext hη0
  rw [h0, A.coord_zero i hy, eq_comm, sub_eq_zero] at h
  have hlam : A.chartConformalFactor i y ≠ 0 :=
    (A.chartConformalFactor_pos i (A.image_subset_target_inter_preimage_baseSet i hy).1).ne'
  rw [h, smul_inv_smul₀ hlam]

/-! ### The Carleman equation of a reading -/

/-- The coefficient `-λᵢ Kᵢ` of the equation `∂ₛ r - i ∂ₜ r - λᵢ Kᵢ r = 0` in chart `i`. -/
private def coeff (i : Fin A.n) (z : ℂ) : F →L[ℝ] F :=
  -(A.chartConformalFactor i z • A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) z)

include hJ in
/-- **The reading of a kernel element solves a Carleman equation.** On the image of chart `i`, the
field `r` of values at `1` of the readings of a smooth `(0,1)`-form `η` with `D* η = 0` is smooth
and solves `∂ₛ r + J ∂ₜ r + C r = 0` for the constant complex structure `J = -i` on `F` and the
continuous coefficient `C = -λᵢ Kᵢ`, which is measurable and locally bounded. -/
private theorem coord_equation [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
    (hV : ∀ x (u v : V x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)
    (hη : η ∈ hD.kerFormalAdjoint cov) (i : Fin A.n) :
    ContDiffOn ℝ 1 (fun z ↦ A.tangentHom.coord i η z 1) (A.image i) ∧
      MeasureTheory.AEStronglyMeasurable (coeff A hD cov i)
        (MeasureTheory.volume.restrict (A.image i)) ∧
      (∀ z ∈ A.image i, ∃ K, ∀ᶠ w in 𝓝 z, ‖coeff A hD cov i w‖ ≤ K) ∧
      ∀ z ∈ A.image i, fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) z 1 +
        (-ContinuousLinearMap.lsmul ℝ ℂ Complex.I : F →L[ℝ] F)
          (fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) z Complex.I) +
        coeff A hD cov i z (A.tangentHom.coord i η z 1) = 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  have hηs := ((hD.mem_kerFormalAdjoint cov).1 hη).1
  have hsub : (A.image i : Set ℂ) ⊆
      (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet := by
    simpa only [image_tangentHom, chart_tangentHom] using
      A.tangentHom.image_subset_target_inter_preimage_baseSet i
  have hr : ContDiffOn ℝ 1 (fun z ↦ A.tangentHom.coord i η z 1) (A.image i) :=
    (((A.tangentHom.contDiffOn_coord hηs i).clm_apply contDiffOn_const).mono hsub).of_le
      (by simp)
  have hC : ContinuousOn (coeff A hD cov i) (A.image i) :=
    ((A.contDiffOn_chartConformalFactor i).continuousOn.mono fun z hz ↦ (hsub hz).1).smul
      ((A.contDiffOn_chartZeroOneZeroOrder i hD cov hDs hJ hV).continuousOn.mono hsub) |>.neg
  refine ⟨hr, hC.aestronglyMeasurable (A.image i).isOpen.measurableSet, fun w hw ↦ ?_,
    fun w hw ↦ ?_⟩
  · exact ⟨‖coeff A hD cov i w‖ + 1, ((hC.continuousAt
      ((A.image i).isOpen.mem_nhds hw)).norm.eventually (Iic_mem_nhds (lt_add_one _)))⟩
  · have h := A.fderiv_coord_apply_one_sub_I_smul_eq_of_mem_kerFormalAdjoint hD cov hJ hη i hw
    have e₁ : (-ContinuousLinearMap.lsmul ℝ ℂ Complex.I : F →L[ℝ] F)
        (fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) w Complex.I) =
          -(Complex.I • fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) w Complex.I) := rfl
    have e₂ : coeff A hD cov i w (A.tangentHom.coord i η w 1) =
        -(A.chartConformalFactor i w •
          A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) w (A.tangentHom.coord i η w 1)) := rfl
    rw [e₁, e₂, ← h]
    abel

omit [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ F V] [∀ x, ContinuousSMul ℂ (V x)] [T2Space M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x]
  [FiniteDimensional ℝ F] [RiemannianBundle fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] in
/-- At a point of the domain of chart `i`, a `(0,1)`-form vanishes exactly when the value at `1`
of its reading in chart `i` does. -/
private theorem coord_apply_one_eq_zero_iff
    (hη01 : ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (η x))
    {i : Fin A.n} {x : M} (hx : x ∈ A.dom i) :
    A.tangentHom.coord i η (A.chart i x) 1 = 0 ↔ η x = 0 := by
  have hy : A.chart i x ∈ A.tangentHom.image i := by
    rw [image_tangentHom]
    exact A.mem_image.2 ⟨x, hx, rfl⟩
  have hxx : (A.chart i).symm (A.chart i x) = x :=
    (A.chart i).left_inv (A.dom_subset_chart_source i hx)
  have hiff := A.tangentHom.coord_eq_zero_iff (s := η) hy
  rw [chart_tangentHom, hxx] at hiff
  have hxe : (A.chart i).symm (A.chart i x) ∈ (A.tangentHom.triv i).baseSet := by
    rw [hxx]
    exact A.tangentHom.dom_subset_baseSet i hx
  have hθ : (ofComplexManifold ℂ M).IsZeroOneForm (η ((A.chart i).symm (A.chart i x))) := by
    rw [hxx]
    exact hη01 x
  refine ⟨fun h ↦ hiff.1 ?_, fun h ↦ by rw [hiff.2 h, zero_apply]⟩
  rw [A.coord_tangentHom_eq_antilinearOfOneL i hxe hθ, h, map_zero]

/-! ### Unique continuation -/

variable [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  (hV : ∀ x (u v : V x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)

omit [FiniteDimensional ℝ F] in
/-- The constant complex structure `-i` on `F` squares to `-1`. -/
private theorem neg_lsmul_I_comp_neg_lsmul_I :
    (-ContinuousLinearMap.lsmul ℝ ℂ Complex.I : F →L[ℝ] F) ∘L
        (-ContinuousLinearMap.lsmul ℝ ℂ Complex.I) = -ContinuousLinearMap.id ℝ F := by
  rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, _root_.neg_neg]
  exact ContinuousLinearMap.lsmul_I_mul_lsmul_I

include hD hJ hDs hV in
/-- If the reading of a kernel element in chart `i` vanishes near one point of a disc in the chart
image, then the kernel element vanishes at the points of `M` read in chart `i` inside the disc. -/
private theorem eqOn_zero_of_eventually_coord_eq_zero (hη : η ∈ hD.kerFormalAdjoint cov)
    {i : Fin A.n} {y : ℂ} {ρ : ℝ} (hρ : ball y ρ ⊆ A.image i) {z₀ : ℂ} (hz₀ : z₀ ∈ ball y ρ)
    (h₀ : ∀ᶠ z in 𝓝 z₀, A.tangentHom.coord i η z 1 = 0) :
    ∀ x ∈ A.dom i ∩ A.chart i ⁻¹' ball y ρ, η x = 0 := by
  obtain ⟨hu, hCm, hCb, heq⟩ := coord_equation A hD cov hJ hDs hV hη i
  obtain ⟨t, hts, hto, hzt⟩ := _root_.eventually_nhds_iff.1 h₀
  have hzero := eqOn_zero_of_contDiffOn_of_eqOn_zero_of_complexStructure
    isOpen_ball isPreconnected_ball contDiffOn_const
    (fun _ _ ↦ neg_lsmul_I_comp_neg_lsmul_I) (hu.mono hρ) (hCm.mono_set hρ)
    (fun z hz ↦ hCb z (hρ hz)) (fun z hz ↦ heq z (hρ hz))
    (hto.inter isOpen_ball) ⟨z₀, hzt, hz₀⟩ inter_subset_right fun z hz ↦ hts z hz.1
  exact fun x ⟨hx, hxb⟩ ↦ (coord_apply_one_eq_zero_iff A
    ((hD.mem_kerFormalAdjoint cov).1 hη).2.1 hx).1 (hzero hxb)

include hD hJ hDs hV in
/-- **Unique continuation for the kernel of the formal adjoint.** On a compact connected complex
curve, with compatible metrics and a smooth connection, a smooth `(0,1)`-form `η` with `D* η = 0`
that vanishes on a nonempty open set vanishes identically. -/
theorem IsRealCauchyRiemannOperator.eq_zero_of_eqOn_zero_of_mem_kerFormalAdjoint
    [CompactSpace M] [ConnectedSpace M] (hη : η ∈ hD.kerFormalAdjoint cov) {U : Set M}
    (hU : IsOpen U) (hUne : U.Nonempty) (hηU : ∀ x ∈ U, η x = 0) : η = 0 := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := F) (V := V)
  -- The set of points near which `η` vanishes is open, nonempty and closed.
  let Z : Set M := {x | ∀ᶠ y in 𝓝 x, η y = 0}
  have hZo : IsOpen Z := isOpen_setOfPred_eventually_nhds
  obtain ⟨x₀, hx₀⟩ := hUne
  have hZne : Z.Nonempty := ⟨x₀, eventually_of_mem (hU.mem_nhds hx₀) hηU⟩
  have hZc : IsClosed Z := isClosed_of_closure_subset fun x hx ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.1 (A.iUnion_dom ▸ mem_univ x)
    have hyi : A.chart i x ∈ A.image i := A.mem_image.2 ⟨x, hxi, rfl⟩
    obtain ⟨ρ, hρ, hρi⟩ := isOpen_iff.1 (A.image i).isOpen _ hyi
    -- An open neighbourhood of `x` read in chart `i` inside a disc of the chart image.
    let N : Set M := A.dom i ∩ A.chart i ⁻¹' ball (A.chart i x) ρ
    have hNo : IsOpen N := A.isOpen_dom_inter_preimage i isOpen_ball
    have hxN : x ∈ N := ⟨hxi, mem_ball_self hρ⟩
    obtain ⟨x', hx'N, hx'Z⟩ := mem_closure_iff.1 hx N hNo hxN
    -- The reading of `η` vanishes near the chart point of `x'`.
    have hz' : A.chart i x' ∈ A.image i := A.mem_image.2 ⟨x', hx'N.1, rfl⟩
    have hsymm : ContinuousAt (A.chart i).symm (A.chart i x') :=
      (A.continuousOn_chart_symm i).continuousAt ((A.image i).isOpen.mem_nhds hz')
    have hx' : (A.chart i).symm (A.chart i x') = x' :=
      (A.chart i).left_inv (A.dom_subset_chart_source i hx'N.1)
    have h₀ : ∀ᶠ z in 𝓝 (A.chart i x'), A.tangentHom.coord i η z 1 = 0 := by
      filter_upwards [hsymm.eventually (hx' ▸ hx'Z),
        (A.image i).isOpen.mem_nhds hz'] with z hz hzi
      have hc : A.tangentHom.coord i η z = 0 :=
        A.tangentHom.coord_eq_zero (i := i) (by rwa [image_tangentHom])
          (by rwa [chart_tangentHom])
      exact (congrArg (fun L : ℂ →L[ℝ] F ↦ L 1) hc).trans (zero_apply _)
    exact eventually_of_mem (hNo.mem_nhds hxN)
      (eqOn_zero_of_eventually_coord_eq_zero A hD cov hJ hDs hV hη hρi hx'N.2 h₀)
  have hZu : Z = univ := IsClopen.eq_univ ⟨hZc, hZo⟩ hZne
  funext x
  exact (hZu ▸ mem_univ x : x ∈ Z).self_of_nhds

include hD hJ hDs hV in
/-- **Unique continuation for the kernel of the formal adjoint from a zero of infinite order.** On
a connected complex curve with a finite bundle atlas `A` of `V`, with compatible metrics and a
smooth connection, a smooth `(0,1)`-form `η` with `D* η = 0`, the values at `1` of whose readings
in a chart of `A` vanish to infinite order at a point of the chart domain, vanishes identically. -/
theorem IsRealCauchyRiemannOperator.eq_zero_of_forall_isBigO_of_mem_kerFormalAdjoint
    [ConnectedSpace M] (hη : η ∈ hD.kerFormalAdjoint cov) {i : Fin A.n} {x₀ : M}
    (hx₀ : x₀ ∈ A.dom i)
    (h₀ : ∀ n : ℕ, (fun z ↦ A.tangentHom.coord i η z 1) =O[𝓝 (A.chart i x₀)]
      fun z ↦ (z - A.chart i x₀) ^ n) :
    η = 0 := by
  have hy : A.chart i x₀ ∈ A.image i := A.mem_image.2 ⟨x₀, hx₀, rfl⟩
  obtain ⟨ρ, hρ, hρi⟩ := isOpen_iff.1 (A.image i).isOpen _ hy
  obtain ⟨hu, hCm, hCb, heq⟩ := coord_equation A hD cov hJ hDs hV hη i
  have hzero := eqOn_zero_of_contDiffOn_of_forall_isBigO_of_complexStructure isOpen_ball
    isPreconnected_ball contDiffOn_const (fun _ _ ↦ neg_lsmul_I_comp_neg_lsmul_I)
    (hu.mono hρi) (hCm.mono_set hρi) (fun z hz ↦ hCb z (hρi hz)) (fun z hz ↦ heq z (hρi hz))
    (mem_ball_self hρ) h₀
  have := A.compactSpace
  refine hD.eq_zero_of_eqOn_zero_of_mem_kerFormalAdjoint cov hJ hDs hV hη
    (A.isOpen_dom_inter_preimage i isOpen_ball) ⟨x₀, hx₀, mem_ball_self hρ⟩
    fun x ⟨hx, hxb⟩ ↦ (coord_apply_one_eq_zero_iff A
      ((hD.mem_kerFormalAdjoint cov).1 hη).2.1 hx).1 (hzero hxb)

/-! ### Isolated zeros -/

include hD hJ hDs hV in
/-- **The zeros of a kernel element of the formal adjoint are isolated.** On a compact complex
curve, with compatible metrics and a smooth connection, a smooth `(0,1)`-form `η` with `D* η = 0`
either vanishes on a neighbourhood of a point, or has no zero on a punctured neighbourhood of
it. -/
theorem IsRealCauchyRiemannOperator.eventually_eq_zero_or_eventually_ne_zero_of_mem_kerFormalAdjoint
    [CompactSpace M] (hη : η ∈ hD.kerFormalAdjoint cov) (x : M) :
    (∀ᶠ y in 𝓝 x, η y = 0) ∨ ∀ᶠ y in 𝓝[≠] x, η y ≠ 0 := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := F) (V := V)
  have hη01 := ((hD.mem_kerFormalAdjoint cov).1 hη).2.1
  obtain ⟨i, hxi⟩ := mem_iUnion.1 (A.iUnion_dom ▸ mem_univ x)
  have hyi : A.chart i x ∈ A.image i := A.mem_image.2 ⟨x, hxi, rfl⟩
  obtain ⟨ρ, hρ, hρi⟩ := isOpen_iff.1 (A.image i).isOpen _ hyi
  -- The points of `M` read in chart `i` inside a disc of the chart image about `x`.
  set N : Set M := A.dom i ∩ A.chart i ⁻¹' ball (A.chart i x) ρ
  have hN : N ∈ 𝓝 x :=
    (A.isOpen_dom_inter_preimage i isOpen_ball).mem_nhds ⟨hxi, mem_ball_self hρ⟩
  set r : ℂ → F := fun z ↦ A.tangentHom.coord i η z 1
  by_cases hr : ∀ z ∈ ball (A.chart i x) ρ, r z = 0
  · -- The reading vanishes on the disc, so `η` vanishes near `x`.
    exact Or.inl (eventually_of_mem hN fun x' ⟨hx', hx'b⟩ ↦
      (coord_apply_one_eq_zero_iff A hη01 hx').1 (hr _ hx'b))
  · -- Otherwise the zeros of the reading are isolated in the disc.
    push Not at hr
    obtain ⟨hu, hCm, hCb, heq⟩ := coord_equation A hD cov hJ hDs hV hη i
    have hcod := setOf_ne_zero_mem_codiscreteWithin_of_contDiffOn_of_complexStructure isOpen_ball
      isPreconnected_ball contDiffOn_const (fun _ _ ↦ neg_lsmul_I_comp_neg_lsmul_I)
      (hu.mono hρi) (hCm.mono_set hρi) (fun z hz ↦ hCb z (hρi hz)) (fun z hz ↦ heq z (hρi hz)) hr
    have hev : ∀ᶠ z in 𝓝[≠] A.chart i x, r z ≠ 0 := by
      have h := (mem_codiscreteWithin.1 hcod) _ (mem_ball_self hρ)
      filter_upwards [disjoint_principal_right.1 h,
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hρ))] with z hz hzb
      by_contra hz0
      exact hz ⟨hzb, fun h ↦ h hz0⟩
    -- The chart is injective near `x`, so it maps a punctured neighbourhood of `x` into a
    -- punctured neighbourhood of `A.chart i x`.
    have hc : Tendsto (A.chart i) (𝓝[≠] x) (𝓝[≠] A.chart i x) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((A.chart i).continuousAt (A.dom_subset_chart_source i hxi)).mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [nhdsWithin_le_nhds hN, self_mem_nhdsWithin] with x' hx' hx'x
      exact fun h ↦ hx'x ((A.chart i).injOn (A.dom_subset_chart_source i hx'.1)
        (A.dom_subset_chart_source i hxi) h)
    refine Or.inr ?_
    filter_upwards [hc.eventually hev, nhdsWithin_le_nhds hN] with x' hx' hx'N
    exact fun h ↦ hx' ((coord_apply_one_eq_zero_iff A hη01 hx'N.1).2 h)

include hD hJ hDs hV in
/-- **A nonzero kernel element of the formal adjoint has finitely many zeros.** On a compact
connected complex curve, with compatible metrics and a smooth connection, a smooth `(0,1)`-form
`η` with `D* η = 0` which is not identically zero vanishes at only finitely many points. -/
theorem IsRealCauchyRiemannOperator.finite_setOf_eq_zero_of_mem_kerFormalAdjoint [CompactSpace M]
    [ConnectedSpace M] (hη : η ∈ hD.kerFormalAdjoint cov) (hne : ∃ x, η x ≠ 0) :
    {x | η x = 0}.Finite := by
  exact finite_setOf_eq_zero_of_forall_eventually
    (hD.eventually_eq_zero_or_eventually_ne_zero_of_mem_kerFormalAdjoint cov hJ hDs hV hη) hne

end TauCeti
