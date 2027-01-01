/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FiberChart
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Manifold.W1p
import TauCeti.Analysis.Sobolev.QuasilinearSection.Parametric
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Frame
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Local parametric transversality for Floer solutions in a manifold

Let `U ⊆ ℝ × ℝ` be a connected open set with a conformal weight `ρ` of bounded geometry, such as the
pair of pants `ℂ ∖ {0, 1}` with its cylindrical weight, and let `u₀ : U → M` solve the Floer
equation of data `(J, K_s, K_t)` in a manifold with a nondegenerate two-form `ω`. To define
operations by counting solutions, the linearized operator must be onto at every solution. This file
shows that, near `u₀`, it is enough to perturb `K_s` by a generic combination `∑ cᵢ δKᵢ` of finitely
many Hamiltonians supported near the graph of `u₀` over any prescribed nonempty open subset of `U`.

Maps near `u₀` are written as `Φ z (ξ z)` in a fibre chart `Φ` along `u₀`, as in
`TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.FiberChart`, with `ξ` in the Sobolev space
`W^{1,p}_0(U, F)` of the metric `ρ (ds² + dt²)`, for `2 < p < ∞`. In the orthonormal frame of the
metric the Floer equation reads

`ξ_s + A(z, ξ) ξ_t + ρ^(-1/2) G(z, ξ) = 0`,

where `(ξ, ξ_s, ξ_t)` is the orthonormal jet, `A` is `TauCeti.Floer.fiberChartStructure` and
`G` is `TauCeti.SmoothTwoForm.fiberChartZerothOrder`
(`TauCeti.SmoothTwoForm.floerOperator_fiberChart_eq_zero_iff_orthonormalJet`).

* `exists_hamiltonianVariations_isNowhereDense_forall_exists_linearization_eq`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: suppose that the coefficients `A` and `ρ^(-1/2) G` are
  uniformly `C^m` near `y = 0`, and that the linearized operator at `u₀` is Fredholm of index less
  than `m` on `W^{1,p}_0(U, F)`, where `m ≥ 1`. Then there are `δK₁, …, δK_n` as above such that,
  for `c` outside a nowhere dense set, every solution `ξ` near `0` of the equation of
  `(J, K_s + ∑ cᵢ δKᵢ, K_t)` with `c` near `0` is regular: the linearized equation at `ξ` has a
  solution in `W^{1,p}_0(U, F)` for every right-hand side in `Lᵖ`.
* `TauCeti.SmoothTwoForm.ae_fiberChart_equation_of_floerOperator_eq_zero`: the theorem applies to
  the differentiable solutions of the Floer equation of the form `Φ(·, ξ)` with `ξ` in `W^{1,p}`.

For `C²` functions `ξ` and `h`, the linearized equation in the theorem is the covariant
linearization of the Floer operator along `Φ(·, ξ)`, read in the frame of the chart
(`TauCeti.SmoothTwoForm.floerLinearization_fiberChart`).
The index is the dimension of the space of solutions near a regular one. So `m = 1` is enough to
count isolated solutions, and `m = 2` is needed for the one-dimensional moduli spaces, whose ends
give the algebraic identities between the counts. No hypothesis is placed on the geometry of `u₀`;
in particular `u₀` may be constant. The theorem is the counterpart in a manifold of the local
statement of
`TauCeti.Geometry.Symplectic.Floer.Transversality.Parametric.Conformal` for symplectic vector
spaces.

**Proof.** The linearization at `ξ = 0` is the operator whose cokernel is spanned by finitely many
Hamiltonian variations
(`sup_span_conformalFrameHamiltonianVariationsOn_eq_top_of_forall_toW1p_mem`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). Read in the chart, the variations are `C^m` families with
compact support in `U`, so they are uniformly `C^m`, and
`TauCeti.exists_mem_nhds_isNowhereDense_forall_exists_ae_linearization_eq` applies.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (transversality) and Section 8.1 (perturbed
  pseudoholomorphic curves).
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995).
-/

public section

noncomputable section

open Bundle Function MeasureTheory Metric Set Filter TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

section Pointwise

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ω : SmoothTwoForm I M)
  (J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (Ks Kt : ℝ × ℝ → M → ℝ)
  {Φ : ℝ × ℝ → F → M} {ξ : ℝ × ℝ → F} {ρ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}

/-- **The Floer equation in a fibre chart, in the orthonormal frame of a conformal metric.** At a
point where the weight `ρ` is positive and the frame is invertible, the map `w ↦ Φ w (ξ w)` solves
the Floer equation if and only if the orthonormal jet `(ξ, ξ_s, ξ_t)` of `ξ` satisfies
`ξ_s + A(z, ξ) ξ_t + ρ^(-1/2) G(z, ξ) = 0`, with `A = fiberChartStructure J Φ` and
`G = ω.fiberChartZerothOrder J Ks Kt Φ`. -/
theorem floerOperator_fiberChart_eq_zero_iff_orthonormalJet (hρ : 0 < ρ z)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) (z, ξ z))
    (hi : (fiberChartFrame I Φ z (ξ z)).IsInvertible) (hξ : DifferentiableAt ℝ ξ z) :
    ω.floerOperator J Ks Kt (fun w ↦ Φ w (ξ w)) z = 0 ↔
      (orthonormalJet ρ ξ z).2.1 + fiberChartStructure J Φ z (ξ z) (orthonormalJet ρ ξ z).2.2 +
        (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z (ξ z) = 0 := by
  rw [ω.floerOperator_fiberChart J Ks Kt hΦ hi hξ, map_eq_zero_iff _ hi.injective,
    orthonormalJet_apply]
  simp only [map_smul, ← smul_add]
  exact (smul_eq_zero_iff_right (inv_ne_zero (Real.sqrt_pos.2 hρ).ne')).symm

/-- **Floer solutions satisfy the weak equation in the chart.** Let `ξ` be differentiable on `U`
with orthonormal jet in `W^{1,p}_0(U, F)`, for `2 < p < ∞`, and let `w ↦ Φ w (ξ w)` solve the Floer
equation on `U`. Then the class `x` of the jet of `ξ` satisfies the equation in the chart almost
everywhere, in the form used in
`IsNondegenerate.exists_hamiltonianVariations_isNowhereDense_forall_exists_linearization_eq`. -/
theorem ae_fiberChart_equation_of_floerOperator_eq_zero [FiniteDimensional ℝ F] {U : Set (ℝ × ℝ)}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hΦ : ∀ z ∈ U, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × F) I (uncurry Φ) (z, ξ z))
    (hi : ∀ z ∈ U, (fiberChartFrame I Φ z (ξ z)).IsInvertible)
    (hξ : ∀ z ∈ U, DifferentiableAt ℝ ξ z) {x : W1p F U ρ p}
    (hx : (x : Lp (F × F × F) p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ] orthonormalJet ρ ξ)
    (hF : ∀ z ∈ U, ω.floerOperator J Ks Kt (fun w ↦ Φ w (ξ w)) z = 0) :
    ∀ᵐ z ∂areaMeasure U ρ, ((x : Lp (F × F × F) p (areaMeasure U ρ)) z).2.1 +
      fiberChartStructure J Φ z (continuousValue p hρ x z)
        ((x : Lp (F × F × F) p (areaMeasure U ρ)) z).2.2 +
          (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z (continuousValue p hρ x z) = 0 := by
  filter_upwards [hx, fst_ae_eq_continuousValue hρ hp hpt x,
    ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet] with z h₁ h₂ hz
  have h : continuousValue p hρ x z = ξ z := by rw [← h₂, h₁, orthonormalJet_apply]
  rw [h, h₁]
  exact (ω.floerOperator_fiberChart_eq_zero_iff_orthonormalJet J Ks Kt (hρ.isWeight.pos z hz)
    (hΦ z hz) (hi z hz) (hξ z hz)).1 (hF z hz)

end Pointwise

section Variation

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) {U : Set (ℝ × ℝ)}
  {ρ : ℝ × ℝ → ℝ} {Φ : ℝ × ℝ → F → M} {r r' : ℝ} {δK : ℝ × ℝ → M → ℝ} {m : ℕ}

include hω in
/-- **Localized Hamiltonian fields in a fibre chart are uniformly `C^m`.** Let `Φ` be a `C^(m+1)`
fibre chart on `U × B(0, r)` with invertible frame. For a `C^(m+1)` family `δK` of Hamiltonians with
compact support over `U`, the fields `-ρ^(-1/2) X_{δK}`, read in the chart, form a family uniformly
`C^m` on smaller balls. -/
theorem IsNondegenerate.isUniformlyContDiffOn_neg_inv_sqrt_smul_inverse_hamiltonianVectorField
    (hρ : IsWeight U ρ)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I (m + 1) (uncurry Φ) (U ×ˢ ball 0 r))
    (hi : ∀ z ∈ U, ∀ y ∈ ball 0 r, (fiberChartFrame I Φ z y).IsInvertible) (hr : r' < r)
    (hδK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (m + 1) (uncurry δK))
    (hc : HasCompactSupport (uncurry δK)) (hs : tsupport (uncurry δK) ⊆ U ×ˢ univ) :
    IsUniformlyContDiffOn m U (ball 0 r') fun z y ↦ -((√(ρ z))⁻¹ •
      (fiberChartFrame I Φ z y).inverse (ω.hamiltonianVectorField (δK z) (Φ z y))) := by
  have : IsManifold I 1 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  simp only [← neg_smul]
  refine .smul_of_contDiffOn hρ.isOpen (hc.isCompact.image continuous_fst)
    (image_subset_iff.2 fun q hq ↦ (hs hq).1) hr
    (hρ.continuousOn.sqrt.inv₀ fun z hz ↦ (Real.sqrt_pos.2 (hρ.pos z hz)).ne').neg (fun q hq ↦ ?_)
    fun z hz y _ ↦ ?_
  · have hΦq := hΦ.contMDiffAt ((hρ.isOpen.prod isOpen_ball).mem_nhds hq)
    refine (ContMDiffAt.contDiffAt ?_).contDiffWithinAt
    refine ContMDiffAt.inverse_frame_apply (V := TangentSpace I) (IB := I)
      (b := fun q : (ℝ × ℝ) × F ↦ Φ q.1 q.2) (Φ := fun q ↦ fiberChartFrame I Φ q.1 q.2)
      (s := fun q ↦ ω.hamiltonianVectorField (δK q.1) (Φ q.1 q.2)) ?_
      (contMDiffAt_fiberChartFrame_apply hΦq le_rfl) (hi q.1 hq.1 q.2 hq.2)
    exact (hω.contMDiffAt_hamiltonianVectorField_uncurry (n := m) (by simp) (hδK _)).comp q
      (contDiffAt_fst.contMDiffAt.prodMk (hΦq.of_le (by simp)))
  · rw [ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport_uncurry fun h ↦ hz ⟨_, h, rfl⟩,
      map_zero]

end Variation

section Transversality

attribute [local instance] InnerProductSpace.complexToReal

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] {ω : SmoothTwoForm I M}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} {U : Set (ℝ × ℝ)}
  {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
  {Ks Kt : ℝ × ℝ → M → ℝ} {Φ : ℝ × ℝ → F → M} {r : ℝ}

omit [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] [FiniteDimensional ℂ F] in
/-- Where the frame carries `i` to `J` along `w ↦ Φ w 0`, the structure of the chart is
multiplication by `i`. -/
private theorem fiberChartStructure_zero_apply {z : ℝ × ℝ}
    (hi : (fiberChartFrame I Φ z 0).IsInvertible) (hJΦ : ∀ v,
      J z (Φ z 0) (fiberChartFrame I Φ z 0 v) = fiberChartFrame I Φ z 0 (Complex.I • v)) (v : F) :
    fiberChartStructure J Φ z 0 v = Complex.I • v :=
  congr($((fiberChartStructure_eq_iff J hi (T := ContinuousLinearMap.lsmul ℝ ℂ Complex.I)).2 hJΦ) v)

omit [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ E] [FiniteDimensional ℂ F] in
/-- Where the frame carries `i` to `J` along `w ↦ Φ w 0`, the structure of the chart has norm at
most `1`. -/
private theorem norm_fiberChartStructure_zero_le_one {z : ℝ × ℝ}
    (hi : (fiberChartFrame I Φ z 0).IsInvertible) (hJΦ : ∀ v,
      J z (Φ z 0) (fiberChartFrame I Φ z 0 v) = fiberChartFrame I Φ z 0 (Complex.I • v)) :
    ‖fiberChartStructure J Φ z 0‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [fiberChartStructure_zero_apply hi hJΦ, norm_smul, Complex.norm_I]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ F] in
/-- The zeroth-order term in the orthonormal frame vanishes where `w ↦ Φ w 0` solves the Floer
equation. -/
private theorem inv_sqrt_smul_fiberChartZerothOrder_zero {z : ℝ × ℝ}
    (hi : (fiberChartFrame I Φ z 0).IsInvertible)
    (hF : ω.floerOperator J Ks Kt (fun w ↦ Φ w 0) z = 0) :
    (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z 0 = 0 := by
  rw [(ω.fiberChartZerothOrder_eq_zero_iff J Ks Kt hi).2 hF, smul_zero]

variable (hω : ω.IsNondegenerate) (htor : cov.IsTorsionFree) (hρ : HasBoundedGeometry U ρ)
  (hr : 0 < r) (hi : ∀ z ∈ U, ∀ y ∈ ball 0 r, (fiberChartFrame I Φ z y).IsInvertible)
  (hJ : ∀ z ∈ U, MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
    (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (Φ z 0))
  (hXs : ∀ z ∈ U, MDiffAt (T% (ω.hamiltonianVectorField (Ks z))) (Φ z 0))
  (hXt : ∀ z ∈ U, MDiffAt (T% (ω.hamiltonianVectorField (Kt z))) (Φ z 0))
  (hF : ∀ z ∈ U, ω.floerOperator J Ks Kt (fun w ↦ Φ w 0) z = 0)

include htor hρ hr hi hJ hXs hXt hF

/-- The coefficient field of the linearized operator along `w ↦ Φ w 0` is essentially bounded when
the zeroth-order term in the chart is uniformly `C¹`. -/
private theorem memLp_floerFrameConformalJetCoeff_fiberChart
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I 2 (uncurry Φ) (U ×ˢ ball 0 r))
    (hG : IsUniformlyC1On U (ball 0 r)
      fun z y ↦ (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z y) :
    MemLp (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt (fun z ↦ Φ z 0)
      (fun z ↦ fiberChartFrame I Φ z 0)) ∞ (areaMeasure U ρ) := by
  have h0 : (0 : F) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨K, hK⟩ := hG.exists_norm_fderiv_le
  have hUm := hρ.isWeight.isOpen.measurableSet
  have hDc : ContinuousOn (fun z ↦
      fderiv ℝ (fun y ↦ (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z y) 0) U :=
    hG.continuousOn_fderiv.comp (continuousOn_id.prodMk continuousOn_const) fun z hz ↦ ⟨hz, h0⟩
  have hD := memLp_top_of_bound (μ := areaMeasure U ρ)
    ((hDc.aestronglyMeasurable hUm).mono_ac areaMeasure_absolutelyContinuous) K
    ((ae_areaMeasure_mem hUm).mono fun z hz ↦ hK z hz 0 h0)
  refine (memLp_top_firstOrderJetCoeff (memLp_top_const
    (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap) hD).ae_eq ?_
  filter_upwards [ae_areaMeasure_mem hUm] with z hz
  rw [floerFrameConformalJetCoeff_def,
    fderiv_const_smul_fiberChartZerothOrder_eq_smul_floerFrameCoeff _ _ _ _ _ htor
      (hΦ.contMDiffAt ((hρ.isWeight.isOpen.prod isOpen_ball).mem_nhds ⟨hz, h0⟩))
      (eventually_of_mem (isOpen_ball.mem_nhds h0) (hi z hz)) (hJ z hz) (hXs z hz) (hXt z hz)
      (hF z hz)]

/-- The linearized operator along `w ↦ Φ w 0`, in the frame of the chart, is
`h_s + A(z, 0) h_t + ρ^(-1/2) ∂_y G(z, 0) h`, with the coefficients read in the chart. -/
private theorem coeFn_jetOperator_floerFrameConformalJetCoeff_fiberChart {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I 2 (uncurry Φ) (U ×ˢ ball 0 r))
    (hG : IsUniformlyC1On U (ball 0 r)
      fun z y ↦ (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z y)
    (hstr : ∀ z ∈ U, ∀ v, fiberChartStructure J Φ z 0 v = Complex.I • v) (h : W1p F U ρ p) :
    ((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt
      (fun z ↦ Φ z 0) (fun z ↦ fiberChartFrame I Φ z 0))).comp (W1p F U ρ p).subtypeL) h
        =ᵐ[areaMeasure U ρ] fun z ↦ ((h : Lp (F × F × F) p (areaMeasure U ρ)) z).2.1 +
      fiberChartStructure J Φ z 0 ((h : Lp (F × F × F) p (areaMeasure U ρ)) z).2.2 +
        fderiv ℝ (fun y ↦ (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z y) 0
          ((h : Lp (F × F × F) p (areaMeasure U ρ)) z).1 := by
  have hM := memLp_floerFrameConformalJetCoeff_fiberChart htor hρ hr hi hJ hXs hXt hF hΦ hG
  have h0 : (0 : F) ∈ ball 0 r := mem_ball_self hr
  filter_upwards [coeFn_jetOperator (p := p) hM (h : Lp (F × F × F) p (areaMeasure U ρ)),
    ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet] with z h₁ hz
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, h₁,
    floerFrameConformalJetCoeff_apply, hstr z hz,
    fderiv_const_smul_fiberChartZerothOrder_eq_smul_floerFrameCoeff _ _ _ _ _ htor
      (hΦ.contMDiffAt ((hρ.isWeight.isOpen.prod isOpen_ball).mem_nhds ⟨hz, h0⟩))
      (eventually_of_mem (isOpen_ball.mem_nhds h0) (hi z hz)) (hJ z hz) (hXs z hz) (hXt z hz)
      (hF z hz), smul_apply]

omit htor hρ hr hJ hXs hXt hF in
include hω in
/-- Finitely many Hamiltonian variations supported near the graph of `w ↦ Φ w 0` over `O` span the
cokernel of the linearized operator, with their classes in `Lᵖ` computed in the frame. -/
private theorem exists_hamiltonianVariations_sup_span_range_eq_top [T2Space M] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞) (hρ : IsWeight U ρ) (hUc : IsPreconnected U)
    (hr : 0 < r) (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I 2 (uncurry Φ) (U ×ˢ ball 0 r))
    (hM : MemLp (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt (fun z ↦ Φ z 0)
      (fun z ↦ fiberChartFrame I Φ z 0)) ∞ (areaMeasure U ρ))
    (hD : ((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt
      (fun z ↦ Φ z 0) (fun z ↦ fiberChartFrame I Φ z 0))).comp (W1p F U ρ p).subtypeL).IsFredholm)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U) {W : Set ((ℝ × ℝ) × M)}
    (hW : ∀ z ∈ O, W ∈ 𝓝 (z, Φ z 0)) :
    ∃ (n : ℕ) (δK : Fin n → ℝ × ℝ → M → ℝ) (d : Fin n → Lp F p (areaMeasure U ρ)),
      (∀ i, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry (δK i)) ∧
        HasCompactSupport (uncurry (δK i)) ∧ tsupport (uncurry (δK i)) ⊆ W ∩ O ×ˢ univ ∧
          d i =ᵐ[areaMeasure U ρ] fun z ↦ -((√(ρ z))⁻¹ •
            (fiberChartFrame I Φ z 0).inverse (ω.hamiltonianVectorField (δK i z) (Φ z 0)))) ∧
      ((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt
        (fun z ↦ Φ z 0) (fun z ↦ fiberChartFrame I Φ z 0))).comp (W1p F U ρ p).subtypeL).range ⊔
          Submodule.span ℝ (range d) = ⊤ := by
  have : IsManifold I 1 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have h0 : (0 : F) ∈ ball 0 r := mem_ball_self hr
  have hspan := hω.sup_span_conformalFrameHamiltonianVariationsOn_eq_top_of_forall_toW1p_mem hM hO
    hOne hOU (fun v ↦ (continuousOn_fiberChartFrame_apply hρ.isOpen isOpen_ball
      (hΦ.of_le one_le_two) h0 v).mono hOU)
    (fun z hz ↦ hi z (hOU hz) 0 h0) (W := W ∩ O ×ˢ univ)
    (fun z hz ↦ inter_mem (hW z hz) ((hO.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)) hp hpt hρ
    hρ.isOpen hUc subset_rfl (by simp) hD.isClosed_range hD.finite_coker
    fun ξ _ ↦ LinearMap.mem_range_self _ _
  have := hD.finite_coker
  obtain ⟨n, d, hd, hd'⟩ := Submodule.exists_fin_sup_span_range_eq_top hspan
  choose δK hδK hc hs hae using fun i ↦ mem_conformalFrameHamiltonianVariationsOn_iff.1 (hd i)
  refine ⟨n, δK, d, fun i ↦ ⟨hδK i, hc i, hs i, ?_⟩, hd'⟩
  filter_upwards [hae i, ae_areaMeasure_mem hρ.isOpen.measurableSet] with z hz hzU
  refine (hi z hzU 0 h0).injective ?_
  rw [hz, map_neg, map_smul, (hi z hzU 0 h0).self_apply_inverse]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ F] htor hρ hr hi hJ hXs hXt hF in
/-- The perturbed zeroth-order term, in the orthonormal frame, as an affine function of the
parameters. -/
private theorem inv_sqrt_smul_fiberChartZerothOrder_add_sum_mul {ι : Type*} [Fintype ι]
    {δK : ι → ℝ × ℝ → M → ℝ}
    (hKs : ∀ z ∈ U, ∀ y ∈ ball 0 r, MDifferentiableAt I 𝓘(ℝ) (Ks z) (Φ z y))
    (hδK : ∀ i, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry (δK i))) (c : ι → ℝ)
    {z : ℝ × ℝ} (hz : z ∈ U) {y : F} (hy : y ∈ ball 0 r) :
    (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J (fun w x ↦ Ks w x + ∑ i, c i * δK i w x) Kt Φ z y =
      (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z y + ∑ i, c i • -((√(ρ z))⁻¹ •
        (fiberChartFrame I Φ z y).inverse (ω.hamiltonianVectorField (δK i z) (Φ z y))) := by
  rw [ω.fiberChartZerothOrder_add_sum_mul J Ks Kt (hKs z hz y hy) fun i ↦
    ((hδK i).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp),
    smul_sub, Finset.smul_sum]
  simp only [smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg, smul_comm (√(ρ z))⁻¹]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℂ F] htor hρ hr hi hJ hXs hXt hF in
/-- The fibre derivative of the perturbed zeroth-order term, in the orthonormal frame, as an affine
function of the parameters. -/
private theorem fderiv_inv_sqrt_smul_fiberChartZerothOrder_add_sum_mul {ι : Type*} [Fintype ι]
    {δK : ι → ℝ × ℝ → M → ℝ}
    (hKs : ∀ z ∈ U, ∀ y ∈ ball 0 r, MDifferentiableAt I 𝓘(ℝ) (Ks z) (Φ z y))
    (hδK : ∀ i, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry (δK i))) (c : ι → ℝ)
    {z : ℝ × ℝ} (hz : z ∈ U) {y : F} (hy : y ∈ ball 0 r)
    (hG : DifferentiableAt ℝ (fun y ↦ (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z y) y)
    (hg : ∀ i, DifferentiableAt ℝ (fun y ↦ -((√(ρ z))⁻¹ •
      (fiberChartFrame I Φ z y).inverse (ω.hamiltonianVectorField (δK i z) (Φ z y)))) y) :
    fderiv ℝ (fun y ↦ (√(ρ z))⁻¹ •
        ω.fiberChartZerothOrder J (fun w x ↦ Ks w x + ∑ i, c i * δK i w x) Kt Φ z y) y =
      fderiv ℝ (fun y ↦ (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z y) y +
        ∑ i, c i • fderiv ℝ (fun y ↦ -((√(ρ z))⁻¹ • (fiberChartFrame I Φ z y).inverse
          (ω.hamiltonianVectorField (δK i z) (Φ z y)))) y := by
  refine ((hG.hasFDerivAt.fun_add (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hg i).hasFDerivAt.const_smul (c i))).congr_of_eventuallyEq ?_).fderiv
  filter_upwards [isOpen_ball.mem_nhds hy] with y hy
  exact inv_sqrt_smul_fiberChartZerothOrder_add_sum_mul hKs hδK c hz hy

include hω in
/-- **Local parametric transversality for Floer solutions in a manifold.** Let `ω` be a
nondegenerate two-form on `M`, `U` a connected open set with a conformal weight `ρ` of bounded
geometry, and `2 < p < ∞`. Let `Φ` be a fibre chart of class `C^(m+1)` on `U × B(0, r)` with
invertible frame such that `u₀ z = Φ z 0` solves the Floer equation of `(J, K_s, K_t)` on `U` and
the frame along `u₀` carries `i` to `J`. Assume that

* the coefficients `A = fiberChartStructure J Φ` and `ρ^(-1/2) G`, with
  `G = ω.fiberChartZerothOrder J Ks Kt Φ`, are uniformly `C^m` on `B(0, r)` for `z ∈ U`, and
* the linearized Floer operator along `u₀`, in the frame of the chart, is Fredholm of index less
  than `m`, where `m ≥ 1`, from `W^{1,p}_0(U, F)` to `Lᵖ(U, ρ ds dt; F)`.

Thus `m = 1` suffices for index at most `0`, and `m = 2` for the solutions of index `1`.

Let `W` be a neighbourhood of the graph of `u₀` over a nonempty open set `O ⊆ U`. Then there are
smooth families `δK₁, …, δK_n` of Hamiltonians with compact support in `W`, a neighbourhood `U'` of
`(0, 0)` in `W^{1,p}_0(U, F) × ℝⁿ` and a nowhere dense set `N ⊆ ℝⁿ` such that for all `(ξ, c) ∈ U'`
the values of `ξ` lie in `B(0, r)`, and if `ξ` solves the Floer equation of the data
`(J, K_s + ∑ cᵢ δKᵢ, K_t)` in the chart and `c ∉ N`, then the linearization of this equation at `ξ`
is onto: for every `φ ∈ Lᵖ` there is `h ∈ W^{1,p}_0(U, F)` with
`h_s + A(z, ξ) h_t + (∂_y A(z, ξ) h) ξ_t + ρ^(-1/2) ∂_y G_c(z, ξ) h = φ`, where `G_c` is the
zeroth-order term of the perturbed data.

The equations are stated almost everywhere, for the weak derivatives of `ξ` and `h` in the
orthonormal frame. -/
theorem IsNondegenerate.exists_hamiltonianVariations_isNowhereDense_forall_exists_linearization_eq
    [T2Space M] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) (hUc : IsPreconnected U)
    {m : ℕ} (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) I (m + 1) (uncurry Φ) (U ×ˢ ball 0 r))
    (hA : IsUniformlyContDiffOn m U (ball 0 r) (fiberChartStructure J Φ))
    (hG : IsUniformlyContDiffOn m U (ball 0 r)
      fun z y ↦ (√(ρ z))⁻¹ • ω.fiberChartZerothOrder J Ks Kt Φ z y)
    (hJΦ : ∀ z ∈ U, ∀ v,
      J z (Φ z 0) (fiberChartFrame I Φ z 0 v) = fiberChartFrame I Φ z 0 (Complex.I • v))
    (hKs : ∀ z ∈ U, ∀ y ∈ ball 0 r, MDifferentiableAt I 𝓘(ℝ) (Ks z) (Φ z y))
    (hD : ((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt
      (fun z ↦ Φ z 0) (fun z ↦ fiberChartFrame I Φ z 0))).comp (W1p F U ρ p).subtypeL).IsFredholm)
    (hind : ((jetOperator p (areaMeasure U ρ) (ω.floerFrameConformalJetCoeff cov ρ J Ks Kt
      (fun z ↦ Φ z 0) (fun z ↦ fiberChartFrame I Φ z 0))).comp
        (W1p F U ρ p).subtypeL).index.toNat < m)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U) {W : Set ((ℝ × ℝ) × M)}
    (hW : ∀ z ∈ O, W ∈ 𝓝 (z, Φ z 0)) :
    ∃ (n : ℕ) (δK : Fin n → ℝ × ℝ → M → ℝ),
      (∀ i, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry (δK i)) ∧
        HasCompactSupport (uncurry (δK i)) ∧ tsupport (uncurry (δK i)) ⊆ W) ∧
      ∃ U' ∈ 𝓝 (0 : W1p F U ρ p × (Fin n → ℝ)), ∃ N : Set (Fin n → ℝ), IsNowhereDense N ∧
        ∀ ξ c, (ξ, c) ∈ U' → (∀ z, ‖continuousValue p hρ ξ z‖ < r) ∧
          let x := (ξ : Lp (F × F × F) p (areaMeasure U ρ))
          let G := fun z y ↦ (√(ρ z))⁻¹ •
            ω.fiberChartZerothOrder J (fun w x ↦ Ks w x + ∑ i, c i * δK i w x) Kt Φ z y
          ((∀ᵐ z ∂areaMeasure U ρ, (x z).2.1 +
              fiberChartStructure J Φ z (continuousValue p hρ ξ z) (x z).2.2 +
                G z (continuousValue p hρ ξ z) = 0) →
            c ∉ N → ∀ φ : Lp F p (areaMeasure U ρ), ∃ h : W1p F U ρ p,
              ∀ᵐ z ∂areaMeasure U ρ,
                ((h : Lp (F × F × F) p (areaMeasure U ρ)) z).2.1 +
                  fiberChartStructure J Φ z (continuousValue p hρ ξ z)
                    ((h : Lp (F × F × F) p (areaMeasure U ρ)) z).2.2 +
                  fderiv ℝ (fiberChartStructure J Φ z) (continuousValue p hρ ξ z)
                    (continuousValue p hρ h z) (x z).2.2 +
                  fderiv ℝ (G z) (continuousValue p hρ ξ z) (continuousValue p hρ h z) = φ z) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have h0 : (0 : F) ∈ ball 0 r := mem_ball_self hr
  have hUm := hρ.isWeight.isOpen.measurableSet
  have hm : m ≠ 0 := Nat.ne_zero_of_lt hind
  have hΦ₂ := hΦ.of_le (n := m + 1) (m := 2) (by exact_mod_cast Nat.succ_le_succ hm.bot_lt)
  have hG₁ := hG.isUniformlyC1On hm
  have hM := memLp_floerFrameConformalJetCoeff_fiberChart htor hρ hr hi hJ hXs hXt hF hΦ₂ hG₁
  obtain ⟨n, δK, d, hδK, hspan⟩ := exists_hamiltonianVariations_sup_span_range_eq_top hω hi
    (ENNReal.one_lt_two.trans hp) hpt hρ.isWeight hUc hr hΦ₂ hM hD hO hOne hOU hW
  have hr' : r / 2 < r := half_lt_self hr
  have hsub : ball (0 : F) (r / 2) ⊆ ball 0 r := ball_subset_ball hr'.le
  have hg i := hω.isUniformlyContDiffOn_neg_inv_sqrt_smul_inverse_hamiltonianVectorField
    hρ.isWeight hΦ hi hr' ((hδK i).1.of_le (by exact_mod_cast le_top)) (hδK i).2.1
    ((hδK i).2.2.1.trans fun q hq ↦ ⟨hOU hq.2.1, mem_univ _⟩)
  obtain ⟨U', hU', N, hN, hreg⟩ := exists_mem_nhds_isNowhereDense_forall_exists_ae_linearization_eq
    (C := 1) (e := continuousValue p hρ) (fst_ae_eq_continuousValue hρ hp hpt)
    (ae_areaMeasure_mem hUm) (half_pos hr) (hA.mono hsub)
    (fun z hz ↦ norm_fiberChartStructure_zero_le_one (hi z hz 0 h0) (hJΦ z hz))
    (hG.mono hsub) (fun z hz ↦ inv_sqrt_smul_fiberChartZerothOrder_zero (hi z hz 0 h0) (hF z hz)) hg
    (fun i ↦ (hδK i).2.2.2) (coeFn_jetOperator_floerFrameConformalJetCoeff_fiberChart htor hρ hr hi
      hJ hXs hXt hF hΦ₂ hG₁ fun z hz ↦ fiberChartStructure_zero_apply (hi z hz 0 h0) (hJΦ z hz)) hD
    hind hspan
  refine ⟨n, δK, fun i ↦ ⟨(hδK i).1, (hδK i).2.1, (hδK i).2.2.1.trans inter_subset_left⟩, U', hU',
    N, hN, fun ξ c hξc ↦ ?_⟩
  obtain ⟨hξ, hreg⟩ := hreg ξ c hξc
  refine ⟨fun z ↦ (hξ z).trans hr', fun hsol hcN φ ↦ ?_⟩
  have hmem (z : ℝ × ℝ) := mem_ball_zero_iff.2 (hξ z)
  obtain ⟨h, hh⟩ := hreg (by
    filter_upwards [hsol, ae_areaMeasure_mem hUm] with z h₁ hz
    rw [← h₁, add_assoc, inv_sqrt_smul_fiberChartZerothOrder_add_sum_mul hKs (fun i ↦ (hδK i).1) c
      hz (hsub (hmem z))]) hcN φ
  refine ⟨h, ?_⟩
  filter_upwards [hh, ae_areaMeasure_mem hUm] with z h₁ hz
  rw [← h₁, fderiv_inv_sqrt_smul_fiberChartZerothOrder_add_sum_mul hKs (fun i ↦ (hδK i).1) c hz
    (hsub (hmem z)) (hG₁.differentiableAt z hz _ (hsub (hmem z))) fun i ↦
      ((hg i).isUniformlyC1On hm).differentiableAt z hz _ (hmem z)]
  simp [sum_apply, add_assoc]

end Transversality

end TauCeti.SmoothTwoForm
