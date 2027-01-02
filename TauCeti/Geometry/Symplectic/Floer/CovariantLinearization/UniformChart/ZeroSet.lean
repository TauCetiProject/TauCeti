/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Height
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UniformChart.Basic
import TauCeti.Analysis.Sobolev.Conformal.CauchyRiemann.Quasilinear
import TauCeti.Analysis.Sobolev.Conformal.Decay
import TauCeti.Analysis.Sobolev.Conformal.Vanishing
import TauCeti.Analysis.Sobolev.QuasilinearSection.Parametric
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.AlongMap

/-!
# Solutions of the Floer equation near a solution are the zeros of a section

Let `M` be a manifold with a nondegenerate two-form `σ`, let `(K, J)` be Floer data over an open set
`U` of the plane, with values in `M`, and let `ρ` be a conformal weight of bounded geometry on `U`.
Let `u : U → M` be a solution of the Floer equation and `Φ` a chart along `u` with uniform
coefficients (`TauCeti.SmoothTwoForm.IsFloerChart`), and let `2 < p < ∞`. An element `x` of
`W^{1,p}_0(U, F)` has a continuous representative `ξ`
(`TauCeti.ConformalSobolev.continuousValue`), and for small `x` it gives the map `Φ(·, ξ)` near `u`.
This file describes the solutions near `u` in this way:

* there is a map `S : W^{1,p}_0(U, F) → Lᵖ(U, F)` with `S 0 = 0`, strictly differentiable at `0`
  with the linearized Floer operator along `u` as its derivative, such that for small `x` the map
  `Φ(·, ξ)` is a `C¹` solution if and only if `S x = 0`;
* if `U` has a height function, as domains with cylindrical ends do, and the linearized operator has
  finite-dimensional kernel and closed range, then every solution uniformly near `u` is `Φ(·, ξ)`
  for a small `x`. It is not assumed to decay towards `u` at the ends of `U`.

So if the linearized operator is onto and Fredholm, then by the implicit function theorem the
solutions near `u` form a manifold of dimension the index of the operator
(`TauCeti.SmoothTwoForm.IsFloerChart.exists_openPartialHomeomorph`).

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsFloerChart`:

* `exists_hasStrictFDerivAt_forall_eq_zero_iff`: the section `S`.
* `exists_isOpen_forall_exists_eq_continuousValue`: solutions uniformly near `u` are small in
  `W^{1,p}_0(U, F)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.1, on moduli spaces as zero sets of Fredholm
  sections.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of surfaces with cylindrical ends.
-/

public section

noncomputable section

open Bundle Complex CovariantDerivative Filter Function MeasureTheory Metric Set
  TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] InnerProductSpace.complexToReal

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] {σ : SmoothTwoForm I M} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {u : ℝ × ℝ → M} {Φ : ℝ × ℝ → F → M} {r : ℝ}

omit [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℂ F] in
/-- The structure of a chart squares to `-1`. -/
private theorem fiberChartStructure_mul_self {z : ℝ × ℝ} {y : F}
    (hi : (fiberChartFrame I Φ z y).IsInvertible) :
    fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z y *
      fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z y = -1 := by
  refine ContinuousLinearMap.ext fun v ↦ hi.injective ?_
  have h := fiberChartFrame_fiberChartStructure_apply
    (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) hi
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h, h]
  simp

variable (hρ : HasBoundedGeometry U ρ)
  (hu : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
    (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
  (hσ : σ.IsNondegenerate)
  (hK : ∀ z ∈ U, ∀ (x : M) (v : ℂ), ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hJ : ∀ α, ContDiffOn ℝ 1 (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
  (hΦ : IsFloerChart σ U ρ K J u Φ r)

include hρ hσ hK hJ hΦ in
/-- **Weak solutions in a chart are classical.** For `x ∈ W^{1,p}_0(U, F)`, `2 < p < ∞`, whose
continuous representative `ξ` has values in the ball of the chart, the Floer equation in the chart
holds almost everywhere if and only if `Φ(·, ξ)` is a `C¹` solution of the Floer equation. -/
private theorem ae_iff_contMDiffOn_and_isComplexLinearMap {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hpt : p ≠ ∞) {x : ConformalSobolev.W1p F U ρ p}
    (hxr : ∀ z, ‖continuousValue p hρ x z‖ < r) :
    (∀ᵐ z ∂areaMeasure U ρ, ((x : Lp (F × F × F) p (areaMeasure U ρ)) z).2.1 +
      fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z
        (continuousValue p hρ x z) ((x : Lp (F × F × F) p (areaMeasure U ρ)) z).2.2 +
      (√(ρ z))⁻¹ • σ.fiberChartZerothOrder (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z (continuousValue p hρ x z) = 0) ↔
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (fun z ↦ Φ z (continuousValue p hρ x z)) U ∧
      ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (Φ z (continuousValue p hρ x z)))
        (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
          (fun z ↦ Φ z (continuousValue p hρ x z)) z).toLinearMap := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have : IsManifold I 1 M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)
  have hU := hρ.isWeight.isOpen
  have hxb (z : ℝ × ℝ) : continuousValue p hρ x z ∈ ball 0 r := mem_ball_zero_iff.2 (hxr z)
  have hW := hU.prod (isOpen_ball (x := (0 : F)) (ε := r))
  have hmd {q : (ℝ × ℝ) × F} (hq : q ∈ U ×ˢ ball 0 r) :=
    (hΦ.contMDiffOn.contMDiffAt (hW.mem_nhds hq)).of_le (m := 2) (by simp)
  have hJ' {q : (ℝ × ℝ) × F} (hq : q ∈ U ×ˢ ball 0 r) :=
    contMDiffAt_mk_of_contDiffOn_almostComplexInChartAt (hJ (Φ q.1 q.2)) (hU.mem_nhds hq.1)
  have hX {q : (ℝ × ℝ) × F} (hq : q ∈ U ×ˢ ball 0 r) (v : ℂ) :=
    hσ.contMDiffAt_hamiltonianVectorField_perturbation (hK q.1 hq.1 (Φ q.1 q.2) v)
  constructor
  · intro h
    obtain ⟨hξ, hsol⟩ := contDiffOn_continuousValue_and_orthonormalJet_eq_zero hρ hp hpt le_rfl hW
      (fun q hq ↦ (contDiffAt_uncurry_fiberChartStructure (m := 1) _ (hmd hq)
        one_add_one_eq_two.le (hΦ.isInvertible q.1 hq.1 q.2 hq.2) (hJ' hq)).contDiffWithinAt)
      (fun q hq ↦ (σ.contDiffAt_uncurry_fiberChartZerothOrder (m := 1) _ _ _ (hmd hq)
        one_add_one_eq_two.le (hΦ.isInvertible q.1 hq.1 q.2 hq.2) (hJ' hq) (hX hq 1)
        (hX hq Complex.I)).contDiffWithinAt)
      (fun z hz ↦ ⟨hz, hxb z⟩)
      (fun z hz ↦ fiberChartStructure_mul_self (hΦ.isInvertible z hz _ (hxb z))) h
    have hξ₁ : ContDiffOn ℝ 1 (continuousValue p hρ x) U := by exact_mod_cast hξ
    refine ⟨(hΦ.contMDiffOn.of_le (by simp)).comp (f := fun z ↦ (z, continuousValue p hρ x z))
      (contDiffOn_id.prodMk hξ₁).contMDiffOn fun z hz ↦ ⟨hz, hxb z⟩, fun z hz ↦ ?_⟩
    exact (hΦ.isComplexLinearMap_perturbedMFDeriv_iff_orthonormalJet hU hz (hρ.isWeight.pos z hz)
      ((hξ₁.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero) (hxb z)).2 (hsol z hz)
  · rintro ⟨hv, hfl⟩
    have hξ := hΦ.contDiffOn_of_apply_eq hU le_rfl (by simp) hv fun z _ ↦ ⟨hxb z, rfl⟩
    filter_upwards [ae_eq_orthonormalJet_continuousValue hρ hp hpt hξ,
      ae_areaMeasure_mem hU.measurableSet] with z hz hzU
    rw [hz]
    exact (hΦ.isComplexLinearMap_perturbedMFDeriv_iff_orthonormalJet hU hzU (hρ.isWeight.pos z hzU)
      ((hξ.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero) (hxb z)).1 (hfl z hzU)

omit [FiniteDimensional ℂ F] in
/-- Along a solution the rescaled zeroth-order term of a chart vanishes at the origin. -/
private theorem smul_fiberChartZerothOrder_zero (hU : IsOpen U)
    (hΦ : IsFloerChart σ U ρ K J u Φ r)
    (hu : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) (z : ℝ × ℝ)
    (hz : z ∈ U) :
    (√(ρ z))⁻¹ • σ.fiberChartZerothOrder (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) Φ z 0 = 0 := by
  rw [(σ.fiberChartZerothOrder_eq_zero_iff _ _ _
    (hΦ.isInvertible z hz 0 (mem_ball_self hΦ.pos))).2 (hΦ.floerOperator_eq_zero hU hu z hz),
    smul_zero]

/-- Along `u` the structure of a chart has norm at most one. -/
private theorem norm_fiberChartStructure_zero_le (hΦ : IsFloerChart σ U ρ K J u Φ r) (z : ℝ × ℝ)
    (hz : z ∈ U) :
    ‖fiberChartStructure (fun z x ↦ (J z x).toLinearMap.toContinuousLinearMap) Φ z 0‖ ≤ 1 := by
  rw [hΦ.fiberChartStructure_zero hz]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [norm_smul]

include hu hσ hK hJ hΦ

/-- **The solutions of the Floer equation in a chart are the zeros of a section.** Let `σ` be a
nondegenerate two-form on `M`, let `ρ` be a weight of bounded geometry on the open set `U`, and let
`2 < p < ∞`. Let `Φ` be a chart with uniform coefficients along a solution `u` of the Floer
equation, for data with `K` of class `C²` and `J` of class `C¹`, and let
`D : W^{1,p}_0(U, F) → Lᵖ(U, F)` be the linearized operator along `u` in the frame of the chart, for
a torsion-free connection. There are a map `S : W^{1,p}_0(U, F) → Lᵖ(U, F)` with `S 0 = 0`, strictly
differentiable at `0` with derivative `D`, and `δ > 0` smaller than the radius of the chart such
that, for every `x` whose continuous representative `ξ` is smaller than `δ`, `S x = 0` if and only
if `Φ(·, ξ)` is a `C¹` solution of the Floer equation on `U`. -/
theorem IsFloerChart.exists_hasStrictFDerivAt_forall_eq_zero_iff
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)} (htor : cov.IsTorsionFree)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) :
    ∃ S : ConformalSobolev.W1p F U ρ p → Lp F p (areaMeasure U ρ), S 0 = 0 ∧
      HasStrictFDerivAt S ((jetOperator p (areaMeasure U ρ) (σ.floerFrameConformalJetCoeff cov ρ
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
            fun z ↦ fiberChartFrame I Φ z 0)).comp (ConformalSobolev.W1p F U ρ p).subtypeL) 0 ∧
      ∃ δ > 0, δ ≤ r ∧ ∀ x, (∀ z, ‖continuousValue p hρ x z‖ < δ) → (S x = 0 ↔
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (fun z ↦ Φ z (continuousValue p hρ x z)) U ∧
        ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (J z (Φ z (continuousValue p hρ x z)))
          (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
            (fun z ↦ Φ z (continuousValue p hρ x z)) z).toLinearMap) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hU := hρ.isWeight.isOpen
  have hUae := ae_areaMeasure_mem (ρ := ρ) hU.measurableSet
  have hnorm := norm_fiberChartStructure_zero_le hΦ
  have hM := memLp_top_firstOrderJetCoeff_of_isUniformlyC1On (ρ := ρ) hU hΦ.pos
    hΦ.isUniformlyC1On_structure hnorm hΦ.isUniformlyC1On_zerothOrder
  rw [jetOperator_congr_ae (hUae.mono
    fun z hz ↦ hΦ.floerFrameConformalJetCoeff_eq hU hu hσ hK hJ htor hz)]
  refine Exists.imp (fun S ⟨hS0, hS, δ, hδ, hδr, h⟩ ↦ ⟨hS0, hS, δ, hδ, hδr, fun x hx ↦
    (h x hx).trans (ae_iff_contMDiffOn_and_isComplexLinearMap hρ hσ hK hJ hΦ hp hpt
      fun z ↦ (hx z).trans_le hδr)⟩) (exists_hasStrictFDerivAt_forall_eq_zero_iff_ae
    (e := continuousValue p hρ) (C := 1) (fst_ae_eq_continuousValue hρ hp hpt) hUae hΦ.pos
    hΦ.isUniformlyC1On_structure hnorm hΦ.isUniformlyC1On_zerothOrder
    (smul_fiberChartZerothOrder_zero hU hΦ hu) fun h ↦ ?_)
  filter_upwards [coeFn_jetOperator (p := p) hM (h : Lp (F × F × F) p (areaMeasure U ρ))] with z hz
  exact hz.trans (firstOrderJetCoeff_apply _ _ _)

/-- **Solutions of the Floer equation uniformly near `u` are small in `W^{1,p}`.** Let the data be
as in `exists_hasStrictFDerivAt_forall_eq_zero_iff`, let `U` have a height function, and let the
linearized operator `W^{1,p}_0(U, F) → Lᵖ(U, F)` along `u` have finite-dimensional kernel and closed
range. Then for every `ε > 0` there is a neighbourhood `D` of the diagonal of `M` such that every
`C¹` solution `v` with `(u z, v z) ∈ D` for all `z ∈ U` is `Φ(·, ξ)` for the continuous
representative `ξ` of an `x ∈ W^{1,p}_0(U, F)` of norm at most `ε`. No decay of `v` towards `u` at
the ends of `U` is assumed. -/
theorem IsFloerChart.exists_isOpen_forall_exists_eq_continuousValue {τ : ℝ × ℝ → ℝ}
    (hτ : IsHeight U ρ τ) {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (htor : cov.IsTorsionFree) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    (hD :
      let D := (jetOperator p (areaMeasure U ρ) (σ.floerFrameConformalJetCoeff cov ρ
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ K (equivRealProdCLM.symm z) y 1)
            (fun z y ↦ K (equivRealProdCLM.symm z) y Complex.I) (fun z ↦ Φ z 0)
            fun z ↦ fiberChartFrame I Φ z 0)).comp (ConformalSobolev.W1p F U ρ p).subtypeL
      FiniteDimensional ℝ D.ker ∧ IsClosed (D.range : Set (Lp F p (areaMeasure U ρ)))) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ D : Set (M × M), IsOpen D ∧ (∀ y, (y, y) ∈ D) ∧
      ∀ {v : ℝ × ℝ → M}, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U →
        (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
          (σ.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap) →
        (∀ z ∈ U, (u z, v z) ∈ D) → ∃ x : ConformalSobolev.W1p F U ρ p, ‖x‖ ≤ ε ∧
          ∀ z ∈ U, v z = Φ z (continuousValue p hρ x z) := by
  have : FiniteDimensional ℝ F := FiniteDimensional.complexToReal F
  have hU := hρ.isWeight.isOpen
  rw [jetOperator_congr_ae ((ae_areaMeasure_mem hU.measurableSet).mono
    fun z hz ↦ hΦ.floerFrameConformalJetCoeff_eq hU hu hσ hK hJ htor hz)] at hD
  obtain ⟨η, hη, h⟩ := hτ.exists_pos_forall_exists_norm_le_of_isUniformlyC1On (C := 1) hρ.isWeight
    (ENNReal.one_lt_two.trans hp) hpt hΦ.pos hΦ.isUniformlyC1On_structure
    (norm_fiberChartStructure_zero_le hΦ) hΦ.isUniformlyC1On_zerothOrder
    (smul_fiberChartZerothOrder_zero hU hΦ hu) hD.1 hD.2 hε
  obtain ⟨D, hDo, hDd, hDξ⟩ :=
    hΦ.exists_isOpen_forall_exists_orthonormalJet_eq_zero hU hρ.isWeight.pos hη
  refine ⟨D, hDo, hDd, fun hv hvfl hvD ↦ ?_⟩
  obtain ⟨ξ, hξc, hξ⟩ := hDξ hv hvfl hvD
  obtain ⟨x, hx, hxξ⟩ := h hξc (fun z hz ↦ (hξ z hz).1) fun z hz ↦ (hξ z hz).2.2.2
  have hxe := eqOn_continuousValue_of_ae_eq hρ hp hpt hξc.continuousOn
    (hxξ.mono fun z hz ↦ by rw [hz, orthonormalJet_apply])
  exact ⟨x, hx, fun z hz ↦ by rw [hxe hz, (hξ z hz).2.2.1]⟩

end TauCeti.SmoothTwoForm
