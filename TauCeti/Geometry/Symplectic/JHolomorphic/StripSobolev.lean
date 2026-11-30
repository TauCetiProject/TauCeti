/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Fredholm
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Strip
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.ODE.BoundaryValue.Eigenbasis
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Analysis.Sobolev.Strip.ProductSection
import TauCeti.Geometry.Symplectic.CompatibleMetric
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Cauchy--Riemann operator on `W^{1,2}` of the strip

The Cauchy--Riemann operator `∂s + J ∂t` (`TauCeti.StripSobolev.cauchyRiemann`) acts on the
Sobolev space `W^{1,2}` of the strip with boundary values in `L₀` and `L₁`
(`TauCeti.StripSobolev.H1`), with values in `L²`, as the first-order operator
`TauCeti.jetOperator` of a constant coefficient. For disjoint isotropic `L₀` and
`L₁`, for instance a transverse pair of Lagrangian subspaces, the energy estimate
`TauCeti.exists_integral_norm_sq_add_partialDeriv_sq_strip_le_mul` bounds the `W^{1,2}` norm of
the jet of a test section by its Cauchy--Riemann image
(`TauCeti.StripSobolev.exists_norm_jetLp_le_mul_norm_cauchyRiemann_jetLp`). On `H1`, the operator is
bounded below: this is the case `A = 0` of the semi-Fredholm estimate below together with the
global `L²` bound from the energy estimate, via
`TauCeti.StripSobolev.exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL`. Hence it is
injective with closed range. This is the linearized operator
of the constant Floer strip at a transverse intersection point of two Lagrangian submanifolds, in
a unitary trivialization.

For transverse Lagrangian `L₀` and `L₁` it is moreover onto, hence an isomorphism
(`TauCeti.StripSobolev.isInvertible_cauchyRiemann`). Its range has no orthogonal complement
(`TauCeti.StripSobolev.eq_zero_of_forall_inner_cauchyRiemann_eq_zero`), by separation of
variables: `J d/dt` on paths `[0, 1] → V` with boundary values in `L₀` and `L₁` has an orthonormal
eigenbasis of smooth eigenfunctions with nonzero eigenvalues `λ`
(`TauCeti.Analysis.ODE.BoundaryValue.Eigenbasis`); on the product section `φ(s) e(t)` the
operator acts as `(φ' + λ φ) e`, so the pairing of an orthogonal section `η` with `e` on the
segments `{s} × [0, 1]` solves `A' = λ A` weakly with bounded local integrals, and vanishes; and
these pairings with a Hilbert basis determine `η`
(`TauCeti.Analysis.Sobolev.Strip.ProductSection`).

Adding a continuous zeroth-order term `A` that vanishes for `|s|` large, the operator
`∂s + J ∂t + A` (with coefficient field `TauCeti.StripSobolev.cauchyRiemannAddJetCoeff J A`) is no
longer bounded below in general, but the same energy estimate gives the semi-Fredholm estimate
`TauCeti.StripSobolev.HasSemiFredholmEstimate` with an error term on the compact piece where `A`
lives (`TauCeti.StripSobolev.exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff`). With
Rellich's theorem on the strip, Peetre's argument gives finite-dimensional kernel
(`TauCeti.StripSobolev.finiteDimensional_ker_jetOperator_cauchyRiemannAddJetCoeff`) and closed
range (`TauCeti.StripSobolev.isClosed_range_jetOperator_cauchyRiemannAddJetCoeff`). Joined to the
isomorphism `∂s + J ∂t` by the path `∂s + J ∂t + τ A`, it is Fredholm of index `0` at transverse
Lagrangian boundary conditions
(`TauCeti.StripSobolev.isFredholm_and_index_eq_zero_jetOperator_cauchyRiemannAddJetCoeff`).

## Main results

* `TauCeti.StripSobolev.exists_norm_le_mul_norm_cauchyRiemann`: on `W^{1,2}`, the Cauchy--Riemann
  operator with disjoint isotropic boundary subspaces is bounded below.
* `TauCeti.StripSobolev.ker_cauchyRiemann_eq_bot` and
  `TauCeti.StripSobolev.isClosed_range_cauchyRiemann`: it is injective with closed range.
* `TauCeti.StripSobolev.exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff`: the
  semi-Fredholm estimate for `∂s + J ∂t + A` with `A` compactly supported in `s`.
* `TauCeti.StripSobolev.finiteDimensional_ker_jetOperator_cauchyRiemannAddJetCoeff` and
  `TauCeti.StripSobolev.isClosed_range_jetOperator_cauchyRiemannAddJetCoeff`: its realization on
  `W^{1,2}` has finite-dimensional kernel and closed range.
* `TauCeti.StripSobolev.surjective_cauchyRiemann` and
  `TauCeti.StripSobolev.isInvertible_cauchyRiemann`: with transverse Lagrangian boundary subspaces
  the Cauchy--Riemann operator is onto, hence an isomorphism `W^{1,2} ≃ L²`.
* `TauCeti.StripSobolev.isFredholm_and_index_eq_zero_jetOperator_cauchyRiemannAddJetCoeff`:
  `∂s + J ∂t + A` with `A` compactly supported in `s` is Fredholm of index `0`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix B,
  on the energy identity, linear Lagrangian boundary integration by parts and the semi-Fredholm
  estimate (energy estimate plus a compact error term).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the semi-Fredholm estimate for the perturbed strip operator,
  and the invertibility of `∂s + A` at a nondegenerate end via the spectral decomposition of `A`.
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33 (the operators `J d/dt` with Lagrangian boundary conditions).
-/

public section

universe u

namespace TauCeti.StripSobolev

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology ENNReal
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V}

/-- The coefficient `(v, v_s, v_t) ↦ v_s + J v_t` of the Cauchy--Riemann operator `∂s + J ∂t`
on jets: the coefficient field `TauCeti.firstOrderJetCoeff` of `∂s + J ∂t + 0`. -/
noncomputable def cauchyRiemannJetCoeff (J : AlmostComplexStructure V) : V × V × V →L[ℝ] V :=
  firstOrderJetCoeff (LinearMap.toContinuousLinearMap J.toLinearMap) 0

@[simp]
theorem cauchyRiemannJetCoeff_apply (J : AlmostComplexStructure V) (v : V × V × V) :
    cauchyRiemannJetCoeff J v = v.2.1 + J v.2.2 := by
  simp [cauchyRiemannJetCoeff]

/-- On the jet `(ξ, ∂s ξ, ∂t ξ)` of a map, the coefficient gives `∂s ξ + J ∂t ξ`. -/
theorem cauchyRiemannJetCoeff_jet (J : AlmostComplexStructure V) (ξ : ℝ × ℝ → V)
    (z : ℝ × ℝ) :
    cauchyRiemannJetCoeff J (jet ξ z) =
      fderiv ℝ ξ z stdComplexLineReal + J (fderiv ℝ ξ z stdComplexLineImag) := by
  rw [cauchyRiemannJetCoeff_apply, jet_apply, stdComplexLineReal_eq, stdComplexLineImag_eq]

variable (J L₀ L₁) in
/-- The Cauchy--Riemann operator `∂s + J ∂t` from the Sobolev space `W^{1,2}` of the strip with
boundary values in `L₀` and `L₁` (`TauCeti.StripSobolev.H1`) to `L²(ℝ × [0, 1], V)`: the
first-order operator `TauCeti.jetOperator` of the constant coefficient field
`TauCeti.StripSobolev.cauchyRiemannJetCoeff J`, restricted to `H1`. -/
noncomputable def cauchyRiemann : H1 L₀ L₁ →L[ℝ] Lp V 2 stripMeasure :=
  (jetOperator 2 stripMeasure fun _ ↦ cauchyRiemannJetCoeff J).comp (H1 L₀ L₁).subtypeL

/-- The Cauchy--Riemann operator is the first-order operator of its constant coefficient field on
`L²` jets, restricted to `H1`. -/
theorem cauchyRiemann_apply (x : H1 L₀ L₁) :
    cauchyRiemann J L₀ L₁ x =
      jetOperator 2 stripMeasure (fun _ ↦ cauchyRiemannJetCoeff J)
        (x : Lp (V × V × V) 2 stripMeasure) :=
  (rfl)

/-- The Cauchy--Riemann operator acts pointwise on `L²` jets: `(v, v_s, v_t) ↦ v_s + J v_t`. -/
theorem coeFn_cauchyRiemann (x : H1 L₀ L₁) :
    cauchyRiemann J L₀ L₁ x =ᵐ[stripMeasure]
      fun z ↦ ((x : Lp (V × V × V) 2 stripMeasure) z).2.1 +
        J ((x : Lp (V × V × V) 2 stripMeasure) z).2.2 := by
  filter_upwards [coeFn_jetOperator (memLp_top_const (cauchyRiemannJetCoeff J))
    (x : Lp (V × V × V) 2 stripMeasure)] with z hz
  rw [cauchyRiemann_apply, hz, cauchyRiemannJetCoeff_apply]

/-- On the jet of a test section `ξ`, the Cauchy--Riemann operator is `∂s ξ + J ∂t ξ`. -/
theorem cauchyRiemann_jetLp_ae_eq (ξ : testSection L₀ L₁) :
    cauchyRiemann J L₀ L₁ ⟨jetLp 2 (testSection L₀ L₁) ξ, jetLp_mem_jetClosure ξ⟩ =ᵐ[stripMeasure]
      fun z ↦ fderiv ℝ (ξ : ℝ × ℝ → V) z stdComplexLineReal +
        J (fderiv ℝ (ξ : ℝ × ℝ → V) z stdComplexLineImag) := by
  filter_upwards [coeFn_cauchyRiemann (J := J)
    ⟨jetLp 2 (testSection L₀ L₁) ξ, jetLp_mem_jetClosure ξ⟩, coeFn_jetLp 2 ξ] with z h₁ h₂
  rw [h₁, h₂, ← cauchyRiemannJetCoeff_apply, cauchyRiemannJetCoeff_jet]

/-- The squared `L²` norm of the Cauchy--Riemann operator on the jet of a test section `ξ` is the
integral of `‖∂s ξ + J ∂t ξ‖²` over the strip. -/
theorem sq_norm_cauchyRiemann_jetLp (ξ : testSection L₀ L₁) :
    ‖cauchyRiemann J L₀ L₁ ⟨jetLp 2 (testSection L₀ L₁) ξ, jetLp_mem_jetClosure ξ⟩‖ ^ 2 =
      ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ‖fderiv ℝ (ξ : ℝ × ℝ → V) z stdComplexLineReal +
        J (fderiv ℝ (ξ : ℝ × ℝ → V) z stdComplexLineImag)‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [cauchyRiemann_jetLp_ae_eq (J := J) ξ] with z hz
  rw [hz]

omit [FiniteDimensional ℝ V] in
/-- A `C²` map of the plane vanishing for `|s|` large agrees, near every point of the strip
`ℝ × [0, 1]`, with a compactly supported `C²` map: multiply it by a bump function of `t` equal to
one near `[0, 1]`. -/
private theorem exists_hasCompactSupport_eventuallyEq_strip {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 2 ξ)
    {R : ℝ} (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) :
    ∃ η : ℝ × ℝ → V, ContDiff ℝ 2 η ∧ HasCompactSupport η ∧
      ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, η =ᶠ[𝓝 z] ξ := by
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  refine ⟨fun z ↦ χ z.2 • ξ z, (χ.contDiff.comp contDiff_snd).smul hξ, ?_, fun z hz ↦ ?_⟩
  · refine HasCompactSupport.intro (K := Icc (-R) R ×ˢ Metric.closedBall (1 / 2) 2)
      (isCompact_Icc.prod (isCompact_closedBall _ _)) fun z hz ↦ ?_
    rw [mem_prod, not_and_or] at hz
    rcases hz with hz | hz
    · rw [hR z.1 z.2 (not_le.1 (mt abs_le.1 hz)).le, smul_zero]
    · rw [Function.notMem_support.1 fun h ↦ hz (Metric.ball_subset_closedBall
        (χ.support_eq ▸ h)), zero_smul]
  · have h1 : χ =ᶠ[𝓝 z.2] 1 := χ.eventuallyEq_one_of_mem_ball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.2.1, hz.2.2, show χ.rIn = 3 / 2 from rfl]
    filter_upwards [h1.comp_tendsto continuous_snd.continuousAt] with w hw
    simp only [Function.comp_apply, Pi.one_apply] at hw
    rw [hw, one_smul]

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ω : SymplecticForm V} {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V}

/-- The energy estimate for `∂s + J ∂t` on the strip, for the test sections with transverse
isotropic boundary values, in the integral form of the semi-Fredholm estimate. -/
private theorem exists_setIntegral_energy_le_mul_setIntegral_cauchyRiemann
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁)
    (hL : Disjoint L₀ L₁) :
    ∃ C > 0, ∀ ξ ∈ testSection L₀ L₁,
      ∫ z in univ ×ˢ Icc (0 : ℝ) 1,
          (‖fderiv ℝ ξ z (1, 0)‖ ^ 2 + ‖fderiv ℝ ξ z (0, 1)‖ ^ 2 + ‖ξ z‖ ^ 2) ≤
        C * ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ‖fderiv ℝ ξ z (1, 0) + J (fderiv ℝ ξ z (0, 1))‖ ^ 2 := by
  obtain ⟨C, hC, hest⟩ := exists_integral_norm_sq_add_partialDeriv_sq_strip_le_mul hg hL₀ hL₁ hL
  refine ⟨C, hC, fun ξ hξS ↦ ?_⟩
  obtain ⟨hξ, h₀, h₁, R, hR⟩ := mem_testSection_iff.1 hξS
  -- On the strip, `ξ` agrees with a compactly supported `C²` map `η`.
  obtain ⟨η, hη, hc, hηξ⟩ := exists_hasCompactSupport_eventuallyEq_strip hξ hR
  have hP : MeasurableSet (univ ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Icc
  have hcongr (z : ℝ × ℝ) (hz : z ∈ univ ×ˢ Icc (0 : ℝ) 1) :
      η z = ξ z ∧ fderiv ℝ η z = fderiv ℝ ξ z :=
    ⟨(hηξ z hz).eq_of_nhds, (hηξ z hz).fderiv_eq⟩
  have hest' := hest η hη hc (fun s ↦ (hcongr (s, 0) ⟨mem_univ _, by norm_num⟩).1 ▸ h₀ s)
    (fun s ↦ (hcongr (s, 1) ⟨mem_univ _, by norm_num⟩).1 ▸ h₁ s)
  rw [stdComplexLineReal_eq, stdComplexLineImag_eq] at hest'
  refine Eq.trans_le ?_ (hest'.trans_eq ?_)
  · exact setIntegral_congr_fun hP fun z hz ↦ by
      simp only [(hcongr z hz).1, (hcongr z hz).2]
      ring
  · exact congrArg (C * ·) (setIntegral_congr_fun hP fun z hz ↦ by
      simp only [(hcongr z hz).2])

/-- The Cauchy--Riemann estimate on the jets of test sections: with transverse isotropic boundary
conditions, `‖ξ‖_{W^{1,2}} ≤ C ‖∂s ξ + J ∂t ξ‖_{L²}` for every test section `ξ`, with `C`
independent of `ξ`. -/
theorem exists_norm_jetLp_le_mul_norm_cauchyRiemann_jetLp (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hL : Disjoint L₀ L₁) :
    ∃ C, ∀ ξ : testSection L₀ L₁,
      ‖jetLp 2 (testSection L₀ L₁) ξ‖ ≤
        C * ‖cauchyRiemann J L₀ L₁ ⟨jetLp 2 (testSection L₀ L₁) ξ, jetLp_mem_jetClosure ξ⟩‖ := by
  obtain ⟨C, hC, hest⟩ := exists_setIntegral_energy_le_mul_setIntegral_cauchyRiemann hg hL₀ hL₁ hL
  refine ⟨√C, fun ξ ↦ ?_⟩
  have hsq : ‖jetLp 2 (testSection L₀ L₁) ξ‖ ^ 2 ≤
      (√C * ‖cauchyRiemann J L₀ L₁
        ⟨jetLp 2 (testSection L₀ L₁) ξ, jetLp_mem_jetClosure ξ⟩‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC.le, sq_norm_cauchyRiemann_jetLp, stdComplexLineReal_eq,
      stdComplexLineImag_eq]
    exact (sq_norm_jetLp_le_integral ξ
      ((mem_testSection_iff.1 ξ.property).1.of_le (by norm_num))).trans (hest ξ ξ.property)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end InnerProductSpace

/-! ### Compactly supported zeroth-order perturbations -/

variable (J) in
/-- The coefficient field `z ↦ ((v, v_s, v_t) ↦ v_s + J v_t + A z v)` on jets of the operator
`∂s + J ∂t + A` with zeroth-order term `A`. -/
noncomputable def cauchyRiemannAddJetCoeff (A : ℝ × ℝ → V →L[ℝ] V) (z : ℝ × ℝ) :
    V × V × V →L[ℝ] V :=
  firstOrderJetCoeff (LinearMap.toContinuousLinearMap J.toLinearMap) (A z)

@[simp]
theorem cauchyRiemannAddJetCoeff_apply (A : ℝ × ℝ → V →L[ℝ] V) (z : ℝ × ℝ) (v : V × V × V) :
    cauchyRiemannAddJetCoeff J A z v = v.2.1 + J v.2.2 + A z v.1 :=
  firstOrderJetCoeff_apply _ _ v

/-- On the jet `(ξ, ∂s ξ, ∂t ξ)` of a map, the coefficient field gives `∂s ξ + J ∂t ξ + A ξ`. -/
theorem cauchyRiemannAddJetCoeff_jet (J : AlmostComplexStructure V) (A : ℝ × ℝ → V →L[ℝ] V)
    (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    cauchyRiemannAddJetCoeff J A z (jet ξ z) =
      fderiv ℝ ξ z stdComplexLineReal + J (fderiv ℝ ξ z stdComplexLineImag) + A z (ξ z) := by
  simp [jet_apply, stdComplexLineReal_eq, stdComplexLineImag_eq]

/-- Without zeroth-order term, the coefficient field is the constant coefficient of `∂s + J ∂t`. -/
@[simp]
theorem cauchyRiemannAddJetCoeff_zero (J : AlmostComplexStructure V) :
    cauchyRiemannAddJetCoeff J 0 = fun _ ↦ cauchyRiemannJetCoeff J :=
  funext fun _ ↦ by rw [cauchyRiemannAddJetCoeff, cauchyRiemannJetCoeff, Pi.zero_apply]

/-- A continuous zeroth-order term gives a continuous coefficient field. -/
theorem continuous_cauchyRiemannAddJetCoeff {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A) :
    Continuous (cauchyRiemannAddJetCoeff J A) :=
  continuous_iff_continuousAt.2 fun _ ↦ continuousAt_firstOrderJetCoeff continuousAt_const
    hA.continuousAt

/-- A continuous zeroth-order term vanishing for `|s| > T` gives an essentially bounded coefficient
field on the strip. -/
theorem memLp_cauchyRiemannAddJetCoeff {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A) {T : ℝ}
    (hAT : ∀ z : ℝ × ℝ, T < |z.1| → A z = 0) :
    MemLp (cauchyRiemannAddJetCoeff J A) ∞ stripMeasure := by
  have h : cauchyRiemannAddJetCoeff J A =
      fun z ↦ cauchyRiemannJetCoeff J + (A z).comp (ContinuousLinearMap.fst ℝ V (V × V)) :=
    funext fun z ↦ ContinuousLinearMap.ext fun v ↦ by simp [add_assoc]
  rw [h]
  exact (memLp_top_const (cauchyRiemannJetCoeff J)).add (memLp_stripMeasure_of_continuous
    (u := fun z ↦ (A z).comp (ContinuousLinearMap.fst ℝ V (V × V)))
    (hA.clm_comp continuous_const) (R := T) (fun z hz ↦ by simp [hAT z hz]) ∞)

/-- The Cauchy--Riemann defect `∂s ξ + J ∂t ξ` of a `C¹` section `ξ` vanishing for `|s| > R` is
bounded in `L²` of the strip by `D ξ = ∂s ξ + J ∂t ξ + A ξ` and by `ξ` on the piece
`[-T, T] × [0, 1]` outside which `A` vanishes, where `‖A‖ ≤ B` on the strip. -/
private theorem setIntegral_cauchyRiemann_le {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A)
    {B T : ℝ} (hB : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ‖A z‖ ≤ B)
    (hAT : ∀ z : ℝ × ℝ, T < |z.1| → A z = 0) {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) {R : ℝ}
    (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) :
    ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ‖fderiv ℝ ξ z (1, 0) + J (fderiv ℝ ξ z (0, 1))‖ ^ 2 ≤
      2 * (∫ z in univ ×ˢ Icc (0 : ℝ) 1, ‖cauchyRiemannAddJetCoeff J A z (jet ξ z)‖ ^ 2) +
        2 * B ^ 2 * ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2 := by
  set P : Set (ℝ × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
  set K : Set (ℝ × ℝ) := Icc (-T) T ×ˢ Icc (0 : ℝ) 1
  have hK : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  -- The integrands are continuous and vanish for `|s| > R`.
  have hd := hξ.continuous_fderiv one_ne_zero
  have hiF : IntegrableOn (fun z ↦ ‖cauchyRiemannAddJetCoeff J A z (jet ξ z)‖ ^ 2) P :=
    integrable_of_jet_eq_zero hR
      (((continuous_cauchyRiemannAddJetCoeff hA).clm_apply (continuous_jet hξ)).norm.pow 2)
      fun z hz ↦ by simp [hz]
  have hiG : IntegrableOn (fun z ↦ ‖ξ z‖ ^ 2) P := integrable_norm_sq_of_continuous hξ.continuous hR
  have hiD : IntegrableOn (fun z ↦ ‖fderiv ℝ ξ z (1, 0) + J (fderiv ℝ ξ z (0, 1))‖ ^ 2) P :=
    integrable_of_jet_eq_zero hR
      (((hd.clm_apply continuous_const).add ((LinearMap.toContinuousLinearMap
        J.toLinearMap).continuous.comp (hd.clm_apply continuous_const))).norm.pow 2)
      fun z hz ↦ by simp_all [jet_apply]
  -- Pointwise, `∂s ξ + J ∂t ξ = D ξ - A ξ`, and `A ξ` lives on `[-T, T] × [0, 1]`.
  have hpt : ∀ z ∈ P, ‖fderiv ℝ ξ z (1, 0) + J (fderiv ℝ ξ z (0, 1))‖ ^ 2 ≤
      2 * ‖cauchyRiemannAddJetCoeff J A z (jet ξ z)‖ ^ 2 +
        2 * B ^ 2 * K.indicator (fun z ↦ ‖ξ z‖ ^ 2) z := by
    intro z hz
    have hsplit : fderiv ℝ ξ z (1, 0) + J (fderiv ℝ ξ z (0, 1)) =
        cauchyRiemannAddJetCoeff J A z (jet ξ z) - A z (ξ z) := by
      rw [cauchyRiemannAddJetCoeff_jet, stdComplexLineReal_eq, stdComplexLineImag_eq]
      abel
    have hAξ : ‖A z (ξ z)‖ ^ 2 ≤ B ^ 2 * K.indicator (fun z ↦ ‖ξ z‖ ^ 2) z := by
      by_cases hzK : z ∈ K
      · rw [indicator_of_mem hzK, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((A z).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hB z hz) (norm_nonneg _))) 2
      · have hzT : T < |z.1| := by
          by_contra h
          exact hzK ⟨abs_le.1 (not_lt.1 h), hz.2⟩
        rw [hAT z hzT, indicator_of_notMem hzK]
        simp
    have hsub := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (cauchyRiemannAddJetCoeff J A z (jet ξ z)) (A z (ξ z))) 2
    rw [hsplit]
    nlinarith [sq_nonneg (‖cauchyRiemannAddJetCoeff J A z (jet ξ z)‖ - ‖A z (ξ z)‖)]
  have hiK := (hiG.indicator hK).const_mul (2 * B ^ 2)
  refine (setIntegral_mono_on hiD ((hiF.const_mul 2).add hiK)
    (MeasurableSet.univ.prod measurableSet_Icc) hpt).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hiF.const_mul 2) hiK, integral_const_mul, integral_const_mul,
    setIntegral_indicator hK, inter_eq_right.2 (prod_mono (subset_univ _) subset_rfl)]

section InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ω : SymplecticForm V} {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V}

/-- **The semi-Fredholm estimate for `∂s + J ∂t + A` on the strip.** Let `J` be compatible with
`ω` in the inner product of `V`, let `L₀`, `L₁` be isotropic subspaces with `L₀ ∩ L₁ = 0`, for
instance a transverse pair of Lagrangian subspaces, and let `A` be a continuous zeroth-order term
vanishing for `|s| > T`. Then the operator `∂s + J ∂t + A` satisfies the semi-Fredholm estimate
on the test sections with boundary values in `L₀` and `L₁`, with error term on
`[-T, T] × [0, 1]`. This follows McDuff--Salamon, Appendix B, and Salamon, Lecture 2. -/
theorem exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁)
    (hL : Disjoint L₀ L₁) {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A) {T : ℝ}
    (hAT : ∀ z : ℝ × ℝ, T < |z.1| → A z = 0) :
    ∃ C, HasSemiFredholmEstimate L₀ L₁ (cauchyRiemannAddJetCoeff J A) C T := by
  -- The energy estimate for `∂s + J ∂t` controls everything up to `A ξ`, which lives on
  -- `[-T, T] × [0, 1]`.
  obtain ⟨C, hC, hest⟩ := exists_setIntegral_energy_le_mul_setIntegral_cauchyRiemann hg hL₀ hL₁ hL
  obtain ⟨B, -, hB⟩ := exists_forall_mem_strip_norm_le hA hAT
  refine ⟨2 * C * (1 + B ^ 2), hasSemiFredholmEstimate_iff.2 fun ξ hξ2 h₀ h₁ a b _ hvan ↦ ?_⟩
  -- A section vanishing for `s ∉ (a, b)` vanishes for `|s| ≥ |a| + |b|`.
  have hR : ∀ s t, |a| + |b| ≤ |s| → ξ (s, t) = 0 := fun s t hs ↦ hvan s t fun h ↦
    not_lt.2 hs (abs_lt.2 ⟨by linarith [neg_abs_le a, abs_nonneg b, h.1],
      by linarith [le_abs_self b, abs_nonneg a, h.2]⟩)
  have hξS : ξ ∈ testSection L₀ L₁ := mem_testSection_iff.2 ⟨hξ2, h₀, h₁, _, hR⟩
  have hξ : ContDiff ℝ 1 ξ := hξ2.of_le (by norm_num)
  have hD := setIntegral_cauchyRiemann_le (J := J) hA hB hAT hξ hR
  rw [integral_strip_eq_setIntegral_Icc_of_jet_eq_zero
    (F := fun z ↦ ‖cauchyRiemannAddJetCoeff J A z (jet ξ z)‖ ^ 2) hvan
    fun z hz ↦ by simp [hz]] at hD
  -- The energy over `[a, b] × [0, 1]` is at most the energy over the strip.
  have hQ := setIntegral_mono_set (μ := volume) (s := Icc a b ×ˢ Icc (0 : ℝ) 1)
    (t := univ ×ˢ Icc (0 : ℝ) 1)
    (f := fun z ↦ ‖fderiv ℝ ξ z (1, 0)‖ ^ 2 + ‖fderiv ℝ ξ z (0, 1)‖ ^ 2 + ‖ξ z‖ ^ 2)
    (integrable_of_jet_eq_zero hR (continuous_norm_partialDeriv_sq_add_norm_sq hξ)
      fun _ ↦ norm_partialDeriv_sq_add_norm_sq_eq_zero_of_jet_eq_zero)
    (Eventually.of_forall fun z ↦ by positivity)
    (Eventually.of_forall (prod_mono (subset_univ _) subset_rfl))
  have hFnn : 0 ≤ ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖cauchyRiemannAddJetCoeff J A z (jet ξ z)‖ ^ 2 :=
    integral_nonneg fun z ↦ by positivity
  have hGnn : 0 ≤ ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2 :=
    integral_nonneg fun z ↦ by positivity
  refine (hQ.trans (hest ξ hξS)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hD hC.le,
    mul_nonneg (mul_nonneg hC.le (sq_nonneg B)) hFnn, mul_nonneg hC.le hGnn]

/-- **`∂s + J ∂t + A` has finite-dimensional kernel on `W^{1,2}` of the strip.** With `J`
compatible with `ω`, transverse isotropic boundary subspaces `L₀`, `L₁` and a continuous
zeroth-order term `A` vanishing for `|s|` large, the operator `∂s + J ∂t + A` from the Sobolev
space `W^{1,2}` of the strip with boundary values in `L₀` and `L₁` to `L²` has finite-dimensional
kernel, by Peetre's argument. -/
theorem finiteDimensional_ker_jetOperator_cauchyRiemannAddJetCoeff
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁)
    (hL : Disjoint L₀ L₁) {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A) {T : ℝ}
    (hAT : ∀ z : ℝ × ℝ, T < |z.1| → A z = 0) :
    FiniteDimensional ℝ
      ((jetOperator 2 stripMeasure (cauchyRiemannAddJetCoeff J A)).comp
        (H1 L₀ L₁).subtypeL).ker := by
  obtain ⟨C, hC⟩ := exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff hg hL₀ hL₁ hL hA hAT
  exact finiteDimensional_ker_jetOperator_comp_subtypeL (memLp_cauchyRiemannAddJetCoeff hA hAT) hC

/-- **`∂s + J ∂t + A` has closed range on `W^{1,2}` of the strip**, under the hypotheses of
`TauCeti.StripSobolev.finiteDimensional_ker_jetOperator_cauchyRiemannAddJetCoeff`. -/
theorem isClosed_range_jetOperator_cauchyRiemannAddJetCoeff
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫) (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁)
    (hL : Disjoint L₀ L₁) {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A) {T : ℝ}
    (hAT : ∀ z : ℝ × ℝ, T < |z.1| → A z = 0) :
    IsClosed
      (((jetOperator 2 stripMeasure (cauchyRiemannAddJetCoeff J A)).comp
        (H1 L₀ L₁).subtypeL).range :
        Set (Lp V 2 stripMeasure)) := by
  obtain ⟨C, hC⟩ := exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff hg hL₀ hL₁ hL hA hAT
  exact isClosed_range_jetOperator_comp_subtypeL (memLp_cauchyRiemannAddJetCoeff hA hAT) hC

/-- **The Cauchy--Riemann operator of the strip with transverse isotropic boundary conditions is
bounded below.** Let `J` be compatible with `ω` in the inner product of `V`, and let `L₀`, `L₁` be
isotropic subspaces with `L₀ ∩ L₁ = 0`, for instance a transverse pair of Lagrangian subspaces.
Then `‖x‖ ≤ C ‖(∂s + J ∂t) x‖` for every `x` in the Sobolev space `W^{1,2}` of the strip with
boundary values in `L₀` and `L₁`. -/
theorem exists_norm_le_mul_norm_cauchyRiemann (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hL : Disjoint L₀ L₁) :
    ∃ C, ∀ x : H1 L₀ L₁, ‖x‖ ≤ C * ‖cauchyRiemann J L₀ L₁ x‖ := by
  obtain ⟨C, -, hest⟩ := exists_setIntegral_energy_le_mul_setIntegral_cauchyRiemann hg hL₀ hL₁ hL
  -- The semi-Fredholm estimate for `A = 0`, together with the global `L²` bound from the energy
  -- estimate, gives the bound below by Peetre's argument.
  obtain ⟨C', hC'⟩ := exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff hg hL₀ hL₁ hL
    (A := 0) continuous_const (T := 0) fun _ _ ↦ rfl
  rw [cauchyRiemannAddJetCoeff_zero] at hC'
  obtain ⟨K, hK⟩ := exists_forall_norm_le_mul_norm_jetOperator_comp_subtypeL
    (memLp_top_const (cauchyRiemannJetCoeff J)) hC' (C' := C) fun ξ ↦ by
      obtain ⟨hξ2, -, -, R, hR⟩ := mem_testSection_iff.1 ξ.property
      have hξ : ContDiff ℝ 1 (ξ : ℝ × ℝ → V) := hξ2.of_le (by norm_num)
      refine (integral_mono (integrable_norm_sq_of_continuous hξ.continuous hR)
        (integrable_of_jet_eq_zero hR (continuous_norm_partialDeriv_sq_add_norm_sq hξ)
        fun _ ↦ norm_partialDeriv_sq_add_norm_sq_eq_zero_of_jet_eq_zero) fun z ↦
          le_add_of_nonneg_left (by positivity)).trans ?_
      simpa only [cauchyRiemannJetCoeff_jet, stdComplexLineReal_eq, stdComplexLineImag_eq] using
        hest ξ ξ.property
  exact ⟨K, fun x ↦ by
    simpa only [cauchyRiemann_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
      using hK x⟩

/-- With transverse isotropic boundary conditions the Cauchy--Riemann operator on `W^{1,2}` of the
strip is injective. -/
theorem ker_cauchyRiemann_eq_bot (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hL : Disjoint L₀ L₁) :
    (cauchyRiemann J L₀ L₁).ker = ⊥ := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_cauchyRiemann hg hL₀ hL₁ hL
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ norm_le_zero_iff.1 ?_
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
  have h := hC x
  rwa [hx, norm_zero, mul_zero] at h

/-- With transverse isotropic boundary conditions the Cauchy--Riemann operator on `W^{1,2}` of the
strip has closed range. -/
theorem isClosed_range_cauchyRiemann (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hL : Disjoint L₀ L₁) :
    IsClosed (Set.range (cauchyRiemann J L₀ L₁)) := by
  obtain ⟨C, hC⟩ := exists_norm_le_mul_norm_cauchyRiemann hg hL₀ hL₁ hL
  refine ((cauchyRiemann J L₀ L₁).antilipschitz_of_bound (K := C.toNNReal) fun x ↦
    (hC x).trans ?_).isClosed_range (cauchyRiemann J L₀ L₁).uniformContinuous
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _)

end InnerProductSpace

/-! ### Surjectivity at transverse Lagrangian boundary conditions -/

section Surjective

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {ω : SymplecticForm V} {J : AlmostComplexStructure V} {L₀ L₁ : Submodule ℝ V}

local notation "μ₁" => (volume.restrict (Ioc (0 : ℝ) 1))

/-- **Eigenfunctions of `J d/dt` at transverse Lagrangian boundary conditions.** With `J`
compatible with `ω` and `L₀`, `L₁` transverse Lagrangian subspaces, `L²((0, 1], V)` has a Hilbert
basis `b` of functions agreeing on `(0, 1]` with solutions of `e' = -λ J e` on the line, that is
`J e' = λ e`, with `λ ≠ 0`, `e 0 ∈ L₀` and `e 1 ∈ L₁`. -/
private theorem exists_hilbertBasis_hasDerivAt_eq_neg_smul (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (Lp V 2 μ₁)) (e : ι → ℝ → V) (lam : ι → ℝ), ∀ i,
      lam i ≠ 0 ∧ (∀ t, HasDerivAt (e i) ((-lam i) • J (e i t)) t) ∧ e i 0 ∈ L₀ ∧ e i 1 ∈ L₁ ∧
        (b i : ℝ → V) =ᵐ[μ₁] e i := by
  set Jc : V →L[ℝ] V := LinearMap.toContinuousLinearMap J.toLinearMap
  have hJJ (v : V) : Jc (Jc v) = -v := J.apply_apply v
  have hJinv : Jc.IsInvertible := ContinuousLinearMap.isInvertible_iff_bijective.2
    ⟨fun a b hab ↦ by simpa [hJJ] using congrArg (fun v ↦ -Jc v) hab,
      fun v ↦ ⟨-Jc v, by simp [hJJ]⟩⟩
  have hiso {L : Submodule ℝ V} (hL' : ω.IsLagrangian L) : ∀ u ∈ L, ∀ v ∈ L, ⟪Jc u, v⟫ = 0 :=
    fun u hu v hv ↦ by
      rw [show Jc u = J u from rfl, SymplecticForm.inner_apply_left_eq_of_apply_apply_eq_inner hg]
      exact SymplecticForm.mem_orthogonal_iff.1
        (SymplecticForm.isIsotropic_iff_le.1 hL'.isIsotropic hv) u hu
  have hdim : Module.finrank ℝ L₀ + Module.finrank ℝ L₁ = Module.finrank ℝ V := by
    have h₀ := hL₀.two_mul_finrank
    have h₁ := hL₁.two_mul_finrank
    omega
  have hSymm : ∀ᵐ t ∂μ₁, ∀ u v : V,
      ⟪(0 : Lp (V →L[ℝ] V) ∞ μ₁) t u, Jc v⟫ = ⟪Jc u, (0 : Lp (V →L[ℝ] V) ∞ μ₁) t v⟫ :=
    (Lp.coeFn_zero ..).mono fun t ht u v ↦ by
      rw [ht]
      simp
  obtain ⟨ι, b, x, lam, c, hc, hx⟩ :=
    PathSobolev.exists_hilbertBasis_compLpL_comp_boundaryValueOperator_eq_smul
      (SymplecticForm.inner_apply_left_eq_neg_of_apply_apply_eq_inner hg) hJinv (hiso hL₀)
      (hiso hL₁) hSymm (PathSobolev.isInvertible_boundaryValueOperator_zero hL hdim)
  suffices key : ∀ i, ∃ e : ℝ → V, lam i ≠ 0 ∧ (∀ t, HasDerivAt e ((-lam i) • J (e t)) t) ∧
      e 0 ∈ L₀ ∧ e 1 ∈ L₁ ∧ (b i : ℝ → V) =ᵐ[μ₁] e by
    choose e he using key
    exact ⟨ι, b, e, lam, he⟩
  intro i
  obtain ⟨hxb, hcl, hxl⟩ := hx i
  -- `J x' = λ x` in `L²` gives `x' = -λ J x`, so `x` is a classical solution of `e' = -λ J e`.
  have hd : PathSobolev.derivL L₀ L₁ (x i) =
      ((-lam i) • Jc).compLpL 2 μ₁ (PathSobolev.valueL L₀ L₁ (x i)) := by
    rw [ContinuousLinearMap.comp_apply, PathSobolev.boundaryValueOperator_apply, map_zero,
      zero_apply, sub_zero, ← hxb] at hxl
    have hxl' := congrArg (fun y : Lp V 2 μ₁ ↦ (y : ℝ → V)) hxl
    refine Lp.ext ?_
    filter_upwards [Jc.coeFn_compLpL (p := 2) (PathSobolev.derivL L₀ L₁ (x i)),
      ((-lam i) • Jc).coeFn_compLpL (p := 2) (PathSobolev.valueL L₀ L₁ (x i)),
      Lp.coeFn_smul (lam i) (PathSobolev.valueL L₀ L₁ (x i))] with t h1 h2 h3
    have h6 := congrArg Jc (show Jc ((PathSobolev.derivL L₀ L₁ (x i) : ℝ → V) t) =
        lam i • (PathSobolev.valueL L₀ L₁ (x i) : ℝ → V) t by rw [← h1, hxl', h3, Pi.smul_apply])
    rw [hJJ, map_smul] at h6
    rw [h2, smul_apply, neg_smul, ← h6, neg_neg]
  obtain ⟨e, he, he₀, he₁, hve⟩ :=
    PathSobolev.exists_hasDerivAt_and_valueL_ae_eq_of_derivL_eq hL hdim hd
  exact ⟨e, fun h0 ↦ by rw [h0, abs_zero] at hcl; linarith, he, he₀, he₁, hxb ▸ hve⟩

omit [FiniteDimensional ℝ V] in
/-- On the product section `φ(s) e(t)`, for a solution `e` of `e' = -λ J e`, the Cauchy--Riemann
operator acts by `(φ' + λ φ) e`. -/
private theorem fderiv_smul_add_apply_fderiv_smul_of_hasDerivAt {e : ℝ → V} {lam : ℝ}
    (he : ∀ t, HasDerivAt e ((-lam) • J (e t)) t) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (z : ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ ↦ φ z.1 • e z.2) z stdComplexLineReal +
        J (fderiv ℝ (fun z : ℝ × ℝ ↦ φ z.1 • e z.2) z stdComplexLineImag) =
      (deriv φ z.1 + lam * φ z.1) • e z.2 := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ φ w.1) (deriv φ z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (hφ z.1).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst
  have h2 := (he z.2).hasFDerivAt.comp z (hasFDerivAt_snd (p := z))
  have h : HasFDerivAt (fun w : ℝ × ℝ ↦ φ w.1 • e w.2) _ z := h1.smul h2
  rw [h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', stdComplexLineReal_fst, stdComplexLineReal_snd,
    stdComplexLineImag_fst, stdComplexLineImag_snd, smul_eq_mul, mul_one, mul_zero, zero_smul,
    one_smul, smul_zero, zero_add, add_zero, J.apply_smul, J.apply_apply]
  module

/-- **The slice pairing with an eigenmode vanishes.** If `e` solves `e' = -λ J e` with `λ ≠ 0`,
`e 0 ∈ L₀` and `e 1 ∈ L₁`, and `η` is orthogonal to the range of `∂s + J ∂t`, then the slice
pairing `A(s) = ∫₀¹ ⟪e, η(s, ·)⟫` vanishes almost everywhere: on the test sections `φ(s) e(t)` the
orthogonality says that `A` solves `A' = λ A` weakly, and `A` has uniformly bounded integrals
over unit intervals. -/
private theorem slice_inner_ae_eq_zero_of_hasDerivAt {e : ℝ → V} {lam : ℝ} (hlam : lam ≠ 0)
    (he : ∀ t, HasDerivAt e ((-lam) • J (e t)) t) (he₀ : e 0 ∈ L₀) (he₁ : e 1 ∈ L₁)
    {η : Lp V 2 stripMeasure} (h : ∀ x, ⟪cauchyRiemann J L₀ L₁ x, η⟫ = 0) :
    (fun s ↦ ∫ t in Icc (0 : ℝ) 1, ⟪e t, (η : ℝ × ℝ → V) (s, t)⟫) =ᵐ[volume] 0 := by
  have hη : MemLp (η : ℝ × ℝ → V) 2 stripMeasure := Lp.memLp η
  have he2 : ContDiff ℝ 2 e := contDiff_succ_of_hasDerivAt_clm_apply (n := 1)
    (A := fun _ ↦ (-lam) • LinearMap.toContinuousLinearMap J.toLinearMap) contDiff_const he
  have hec : Continuous e := he2.continuous
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hec.continuousOn
  refine (locallyIntegrable_slice_inner hη hec).ae_eq_zero_of_integral_deriv_add_mul_smul_eq_zero
    hlam (M := (B ^ 2 + ∫ z, ‖(η : ℝ × ℝ → V) z‖ ^ 2 ∂stripMeasure) / 2)
    (fun n ↦ by
      simpa [Real.norm_eq_abs] using integral_abs_slice_inner_le hη hec hB
        (a := n) (b := n + 1) (by linarith))
    fun φ hφ hφc ↦ ?_
  -- Test the orthogonality against the product section `φ(s) e(t)`.
  obtain ⟨R, -, hR⟩ := hφc.exists_pos_le_norm
  have hξ : (fun z : ℝ × ℝ ↦ φ z.1 • e z.2) ∈ testSection L₀ L₁ :=
    mem_testSection_iff.2 ⟨((hφ.of_le (by simp)).comp contDiff_fst).smul (he2.comp contDiff_snd),
      fun s ↦ L₀.smul_mem _ he₀, fun s ↦ L₁.smul_mem _ he₁, R,
      fun s t hs ↦ by simp [hR s (by rwa [Real.norm_eq_abs])]⟩
  have h0 := h ⟨jetLp 2 (testSection L₀ L₁) ⟨_, hξ⟩, jetLp_mem_jetClosure _⟩
  rw [L2.inner_def, integral_congr_ae
    (g := fun z ↦ ⟪(deriv φ z.1 + lam * φ z.1) • e z.2, (η : ℝ × ℝ → V) z⟫)
    ((cauchyRiemann_jetLp_ae_eq (J := J) ⟨_, hξ⟩).mono fun z hz ↦ by
      rw [hz]
      exact congrArg (fun v ↦ ⟪v, (η : ℝ × ℝ → V) z⟫)
        (fderiv_smul_add_apply_fderiv_smul_of_hasDerivAt he (hφ.differentiable (by simp)) z))]
    at h0
  simp_rw [smul_eq_mul]
  rw [← integral_inner_smul_eq_integral_mul_slice hη (φ := fun s ↦ deriv φ s + lam * φ s)
    ((hφ.continuous_deriv (by simp)).add (continuous_const.mul hφ.continuous))
    (hφc.deriv.add (hφc.smul_left (f := fun _ ↦ lam))) hec]
  exact h0

/-- **The Cauchy--Riemann operator of the strip has no cokernel.** Let `J` be compatible with `ω`
in the inner product of `V`, and let `L₀`, `L₁` be transverse Lagrangian subspaces. If a square
integrable section `η` of the strip is `L²`-orthogonal to `(∂s + J ∂t) x` for every `x` in the
Sobolev space `W^{1,2}` of the strip with boundary values in `L₀` and `L₁`, then `η = 0`.

The proof separates variables. The operator `J d/dt` on paths `[0, 1] → V` with boundary values in
`L₀` and `L₁` has an orthonormal eigenbasis of `L²((0, 1], V)` with nonzero eigenvalues `λ`
(`TauCeti.PathSobolev.exists_hilbertBasis_compLpL_comp_boundaryValueOperator_eq_smul`), whose
members are smooth solutions `e` of `J e' = λ e` with `e 0 ∈ L₀`, `e 1 ∈ L₁`
(`TauCeti.PathSobolev.exists_hasDerivAt_and_valueL_ae_eq_of_derivL_eq`). On the test section
`φ(s) e(t)` the operator acts as `(φ' + λ φ) e`, so the slice pairing `s ↦ ∫₀¹ ⟪e, η(s, ·)⟫` is a
distributional solution of `A' = λ A` with uniformly bounded integrals over unit intervals, hence
zero (`MeasureTheory.LocallyIntegrable.ae_eq_zero_of_integral_deriv_add_mul_smul_eq_zero`). The
slice pairings with a Hilbert basis vanishing, `η` vanishes
(`TauCeti.StripSobolev.ae_eq_zero_of_forall_slice_inner_ae_eq_zero`). -/
theorem eq_zero_of_forall_inner_cauchyRiemann_eq_zero (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁)
    {η : Lp V 2 stripMeasure} (h : ∀ x, ⟪cauchyRiemann J L₀ L₁ x, η⟫ = 0) : η = 0 := by
  obtain ⟨ι, b, e, lam, he⟩ := exists_hilbertBasis_hasDerivAt_eq_neg_smul hg hL₀ hL₁ hL
  refine Lp.ext ((ae_eq_zero_of_forall_slice_inner_ae_eq_zero (Lp.memLp η) b fun i ↦ ?_).trans
    (Lp.coeFn_zero ..).symm)
  obtain ⟨hlam, hde, he₀, he₁, hbe⟩ := he i
  -- The slice pairings with `b i` and with `e i` agree.
  have hbe' : (b i : ℝ → V) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] e i :=
    (ae_restrict_congr_set Ioc_ae_eq_Icc).1 hbe
  have hslice : (fun s ↦ ∫ t in Icc (0 : ℝ) 1, ⟪(b i : ℝ → V) t, (η : ℝ × ℝ → V) (s, t)⟫) =
      fun s ↦ ∫ t in Icc (0 : ℝ) 1, ⟪e i t, (η : ℝ × ℝ → V) (s, t)⟫ :=
    funext fun s ↦ integral_congr_ae (hbe'.mono fun t ht ↦
      congrArg (fun v ↦ ⟪v, (η : ℝ × ℝ → V) (s, t)⟫) ht)
  rw [hslice]
  exact slice_inner_ae_eq_zero_of_hasDerivAt hlam hde he₀ he₁ h

/-- **The Cauchy--Riemann operator of the strip is onto** at transverse Lagrangian boundary
conditions: with `J` compatible with `ω` in the inner product, every `f ∈ L²(ℝ × [0, 1], V)` is
`∂s ξ + J ∂t ξ` for some `ξ` in the Sobolev space `W^{1,2}` of the strip with boundary values in
`L₀` and `L₁`. The range is closed (`TauCeti.StripSobolev.isClosed_range_cauchyRiemann`) and has
no orthogonal complement (`TauCeti.StripSobolev.eq_zero_of_forall_inner_cauchyRiemann_eq_zero`). -/
theorem surjective_cauchyRiemann (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁) :
    Function.Surjective (cauchyRiemann J L₀ L₁) := by
  set K := LinearMap.range (cauchyRiemann J L₀ L₁ : H1 L₀ L₁ →ₗ[ℝ] Lp V 2 stripMeasure)
  have hK : Kᗮ = ⊥ := (Submodule.eq_bot_iff _).2 fun η hη ↦
    eq_zero_of_forall_inner_cauchyRiemann_eq_zero hg hL₀ hL₁ hL fun x ↦
      (Submodule.mem_orthogonal _ η).1 hη _ (LinearMap.mem_range_self _ x)
  have hcl : IsClosed (K : Set (Lp V 2 stripMeasure)) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
    exact isClosed_range_cauchyRiemann hg hL₀.isIsotropic hL₁.isIsotropic hL
  have hKtop : K = ⊤ := by
    rw [← hcl.submodule_topologicalClosure_eq]
    exact Submodule.topologicalClosure_eq_top_iff.2 hK
  exact LinearMap.range_eq_top.1 hKtop

/-- **The Cauchy--Riemann operator of the strip is an isomorphism** from the Sobolev space
`W^{1,2}` of the strip with boundary values in transverse Lagrangian subspaces `L₀` and `L₁`
onto `L²(ℝ × [0, 1], V)`, for `J` compatible with `ω` in the inner product. This is the
linearized operator of the constant Floer strip at a transverse intersection point of two
Lagrangian submanifolds, in a unitary trivialization. -/
theorem isInvertible_cauchyRiemann (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁) :
    (cauchyRiemann J L₀ L₁).IsInvertible :=
  ContinuousLinearMap.isInvertible_iff_bijective.2
    ⟨LinearMap.ker_eq_bot.1 (ker_cauchyRiemann_eq_bot hg hL₀.isIsotropic hL₁.isIsotropic hL),
      surjective_cauchyRiemann hg hL₀ hL₁ hL⟩

/-- The coefficient fields of `∂s + J ∂t + τ A` are Lipschitz in `τ` on the strip, with constant a
bound `B` of `A` there. -/
private theorem dist_cauchyRiemannAddJetCoeff_smul_le {A : ℝ × ℝ → V →L[ℝ] V} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, ‖A z‖ ≤ B) (x y : ℝ) {z : ℝ × ℝ}
    (hz : z.2 ∈ Icc (0 : ℝ) 1) :
    dist (cauchyRiemannAddJetCoeff J (y • A) z) (cauchyRiemannAddJetCoeff J (x • A) z) ≤
      |y - x| * B := by
  have h : cauchyRiemannAddJetCoeff J (y • A) z - cauchyRiemannAddJetCoeff J (x • A) z =
      ((y - x) • A z).comp (ContinuousLinearMap.fst ℝ V (V × V)) :=
    ContinuousLinearMap.ext fun v ↦ by simp [cauchyRiemannAddJetCoeff_apply, sub_smul]
  refine (dist_eq_norm (cauchyRiemannAddJetCoeff J (y • A) z)
    (cauchyRiemannAddJetCoeff J (x • A) z)).le.trans ?_
  rw [h]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc |y - x| * ‖A z‖ * ‖ContinuousLinearMap.fst ℝ V (V × V)‖ ≤ |y - x| * B * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hB z ⟨mem_univ _, hz⟩) (abs_nonneg _))
          (ContinuousLinearMap.norm_fst_le ℝ V (V × V)) (ContinuousLinearMap.opNorm_nonneg _)
          (mul_nonneg (abs_nonneg _) hB0)
    _ = |y - x| * B := mul_one _

/-- A family of coefficient fields that is Lipschitz in its parameter on the strip depends
continuously on it in `L^∞`. -/
private theorem tendsto_eLpNorm_sub_of_dist_le {E : Type*} [NormedAddCommGroup E]
    {M : ℝ → ℝ × ℝ → E} {x B : ℝ} {s : Set ℝ}
    (hM : ∀ y, AEStronglyMeasurable (M y - M x) stripMeasure)
    (h : ∀ y (z : ℝ × ℝ), z.2 ∈ Icc (0 : ℝ) 1 → dist (M y z) (M x z) ≤ |y - x| * B) :
    Tendsto (fun y ↦ eLpNorm (M y - M x) ∞ stripMeasure) (𝓝[s] x) (𝓝 0) := by
  have hc : Continuous fun y : ℝ ↦ |y - x| * B := by fun_prop
  refine tendsto_eLpNorm_sub_of_forall_dist_lt (Eventually.of_forall hM) fun r hr ↦ ?_
  filter_upwards [nhdsWithin_le_nhds ((hc.tendsto' x 0 (by simp)).eventually (Iio_mem_nhds hr))]
    with y hy z hz
  exact (h y z hz).trans_lt hy

/-- **Compactly supported perturbations are Fredholm of index zero.** Let `J` be compatible with
`ω` in the inner product of `V`, let `L₀`, `L₁` be transverse Lagrangian subspaces, and let `A` be
a continuous zeroth-order term vanishing for `|s| > T`. Then `∂s + J ∂t + A`, from the Sobolev
space `W^{1,2}` of the strip with boundary values in `L₀` and `L₁` to `L²`, is Fredholm of index
`0`. The operators `∂s + J ∂t + τ A`, `τ ∈ [0, 1]`, all satisfy the semi-Fredholm estimate
(`TauCeti.StripSobolev.exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff`) and depend
continuously on `τ` in `L^∞`, so they share the Fredholm property and the index
(`TauCeti.StripSobolev.isFredholm_and_index_eq_of_hasSemiFredholmEstimate`) with the invertible
operator at `τ = 0` (`TauCeti.StripSobolev.isInvertible_cauchyRiemann`). -/
theorem isFredholm_and_index_eq_zero_jetOperator_cauchyRiemannAddJetCoeff
    (hg : ∀ v w, ω v (J w) = ⟪v, w⟫)
    (hL₀ : ω.IsLagrangian L₀) (hL₁ : ω.IsLagrangian L₁) (hL : Disjoint L₀ L₁)
    {A : ℝ × ℝ → V →L[ℝ] V} (hA : Continuous A) {T : ℝ}
    (hAT : ∀ z : ℝ × ℝ, T < |z.1| → A z = 0) :
    ((jetOperator 2 stripMeasure (cauchyRiemannAddJetCoeff J A)).comp
        (H1 L₀ L₁).subtypeL).IsFredholm ∧
      ((jetOperator 2 stripMeasure (cauchyRiemannAddJetCoeff J A)).comp
        (H1 L₀ L₁).subtypeL).index = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ × ℝ → V × V × V →L[ℝ] V,
      M = fun τ ↦ cauchyRiemannAddJetCoeff J (τ • A) := ⟨_, rfl⟩
  have hτA (τ : ℝ) : Continuous (τ • A) := continuous_const.smul hA
  have hτAT (τ : ℝ) (z : ℝ × ℝ) (hz : T < |z.1|) : (τ • A) z = 0 := by
    simp [hAT z hz]
  obtain ⟨B, hB0, hB⟩ := exists_forall_mem_strip_norm_le hA hAT
  have hMm (τ : ℝ) : MemLp (M τ) ∞ stripMeasure := by
    rw [hM]
    exact memLp_cauchyRiemannAddJetCoeff (hτA τ) (hτAT τ)
  -- The coefficient fields depend on `τ` in `L^∞` with Lipschitz constant `B`.
  have hcont (x : ℝ) (_ : x ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun y ↦ eLpNorm (M y - M x) ∞ stripMeasure) (𝓝[Icc 0 1] x) (𝓝 0) := by
    have h := tendsto_eLpNorm_sub_of_dist_le (M := M) (x := x) (B := B) (s := Icc 0 1)
      (fun y ↦ ((hMm y).sub (hMm x)).aestronglyMeasurable) fun y z hz ↦ by
        rw [hM]
        exact dist_cauchyRiemannAddJetCoeff_smul_le hB0 hB x y hz
    exact h
  obtain ⟨hF, hindex⟩ := isFredholm_and_index_eq_of_hasSemiFredholmEstimate (M := M)
    isPreconnected_Icc (fun τ _ ↦ hMm τ) hcont
    (fun τ _ ↦ by
      simp only [hM]
      exact (exists_hasSemiFredholmEstimate_cauchyRiemannAddJetCoeff hg hL₀.isIsotropic
        hL₁.isIsotropic hL (hτA τ) (hτAT τ)).elim fun C hC ↦ ⟨C, T, hC⟩)
    (x₀ := 0) (x := 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (by
      simp only [hM, zero_smul, cauchyRiemannAddJetCoeff_zero]
      exact (isInvertible_cauchyRiemann hg hL₀ hL₁ hL).isFredholm)
  have h0 : (jetOperator 2 stripMeasure (M 0)).comp (H1 L₀ L₁).subtypeL =
      cauchyRiemann J L₀ L₁ := by
    simp only [hM, zero_smul, cauchyRiemannAddJetCoeff_zero]
    rfl
  rw [h0] at hindex
  simp only [hM, one_smul] at hF hindex
  refine ⟨hF, hindex.trans ?_⟩
  simpa only [ContinuousLinearMap.index_def] using
    LinearMap.index_of_bijective (isInvertible_cauchyRiemann hg hL₀ hL₁ hL).bijective

end Surjective

end TauCeti.StripSobolev
