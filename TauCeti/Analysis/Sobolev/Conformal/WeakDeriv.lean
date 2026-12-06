/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Function.Holder

/-!
# Weak derivatives of the elements of `W^{1,p}` of a conformal metric

Let `U ⊆ ℝ × ℝ` be open and `ρ` a conformal weight on `U`. The Sobolev space
`W^{1,p}_0(U, V)` of the metric `ρ (ds² + dt²)` (`TauCeti.ConformalSobolev.W1p V U ρ p`) is the
closure of the orthonormal jets `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` of test sections in
`Lᵖ(U, ρ ds dt; V × V × V)`, so its elements are `Lᵖ` jets `(ξ, ξ_s, ξ_t)`. This file shows that
`√ρ ξ_s` and `√ρ ξ_t` are the weak partial derivatives of `ξ` on `U`, for Lebesgue measure, in the
sense of `TauCeti.HasWeakFDerivOn` used by the local Sobolev classes and by interior elliptic
regularity. This is the conformal counterpart of
`TauCeti.Analysis.Sobolev.Strip.WeakDeriv`.

* **The area measure and Lebesgue measure.** On a compact subset of `U` the weight is bounded
  above and below by positive constants, so every function in `Lᵖ(U, ρ ds dt)` is locally `Lᵖ` on
  `U` for Lebesgue measure (`TauCeti.ConformalSobolev.memLpLoc_of_memLp_areaMeasure`), Lebesgue
  measure on `U` is absolutely continuous with respect to the area measure
  (`TauCeti.ConformalSobolev.IsWeight.volume_restrict_absolutelyContinuous`), and the Lebesgue
  integral of a function vanishing off `U` is the area integral of its product with `ρ⁻¹`
  (`TauCeti.ConformalSobolev.integral_inv_smul_areaMeasure`). A function continuous on `U` with
  compact support in `U` lies in every `Lᵖ` of the area measure
  (`TauCeti.ConformalSobolev.memLp_areaMeasure_of_continuousOn`).
* **Weak derivatives of the value.** For every `1 ≤ p`,
  `z ↦ ds ⊗ √(ρ z) ξ_s z + dt ⊗ √(ρ z) ξ_t z` is the weak derivative of `ξ` on `U`
  (`TauCeti.ConformalSobolev.hasWeakFDerivOn_of_mem_W1p`). Against a test function `φ` supported in
  `U`, the integration by parts identity `∫ (∂ₑφ) ξ = -∫ φ ∂ₑξ` of a test section `ξ` reads, in the
  area measure, `∫ ρ⁻¹ (∂ₑφ) ξ + ∫ ρ^(-1/2) φ (ρ^(-1/2) ∂ₑξ) = 0`: a pairing of the orthonormal jet
  with the functions `ρ⁻¹ ∂ₑφ` and `ρ^(-1/2) φ`, continuous with compact support in `U`. Such a
  pairing is continuous on `Lᵖ(U, ρ ds dt)`, so an identity between pairings that holds on the
  jets of test sections holds on all of `W^{1,p}_0(U, V)`
  (`TauCeti.ConformalSobolev.integral_smul_add_integral_smul_eq_zero_of_mem_W1p`). Hence `ξ` lies
  in the first-order local Sobolev class `W^{1,p}_loc` of `U`, with its weak derivative locally in
  `Lᵖ` (`TauCeti.ConformalSobolev.memW1pLoc_of_mem_W1p`,
  `TauCeti.ConformalSobolev.memLpLoc_weakDeriv_of_mem_W1p`).
* **The continuous representative.** For `2 < p < ∞` and a weight of bounded geometry the value
  has the continuous representative `TauCeti.ConformalSobolev.continuousValue p hρ x`, with the
  same weak derivative on `U`
  (`TauCeti.ConformalSobolev.hasWeakFDerivOn_continuousValue`), and it lies in `W^{1,p}_loc` of `U`
  (`TauCeti.ConformalSobolev.memW1pLoc_continuousValue`).

The nonlinear Floer section of a pair of pants or of a PSS plane is formed on increments in
`W^{1,p}_0(U, V)`, `p > 2`; these weak derivatives are the passage from such increments to weak
solutions of Cauchy–Riemann equations on `U`, to which interior elliptic bootstrapping applies
(`TauCeti.contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1,
  on weak derivatives and Sobolev spaces on surfaces.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Distributions

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set (ℝ × ℝ)}
  {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞}

/-! ### Local integrability -/

/-- **`Lᵖ` of the area measure is locally `Lᵖ` for Lebesgue measure.** A function in
`Lᵖ(U, ρ ds dt)` lies in `Lᵖ` of Lebesgue measure on every compact subset of `U`, on which the
weight is bounded above and below by positive constants. -/
theorem memLpLoc_of_memLp_areaMeasure (hρ : IsWeight U ρ) {E : Type*} [NormedAddCommGroup E]
    {f : ℝ × ℝ → E} (hf : MemLp f p (areaMeasure U ρ)) : MemLpLoc p U f := by
  have h := (hf.restrict U).memLpLoc
  rwa [areaMeasure_def, memLpLoc_withDensity_iff hρ.continuousOn hρ.pos,
    memLpLoc_restrict_iff] at h

/-- Lebesgue measure on `U` is absolutely continuous with respect to the area measure, whose
density is positive on `U`. -/
theorem IsWeight.volume_restrict_absolutelyContinuous (hρ : IsWeight U ρ) :
    volume.restrict U ≪ areaMeasure U ρ := by
  rw [areaMeasure_def]
  exact withDensity_absolutelyContinuous'
    ((hρ.continuousOn.aemeasurable hρ.isOpen.measurableSet).ennreal_ofReal)
    ((ae_restrict_iff' hρ.isOpen.measurableSet).2
      (Eventually.of_forall fun z hz ↦ ENNReal.ofReal_pos.2 (hρ.pos z hz) |>.ne'))

/-- **Lebesgue integrals against the area measure.** For `h` vanishing outside `U`, the integral
of `ρ⁻¹ h` against the area measure `ρ ds dt` is the Lebesgue integral of `h`. -/
theorem integral_inv_smul_areaMeasure (hρ : IsWeight U ρ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : ℝ × ℝ → E} (hh : ∀ z ∉ U, h z = 0) :
    ∫ z, (ρ z)⁻¹ • h z ∂areaMeasure U ρ = ∫ z, h z := by
  have hU := hρ.isOpen.measurableSet
  rw [areaMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    ((hρ.continuousOn.aemeasurable hU).ennreal_ofReal)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hh]
  refine setIntegral_congr_fun hU fun z hz ↦ ?_
  rw [ENNReal.toReal_ofReal (hρ.pos z hz).le, smul_smul, mul_inv_cancel₀ (hρ.pos z hz).ne',
    one_smul]

/-- A function continuous on `U` and vanishing outside a compact subset of `U` lies in every `Lᵖ`
of the area measure. -/
theorem memLp_areaMeasure_of_continuousOn (hρ : IsWeight U ρ) {E : Type*}
    [NormedAddCommGroup E] {g : ℝ × ℝ → E} (hg : ContinuousOn g U) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) (hgK : ∀ z ∉ K, g z = 0) (q : ℝ≥0∞) :
    MemLp g q (areaMeasure U ρ) := by
  have hgm : AEStronglyMeasurable g (areaMeasure U ρ) := by
    refine (hg.aestronglyMeasurable (μ := volume) hρ.isOpen.measurableSet).mono_ac ?_
    rw [areaMeasure_def]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg.mono hKU)
  have : IsFiniteMeasure ((areaMeasure U ρ).restrict K) :=
    isFiniteMeasure_restrict.2 (hρ.areaMeasure_lt_top hK hKU).ne
  have hsupp : Function.support g ⊆ K := fun z hz ↦ by_contra fun h ↦ hz (hgK z h)
  rw [memLp_iff, ← eLpNorm_restrict_eq_of_support_subset hgm hsupp]
  exact MemLp.of_bound hgm.restrict M ((ae_restrict_iff' hK.measurableSet).2
    (Eventually.of_forall hM))

/-! ### Weak derivatives of the value -/

variable [Fact (1 ≤ p)]

/-- **Pairings with the jets pass to the closure.** Let `g₁` and `g₂` lie in `L^q` of the area
measure for the Hölder conjugate exponent `q` of `p`, and let `P : V × V × V →L[ℝ] V`. If
`∫ g₁ ξ + ∫ g₂ P(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ) = 0` for the area measure and every test section
`ξ`, then `∫ g₁ x₁ + ∫ g₂ P(x) = 0` for every element `x` of `W^{1,p}_0(U, V)`. -/
theorem integral_smul_add_integral_smul_eq_zero_of_mem_W1p [CompleteSpace V]
    (hρ : IsWeight U ρ) {g₁ g₂ : ℝ × ℝ → ℝ} (hg₁ : MemLp g₁ p.conjExponent (areaMeasure U ρ))
    (hg₂ : MemLp g₂ p.conjExponent (areaMeasure U ρ)) {P : V × V × V →L[ℝ] V}
    (h : ∀ ξ ∈ testSection V U, (∫ z, g₁ z • ξ z ∂areaMeasure U ρ) +
      ∫ z, g₂ z • P (orthonormalJet ρ ξ z) ∂areaMeasure U ρ = 0) (x : W1p V U ρ p) :
    (∫ z, g₁ z • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1 ∂areaMeasure U ρ) +
      ∫ z, g₂ z • P ((x : Lp (V × V × V) p (areaMeasure U ρ)) z) ∂areaMeasure U ρ = 0 := by
  set μ := areaMeasure U ρ
  set q := p.conjExponent
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  set B : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ
  set Λ : Lp (V × V × V) p μ →L[ℝ] V :=
    (B.lpPairing μ q p (hg₁.toLp g₁)).comp
        ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p μ) +
      (B.lpPairing μ q p (hg₂.toLp g₂)).comp (P.compLpL p μ)
  have hΛ : ∀ f : Lp (V × V × V) p μ,
      Λ f = (∫ z, g₁ z • (f z).1 ∂μ) + ∫ z, g₂ z • P (f z) ∂μ := by
    intro f
    simp only [Λ, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.lpPairing_eq_integral]
    congr 1 <;> refine integral_congr_ae ?_
    · filter_upwards [hg₁.coeFn_toLp,
        (ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLp f] with z h₁ h₂
      simp [B, h₁, h₂]
    · filter_upwards [hg₂.coeFn_toLp, P.coeFn_compLp f] with z h₁ h₂
      simp [B, h₁, h₂]
  -- `Λ` vanishes on the jets of test sections, hence on their closure.
  have hrange : Set.range (jetLp (V := V) p hρ) ⊆ {f | Λ f = 0} := by
    rintro _ ⟨ξ, rfl⟩
    rw [mem_ofPred_eq, hΛ, ← h ξ ξ.property]
    congr 1 <;> refine integral_congr_ae ((coeFn_jetLp p hρ ξ).mono fun z hz ↦ ?_) <;>
      simp only [hz, orthonormalJet_apply]
  have hker : (W1p V U ρ p : Set (Lp (V × V × V) p μ)) ⊆ {f | Λ f = 0} := by
    rw [coe_W1p p hρ]
    exact closure_minimal hrange (isClosed_eq Λ.continuous continuous_const)
  rw [← hΛ]
  exact hker x.property

variable [CompleteSpace V]

/-- The open set `U` of a conformal weight, as an element of `TopologicalSpace.Opens`. -/
private abbrev opens (hρ : IsWeight U ρ) : TopologicalSpace.Opens (ℝ × ℝ) := ⟨U, hρ.isOpen⟩

omit [Fact (1 ≤ p)] [CompleteSpace V] in
/-- Where `r > 0`, `(r^(-1/2) c) v = r⁻¹ (c (√r v))`. -/
private theorem inv_sqrt_mul_smul_eq {r : ℝ} (hr : 0 < r) (c : ℝ) (v : V) :
    ((√r)⁻¹ * c) • v = r⁻¹ • (c • (√r • v)) := by
  have hs : √r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  rw [smul_smul, smul_smul, show r⁻¹ = (√r)⁻¹ * (√r)⁻¹ by
    rw [← mul_inv, Real.mul_self_sqrt hr.le]]
  congr 1
  field_simp

omit [Fact (1 ≤ p)] in
/-- **Integration by parts against the area measure.** For a test section `ξ`, a test function
`φ` supported in `U`, a coordinate direction `e` and the component `P` of the orthonormal jet
recording the derivative in the direction `e`, the identity `∫ (∂ₑφ) ξ + ∫ φ ∂ₑξ = 0` reads
`∫ (ρ⁻¹ ∂ₑφ) ξ + ∫ (ρ^(-1/2) φ) P(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ) = 0` for the area measure. -/
private theorem integral_smul_add_integral_smul_orthonormalJet_eq_zero (hρ : IsWeight U ρ)
    (φ : 𝓓(opens hρ, ℝ)) (e : ℝ × ℝ) {P : V × V × V →L[ℝ] V}
    (hP : ∀ (ξ : ℝ × ℝ → V) z, P (orthonormalJet ρ ξ z) = (√(ρ z))⁻¹ • fderiv ℝ ξ z e)
    {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection V U) :
    (∫ z, ((ρ z)⁻¹ * fderiv ℝ (φ : ℝ × ℝ → ℝ) z e) • ξ z ∂areaMeasure U ρ) +
      ∫ z, ((√(ρ z))⁻¹ * (φ : ℝ × ℝ → ℝ) z) • P (orthonormalJet ρ ξ z) ∂areaMeasure U ρ = 0 := by
  have hKU : tsupport (φ : ℝ × ℝ → ℝ) ⊆ U := φ.tsupport_subset
  have hφ0 (z : ℝ × ℝ) (hz : z ∉ tsupport (φ : ℝ × ℝ → ℝ)) : (φ : ℝ × ℝ → ℝ) z = 0 :=
    image_eq_zero_of_notMem_tsupport hz
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  -- Integration by parts for the `C¹` section `ξ` against `φ`, for Lebesgue measure.
  have hibp := (hasWeakFDerivOn_iff.1 ((((mem_testSection_iff.1 hξ).1.of_le
    (by norm_num)).contDiffOn (s := U)).hasWeakFDerivOn_fderiv (μ := volume)
      (Ω := opens hρ)) e).integral_lineDeriv_smul_eq_neg_integral_smul φ
  simp_rw [((φ.contDiff.differentiable (by simp)) _).lineDeriv_eq_fderiv] at hibp
  have e₁ : ∫ z, ((ρ z)⁻¹ * fderiv ℝ (φ : ℝ × ℝ → ℝ) z e) • ξ z ∂areaMeasure U ρ =
      ∫ z, fderiv ℝ (φ : ℝ × ℝ → ℝ) z e • ξ z := by
    simp_rw [mul_smul]
    exact integral_inv_smul_areaMeasure hρ fun z hz ↦ by
      rw [fderiv_of_notMem_tsupport ℝ fun h ↦ hz (hKU h), zero_apply, zero_smul]
  have e₂ : ∫ z, ((√(ρ z))⁻¹ * (φ : ℝ × ℝ → ℝ) z) • P (orthonormalJet ρ ξ z) ∂areaMeasure U ρ =
      ∫ z, (φ : ℝ × ℝ → ℝ) z • fderiv ℝ ξ z e := by
    rw [← integral_inv_smul_areaMeasure hρ fun z hz ↦ by rw [hφ0 z fun h ↦ hz (hKU h), zero_smul]]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ tsupport (φ : ℝ × ℝ → ℝ)
    · have hρz := hρ.pos z (hKU hz)
      rw [hP, inv_sqrt_mul_smul_eq hρz, smul_smul (√(ρ z)), mul_inv_cancel₀
        (Real.sqrt_pos.2 hρz).ne', one_smul]
    · simp [hφ0 z hz]
  rw [e₁, e₂, hibp, neg_add_cancel]

/-- **Integration by parts passes to the closure of the jets.** For an element
`x = (ξ, ξ_s, ξ_t)` of `W^{1,p}_0(U, V)`, a test function `φ` supported in `U`, a coordinate
direction `e` and the component `P` of the orthonormal jet recording the derivative in the direction
`e`, `∫ (∂ₑφ) ξ = -∫ φ √ρ P(x)` for Lebesgue measure. -/
private theorem integral_fderiv_smul_eq_neg_of_mem_W1p (hρ : IsWeight U ρ) (x : W1p V U ρ p)
    (φ : 𝓓(opens hρ, ℝ)) (e : ℝ × ℝ) {P : V × V × V →L[ℝ] V}
    (hP : ∀ (ξ : ℝ × ℝ → V) z, P (orthonormalJet ρ ξ z) = (√(ρ z))⁻¹ • fderiv ℝ ξ z e) :
    ∫ z, fderiv ℝ (φ : ℝ × ℝ → ℝ) z e • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1 =
      -∫ z, (φ : ℝ × ℝ → ℝ) z • (√(ρ z) • P ((x : Lp (V × V × V) p (areaMeasure U ρ)) z)) := by
  set K := tsupport (φ : ℝ × ℝ → ℝ)
  have hKc : IsCompact K := φ.hasCompactSupport
  have hKU : K ⊆ U := φ.tsupport_subset
  have hφ : ContDiff ℝ 1 (φ : ℝ × ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hφ0 (z : ℝ × ℝ) (hz : z ∉ K) : (φ : ℝ × ℝ → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport hz
  have hdφ0 (z : ℝ × ℝ) (hz : z ∉ K) : fderiv ℝ (φ : ℝ × ℝ → ℝ) z = 0 :=
    fderiv_of_notMem_tsupport ℝ hz
  -- Pair the jet with `ρ⁻¹ ∂ₑφ` and `ρ^(-1/2) φ`, continuous with compact support in `U`.
  have hg₁ : MemLp (fun z ↦ (ρ z)⁻¹ * fderiv ℝ (φ : ℝ × ℝ → ℝ) z e) p.conjExponent
      (areaMeasure U ρ) :=
    memLp_areaMeasure_of_continuousOn hρ ((hρ.continuousOn.inv₀ fun z hz ↦
      (hρ.pos z hz).ne').mul ((hφ.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).continuousOn) hKc hKU (fun z hz ↦ by simp [hdφ0 z hz]) _
  have hg₂ : MemLp (fun z ↦ (√(ρ z))⁻¹ * (φ : ℝ × ℝ → ℝ) z) p.conjExponent
      (areaMeasure U ρ) :=
    memLp_areaMeasure_of_continuousOn hρ ((hρ.continuousOn.sqrt.inv₀ fun z hz ↦
      (Real.sqrt_pos.2 (hρ.pos z hz)).ne').mul hφ.continuous.continuousOn) hKc hKU
      (fun z hz ↦ by simp [hφ0 z hz]) _
  have h := integral_smul_add_integral_smul_eq_zero_of_mem_W1p hρ hg₁ hg₂
    (fun _ hξ ↦ integral_smul_add_integral_smul_orthonormalJet_eq_zero hρ φ e hP hξ) x
  -- Read the two pairings back as Lebesgue integrals.
  have e₁ : ∫ z, ((ρ z)⁻¹ * fderiv ℝ (φ : ℝ × ℝ → ℝ) z e) •
      ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1 ∂areaMeasure U ρ =
      ∫ z, fderiv ℝ (φ : ℝ × ℝ → ℝ) z e • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1 := by
    simp_rw [mul_smul]
    exact integral_inv_smul_areaMeasure hρ fun z hz ↦ by
      rw [hdφ0 z fun h ↦ hz (hKU h), zero_apply, zero_smul]
  have e₂ : ∫ z, ((√(ρ z))⁻¹ * (φ : ℝ × ℝ → ℝ) z) •
      P ((x : Lp (V × V × V) p (areaMeasure U ρ)) z) ∂areaMeasure U ρ =
      ∫ z, (φ : ℝ × ℝ → ℝ) z • (√(ρ z) • P ((x : Lp (V × V × V) p (areaMeasure U ρ)) z)) := by
    rw [← integral_inv_smul_areaMeasure hρ fun z hz ↦ by rw [hφ0 z fun h ↦ hz (hKU h), zero_smul]]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ K
    · exact inv_sqrt_mul_smul_eq (hρ.pos z (hKU hz)) _ _
    · simp [hφ0 z hz]
  rw [e₁, e₂] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **Weak derivatives of an element of `W^{1,p}` of a conformal metric.** For `1 ≤ p`,
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_0(U, V)`, a coordinate direction `e` and the component `P` of the
orthonormal jet recording the derivative in the direction `e`, the function `√ρ P(x)` is the weak
derivative of `ξ` in the direction `e` on `U`, for Lebesgue measure. -/
theorem hasWeakLineDerivOn_of_mem_W1p (hρ : IsWeight U ρ) (x : W1p V U ρ p) (e : ℝ × ℝ)
    {P : V × V × V →L[ℝ] V}
    (hP : ∀ (ξ : ℝ × ℝ → V) z, P (orthonormalJet ρ ξ z) = (√(ρ z))⁻¹ • fderiv ℝ ξ z e) :
    HasWeakLineDerivOn volume ⟨U, hρ.isOpen⟩
      (fun z ↦ ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1)
      (fun z ↦ √(ρ z) • P ((x : Lp (V × V × V) p (areaMeasure U ρ)) z)) e := by
  have hx := Lp.memLp (x : Lp (V × V × V) p (areaMeasure U ρ))
  have h1 : MemLpLoc p U (fun z ↦ ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1) :=
    memLpLoc_of_memLp_areaMeasure hρ ((ContinuousLinearMap.fst ℝ V (V × V)).comp_memLp' hx)
  have h2 : MemLpLoc p U
      (fun z ↦ √(ρ z) • P ((x : Lp (V × V × V) p (areaMeasure U ρ)) z)) :=
    (memLpLoc_of_memLp_areaMeasure hρ (P.comp_memLp' hx)).continuousOn_smul
      hρ.continuousOn.sqrt
  have hp : 1 ≤ p := Fact.out
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    h1.locallyIntegrableOn hp hρ.isOpen.isLocallyClosed,
    h2.locallyIntegrableOn hp hρ.isOpen.isLocallyClosed, fun φ ↦ ?_⟩
  have hl : ∀ z, lineDeriv ℝ (φ : ℝ × ℝ → ℝ) z e = fderiv ℝ (φ : ℝ × ℝ → ℝ) z e := fun z ↦
    ((φ.contDiff.differentiable (by simp)) z).lineDeriv_eq_fderiv
  simp_rw [hl]
  exact integral_fderiv_smul_eq_neg_of_mem_W1p hρ x φ e hP

/-- **The weak derivative of an element of `W^{1,p}` of a conformal metric.** For `1 ≤ p` and
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_0(U, V)`, the map `z ↦ ds ⊗ √(ρ z) ξ_s z + dt ⊗ √(ρ z) ξ_t z` is the
weak derivative of `ξ` on `U`, for Lebesgue measure. -/
theorem hasWeakFDerivOn_of_mem_W1p (hρ : IsWeight U ρ) (x : W1p V U ρ p) :
    HasWeakFDerivOn volume ⟨U, hρ.isOpen⟩
      (fun z ↦ ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1) (fun z ↦
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
            (√(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (√(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2)) := by
  have hs := hasWeakLineDerivOn_of_mem_W1p hρ x (1, 0)
    (P := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
    fun _ _ ↦ by simp [orthonormalJet_apply]
  have ht := hasWeakLineDerivOn_of_mem_W1p hρ x (0, 1)
    (P := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))
    fun _ _ ↦ by simp [orthonormalJet_apply]
  refine (Module.Basis.finTwoProd ℝ).hasWeakFDerivOn_of_forall hs.locallyIntegrableOn fun i ↦ ?_
  fin_cases i
  · simpa using hs
  · simpa using ht

omit [CompleteSpace V] in
/-- The weak derivative `z ↦ ds ⊗ √(ρ z) ξ_s z + dt ⊗ √(ρ z) ξ_t z` of an element of `W^{1,p}` of
a conformal metric is locally `Lᵖ` on `U` for Lebesgue measure. -/
theorem memLpLoc_weakDeriv_of_mem_W1p (hρ : IsWeight U ρ) (x : W1p V U ρ p) :
    MemLpLoc p U (fun z ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (√(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (√(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2)) := by
  have hx := Lp.memLp (x : Lp (V × V × V) p (areaMeasure U ρ))
  have hs := (memLpLoc_of_memLp_areaMeasure hρ
    (((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).comp_memLp'
      hx)).continuousOn_smul hρ.continuousOn.sqrt
  have ht := (memLpLoc_of_memLp_areaMeasure hρ
    (((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).comp_memLp'
      hx)).continuousOn_smul hρ.continuousOn.sqrt
  refine ((hs.clm_comp (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × ℝ) V
    (ContinuousLinearMap.fst ℝ ℝ ℝ))).add (ht.clm_comp (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
      (ℝ × ℝ) V (ContinuousLinearMap.snd ℝ ℝ ℝ)))).congr fun z _ ↦ ?_
  ext <;> simp

/-- **`W^{1,p}` of a conformal metric lies in `W^{1,p}_loc` of `U`.** For `1 ≤ p`, the value `ξ`
of an element `x = (ξ, ξ_s, ξ_t)` of `W^{1,p}_0(U, V)` belongs to the first-order local Sobolev
class of `U`, with weak derivative `z ↦ ds ⊗ √(ρ z) ξ_s z + dt ⊗ √(ρ z) ξ_t z`
(`TauCeti.ConformalSobolev.hasWeakFDerivOn_of_mem_W1p`). -/
theorem memW1pLoc_of_mem_W1p (hρ : IsWeight U ρ) (x : W1p V U ρ p) :
    MemW1pLoc p ⟨U, hρ.isOpen⟩ (fun z ↦ ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1) :=
  memW1pLoc_iff.2 ⟨memLpLoc_of_memLp_areaMeasure hρ
      ((ContinuousLinearMap.fst ℝ V (V × V)).comp_memLp'
        (Lp.memLp (x : Lp (V × V × V) p (areaMeasure U ρ)))),
    _, hasWeakFDerivOn_of_mem_W1p hρ x, memLpLoc_weakDeriv_of_mem_W1p hρ x⟩

/-! ### The continuous representative -/

/-- **The weak derivative of the continuous representative.** For `2 < p < ∞`, a weight of
bounded geometry and `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_0(U, V)`, the map
`z ↦ ds ⊗ √(ρ z) ξ_s z + dt ⊗ √(ρ z) ξ_t z` is the weak derivative on `U` of the continuous
representative `TauCeti.ConformalSobolev.continuousValue p hρ x` of `ξ`. -/
theorem hasWeakFDerivOn_continuousValue (hρ : HasBoundedGeometry U ρ) (hp : 2 < p)
    (hpt : p ≠ ∞) (x : W1p V U ρ p) :
    HasWeakFDerivOn volume ⟨U, hρ.isWeight.isOpen⟩ (continuousValue p hρ x) (fun z ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (√(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (√(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2)) :=
  (hasWeakFDerivOn_of_mem_W1p hρ.isWeight x).congr_ae <|
    hρ.isWeight.volume_restrict_absolutelyContinuous.ae_le
      (fst_ae_eq_continuousValue hρ hp hpt x)

/-- **The continuous representative lies in `W^{1,p}_loc` of `U`.** For `2 < p < ∞` and a weight
of bounded geometry, the continuous representative
`TauCeti.ConformalSobolev.continuousValue p hρ x` of the value of an element of `W^{1,p}_0(U, V)`
belongs to the first-order local Sobolev class of `U`. -/
theorem memW1pLoc_continuousValue (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (x : W1p V U ρ p) :
    MemW1pLoc p ⟨U, hρ.isWeight.isOpen⟩ (continuousValue p hρ x) :=
  memW1pLoc_iff.2 ⟨(continuousValue p hρ x).continuous.memLpLoc, _,
    hasWeakFDerivOn_continuousValue hρ hp hpt x,
    memLpLoc_weakDeriv_of_mem_W1p hρ.isWeight x⟩

end TauCeti.ConformalSobolev
