/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import Mathlib.Analysis.Complex.Tietze
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.ContinuousMap.Extension
import TauCeti.Topology.ContinuousMap.StoneWeierstrass

/-!
# Separating multiplicative tests on a compact space

Characters restricted to a compact orbit still multiply and conjugate pointwise, even
when the orbit has no group law. If they separate points, their moments determine a
continuous density for any finite measure positive on open sets.

The tests may also be read through a continuous map `p : Z → X` from a space `Z` that need not be
compact, with any measure `ν`. If the integrals of an integrable function `w` on `Z` against
`φ ∘ p` vanish for all tests `φ` on `X`, they vanish for all continuous `φ`. This does not give
`w = 0`, since the functions `φ ∘ p` are constant on the fibres of `p`. It does if `w = ρ I` with
a weight `ρ ≥ 0` and a function `I` that, where `ρ ≠ 0`, is a continuous function of `p`: then
`conj I` is a test, and `∫ ρ |I|² = 0`.

## Main results

* `Continuous.eq_zero_of_separatesPoints_of_forall_integral_mul_eq_zero`: the statement on the
  compact space itself.
* `MeasureTheory.Integrable.integral_comp_smul_eq_zero_of_separatesPoints`: from the tests read
  through `p` to all continuous functions read through `p`.
* `MeasureTheory.Integrable.ae_eq_zero_of_separatesPoints_of_forall_integral_comp_mul_eq_zero`:
  a weighted function `ρ I` as above that is orthogonal to the tests vanishes almost everywhere.

## Attribution

The statements for tests read through a map are adapted from
`New.SiegelWeil.integral_continuousMap_frameChar_eq_zero` and from steps of
`New.SiegelWeil.exists_continuousMap_eq_conj_blockPeriod` and
`New.SiegelWeil.integral_definiteBlockEmb_eq_zero_of_descentsVanish` in
`src/Lib/Weil/Periods/DescentVanishing.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the tests are additive characters of
adelic frames.
-/

public section

open MeasureTheory ContinuousMap

variable {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [RCLike 𝕜]

/-- A continuous density vanishes if its moments against a separating monoid of tests
closed under conjugation vanish. -/
theorem Continuous.eq_zero_of_separatesPoints_of_forall_integral_mul_eq_zero
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {f : X → 𝕜} (hf : Continuous f)
    (S : Submonoid C(X, 𝕜)) (hstar : ∀ φ ∈ S, Star.star φ ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ φ ∈ S, φ x ≠ φ y)
    (h : ∀ φ ∈ S, ∫ x, φ x * f x ∂μ = 0) : f = 0 := by
  have hd := S.dense_span_of_separatesPoints hstar hsep
  exact hf.eq_zero_of_forall_integral_smul_eq_zero (μ := μ)
    (hf.integrable_of_compactSpace.integral_smul_eq_zero_of_span_closure_eq_top
      (Submodule.dense_iff_topologicalClosure_eq_top.mp hd) h)

namespace MeasureTheory.Integrable

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  {ν : Measure Z} {p : Z → X}

/-- **Tests read through a map.** Let `p : Z → X` be continuous with `X` compact, `S` a separating
monoid of continuous functions on `X` closed under conjugation, and `w` integrable on `Z`. If
`∫ φ(p z) w(z) dν = 0` for all `φ ∈ S`, then this holds for all continuous `φ` on `X`. -/
theorem integral_comp_smul_eq_zero_of_separatesPoints {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E] {w : Z → E} (hw : Integrable w ν)
    (hp : Continuous p) (S : Submonoid C(X, 𝕜)) (hstar : ∀ φ ∈ S, Star.star φ ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ φ ∈ S, φ x ≠ φ y)
    (h : ∀ φ ∈ S, ∫ z, φ (p z) • w z ∂ν = 0) (φ : C(X, 𝕜)) :
    ∫ z, φ (p z) • w z ∂ν = 0 := by
  -- The integral is a continuous linear form of `φ`, and the span of `S` is dense.
  let L : C(X, 𝕜) →L[𝕜] E := (ContinuousLinearMap.lsmul 𝕜 𝕜).integralBilinCLM
    (fun z ↦ ContinuousMap.evalCLM 𝕜 (p z)) (fun φ z ↦ φ.norm_coe_le_norm (p z))
    (fun φ ↦ (φ.continuous.comp hp).aestronglyMeasurable) hw
  have hL (φ : C(X, 𝕜)) : L φ = ∫ z, φ (p z) • w z ∂ν :=
    ContinuousLinearMap.integralBilinCLM_apply _ _ _ _ hw φ
  have hL₀ : L = 0 := ContinuousLinearMap.ext_on (S.dense_span_of_separatesPoints hstar hsep)
    fun φ hφ ↦ by rw [hL, h φ hφ, zero_apply]
  rw [← hL, hL₀, zero_apply]

/-- **Weighted functions of the tests.** Let `p : Z → X` be continuous with `X` compact, and `S` a
separating monoid of continuous functions on `X` closed under conjugation. Let `ρ ≥ 0` be a weight
and `I` a function on `Z` with `ρ I` integrable. Suppose that `I` is continuous on a compact set
`K`, that on `K` the value of `I` only depends on that of `p`, and that every point where `ρ ≠ 0`
has the same values of `p` and `I` as some point of `K`. If `∫ φ(p z) ρ(z) I(z) dν = 0` for all
`φ ∈ S`, then `ρ I = 0` almost everywhere. -/
theorem ae_eq_zero_of_separatesPoints_of_forall_integral_comp_mul_eq_zero {ρ : Z → ℝ}
    {I : Z → 𝕜} (hw : Integrable (fun z ↦ (ρ z : 𝕜) * I z) ν) (hρ : 0 ≤ ρ) (hp : Continuous p)
    {K : Set Z} (hK : IsCompact K) (hIK : ContinuousOn I K)
    (hIp : ∀ a ∈ K, ∀ b ∈ K, p a = p b → I a = I b)
    (hρK : ∀ z, ρ z ≠ 0 → ∃ k ∈ K, p k = p z ∧ I k = I z)
    (S : Submonoid C(X, 𝕜)) (hstar : ∀ φ ∈ S, Star.star φ ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ φ ∈ S, φ x ≠ φ y)
    (h : ∀ φ ∈ S, ∫ z, φ (p z) * ((ρ z : 𝕜) * I z) ∂ν = 0) :
    (fun z ↦ (ρ z : 𝕜) * I z) =ᵐ[ν] 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : T2Space X := ⟨fun x y hxy ↦ by
    obtain ⟨φ, -, hφ⟩ := hsep x y hxy
    exact separated_by_continuous φ.continuous hφ⟩
  -- Where `ρ ≠ 0`, the conjugate of `I` is a continuous function `χ` of `p`.
  obtain ⟨χ, hχ⟩ := (ContinuousMap.exists_comp_eq_iff_factorsThrough
    (p := ⟨fun k : K ↦ p k, by fun_prop⟩)
    (f := ⟨fun k : K ↦ star (I k), (continuousOn_iff_continuous_domRestrict.1 hIK).star⟩)).2
      fun a b hab ↦ congrArg star (hIp a a.property b b.property hab)
  have hχI (z : Z) : χ (p z) * ((ρ z : 𝕜) * I z) = ((ρ z * ‖I z‖ ^ 2 : ℝ) : 𝕜) := by
    by_cases hz : ρ z = 0
    · simp [hz]
    obtain ⟨k, hk, hpk, hIk⟩ := hρK z hz
    have hχz : χ (p z) = star (I z) := by
      rw [← hpk, ← hIk]
      exact DFunLike.congr_fun hχ ⟨k, hk⟩
    rw [hχz, mul_left_comm, RCLike.star_def, RCLike.conj_mul]
    push_cast
    rfl
  -- So `∫ ρ |I|² = 0`.
  have hzero := hw.integral_comp_smul_eq_zero_of_separatesPoints hp S hstar hsep h χ
  have hint : Integrable (fun z ↦ χ (p z) * ((ρ z : 𝕜) * I z)) ν :=
    hw.bdd_mul (χ.continuous.comp hp).aestronglyMeasurable
      (.of_forall fun z ↦ χ.norm_coe_le_norm (p z))
  simp only [smul_eq_mul, hχI, integral_ofReal, RCLike.ofReal_eq_zero] at hzero
  simp only [hχI] at hint
  have hint' : Integrable (fun z ↦ ρ z * ‖I z‖ ^ 2) ν := by simpa using hint.re
  filter_upwards [(integral_eq_zero_iff_of_nonneg
    (fun z ↦ mul_nonneg (hρ z) (sq_nonneg _)) hint').1 hzero] with z hz
  simpa using hz

end MeasureTheory.Integrable
