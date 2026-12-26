/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Integral.ContinuousMap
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
a weight `ρ ≥ 0` and a function `I` for which some continuous `χ` on `X` satisfies
`χ (p z) = conj (I z)` at every `z` with `ρ z ≠ 0`: then `∫ ρ |I|² = 0`. If `I` is continuous on a
compact set `K` and constant on the fibres of `p` in `K`, then
`ContinuousMap.exists_comp_eq_iff_factorsThrough` gives a `χ` with this property on `K`.

## Main results

* `Continuous.eq_zero_of_separatesPoints_of_forall_integral_mul_eq_zero`: the statement on the
  compact space itself.
* `MeasureTheory.Integrable.integral_comp_smul_eq_zero_of_separatesPoints`: from the tests read
  through `p` to all continuous functions read through `p`.
* `MeasureTheory.Integrable.ae_eq_zero_of_separatesPoints_of_forall_integral_comp_mul_eq_zero`:
  if `χ ∘ p = conj I` where the weight `ρ ≥ 0` is not zero, for a continuous `χ` on `X`, and `ρ I`
  is orthogonal to the tests read through `p`, then `ρ I = 0` almost everywhere.

## Attribution

The statements for tests read through a map are adapted from
`New.SiegelWeil.integral_continuousMap_frameChar_eq_zero` and from the last step of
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
    (hf.integrable_of_compactSpace.integral_smul_eq_zero_of_span_closure_eq_top continuous_id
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
    ∫ z, φ (p z) • w z ∂ν = 0 :=
  hw.integral_smul_eq_zero_of_span_closure_eq_top hp
    (Submodule.dense_iff_topologicalClosure_eq_top.mp (S.dense_span_of_separatesPoints hstar hsep))
    h φ

/-- **Weighted functions of the tests.** Let `p : Z → X` be continuous with `X` compact, and `S` a
separating monoid of continuous functions on `X` closed under conjugation. Let `ρ ≥ 0` be a weight
and `I` a function on `Z` with `ρ I` integrable, and suppose that a continuous function `χ` on `X`
satisfies `χ (p z) = conj (I z)` at every `z` with `ρ z ≠ 0`. If `∫ φ(p z) ρ(z) I(z) dν = 0` for
all `φ ∈ S`, then `ρ I = 0` almost everywhere. -/
theorem ae_eq_zero_of_separatesPoints_of_forall_integral_comp_mul_eq_zero {ρ : Z → ℝ}
    {I : Z → 𝕜} (hw : Integrable (fun z ↦ (ρ z : 𝕜) * I z) ν) (hρ : 0 ≤ ρ) (hp : Continuous p)
    (χ : C(X, 𝕜)) (hχ : ∀ z, ρ z ≠ 0 → χ (p z) = star (I z))
    (S : Submonoid C(X, 𝕜)) (hstar : ∀ φ ∈ S, Star.star φ ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ φ ∈ S, φ x ≠ φ y)
    (h : ∀ φ ∈ S, ∫ z, φ (p z) * ((ρ z : 𝕜) * I z) ∂ν = 0) :
    (fun z ↦ (ρ z : 𝕜) * I z) =ᵐ[ν] 0 := by
  have hχI (z : Z) : χ (p z) * ((ρ z : 𝕜) * I z) = ((ρ z * ‖I z‖ ^ 2 : ℝ) : 𝕜) := by
    by_cases hz : ρ z = 0
    · simp [hz]
    rw [hχ z hz, mul_left_comm, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_mul,
      RCLike.ofReal_pow]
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
