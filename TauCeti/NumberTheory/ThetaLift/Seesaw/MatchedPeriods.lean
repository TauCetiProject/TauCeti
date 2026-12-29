/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proportional periods from matching kernels

In the seesaw argument the two kernels need only agree after inserting the weights
and pulling back along the two period maps. The resulting integrands are indexed by
a finite set of tests that can vary with the output coordinate. Integrability on
the product permits the two lifts to integrate in opposite orders.

The comparison kernel and its scalar may depend on the polynomial datum. A common
linear functional on the real translates models evaluation after convolution.
Only the transposed period vector has to be linear in the polynomial datum.

## Attribution

The seesaw argument goes back to Kudla (1984). For an earlier formalization see
`New.Exchange.IsSeesawMatched` and `New.Exchange.seesaw_periods` in
[grh-lean](https://github.com/lsernau/grh-lean), `grh/src/Lib/Weil/Seesaw.lean`.
Here we work with an abstract spanning set and families of weighted kernels.
-/

public section

open MeasureTheory

namespace TauCeti.ThetaLift

variable {X Y J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Suppose a spanning set of data admits matching weighted kernels on the reversed
product. Their periods come from applying a common linear functional to translated
periods whose weighted sums are pointwise proportional to a fixed vector.
Then a *single* scalar per datum works for all coordinates of the transposed period vector,
even when the test sets differ or the comparison vector vanishes. -/
theorem exists_period_scalar_of_matching_span {𝕜 : Type*} [NormedField 𝕜] [NormedSpace ℝ 𝕜]
    {P : Type*} [AddCommMonoid P] [Module 𝕜 P]
    {W : J → Type*} [∀ j, Fintype (W j)] (u : ∀ j, W j → 𝕜) (c : J → 𝕜)
    (L : P →ₗ[𝕜] (J → 𝕜)) {s : Set P} (hs : Submodule.span 𝕜 s = ⊤)
    (F : P → ∀ j, W j → X → Y → 𝕜)
    (hF : ∀ p ∈ s, ∀ j, L p j = ∑ i, u j i * ∫ x, ∫ y, F p j i x y ∂ν ∂μ)
    {R : Type*}
    (hm : ∀ p ∈ s, ∃ (G : ∀ j, W j → Y → X → 𝕜) (H : ∀ j, W j → R → 𝕜)
        (A : (R → 𝕜) →ₗ[𝕜] 𝕜) (b : R → 𝕜),
      (∀ j i, Integrable (Function.uncurry (F p j i)) (μ.prod ν)) ∧
      (∀ j i, ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, F p j i x y = G j i y x) ∧
      (∀ j i, (∫ y, ∫ x, G j i y x ∂μ ∂ν) = A (H j i)) ∧
      (∀ r j, ∑ i, u j i * H j i r = b r * c j))
    (p : P) : ∃ b : 𝕜, ∀ j, L p j = b * c j := by
  have hp : p ∈ Submodule.span 𝕜 s := by rw [hs]; exact Submodule.mem_top
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨G, H, A, b, hi, he, hG, hb⟩ := hm q hq
    refine ⟨A b, fun j ↦ ?_⟩
    have heq : ∑ i, u j i • H j i = c j • b := by
      funext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb, mul_comm (c j)]
    rw [hF q hq, mul_comm (A b), ← smul_eq_mul, ← map_smul, ← heq, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_integral_swap (hi j i), map_smul, smul_eq_mul, ← hG]
    exact congrArg (u j i * ·) (integral_congr_ae
      ((he j i).mono fun _ h ↦ integral_congr_ae h))
  | zero => exact ⟨0, by simp⟩
  | add q r _ _ hq hr =>
    obtain ⟨a, ha⟩ := hq
    obtain ⟨b, hb⟩ := hr
    exact ⟨a + b, fun j ↦ by rw [map_add, Pi.add_apply, ha, hb, add_mul]⟩
  | smul a q _ hq =>
    obtain ⟨b, hb⟩ := hq
    exact ⟨a * b, fun j ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, hb, mul_assoc]⟩

end TauCeti.ThetaLift
