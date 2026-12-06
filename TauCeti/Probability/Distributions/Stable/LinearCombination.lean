/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Stable.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Probability.Distributions.Stable.Moments
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.HasLaw

/-!
# Linear combinations of independent symmetric stable variables

Let `0 < α ≤ 2` and let `X i` be independent random variables with centered symmetric stable
laws `stableMeasure α 0 (σ i) 0`. Then a real linear combination `∑ i ∈ s, a i * X i` has the
centered symmetric stable law of scale `(∑ i ∈ s, (|a i| * σ i) ^ α) ^ (1 / α)`
(`ProbabilityTheory.iIndepFun.hasLaw_sum_mul_stableMeasure`): the characteristic function of
the combination is `∏ i ∈ s, exp (-|a i σ i t| ^ α) = exp (-∑ i ∈ s, (|a i| σ i) ^ α |t| ^ α)`.

Consequently, for every exponent `p`, the `Lᵖ` norm of the combination is that scale times the
`Lᵖ` norm `c` of the standard law `stableMeasure α 0 1 0`. For `1 ≤ α ≤ 2` this is
`c` times the `ℓ^α` norm of the coefficient family `i ↦ |a i| * σ i`. For `0 < p < α` the
constant `c` is finite and positive, with the explicit value of
`TauCeti.Probability.eLpNorm_id_stableMeasure`. With equal scales this is the identity behind
the isometric embeddings of `ℓ^α` into `Lᵖ`, `1 ≤ p < α < 2`. With the scales
`σ i = λ (A i) ^ (1 / α)` of disjoint sets `A i`, the factor `(∑ i, (|a i| * σ i) ^ α) ^ (1 / α)`
is the `L^α(λ)` norm of the step function `∑ i, a i • 𝟙_{A i}`, which is the identity behind
the isometric embeddings of `L^α` into `Lᵖ`. At `α = 2` the laws are centered Gaussians.

## Main results

* `ProbabilityTheory.iIndepFun.hasLaw_sum_mul_stableMeasure`: the law of a linear combination
  of independent centered symmetric stable variables.
* `ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_stableMeasure`: its `Lᵖ` norm, for every `p`.
* `TauCeti.Probability.norm_sum_smul_stableMeasure`: the same identity for finite combinations
  of elements of `Lᵖ`.
* `TauCeti.Probability.eLpNorm_id_stableMeasure_lt_top`,
  `TauCeti.Probability.eLpNorm_id_stableMeasure_ne_zero` and
  `TauCeti.Probability.toReal_eLpNorm_id_stableMeasure_pos`: the constant `c` is finite for
  `p < α` and nonzero for every `p ≠ 0`.

## References

* G. Samorodnitsky, M. S. Taqqu, *Stable Non-Gaussian Random Processes*, Chapman & Hall, 1994,
  section 1.2 (Properties 1.2.1 and 1.2.3).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {α : ℝ}

/-! ### The `Lᵖ` norm of the standard law -/

/-- The `Lᵖ` norm of a centered symmetric stable law is finite for `p < α`, `p ≠ ∞`. -/
theorem eLpNorm_id_stableMeasure_lt_top (hα : α ∈ Ioc 0 2) (s : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hpα : p.toReal < α) : eLpNorm id p (stableMeasure α 0 s 0) < ∞ := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · rw [eLpNorm_exponent_zero aestronglyMeasurable_id]
    exact ENNReal.zero_lt_top
  · rw [eLpNorm_id_stableMeasure hα s hp₀ hp hpα]
    exact ENNReal.ofReal_lt_top

/-- A centered symmetric stable law of nonzero scale has nonzero `Lᵖ` norm, for every
`p ≠ 0`: otherwise it would be the Dirac mass at the origin, whose characteristic function is
identically one. -/
theorem eLpNorm_id_stableMeasure_ne_zero (hα : α ∈ Ioc 0 2) {s : ℝ≥0} (hs : s ≠ 0)
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) : eLpNorm id p (stableMeasure α 0 s 0) ≠ 0 := by
  have := isProbabilityMeasure_stableMeasure hα (by simp : |(0 : ℝ)| ≤ 1) s 0
  rw [Ne, eLpNorm_eq_zero_iff hp₀]
  intro h
  have hae : (fun x : ℝ ↦ Complex.exp ((1 : ℝ) * x * Complex.I)) =ᵐ[stableMeasure α 0 s 0]
      fun _ ↦ 1 := h.mono fun x hx ↦ by
    simp only [id, Pi.zero_apply] at hx
    simp [hx]
  have hone : charFun (stableMeasure α 0 s 0) 1 = 1 := by
    rw [charFun_apply_real, integral_congr_ae hae]
    simp
  have hlt : Real.exp (-|(s : ℝ) * 1| ^ α) < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero, mul_one, abs_of_nonneg s.coe_nonneg]
    exact Real.rpow_pos_of_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)) α
  rw [charFun_stableMeasure_zero_skew_zero_location hα, ← Complex.ofReal_one,
    Complex.ofReal_inj] at hone
  exact hlt.ne hone

/-- For `0 < p < α`, `p ≠ ∞`, a centered symmetric stable law of nonzero scale has positive
finite `Lᵖ` norm. -/
theorem toReal_eLpNorm_id_stableMeasure_pos (hα : α ∈ Ioc 0 2) {s : ℝ≥0} (hs : s ≠ 0)
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) (hpα : p.toReal < α) :
    0 < (eLpNorm id p (stableMeasure α 0 s 0)).toReal :=
  ENNReal.toReal_pos (eLpNorm_id_stableMeasure_ne_zero hα hs hp₀)
    (eLpNorm_id_stableMeasure_lt_top hα s hp hpα).ne

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

open TauCeti.Probability

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι} {α : ℝ}
  {X : ι → Ω → ℝ} {σ : ι → ℝ≥0}

/-- **Linear combinations of independent symmetric stable variables.** If the variables indexed
by `s` are independent with centered symmetric stable laws `stableMeasure α 0 (σ i) 0`, then
`∑ i ∈ s, a i * X i` has the centered symmetric stable law of scale
`(∑ i ∈ s, (|a i| * σ i) ^ α) ^ (1 / α)`. -/
theorem hasLaw_sum_mul_stableMeasure (hα : α ∈ Ioc 0 2) (hInd : iIndepFun (s.restrict X) P)
    (hLaw : ∀ i ∈ s, HasLaw (X i) (stableMeasure α 0 (σ i) 0) P) (a : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i ∈ s, a i * X i ω)
      (stableMeasure α 0 ((∑ i ∈ s, (‖a i‖₊ * σ i) ^ α) ^ α⁻¹) 0) P := by
  have := hInd.isProbabilityMeasure
  -- Each summand is a centered symmetric stable variable of scale `|a i| * σ i`.
  have hY (i : ι) (hi : i ∈ s) :
      HasLaw (fun ω ↦ a i * X i ω) (stableMeasure α 0 (‖a i‖₊ * σ i) 0) P := by
    simpa using hasLaw_affine_stableMeasure 0 (a i) (Or.inr ⟨hα, by simp⟩) (hLaw i hi)
  have hYInd : iIndepFun (s.restrict fun i ω ↦ a i * X i ω) P :=
    hInd.comp (fun i x ↦ a i * x) fun _ ↦ measurable_const_mul _
  refine ⟨Finset.aemeasurable_fun_sum s fun i hi ↦ (hY i hi).aemeasurable,
    Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [hYInd.charFun_map_fun_finsetSum_eq_prod fun i hi ↦ (hY i hi).aemeasurable,
    Finset.prod_apply, Finset.prod_congr rfl fun i hi ↦ by
      rw [(hY i hi).map_eq, charFun_stableMeasure_zero_skew_zero_location hα],
    charFun_stableMeasure_zero_skew_zero_location hα, ← Complex.ofReal_prod, ← Real.exp_sum]
  -- Both exponents are `-(∑ i ∈ s, (|a i| * σ i) ^ α) * |t| ^ α`.
  congr 2
  rw [Finset.sum_neg_distrib, neg_inj]
  have hsum : 0 ≤ ∑ i ∈ s, ((‖a i‖₊ * σ i : ℝ≥0) : ℝ) ^ α :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  simp only [abs_mul, NNReal.abs_eq, NNReal.coe_rpow, NNReal.coe_sum,
    Real.mul_rpow (NNReal.coe_nonneg _) (abs_nonneg t), ← Finset.sum_mul]
  rw [abs_of_nonneg (Real.rpow_nonneg hsum _), Real.mul_rpow (by positivity) (abs_nonneg t),
    Real.rpow_inv_rpow hsum hα.1.ne']

/-- The `Lᵖ` norm, for every exponent, of a linear combination of independent centered symmetric
stable variables with laws `stableMeasure α 0 (σ i) 0` is `(∑ i ∈ s, (|a i| * σ i) ^ α) ^ (1 / α)`
times the `Lᵖ` norm of the standard law `stableMeasure α 0 1 0`. -/
theorem eLpNorm_sum_mul_stableMeasure (hα : α ∈ Ioc 0 2) (hInd : iIndepFun (s.restrict X) P)
    (hLaw : ∀ i ∈ s, HasLaw (X i) (stableMeasure α 0 (σ i) 0) P) (a : ι → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, a i * X i ω) p P =
      ((∑ i ∈ s, (‖a i‖₊ * σ i) ^ α) ^ α⁻¹ : ℝ≥0) * eLpNorm id p (stableMeasure α 0 1 0) := by
  have h := hInd.hasLaw_sum_mul_stableMeasure hα hLaw a
  rw [← stableMeasure_one_zero_map_affine] at h
  simp only [zero_add] at h
  rw [h.eLpNorm_eq_enorm_mul_of_map_mul, Real.eNorm_of_nonneg (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal]

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞} {α : ℝ}

/-- In `Lᵖ`, a linear combination of independent centered symmetric stable variables with laws
`stableMeasure α 0 (σ i) 0` has norm `c * (∑ i ∈ s, (|a i| * σ i) ^ α) ^ (1 / α)`, where `c` is
the `Lᵖ` norm of the standard law `stableMeasure α 0 1 0`. -/
theorem norm_sum_smul_stableMeasure (hα : α ∈ Ioc 0 2) {σ : ι → ℝ≥0} (g : ι → Lp ℝ p P)
    (hInd : iIndepFun (fun i ↦ (g i : Ω → ℝ)) P)
    (hLaw : ∀ i, HasLaw (g i) (stableMeasure α 0 (σ i) 0) P) (s : Finset ι) (a : ι → ℝ) :
    ‖∑ i ∈ s, a i • g i‖ = (eLpNorm id p (stableMeasure α 0 1 0)).toReal *
      (∑ i ∈ s, (|a i| * σ i) ^ α) ^ α⁻¹ := by
  rw [Lp.norm_sum_smul_eq_toReal_eLpNorm]
  simp only [smul_eq_mul]
  rw [(hInd.restrict s).eLpNorm_sum_mul_stableMeasure hα (fun i _ ↦ hLaw i) a p,
    ENNReal.toReal_mul, ENNReal.coe_toReal, mul_comm]
  simp [NNReal.coe_rpow, NNReal.coe_sum]

end TauCeti.Probability
