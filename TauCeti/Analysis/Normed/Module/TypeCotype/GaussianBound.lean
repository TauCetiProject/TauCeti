/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Probability.RandomSums.Norm.Index
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Probability.RandomSums.Norm.SupremumComparison

/-!
# Comparing coefficient laws on uniform supremum blocks

Suppose that a normed space `E` contains the finite supremum spaces `ℓ∞_n` uniformly: for every
`n` there are vectors `x₁, …, xₙ` and a scale `b > 0` with
`b ‖a‖ ≤ ‖∑ aᵢ xᵢ‖ ≤ D b ‖a‖` for all scalar tuples `a`, where `‖a‖` is the supremum norm and
the distortion `D` does not depend on `n`. Then a uniform comparison
`H_s^μ(x) ≤ C H_t^ν(x)`, with `s ≠ 0`, of the random norms of two coefficient laws on all finite
tuples in `E` forces the same comparison of their essential suprema,
`‖ξ_μ‖_∞ ≤ C D ‖ξ_ν‖_∞`.

Indeed, on the coordinate vectors of `ℓ∞_n` the random norm with law `μ` is the moment of the
maximum of `n` independent copies of `|ξ_μ|`. As `n` grows it tends to `‖ξ_μ‖_∞`
(`MeasureTheory.Measure.tendsto_lawNorm_pi_single`), while for `ν` it never exceeds `‖ξ_ν‖_∞`
(`MeasureTheory.Measure.lawNorm_pi_single_le_lawNorm_top`). The embedded copies transfer both
estimates to `E` at the cost of the distortion.

A standard Gaussian law is essentially unbounded and a unit law is bounded by one. Hence a space
that contains the supremum spaces uniformly admits no estimate of Gaussian random norms by unit
random norms with a finite constant, at any moments with nonzero Gaussian moment. Combined with
the Maurey–Pisier theorem, which produces such blocks in every space without finite cotype, this
shows that the domination of Gaussian sums by unit sums implies finite cotype.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 97–100.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

variable {E : Type*} [NormedAddCommGroup E]

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [SecondCountableTopology 𝕜] [NormedSpace 𝕜 E]

/-- If `E` contains the finite supremum spaces uniformly with distortion `D`, a uniform comparison
of the random norms with coefficient laws `μ` and `ν` on all finite tuples in `E` compares their
essential suprema with the same constant times `D`. The two moments are independent; only the
moment of `μ` must be nonzero. Neither law needs finite moments. -/
theorem eLpNorm_id_top_le_mul_of_forall_lawNorm_le_mul {μ ν : Measure 𝕜}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s t C : ℝ≥0∞} (hs : s ≠ 0) {D : ℝ}
    (hblock : ∀ n : ℕ, ∃ (x : Fin n → E) (b : ℝ), 0 < b ∧ ∀ a : Fin n → 𝕜,
      b * ‖a‖ ≤ ‖∑ i, a i • x i‖ ∧ ‖∑ i, a i • x i‖ ≤ D * b * ‖a‖)
    (h : ∀ (n : ℕ) (x : Fin n → E), μ.lawNorm s x ≤ C * ν.lawNorm t x) :
    eLpNorm id ∞ μ ≤ C * ENNReal.ofReal D * eLpNorm id ∞ ν := by
  -- Coordinate vectors of `ℓ∞_(n+1)`: their `μ`-norms tend to `‖ξ_μ‖_∞`, their `ν`-norms stay
  -- below `‖ξ_ν‖_∞`.
  let c : Unit → 𝕜 := fun _ ↦ 1
  have hlim := μ.tendsto_lawNorm_pi_single hs c
  have hν (n : ℕ) := ν.lawNorm_pi_single_le_lawNorm_top t (J := Fin (n + 1)) c
  rw [lawNorm_of_subsingleton (), eNorm_one, mul_one] at hlim
  simp only [lawNorm_of_subsingleton (), c, eNorm_one, mul_one] at hν
  refine le_of_tendsto' hlim fun n ↦ ?_
  obtain ⟨x, b, hb, hx⟩ := hblock (n + 1)
  -- Transfer along the map `a ↦ ∑ aᵢ xᵢ`, which sends the coordinate vectors to the `xᵢ`.
  let f : (Fin (n + 1) → 𝕜) →ₗ[𝕜] E := Fintype.linearCombination 𝕜 x
  have hfx : (fun k : Fin (n + 1) × Unit ↦ f (Pi.single k.1 (c k.2))) =
      x ∘ Equiv.prodPUnit (Fin (n + 1)) := by
    ext k
    simp [f, c, Fintype.linearCombination_apply_single]
  have hlow := f.lawNorm_le_mul_comp (ν := μ) (s := s) (C := b⁻¹)
    (fun a ↦ by simpa [f, Fintype.linearCombination_apply, le_inv_mul_iff₀ hb] using (hx a).1)
    (fun k : Fin (n + 1) × Unit ↦ Pi.single k.1 (c k.2))
  have hup := f.lawNorm_comp_le (ν := ν) (s := t) (C := D * b)
    (fun a ↦ by simpa [f, Fintype.linearCombination_apply] using (hx a).2)
    (fun k : Fin (n + 1) × Unit ↦ Pi.single k.1 (c k.2))
  rw [hfx, lawNorm_comp_equiv] at hlow hup
  calc μ.lawNorm s (fun k : Fin (n + 1) × Unit ↦ Pi.single k.1 (c k.2))
      _ ≤ ENNReal.ofReal b⁻¹ * (C * (ENNReal.ofReal (D * b) * eLpNorm id ∞ ν)) := by
        refine hlow.trans ?_
        gcongr
        refine (h _ x).trans ?_
        gcongr
        exact hup.trans (by gcongr; exact hν n)
      _ = C * ENNReal.ofReal (b⁻¹ * (D * b)) * eLpNorm id ∞ ν := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hb.le)]
        ring
      _ = C * ENNReal.ofReal D * eLpNorm id ∞ ν := by
        rw [mul_comm D b, inv_mul_cancel_left₀ hb.ne']

/-- If `E` contains the finite supremum spaces uniformly, random norms with an essentially
unbounded coefficient law admit no uniform estimate by random norms with an essentially bounded
law, for any nonzero moment of the unbounded law and any moment of the bounded one. -/
theorem not_exists_forall_lawNorm_le_mul_of_eLpNorm_id_top {μ ν : Measure 𝕜}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : eLpNorm id ∞ μ = ∞)
    (hν : eLpNorm id ∞ ν ≠ ∞) {s t : ℝ≥0∞} (hs : s ≠ 0) {D : ℝ}
    (hblock : ∀ n : ℕ, ∃ (x : Fin n → E) (b : ℝ), 0 < b ∧ ∀ a : Fin n → 𝕜,
      b * ‖a‖ ≤ ‖∑ i, a i • x i‖ ∧ ‖∑ i, a i • x i‖ ≤ D * b * ‖a‖) :
    ¬ ∃ C : ℝ≥0, ∀ (n : ℕ) (x : Fin n → E), μ.lawNorm s x ≤ C * ν.lawNorm t x := by
  rintro ⟨C, hC⟩
  have := eLpNorm_id_top_le_mul_of_forall_lawNorm_le_mul hs hblock hC
  rw [hμ, top_le_iff] at this
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hν this

end NormedField

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [NormedSpace 𝕜 E]

/-- If `E` contains the finite supremum spaces uniformly, Gaussian random norms admit no uniform
estimate by unit random norms (real signs over `ℝ`, uniform phases over `ℂ`), at any moments with
nonzero Gaussian moment. -/
theorem not_exists_forall_lawNorm_le_mul_of_isStandardGaussianLaw {g u : Measure 𝕜}
    (hg : IsStandardGaussianLaw g) (hu : IsUnitLaw u) [IsProbabilityMeasure u] {s t : ℝ≥0∞}
    (hs : s ≠ 0) {D : ℝ}
    (hblock : ∀ n : ℕ, ∃ (x : Fin n → E) (b : ℝ), 0 < b ∧ ∀ a : Fin n → 𝕜,
      b * ‖a‖ ≤ ‖∑ i, a i • x i‖ ∧ ‖∑ i, a i • x i‖ ≤ D * b * ‖a‖) :
    ¬ ∃ C : ℝ≥0, ∀ (n : ℕ) (x : Fin n → E), g.lawNorm s x ≤ C * u.lawNorm t x :=
  have := hg.isProbabilityMeasure
  not_exists_forall_lawNorm_le_mul_of_eLpNorm_id_top hg.eLpNorm_id_top
    (by simp [hu.eLpNorm_id ENNReal.top_ne_zero]) hs hblock

end RCLike

end TauCeti.TypeCotype
