/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.Analysis.MeanInequalities
import TauCeti.Probability.Martingale.MaximalInequality.DualDoob

/-!
# Conditional differences in mixed `Lʳ(ℓˢ)` norms

Let `ℱ` be a filtration, on a countable linearly ordered index set, such that the restriction of
`μ` to each `ℱ i` is σ-finite, and let `uᵢ` be Banach-valued functions. Writing `Eᵢ` for the
relative conditional expectation with respect to `ℱ i` (`TauCeti.IsRelativeCondExp`), the
diagonal map `(uᵢ) ↦ (Eᵢ uᵢ)` is bounded on the mixed norm space `Lʳ(ℓˢ)` for `1 ≤ s ≤ r`:

`‖(∑ᵢ ‖Eᵢ uᵢ‖ ^ s) ^ (1 / s)‖ᵣ ≤ (r / s) ^ (1 / s) ‖(∑ᵢ ‖uᵢ‖ ^ s) ^ (1 / s)‖ᵣ`

(`TauCeti.eLpNorm_rpow_tsum_rpow_le_of_isRelativeCondExp`). Conditional Jensen bounds
`‖Eᵢ uᵢ‖ ^ s` by the nonnegative conditional expectation of `‖uᵢ‖ ^ s`
(`TauCeti.IsRelativeCondExp.ae_eNorm_rpow_le_condLExp`), and the dual Doob inequality
(`TauCeti.eLpNorm_tsum_condLExp_le`) at the exponent `r / s ≥ 1` bounds the sum of these.

For a filtration indexed by `ℕ` the coordinatewise conditional differences

`(u₀, u₁, u₂, …) ↦ (E₀ u₀, (E₁ - E₀) u₁, (E₂ - E₁) u₂, …)`

therefore satisfy the same bound with the constant `2 (r / s) ^ (1 / s)`
(`TauCeti.eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp`), by Minkowski's inequality
in `ℓˢ` and in `Lʳ`. This is the estimate behind the conditional difference projection on
`Lʳ(S; ℓˢ(X))`, which compares martingale type and cotype at different exponents, in the range
`s ≤ r`; the range `r < s` follows from it by duality and is not treated here.

The ambient measure may be infinite, and the `uᵢ` are only assumed to be almost everywhere
strongly measurable: conditional Jensen holds for relative conditional expectations of such
functions without any integrability. All sums are taken in `ℝ≥0∞`, so no summability is assumed
either. At `r = ∞` the constant is infinite.

## Main results

* `TauCeti.eLpNorm_rpow_tsum_rpow_le_of_isRelativeCondExp`: the diagonal map `(uᵢ) ↦ (Eᵢ uᵢ)`
  on `Lʳ(ℓˢ)`, `1 ≤ s ≤ r`.
* `TauCeti.eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp`: the conditional differences
  `(E₀ u₀, (E₁ - E₀) u₁, …)` on `Lʳ(ℓˢ)`, `1 ≤ s ≤ r`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.2 (dual Doob inequality) and §3.5, pp. 238–244 (martingale type and
  cotype).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω ι E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

section Diagonal

variable [LinearOrder ι] [Countable ι] {ℱ : Filtration ι m₀} [SigmaFiniteFiltration μ ℱ]

/-- **Conditional expectations on mixed norm sequence spaces.** Let `hᵢ` be a relative conditional
expectation of `uᵢ` with respect to `ℱ i` for each `i` of a countable index set. For
`1 ≤ s ≤ r ≤ ∞`,

`‖(∑ᵢ ‖hᵢ‖ ^ s) ^ (1 / s)‖ᵣ ≤ (r / s) ^ (1 / s) ‖(∑ᵢ ‖uᵢ‖ ^ s) ^ (1 / s)‖ᵣ`,

with both series summed in `ℝ≥0∞`. The measure may be infinite and the `uᵢ` need not be
integrable. At `r = ∞` the constant is infinite, so the bound only asserts that the left side
vanishes when the right side does. -/
theorem eLpNorm_rpow_tsum_rpow_le_of_isRelativeCondExp {u h : ι → Ω → E}
    (hu : ∀ i, AEStronglyMeasurable (u i) μ) (hh : ∀ i, IsRelativeCondExp (ℱ.le i) μ (u i) (h i))
    {s : ℝ} (hs : 1 ≤ s) {r : ℝ≥0∞} (hsr : ENNReal.ofReal s ≤ r) :
    eLpNorm (fun ω ↦ (∑' i, ‖h i ω‖ₑ ^ s) ^ (1 / s)) r μ ≤
      (r / ENNReal.ofReal s) ^ (1 / s) * eLpNorm (fun ω ↦ (∑' i, ‖u i ω‖ₑ ^ s) ^ (1 / s)) r μ := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hp : 1 ≤ r / ENNReal.ofReal s := by
    rwa [ENNReal.le_div_iff_mul_le (by simp [hs0]) (by simp), one_mul]
  -- The `Lʳ` norm of a `1 / s`-th power is the `1 / s`-th power of an `L^(r / s)` norm.
  have hpow (F : Ω → ℝ≥0∞) (hF : AEMeasurable F μ) :
      eLpNorm (fun ω ↦ F ω ^ (1 / s)) r μ = eLpNorm F (r / ENNReal.ofReal s) μ ^ (1 / s) := by
    have := eLpNorm_eNorm_rpow (p := r) F hF.aestronglyMeasurable (one_div_pos.2 hs0)
    simp only [eNorm_eq_self] at this
    rw [this, ENNReal.ofReal_div_of_pos hs0, ENNReal.ofReal_one, mul_one_div]
  have hum : ∀ i, AEMeasurable (fun ω ↦ ‖u i ω‖ₑ ^ s) μ := fun i ↦ (hu i).eNorm.pow_const s
  have hhm : AEMeasurable (fun ω ↦ ∑' i, ‖h i ω‖ₑ ^ s) μ :=
    AEMeasurable.tsum fun i ↦ ((hh i).aestronglyMeasurable.mono (ℱ.le i)).eNorm.pow_const s
  rw [hpow _ hhm, hpow _ (AEMeasurable.tsum hum),
    ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs0.le)]
  gcongr
  -- Conditional Jensen bounds each term, and dual Doob bounds the sum at the exponent `r / s`.
  refine le_trans (eLpNorm_mono_eNorm_ae hhm.aestronglyMeasurable ?_)
    (eLpNorm_tsum_condLExp_le (ℱ := ℱ) hum hp)
  filter_upwards [ae_all_iff.2 fun i ↦ (hh i).ae_eNorm_rpow_le_condLExp (hu i) hs] with ω hω
  simpa only [eNorm_eq_self] using tsum_le_tsum hω

end Diagonal

/-- **Conditional differences on mixed norm sequence spaces.** Let `ℱ` be a filtration indexed by
`ℕ`. For each `j` let `hⱼ` be a relative conditional expectation of `uⱼ` with respect to `ℱ j` and
`kⱼ` one of `uⱼ₊₁` with respect to `ℱ j`, so that `hⱼ₊₁ - kⱼ = (Eⱼ₊₁ - Eⱼ) uⱼ₊₁`. For
`1 ≤ s ≤ r ≤ ∞` the sequence `(h₀, h₁ - k₀, h₂ - k₁, …)` of conditional differences satisfies

`‖(‖h₀‖ ^ s + ∑ⱼ ‖hⱼ₊₁ - kⱼ‖ ^ s) ^ (1 / s)‖ᵣ ≤ 2 (r / s) ^ (1 / s) ‖(∑ⱼ ‖uⱼ‖ ^ s) ^ (1 / s)‖ᵣ`,

with both series summed in `ℝ≥0∞`. The measure may be infinite and the `uⱼ` need not be
integrable. At `r = ∞` the constant is infinite. -/
theorem eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp {ℱ : Filtration ℕ m₀}
    [SigmaFiniteFiltration μ ℱ] {u h k : ℕ → Ω → E} (hu : ∀ j, AEStronglyMeasurable (u j) μ)
    (hh : ∀ j, IsRelativeCondExp (ℱ.le j) μ (u j) (h j))
    (hk : ∀ j, IsRelativeCondExp (ℱ.le j) μ (u (j + 1)) (k j)) {s : ℝ} (hs : 1 ≤ s) {r : ℝ≥0∞}
    (hsr : ENNReal.ofReal s ≤ r) :
    eLpNorm (fun ω ↦ (‖h 0 ω‖ₑ ^ s + ∑' j, ‖h (j + 1) ω - k j ω‖ₑ ^ s) ^ (1 / s)) r μ ≤
      2 * (r / ENNReal.ofReal s) ^ (1 / s) *
        eLpNorm (fun ω ↦ (∑' j, ‖u j ω‖ₑ ^ s) ^ (1 / s)) r μ := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hr : 1 ≤ r := le_trans (by simpa using ENNReal.ofReal_le_ofReal hs) hsr
  have hhm : ∀ j, AEStronglyMeasurable (h j) μ := fun j ↦ (hh j).aestronglyMeasurable.mono (ℱ.le j)
  have hkm : ∀ j, AEStronglyMeasurable (k j) μ := fun j ↦ (hk j).aestronglyMeasurable.mono (ℱ.le j)
  -- Minkowski's inequality in `ℓˢ`, after padding the `kⱼ` by a zero in front.
  have hpt (ω : Ω) : (‖h 0 ω‖ₑ ^ s + ∑' j, ‖h (j + 1) ω - k j ω‖ₑ ^ s) ^ (1 / s) ≤
      (∑' j, ‖h j ω‖ₑ ^ s) ^ (1 / s) + (∑' j, ‖k j ω‖ₑ ^ s) ^ (1 / s) := by
    let b : ℕ → ℝ≥0∞ := fun | 0 => 0 | j + 1 => ‖k j ω‖ₑ
    have hb : ∑' j, b j ^ s = ∑' j, ‖k j ω‖ₑ ^ s := by
      rw [tsum_eq_zero_add' CompleteLattice.summable]
      simp [b, ENNReal.zero_rpow_of_pos hs0]
    rw [← hb]
    refine le_trans ?_ (ENNReal.Lp_add_le_tsum (fun j ↦ ‖h j ω‖ₑ) b hs)
    gcongr
    conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
    refine add_le_add ?_ ?_
    · simp [b]
    · exact tsum_le_tsum fun j ↦ ENNReal.rpow_le_rpow eNorm_sub_le hs0.le
  -- Both pieces are bounded by the diagonal estimate.
  have hU : eLpNorm (fun ω ↦ (∑' j, ‖u (j + 1) ω‖ₑ ^ s) ^ (1 / s)) r μ ≤
      eLpNorm (fun ω ↦ (∑' j, ‖u j ω‖ₑ ^ s) ^ (1 / s)) r μ := by
    refine eLpNorm_mono_eNorm_ae (((AEMeasurable.tsum fun j ↦
      (hu (j + 1)).eNorm.pow_const s).pow_const _).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    simp only [eNorm_eq_self]
    gcongr ?_ ^ _
    exact tsum_comp_le_tsum_of_injective (add_left_injective 1) fun j ↦ ‖u j ω‖ₑ ^ s
  calc eLpNorm (fun ω ↦ (‖h 0 ω‖ₑ ^ s + ∑' j, ‖h (j + 1) ω - k j ω‖ₑ ^ s) ^ (1 / s)) r μ
      ≤ eLpNorm ((fun ω ↦ (∑' j, ‖h j ω‖ₑ ^ s) ^ (1 / s)) +
          fun ω ↦ (∑' j, ‖k j ω‖ₑ ^ s) ^ (1 / s)) r μ := by
        refine eLpNorm_mono_eNorm_ae ?_ (.of_forall fun ω ↦ ?_)
        · exact ((((hhm 0).eNorm.pow_const s).add (AEMeasurable.tsum fun j ↦
            ((hhm (j + 1)).sub (hkm j)).eNorm.pow_const s)).pow_const _).aestronglyMeasurable
        · simpa only [eNorm_eq_self, Pi.add_apply] using hpt ω
    _ ≤ eLpNorm (fun ω ↦ (∑' j, ‖h j ω‖ₑ ^ s) ^ (1 / s)) r μ +
          eLpNorm (fun ω ↦ (∑' j, ‖k j ω‖ₑ ^ s) ^ (1 / s)) r μ := eLpNorm_add_le hr
    _ ≤ (r / ENNReal.ofReal s) ^ (1 / s) * eLpNorm (fun ω ↦ (∑' j, ‖u j ω‖ₑ ^ s) ^ (1 / s)) r μ +
          (r / ENNReal.ofReal s) ^ (1 / s) *
            eLpNorm (fun ω ↦ (∑' j, ‖u j ω‖ₑ ^ s) ^ (1 / s)) r μ := by
        gcongr
        · exact eLpNorm_rpow_tsum_rpow_le_of_isRelativeCondExp hu hh hs hsr
        · exact (eLpNorm_rpow_tsum_rpow_le_of_isRelativeCondExp (fun j ↦ hu (j + 1)) hk hs
            hsr).trans (by gcongr)
    _ = _ := by rw [← two_mul, mul_assoc]

end TauCeti
