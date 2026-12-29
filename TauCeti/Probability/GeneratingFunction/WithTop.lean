/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import TauCeti.Probability.GeneratingFunction
import Mathlib.Data.Nat.Cast.WithTop

/-!
# Generating functions of laws on `ℕ ∪ {∞}`

The generating function of a law `μ` on `WithTop ℕ`, such as the law of a random time that may be
infinite, is `s ↦ ∫ t, s ^ t ∂μ`, where `s ^ t` is read as `0` at `t = ∞`. If `μ` is carried by `ℕ`
this is the generating function `TauCeti.Probability.pgf` of a law on `ℕ`
(`TauCeti.Probability.integral_untopD_map_pow_map_natCast`). Conversely, a probability measure `μ`
whose generating function agrees on `(-1, 1)` with that of a probability measure `ρ` on `ℕ` has no
mass at `∞` and equals `ρ` (`TauCeti.Probability.eq_map_natCast_iff_integral_untopD_map_pow`).

## Main results

* `TauCeti.Probability.integral_untopD_map_pow_map_natCast`: the generating function of a law
  carried by `ℕ`.
* `TauCeti.Probability.eq_map_natCast_iff_integral_untopD_map_pow`: a probability measure on
  `WithTop ℕ` is a given law on `ℕ` exactly when the generating functions agree on `(-1, 1)`.

## References

* W. Feller, *An introduction to probability theory and its applications*, vol. 1, third edition,
  Wiley, 1968, Chapter XI.
-/

public section

open MeasureTheory

namespace TauCeti.Probability

/-- The generating function of a law on `ℕ`, seen as a law on `WithTop ℕ`. -/
theorem integral_untopD_map_pow_map_natCast (ρ : Measure ℕ) (s : ℝ) :
    ∫ t, (t.map (s ^ ·)).untopD 0 ∂ρ.map (Nat.cast : ℕ → WithTop ℕ) = pgf id ρ s := by
  simp only [(MeasurableEmbedding.natCast (α := WithTop ℕ)).integral_map, Nat.cast_withTop,
    WithTop.map_coe, WithTop.untopD_coe, pgf_def, id_eq]

/-- **A law on `WithTop ℕ` from its generating function.** A probability measure `μ` on `WithTop ℕ`
is a given probability measure `ρ` on `ℕ`, and so has no mass at `∞`, exactly when the generating
functions of `μ` and `ρ` agree on `(-1, 1)`. -/
theorem eq_map_natCast_iff_integral_untopD_map_pow {μ : Measure (WithTop ℕ)}
    [IsProbabilityMeasure μ] {ρ : Measure ℕ} [IsProbabilityMeasure ρ] :
    μ = ρ.map (Nat.cast : ℕ → WithTop ℕ) ↔
      ∀ s : ℝ, |s| < 1 → ∫ t, (t.map (s ^ ·)).untopD 0 ∂μ = pgf id ρ s := by
  have hc := MeasurableEmbedding.natCast (α := WithTop ℕ)
  refine ⟨fun h s _ ↦ h ▸ integral_untopD_map_pow_map_natCast ρ s, fun h ↦ ?_⟩
  -- `μ` restricted to the finite times is the image of a measure on `ℕ`, which is `ρ`.
  have hρ : μ.comap (Nat.cast : ℕ → WithTop ℕ) = ρ := by
    refine measure_eq_of_pgf_eqOn fun s hs ↦ ?_
    rw [← h s (abs_lt.2 hs), ← integral_untopD_map_pow_map_natCast, hc.map_comap]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    induction t using WithTop.recTopCoe with
    | top => rw [WithTop.map_top, WithTop.untopD_top]
    | coe k => exact absurd ⟨k, Nat.cast_withTop k⟩ ht
  have hrange : μ (Set.range (Nat.cast : ℕ → WithTop ℕ)) = 1 := by
    rw [← Set.image_univ, ← hc.comap_apply, hρ, measure_univ]
  rw [← hρ, hc.map_comap, Measure.restrict_eq_self_of_ae_mem]
  exact (prob_compl_eq_zero_iff hc.measurableSet_range).2 hrange

end TauCeti.Probability
