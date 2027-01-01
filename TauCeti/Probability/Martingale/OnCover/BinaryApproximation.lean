/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import TauCeti.Probability.Martingale.BinaryModel
public import TauCeti.Probability.Martingale.OnCover
import TauCeti.Probability.Martingale.OnCover.DyadicApproximation

/-!
# Paley–Walsh approximation of martingales on a cover

On a nonzero atomless measure space, a martingale on a σ-finite cover with terminal value in `Lᵖ`,
`1 ≤ p < ∞`, is approximated at the times `0, …, n` by a finite binary (Paley–Walsh) martingale
(`TauCeti.BinaryModel`) on a set of positive finite measure, extended by zero
(`TauCeti.MartingaleOnCover.exists_binaryModel_strictMono_eLpNorm_sub_lt`). The approximating
martingale may be longer than the given one: `f k` is approximated by the generation `t k`, where
`t 0 < t 1 < ⋯ < t n` and `t n` is the last generation. The errors are measured in `Lᵖ` of the
original measure, and a zero initial value is preserved. An inequality between the values of a
martingale at finitely many times that is stable under such approximation therefore only needs to
be checked for Paley–Walsh martingales.

## Implementation notes

The martingale is first approximated by a martingale `g` on dyadic levels `𝒢 0, …, 𝒢 n` for the
normalized restriction of the measure to a set `s`
(`TauCeti.MartingaleOnCover.exists_dyadic_martingale_restrict_eLpNorm_sub_lt`). These levels
increase strictly, even up to null sets, so `g` is sampled exactly by a binary model at strictly
increasing generations
(`MeasureTheory.Martingale.exists_binaryModel_strictMono_ae_eq_of_not_le`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, Section 3.6 (3.6.1–3.6.7), pp. 244–249.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti.MartingaleOnCover

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ m} {f : ℕ → Ω → E}

/-- **Paley–Walsh approximation.** Let `f` be a martingale on a cover for a filtration `ℱ` with
σ-finite initial level, on a nonzero space without atoms, with `f n ∈ Lᵖ`, `1 ≤ p < ∞`. Then for
every `ε > 0` there are a finite binary martingale `g` of some length `N` on an `ℱ 0`-measurable set
`s` of positive finite measure, extended by zero, and generations `t 0 < ⋯ < t n = N` such that
`‖f k - g (t k)‖_p < ε` in `Lᵖ(μ)` for every `k ≤ n`. If `f 0 = 0` almost everywhere, then
`g 0 = 0` almost everywhere. -/
theorem exists_binaryModel_strictMono_eLpNorm_sub_lt (hf : MartingaleOnCover f ℱ μ)
    [SigmaFinite (μ.trim (ℱ.le 0))] [NoAtoms μ] (hμ : μ ≠ 0) {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hn : MemLp (f n) p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (s : Set Ω) (N : ℕ) (g : ℕ → Ω → E) (t : Fin (n + 1) → ℕ), MeasurableSet[ℱ 0] s ∧
      BinaryModel μ s N g ∧ StrictMono t ∧ t (Fin.last n) = N ∧
      (∀ k : Fin (n + 1), eLpNorm (f k - g (t k)) p μ < ε) ∧ (f 0 =ᵐ[μ] 0 → g 0 =ᵐ[μ] 0) := by
  obtain ⟨s, G, u, hs, hpos, hfin, hu, hG, hstrict, hu0⟩ :=
    hf.exists_dyadic_martingale_restrict_eLpNorm_sub_lt hμ hp hp' hn hε
  obtain ⟨N, g, t, hg, ht, htN, hug, hg0⟩ :=
    hu.exists_binaryModel_strictMono_ae_eq_of_not_le (fun j hj ↦ (hG j hj).1) hstrict
  have hsm : MeasurableSet s := ℱ.le 0 s hs
  -- Equality for the normalized restriction is equality in `μ` of the extensions by zero.
  have hind {v w : Ω → E} (h : v =ᵐ[(μ s)⁻¹ • μ.restrict s] w) :
      s.indicator v =ᵐ[μ] s.indicator w :=
    (ae_eq_restrict_iff_indicator_ae_eq hsm).1
      ((Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 hfin.ne)).1 h)
  refine ⟨s, N, fun j ↦ s.indicator (g j), t, hs, (binaryModel_indicator_iff hsm hpos hfin).2 hg,
    ht, htN, fun k ↦ ?_, fun h0 ↦ by simpa [Pi.zero_def] using hind (hg0 0 (hu0 h0))⟩
  refine (eLpNorm_congr_ae ?_).trans_lt (hG k (Nat.lt_succ_iff.1 k.isLt)).2.2
  exact (EventuallyEq.refl _ (f k)).sub (hind (hug k)).symm

end TauCeti.MartingaleOnCover
