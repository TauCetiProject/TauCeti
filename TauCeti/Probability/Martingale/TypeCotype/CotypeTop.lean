/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.OnCover
public import TauCeti.Probability.Martingale.TypeCotype
import TauCeti.Basic.ENNReal.Real
import TauCeti.Probability.Martingale.MaximalInequality.Family

/-!
# Martingale cotype `∞`

Martingale cotype `∞` bounds the maximal jump `TauCeti.jumpMax f N`, the largest of `‖f 0‖` and
the norms of the differences `f (j + 1) - f j` for `j < N`, by the terminal value `f N`. Every
Banach space has martingale cotype `∞`, with constant `2` for the outer exponent `∞` and
`2 p / (p - 1)` for the outer exponents `1 < p < ∞`.

The bounds hold for martingales on a cover (`TauCeti.MartingaleOnCover`) on every filtration whose
initial level is σ-finite, with constants independent of the space, the filtration and the time
`N`. The measure may be infinite and the levels need not be integrable. This matters for the outer
exponent `∞`: on an infinite measure space a bounded martingale, such as a nonzero constant, need
not have integrable levels. A martingale in the sense of Mathlib on a σ-finite filtration is a
martingale on a cover (`MeasureTheory.Martingale.martingaleOnCover`).

Both bounds rest on the estimate `TauCeti.eLpNorm_jumpMax_le_two_mul_eLpNorm_biSup_eNorm`: each
difference is at most twice the running maximum of the norms. The running maximum is bounded by the
terminal value,

* for the outer exponent `∞` with constant `1`, since conditioning contracts the essential
  supremum (`TauCeti.eLpNorm_top_iSup_biSup_eNorm_le`);
* for `1 < p < ∞` with constant `p / (p - 1)`, by Doob's `Lᵖ` maximal inequality
  (`TauCeti.MartingaleOnCover.eLpNorm_biSup_eNorm_le`).

A martingale cotype bound with a finite exponent `q` gives the bound for the maximal jump with
the same constant (`TauCeti.MartingaleCotypeBound.eLpNorm_jumpMax_le_of_martingaleOnCover`), as the
`ℓ^∞` norm is at most the `ℓ^q` norm.

## Main results

* `TauCeti.MartingaleOnCover.eLpNorm_jumpMax_top_le`: the maximal jump of a martingale has
  essential supremum at most twice that of the terminal value.
* `TauCeti.MartingaleOnCover.eLpNorm_jumpMax_le`: for `1 < p < ∞`, the maximal jump has `Lᵖ` norm
  at most `2 p / (p - 1)` times that of the terminal value.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Section 3.5, pp. 238–244.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.MartingaleOnCover

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ m}
  [SigmaFinite (μ.trim (ℱ.le 0))] {f : ℕ → Ω → E}

/-- **Every Banach space has martingale cotype `∞`, outer exponent `∞`.** On a filtration whose
initial level is σ-finite, the maximal jump up to time `N` of a martingale on a cover has essential
supremum at most twice that of the terminal value `f N`. The measure may be infinite and the levels
need not be integrable. -/
theorem eLpNorm_jumpMax_top_le (hf : MartingaleOnCover f ℱ μ) (N : ℕ) :
    eLpNorm (jumpMax f N) ∞ μ ≤ 2 * eLpNorm (f N) ∞ μ := by
  have : SigmaFiniteFiltration μ ℱ :=
    ⟨fun j ↦ sigmaFiniteTrim_mono (ℱ.le j) (ℱ.mono (Nat.zero_le j))⟩
  have hm (j : ℕ) : AEStronglyMeasurable (f j) μ :=
    hf.stronglyAdapted.stronglyMeasurable.aestronglyMeasurable
  -- Doob's `L∞` inequality for families, applied to the single martingale `f`.
  have hmax : eLpNorm (fun ω ↦ ⨆ j ≤ N, ‖f j ω‖ₑ) ∞ μ ≤ eLpNorm (f N) ∞ μ := by
    have h := eLpNorm_top_iSup_biSup_eNorm_le (S := Set.Iic N) (n := N) (fun _ : Unit ↦ hf)
      (Set.to_countable _) fun _ ↦ id
    simp only [iSup_unique, Set.mem_Iic] at h
    rwa [eLpNorm_eNorm _ (hm N)] at h
  exact (eLpNorm_jumpMax_le_two_mul_eLpNorm_biSup_eNorm (fun j _ ↦ hm j) ∞).trans (by gcongr)

/-- **Every Banach space has martingale cotype `∞`, outer exponents `1 < p < ∞`.** On a filtration
whose initial level is σ-finite, the maximal jump up to time `N` of a martingale on a cover has
`Lᵖ` norm at most `2 p / (p - 1)` times that of the terminal value `f N`. The measure may be
infinite. -/
theorem eLpNorm_jumpMax_le (hf : MartingaleOnCover f ℱ μ) (N : ℕ) {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    eLpNorm (jumpMax f N) p μ ≤ 2 * (p / (p - 1)) * eLpNorm (f N) p μ := by
  have : SigmaFiniteFiltration μ ℱ :=
    ⟨fun j ↦ sigmaFiniteTrim_mono (ℱ.le j) (ℱ.mono (Nat.zero_le j))⟩
  have hm (j : ℕ) : AEStronglyMeasurable (f j) μ :=
    hf.stronglyAdapted.stronglyMeasurable.aestronglyMeasurable
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hmax := hf.eLpNorm_biSup_eNorm_le (n := N) hpr
  rw [ENNReal.ofReal_div_sub_one hpr, ENNReal.ofReal_toReal hp_top] at hmax
  rw [mul_assoc]
  exact (eLpNorm_jumpMax_le_two_mul_eLpNorm_biSup_eNorm (fun j _ ↦ hm j) p).trans (by gcongr)

end TauCeti.MartingaleOnCover
