/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.DecreasingRearrangement
public import Mathlib.Analysis.Convex.Function
import TauCeti.Analysis.Convex.Subgradient.Image
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Integrated rearrangements of disjoint sums

A common affine upper bound on the integrated rearrangements of two a.e. disjoint functions
gives a bound on their sum with twice the intercept and the same slope. Applying this
to a supporting line at `t / 2` gives the estimate `2 ψ(t / 2)` for a concave gauge `ψ`.

## Main declaration

* `MeasureTheory.Measure.lintegral_decreasingRearrangement_add_le_of_disjoint`

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Lemma 3.27.
* P. van den Bosch, *GrothendieckMarcinkiewicz*, `GM.lintegral_rearr_add_le_of_disjoint`
  and its affine-bound argument (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Space/Disjoint.lean>
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- For a.e. disjoint functions with the same affine bound on their integrated rearrangements,
the intercept doubles and the slope is unchanged under addition. -/
theorem lintegral_decreasingRearrangement_add_le_of_disjoint_of_affine_bound
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hdis : ∀ᵐ x ∂μ, f x = 0 ∨ g x = 0) {a l t : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (ht : 0 ≤ t)
    (hbf : ∀ s > 0, (∫⁻ r in Ioc 0 s, μ.decreasingRearrangement f r) ≤
      ENNReal.ofReal (a + l * s))
    (hbg : ∀ s > 0, (∫⁻ r in Ioc 0 s, μ.decreasingRearrangement g r) ≤
      ENNReal.ofReal (a + l * s)) :
    ∫⁻ r in Ioc 0 t, μ.decreasingRearrangement (f + g) r ≤ ENNReal.ofReal (2 * a + l * t) := by
  set c := ENNReal.ofReal l
  apply (μ.lintegral_decreasingRearrangement_le_lintegral_sub (hf.add hg) t c).trans
  have hsplit : (fun x ↦ (f + g) x - c) =ᵐ[μ] fun x ↦ (f x - c) + (g x - c) :=
    hdis.mono fun x hx ↦ by
      rcases hx with hx | hx <;> simp [hx]
  rw [lintegral_congr_ae hsplit, lintegral_add_left' (hf.sub_const c)]
  calc
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal a + ENNReal.ofReal t * c :=
      add_le_add_left (add_le_add (μ.lintegral_tsub_le_of_affine_rearrangement_bound hf hl hbf)
        (μ.lintegral_tsub_le_of_affine_rearrangement_bound hg hl hbg)) _
    _ = _ := by
      rw [mul_comm (ENNReal.ofReal t), ← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_add ha ha,
        ← ENNReal.ofReal_add (add_nonneg ha ha) (mul_nonneg hl ht)]
      congr 1
      ring

/-- Adapting van den Bosch's Lemma 3.27, a common concave gauge bound gives
`2 ψ(t / 2)` for the integrated rearrangement of an a.e. disjoint sum. -/
theorem lintegral_decreasingRearrangement_add_le_of_disjoint
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hdis : ∀ᵐ x ∂μ, f x = 0 ∨ g x = 0) {ψ : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Ioi 0) ψ) (hψ : ∀ s > 0, 0 ≤ ψ s)
    (hbf : ∀ s > 0, (∫⁻ r in Ioc 0 s, μ.decreasingRearrangement f r) ≤ ENNReal.ofReal (ψ s))
    (hbg : ∀ s > 0, (∫⁻ r in Ioc 0 s, μ.decreasingRearrangement g r) ≤ ENNReal.ofReal (ψ s))
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ r in Ioc 0 t, μ.decreasingRearrangement (f + g) r ≤ ENNReal.ofReal (2 * ψ (t / 2)) := by
  obtain ⟨l, hl, ha, hsup⟩ := hc.exists_nonneg_supporting_slope hψ (half_pos ht)
  let a := ψ (t / 2) - l * (t / 2)
  have hsupp (s : ℝ) (hs : 0 < s) : ψ s ≤ a + l * s := by
    dsimp only [a]
    linarith [hsup s hs]
  have h := μ.lintegral_decreasingRearrangement_add_le_of_disjoint_of_affine_bound
    hf hg hdis ha hl ht.le
    (fun s hs ↦ (hbf s hs).trans (ENNReal.ofReal_le_ofReal (hsupp s hs)))
    (fun s hs ↦ (hbg s hs).trans (ENNReal.ofReal_le_ofReal (hsupp s hs)))
  convert h using 2
  ring

end MeasureTheory.Measure
