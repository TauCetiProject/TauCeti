/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Monotone
import TauCeti.Topology.Instances.ENNReal

/-!
# The positive part of a convex function on `(0, ∞)`, with values in `ℝ≥0∞`

For `φ : ℝ → ℝ` convex on `(0, ∞)`, the function `x ↦ ENNReal.ofReal (φ x.toReal)` on `ℝ≥0∞` has a
limit along `(0, ∞)` at every point of `[0, ∞]`: at the points of `(0, ∞)` because `φ` is continuous
there, and at `0` and `∞` because `φ` is monotone near each end. So it extends from `(0, ∞)` to a
continuous function on `[0, ∞]`.

## Main results

* `ConvexOn.exists_tendsto_ofReal_comp_toReal`: the limit exists at every point of `[0, ∞]`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace ConvexOn

/-- If `φ` is convex on `(0, ∞)`, then its positive part has a limit in `ℝ≥0∞` along `(0, ∞)` at
every point of `[0, ∞]`, the end points `0` and `∞` included. -/
theorem exists_tendsto_ofReal_comp_toReal {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Ioi 0) φ) (x : ℝ≥0∞) :
    ∃ y, Tendsto (fun x : ℝ≥0∞ ↦ ENNReal.ofReal (φ x.toReal)) (𝓝[Ioo 0 ∞] x) (𝓝 y) := by
  have hpos {a : ℝ≥0∞} (ha : a ∈ Ioo 0 ∞) : 0 < a.toReal := ENNReal.toReal_pos ha.1.ne' ha.2.ne
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [nhdsWithin_Ioo_eq_nhdsGT ENNReal.zero_lt_top]
    rcases hφ.quasiconvexOn.monotoneOn_or_exists_antitoneOn_inter_Iic with h | ⟨c, hc, h⟩
    · exact ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 ENNReal.zero_lt_top)
        (fun a ha b hb hab ↦ ENNReal.ofReal_le_ofReal
          (h (hpos ha) (hpos hb) (ENNReal.toReal_mono hb.2.ne hab))) (OrderBot.bddBelow _)⟩
    · have hc' {a : ℝ≥0∞} (ha : a ∈ Ioo 0 (ENNReal.ofReal c)) : a.toReal ∈ Ioi 0 ∩ Iic c :=
        ⟨hpos ⟨ha.1, ha.2.trans ENNReal.ofReal_lt_top⟩, (ENNReal.toReal_lt_of_lt_ofReal ha.2).le⟩
      exact ⟨_, AntitoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 (ENNReal.ofReal_pos.2 hc))
        (fun a ha b hb hab ↦ ENNReal.ofReal_le_ofReal
          (h (hc' ha) (hc' hb) (ENNReal.toReal_mono hb.2.ne_top hab))) (OrderTop.bddAbove _)⟩
  rcases eq_or_ne x ∞ with rfl | hx
  · rw [nhdsWithin_Ioo_eq_nhdsLT ENNReal.zero_lt_top]
    rcases hφ.quasiconvexOn.antitoneOn_or_exists_monotoneOn_inter_Ici with h | ⟨c, _, h⟩
    · exact ⟨_, AntitoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 ENNReal.zero_lt_top)
        (fun a ha b hb hab ↦ ENNReal.ofReal_le_ofReal
          (h (hpos ha) (hpos hb) (ENNReal.toReal_mono hb.2.ne hab))) (OrderBot.bddBelow _)⟩
    · have hc' {a : ℝ≥0∞} (ha : a ∈ Ioo (ENNReal.ofReal c) ∞) : a.toReal ∈ Ioi 0 ∩ Ici c :=
        ⟨hpos ⟨pos_of_gt ha.1, ha.2⟩, (ENNReal.ofReal_le_iff_le_toReal ha.2.ne).1 ha.1.le⟩
      exact ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 ENNReal.ofReal_lt_top)
        (fun a ha b hb hab ↦ ENNReal.ofReal_le_ofReal
          (h (hc' ha) (hc' hb) (ENNReal.toReal_mono hb.2.ne hab))) (OrderTop.bddAbove _)⟩
  · exact ⟨_, (hφ.continuousOn isOpen_Ioi).ennreal_ofReal_comp_toReal x
      ⟨pos_iff_ne_zero.2 hx0, hx.lt_top⟩⟩

end ConvexOn
