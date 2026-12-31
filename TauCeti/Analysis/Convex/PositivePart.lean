/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.ExtendFrom
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Monotone
import TauCeti.Data.ENNReal.Operations
import TauCeti.Topology.Instances.ENNReal
import TauCeti.Topology.Instances.ENNReal.Dense

/-!
# The positive part of a convex function on `(0, ∞)`, with values in `ℝ≥0∞`

For `φ : ℝ → ℝ` convex on `(0, ∞)`, the function `x ↦ ENNReal.ofReal (φ x.toReal)` on `ℝ≥0∞` has a
limit along `(0, ∞)` at every point of `[0, ∞]`: at the points of `(0, ∞)` because `φ` is continuous
there, and at `0` and `∞` because `φ` is monotone near each end. So it extends from `(0, ∞)` to a
continuous function on `[0, ∞]`, given by Mathlib's `extendFrom`. This extension is convex.

## Main results

* `ConvexOn.exists_tendsto_ofReal_comp_toReal`: the limit exists at every point of `[0, ∞]`.
* `ContinuousOn.extendFrom_ofReal_comp_toReal_apply`: the values of the extension on `(0, ∞)`, for
  any `φ` continuous on `(0, ∞)`.
* `ConvexOn.continuous_extendFrom_ofReal_comp_toReal`, `ConvexOn.extendFrom_ofReal_comp_toReal`: the
  extension is continuous and convex on `[0, ∞]`.

## Provenance

The continuity and the convexity of the extension are adapted from Statlib
(https://github.com/stat-lib/statlib), commit `8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0,
Copyright (c) 2024 Rémy Degenne: file `Statlib/Divergence/FDiv/DivFunction/OfReal.lean` by Rémy
Degenne, declarations `continuous_ofRealFun` and `convexOn_ofRealFun`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

/-- If `φ` is continuous on `(0, ∞)`, then the extension of its positive part from `(0, ∞)` to
`[0, ∞]` is unchanged on `(0, ∞)`. -/
theorem ContinuousOn.extendFrom_ofReal_comp_toReal_apply {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioi 0))
    {x : ℝ≥0∞} (hx : x ∈ Ioo 0 ∞) :
    extendFrom (Ioo 0 ∞) (fun x : ℝ≥0∞ ↦ ENNReal.ofReal (φ x.toReal)) x =
      ENNReal.ofReal (φ x.toReal) :=
  extendFrom_extends hφ.ennreal_ofReal_comp_toReal x hx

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

/-- If `φ` is convex on `(0, ∞)`, then the extension of its positive part from `(0, ∞)` to `[0, ∞]`
is continuous. -/
theorem continuous_extendFrom_ofReal_comp_toReal {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Ioi 0) φ) :
    Continuous (extendFrom (Ioo 0 ∞) fun x : ℝ≥0∞ ↦ ENNReal.ofReal (φ x.toReal)) :=
  continuous_extendFrom (ENNReal.image_ofReal_Ioi_zero ▸ ENNReal.dense_image_ofReal_Ioi)
    hφ.exists_tendsto_ofReal_comp_toReal

/-- If `φ` is convex on `(0, ∞)`, then the extension by continuity of its positive part from
`(0, ∞)` to `[0, ∞]` is convex. -/
theorem extendFrom_ofReal_comp_toReal {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Ioi 0) φ) :
    ConvexOn ℝ≥0 univ (extendFrom (Ioo 0 ∞) fun x : ℝ≥0∞ ↦ ENNReal.ofReal (φ x.toReal)) := by
  have hc := hφ.continuous_extendFrom_ofReal_comp_toReal
  have happly {x : ℝ≥0∞} (hx : x ∈ Ioo 0 ∞) :=
    (hφ.continuousOn isOpen_Ioi).extendFrom_ofReal_comp_toReal_apply hx
  set F := extendFrom (Ioo 0 ∞) fun x : ℝ≥0∞ ↦ ENNReal.ofReal (φ x.toReal)
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  -- by continuity, it suffices to prove the inequality for `x` and `y` in `(0, ∞)`
  refine le_on_closure (s := Ioo 0 ∞ ×ˢ Ioo 0 ∞)
    (f := fun p : ℝ≥0∞ × ℝ≥0∞ ↦ F (a • p.1 + b • p.2))
    (g := fun p ↦ a • F p.1 + b • F p.2) (fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_)
    (by fun_prop) (by fun_prop) (x := (x, y))
    (by simp [closure_prod_eq, closure_Ioo ENNReal.zero_ne_top])
  have hab' : (a : ℝ) + b = 1 := mod_cast hab
  lift x to ℝ≥0 using hx.2.ne
  lift y to ℝ≥0 using hy.2.ne
  have hx0 : (x : ℝ) ∈ Ioi 0 := by simpa using hx.1
  have hy0 : (y : ℝ) ∈ Ioi 0 := by simpa using hy.1
  have hcoe : a • (x : ℝ≥0∞) + b • (y : ℝ≥0∞) = ((a * x + b * y : ℝ≥0) : ℝ≥0∞) := by
    simp [ENNReal.smul_def]
  have hpos : (0 : ℝ) < (a * x + b * y : ℝ≥0) := by
    simpa using hφ.1 hx0 hy0 a.coe_nonneg b.coe_nonneg hab'
  simp only [hcoe]
  rw [happly hx, happly hy, happly ⟨mod_cast hpos, ENNReal.coe_lt_top⟩]
  simp only [ENNReal.coe_toReal, NNReal.coe_add, NNReal.coe_mul, ENNReal.smul_def, smul_eq_mul]
  calc ENNReal.ofReal (φ (a * x + b * y))
      ≤ ENNReal.ofReal (a * φ x + b * φ y) :=
        ENNReal.ofReal_le_ofReal (hφ.2 hx0 hy0 a.coe_nonneg b.coe_nonneg hab')
    _ ≤ ENNReal.ofReal (a * φ x) + ENNReal.ofReal (b * φ y) := ENNReal.ofReal_add_le
    _ = a * ENNReal.ofReal (φ x) + b * ENNReal.ofReal (φ y) := by
        simp [ENNReal.ofReal_mul]

end ConvexOn
