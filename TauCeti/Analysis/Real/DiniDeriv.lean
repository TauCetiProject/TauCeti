/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Algebra.Group.Order
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.LinearAlgebra.AffineSpace.Slope
import TauCeti.Topology.Bases
import TauCeti.Topology.Instances.EReal

/-!
# Dini derivatives of real functions

The four one-sided Dini derivatives are the `limsup` and `liminf` of the
`EReal`-valued difference quotient, formed using `slope`.
The one-sided characterizations `hasDerivWithinAt_Ioi_iff_dini` and
`hasDerivWithinAt_Iio_iff_dini` combine to give `hasDerivAt_iff_dini`:
the ordinary derivative exists with value `d` exactly when all four Dini derivatives agree at `d`.
An upper bound of first order on `f` near `x` bounds the upper right derivative above and the lower
left one below, `upperRightDini_le_and_le_lowerLeftDini_of_eventually_sub_le`, and a lower bound
does the same on the other diagonal, `upperLeftDini_le_and_le_lowerRightDini_of_eventually_le_sub`.
Each of the four conclusions needs the bound on one side of `x` only, as in
`upperRightDini_le_of_eventually_sub_le`.
An upper derivative other than `⊤` and a lower one other than `⊥` on the same side bound the slopes
there:
`exists_eventually_abs_sub_le_of_limsup_slope_ne_top_of_liminf_slope_ne_bot`.
The theorem `measurable_dini_of_continuous` proves Borel measurability for continuous functions
using semicontinuity of the slope bounds over fixed sets of increments.
The lower Dini derivatives of a difference are bounded below in
`lowerRightDini_sub_upperRightDini_le` and `lowerLeftDini_sub_upperLeftDini_le`.
Dini's bounds theorem identifies the supremum and the infimum of each Dini derivative over an
interval with those of the secant slopes in it: `iSup_upperRightDini_eq_iSup_slope`,
`iSup_lowerRightDini_eq_iSup_slope`, `iInf_upperRightDini_eq_iInf_slope` and
`iInf_lowerRightDini_eq_iInf_slope` on `[a, b)`, and their left-hand counterparts on `(a, b]`.
Each needs only the semicontinuity of `f` on `[a, b]` that its pointwise secant bound uses, such as
`exists_mem_Ico_slope_le_lowerRightDini` for lower semicontinuous `f`; the left-hand secant bounds
come from the right-hand ones through the reflection identities `upperLeftDini_comp_neg` and its
three siblings for `t ↦ f (-t)`. As a consequence, if one Dini derivative of a function continuous
near `x` is continuous at `x`, then all four agree there (`dini_eq_upperRightDini_of_continuousAt`
and its siblings), and `f` is differentiable at `x` when the common value is finite
(`hasDerivAt_of_continuousAt_upperRightDini` and its siblings).
Young’s theorems `countable_setOf_upperRightDini_lt_lowerLeftDini` and
`countable_setOf_upperLeftDini_lt_lowerRightDini` bound the exceptional sets where the upper
derivative from one side is strictly below the lower derivative from the other, including when one
or both derivatives are infinite. Negation interchanges upper and lower derivatives on each side:
`upperRightDini_neg`, `lowerRightDini_neg`, `upperLeftDini_neg`, and `lowerLeftDini_neg`.
The slope of a differentiable curve touching the graph from one side bounds a Dini derivative:
`div_le_upperRightDini_of_curve` and `lowerRightDini_le_div_of_curve`.
The lower Dini derivatives are superadditive (`le_lowerRightDini_add`, `le_lowerLeftDini_add`).

The four definitions adapt the Dini derivatives in `CKMA/Analysis/Real/Dini/Basic.lean` from
[lean-CKMA](https://github.com/bjbraams/lean-CKMA) (commit `f4bd822`, Apache 2.0).
Where CKMA uses increments approaching zero from one side,
these definitions use `slope` with the second point approaching `x` from that side.

## References

- E. Hewitt and K. Stromberg, *Real and Abstract Analysis*, Springer-Verlag, 1965,
  §17, (17.1)–(17.2).
- A. M. Bruckner, *Differentiation of Real Functions*, 2nd ed., CRM Monograph Series 5,
  American Mathematical Society, 1994, Chapter IV, Theorems 1.1–1.3.
- B. S. Thomson, *Real Functions*, Lecture Notes in Mathematics 1170, Springer, 1985,
  §59, p. 143.
-/

public section

open Filter Set
open scoped Function Topology

namespace TauCeti.Real

/-- The upper right Dini derivative is the `limsup` of the slope as the second point approaches
`x` from the right, taken in `EReal` (Hewitt–Stromberg, (17.1)). -/
noncomputable def upperRightDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  limsup (fun y ↦ (slope f x y : EReal)) (𝓝[>] x)

/-- The lower right Dini derivative is the `liminf` of the slope as the second point approaches
`x` from the right, taken in `EReal` (Hewitt–Stromberg, (17.1)). -/
noncomputable def lowerRightDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  liminf (fun y ↦ (slope f x y : EReal)) (𝓝[>] x)

/-- The upper left Dini derivative is the `limsup` of the slope as the second point approaches
`x` from the left, taken in `EReal` (Hewitt–Stromberg, (17.2)). -/
noncomputable def upperLeftDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  limsup (fun y ↦ (slope f x y : EReal)) (𝓝[<] x)

/-- The lower left Dini derivative is the `liminf` of the slope as the second point approaches
`x` from the left, taken in `EReal` (Hewitt–Stromberg, (17.2)). -/
noncomputable def lowerLeftDini (f : ℝ → ℝ) (x : ℝ) : EReal :=
  liminf (fun y ↦ (slope f x y : EReal)) (𝓝[<] x)

/-- The upper right Dini derivative is the `limsup` of the slope over the right punctured
neighborhood. -/
theorem upperRightDini_def (f : ℝ → ℝ) (x : ℝ) :
    upperRightDini f x = limsup (fun y ↦ (slope f x y : EReal)) (𝓝[>] x) := (rfl)

/-- The lower right Dini derivative is the `liminf` of the slope over the right punctured
neighborhood. -/
theorem lowerRightDini_def (f : ℝ → ℝ) (x : ℝ) :
    lowerRightDini f x = liminf (fun y ↦ (slope f x y : EReal)) (𝓝[>] x) := (rfl)

/-- The upper left Dini derivative is the `limsup` of the slope over the left punctured
neighborhood. -/
theorem upperLeftDini_def (f : ℝ → ℝ) (x : ℝ) :
    upperLeftDini f x = limsup (fun y ↦ (slope f x y : EReal)) (𝓝[<] x) := (rfl)

/-- The lower left Dini derivative is the `liminf` of the slope over the left punctured
neighborhood. -/
theorem lowerLeftDini_def (f : ℝ → ℝ) (x : ℝ) :
    lowerLeftDini f x = liminf (fun y ↦ (slope f x y : EReal)) (𝓝[<] x) := (rfl)

/-- All four one-sided Dini derivatives of a continuous real function are Borel measurable.
See A. M. Bruckner, *Differentiation of Real Functions*, 2nd ed., Chapter IV, Theorem 2.2. -/
theorem measurable_dini_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable (upperRightDini f) ∧ Measurable (lowerRightDini f) ∧
      Measurable (upperLeftDini f) ∧ Measurable (lowerLeftDini f) := by
  have hslope (t : ℝ) : Continuous (fun x ↦ (slope f x (x + t) : EReal)) := by
    simp only [EReal.continuous_coe_iff, slope_def_field, add_sub_cancel_left]
    exact ((hf.comp (continuous_id.add continuous_const)).sub hf).div_const t
  have hmeas (l : Filter ℝ) [l.IsCountablyGenerated] :
      Measurable (fun x ↦ limsup (fun y ↦ (slope f x y : EReal)) (map (x + ·) l)) ∧
        Measurable (fun x ↦ liminf (fun y ↦ (slope f x y : EReal)) (map (x + ·) l)) := by
    obtain ⟨s, hs, _⟩ := l.exists_antitone_basis
    have hsup (n : ℕ) :
        Measurable (fun x ↦ ⨆ t ∈ s n, (slope f x (x + t) : EReal)) :=
      (lowerSemicontinuous_iSup fun t ↦
        lowerSemicontinuous_iSup fun _ ↦ (hslope t).lowerSemicontinuous).measurable
    have hinf (n : ℕ) :
        Measurable (fun x ↦ ⨅ t ∈ s n, (slope f x (x + t) : EReal)) :=
      (upperSemicontinuous_iInf fun t ↦
        upperSemicontinuous_iInf fun _ ↦ (hslope t).upperSemicontinuous).measurable
    simp only [← limsup_comp, ← liminf_comp, Function.comp_def, hs.limsup_eq_iInf_iSup,
      hs.liminf_eq_iSup_iInf, iInf_true, iSup_true]
    exact ⟨Measurable.iInf hsup, Measurable.iSup hinf⟩
  have hright := hmeas (𝓝[>] (0 : ℝ))
  have hleft := hmeas (𝓝[<] (0 : ℝ))
  exact ⟨by simpa only [map_add_left_nhdsGT, add_zero, ← upperRightDini_def] using hright.1,
    by simpa only [map_add_left_nhdsGT, add_zero, ← lowerRightDini_def] using hright.2,
    by simpa only [map_add_left_nhdsLT, add_zero, ← upperLeftDini_def] using hleft.1,
    by simpa only [map_add_left_nhdsLT, add_zero, ← lowerLeftDini_def] using hleft.2⟩

/-- The lower right Dini derivative is at most the upper right Dini derivative. -/
theorem lowerRightDini_le_upperRightDini (f : ℝ → ℝ) (x : ℝ) :
    lowerRightDini f x ≤ upperRightDini f x := by
  rw [lowerRightDini_def, upperRightDini_def]
  exact Filter.liminf_le_limsup

/-- The lower left Dini derivative is at most the upper left Dini derivative. -/
theorem lowerLeftDini_le_upperLeftDini (f : ℝ → ℝ) (x : ℝ) :
    lowerLeftDini f x ≤ upperLeftDini f x := by
  rw [lowerLeftDini_def, upperLeftDini_def]
  exact Filter.liminf_le_limsup

/-- The lower right Dini derivative is superadditive, with the `EReal` convention `⊥ + ⊤ = ⊥`. -/
theorem le_lowerRightDini_add (f g : ℝ → ℝ) (x : ℝ) :
    lowerRightDini f x + lowerRightDini g x ≤ lowerRightDini (f + g) x := by
  simp only [lowerRightDini_def]
  refine EReal.le_liminf_add.trans_eq (congrArg (liminf · _) (funext fun y ↦ ?_))
  rw [Pi.add_apply, slope_add, EReal.coe_add]

/-- The lower left Dini derivative is superadditive, with the `EReal` convention `⊥ + ⊤ = ⊥`. -/
theorem le_lowerLeftDini_add (f g : ℝ → ℝ) (x : ℝ) :
    lowerLeftDini f x + lowerLeftDini g x ≤ lowerLeftDini (f + g) x := by
  simp only [lowerLeftDini_def]
  refine EReal.le_liminf_add.trans_eq (congrArg (liminf · _) (funext fun y ↦ ?_))
  rw [Pi.add_apply, slope_add, EReal.coe_add]

/-- If along a filter `l` the `limsup` of the slopes of `f` at `x` is not `⊤` and their `liminf` is
not `⊥`, then `|f y - f x| ≤ C * |y - x|` for some constant `C`, eventually along `l`. For `𝓝[>] x`
and `𝓝[<] x` the two conditions are on the right and on the left Dini derivatives at `x`. -/
theorem exists_eventually_abs_sub_le_of_limsup_slope_ne_top_of_liminf_slope_ne_bot
    {f : ℝ → ℝ} {x : ℝ} {l : Filter ℝ} (hu : limsup (fun y ↦ (slope f x y : EReal)) l ≠ ⊤)
    (hl : liminf (fun y ↦ (slope f x y : EReal)) l ≠ ⊥) :
    ∃ C : ℝ, ∀ᶠ y in l, |f y - f x| ≤ C * |y - x| := by
  obtain ⟨C, hC⟩ := EReal.isBoundedUnder_abs_of_limsup_ne_top_of_liminf_ne_bot hu hl
  refine ⟨C, (eventually_map.1 hC).mono fun y hy ↦ ?_⟩
  rw [← vsub_eq_sub (f y), ← sub_smul_slope, smul_eq_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)

/-- A real function has derivative `d` from the right at `x` exactly when both right Dini
derivatives equal `(d : EReal)`. -/
theorem hasDerivWithinAt_Ioi_iff_dini {f : ℝ → ℝ} {d x : ℝ} :
    HasDerivWithinAt f d (Ioi x) x ↔
      upperRightDini f x = (d : EReal) ∧ lowerRightDini f x = (d : EReal) := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi, ← EReal.tendsto_coe]
  rw [upperRightDini_def, lowerRightDini_def]
  exact ⟨fun h ↦ ⟨h.limsup_eq, h.liminf_eq⟩, fun h ↦ tendsto_of_liminf_eq_limsup h.2 h.1⟩

/-- A real function has derivative `d` from the left at `x` exactly when both left Dini
derivatives equal `(d : EReal)`. -/
theorem hasDerivWithinAt_Iio_iff_dini {f : ℝ → ℝ} {d x : ℝ} :
    HasDerivWithinAt f d (Iio x) x ↔
      upperLeftDini f x = (d : EReal) ∧ lowerLeftDini f x = (d : EReal) := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio, ← EReal.tendsto_coe]
  rw [upperLeftDini_def, lowerLeftDini_def]
  exact ⟨fun h ↦ ⟨h.limsup_eq, h.liminf_eq⟩, fun h ↦ tendsto_of_liminf_eq_limsup h.2 h.1⟩

/-- A real function has derivative `d` at `x` exactly when all four Dini derivatives equal
the finite value `d` (Bruckner, Chapter IV, Theorem 1.1). -/
theorem hasDerivAt_iff_dini {f : ℝ → ℝ} {d x : ℝ} :
    HasDerivAt f d x ↔
      upperRightDini f x = (d : EReal) ∧ lowerRightDini f x = (d : EReal) ∧
      upperLeftDini f x = (d : EReal) ∧ lowerLeftDini f x = (d : EReal) := by
  calc
    HasDerivAt f d x ↔ HasDerivWithinAt f d (Ioi x) x ∧ HasDerivWithinAt f d (Iio x) x := by
      rw [hasDerivAt_iff_tendsto_slope_left_right,
        hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi,
        hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio, and_comm]
    _ ↔ _ := by
      simp only [hasDerivWithinAt_Ioi_iff_dini, hasDerivWithinAt_Iio_iff_dini, and_assoc]

/-- The upper right Dini derivative of `-f` is the negative of the lower right derivative of `f`. -/
@[simp] theorem upperRightDini_neg (f : ℝ → ℝ) (x : ℝ) :
    upperRightDini (-f) x = -lowerRightDini f x := by
  simp only [upperRightDini_def, lowerRightDini_def, slope_neg_fun, Pi.neg_apply, EReal.coe_neg,
    ← Pi.neg_def, EReal.limsup_neg]

/-- The lower right Dini derivative of `-f` is the negative of the upper right derivative of `f`. -/
@[simp] theorem lowerRightDini_neg (f : ℝ → ℝ) (x : ℝ) :
    lowerRightDini (-f) x = -upperRightDini f x := by
  simpa only [neg_neg] using congrArg Neg.neg (upperRightDini_neg (-f) x).symm

/-- The lower left Dini derivative of `-f` is the negative of the upper left derivative of `f`. -/
@[simp] theorem lowerLeftDini_neg (f : ℝ → ℝ) (x : ℝ) :
    lowerLeftDini (-f) x = -upperLeftDini f x := by
  simp only [lowerLeftDini_def, upperLeftDini_def, slope_neg_fun, Pi.neg_apply, EReal.coe_neg,
    ← Pi.neg_def, EReal.liminf_neg]

/-- The upper left Dini derivative of `-f` is the negative of the lower left derivative of `f`. -/
@[simp] theorem upperLeftDini_neg (f : ℝ → ℝ) (x : ℝ) :
    upperLeftDini (-f) x = -lowerLeftDini f x := by
  simpa only [neg_neg] using congrArg Neg.neg (lowerLeftDini_neg (-f) x).symm

/-- If `f y ≤ f x + d * (y - x) + o(y - x)` as `y → x` from the right, then `D⁺f x ≤ d`. -/
theorem upperRightDini_le_of_eventually_sub_le {f : ℝ → ℝ} {d x : ℝ}
    (h : ∀ c > 0, ∀ᶠ y in 𝓝[>] x, f y - f x ≤ (d + c) * (y - x)) : upperRightDini f x ≤ d := by
  rw [upperRightDini_def]
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h _ (sub_pos.2 (EReal.coe_lt_coe_iff.1 hr)), self_mem_nhdsWithin] with y hy hxy
  rwa [EReal.coe_le_coe_iff, slope_def_field, div_le_iff₀ (sub_pos.2 hxy),
    ← add_sub_cancel d r]

/-- If `f y ≤ f x + d * (y - x) + o(y - x)` as `y → x` from the left, then `d ≤ D₋f x`. -/
theorem le_lowerLeftDini_of_eventually_sub_le {f : ℝ → ℝ} {d x : ℝ}
    (h : ∀ c > 0, ∀ᶠ y in 𝓝[<] x, f y - f x ≤ (d - c) * (y - x)) : d ≤ lowerLeftDini f x := by
  rw [lowerLeftDini_def]
  refine EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h _ (sub_pos.2 (EReal.coe_lt_coe_iff.1 hr)), self_mem_nhdsWithin] with y hy hxy
  rwa [EReal.coe_le_coe_iff, slope_def_field, le_div_iff_of_neg (sub_neg.2 hxy),
    ← sub_sub_cancel d r]

/-- If `f y ≥ f x + d * (y - x) + o(y - x)` as `y → x` from the left, then `D⁻f x ≤ d`. -/
theorem upperLeftDini_le_of_eventually_le_sub {f : ℝ → ℝ} {d x : ℝ}
    (h : ∀ c > 0, ∀ᶠ y in 𝓝[<] x, (d + c) * (y - x) ≤ f y - f x) : upperLeftDini f x ≤ d := by
  rw [← EReal.neg_le_neg_iff, ← lowerLeftDini_neg, ← EReal.coe_neg]
  refine le_lowerLeftDini_of_eventually_sub_le fun c hc ↦ (h c hc).mono fun y hy ↦ ?_
  simp only [Pi.neg_apply]
  linarith

/-- If `f y ≥ f x + d * (y - x) + o(y - x)` as `y → x` from the right, then `d ≤ D₊f x`. -/
theorem le_lowerRightDini_of_eventually_le_sub {f : ℝ → ℝ} {d x : ℝ}
    (h : ∀ c > 0, ∀ᶠ y in 𝓝[>] x, (d - c) * (y - x) ≤ f y - f x) : d ≤ lowerRightDini f x := by
  rw [← EReal.neg_le_neg_iff, ← upperRightDini_neg, ← EReal.coe_neg]
  refine upperRightDini_le_of_eventually_sub_le fun c hc ↦ (h c hc).mono fun y hy ↦ ?_
  simp only [Pi.neg_apply]
  linarith

/-- If `f y ≤ f x + d * (y - x) + o(y - x)` as `y → x`, then `D⁺f x ≤ d ≤ D₋f x`. -/
theorem upperRightDini_le_and_le_lowerLeftDini_of_eventually_sub_le {f : ℝ → ℝ} {d x : ℝ}
    (h : ∀ c > 0, ∀ᶠ y in 𝓝 x, f y - f x ≤ d * (y - x) + c * |y - x|) :
    upperRightDini f x ≤ d ∧ d ≤ lowerLeftDini f x := by
  refine ⟨upperRightDini_le_of_eventually_sub_le fun c hc ↦ ?_,
    le_lowerLeftDini_of_eventually_sub_le fun c hc ↦ ?_⟩ <;>
  filter_upwards [nhdsWithin_le_nhds (h c hc), self_mem_nhdsWithin] with y hy hxy
  · rw [abs_of_pos (sub_pos.2 hxy)] at hy
    linarith
  · rw [abs_of_neg (sub_neg.2 hxy)] at hy
    linarith

/-- If `f y ≥ f x + d * (y - x) + o(y - x)` as `y → x`, then `D⁻f x ≤ d ≤ D₊f x`. -/
theorem upperLeftDini_le_and_le_lowerRightDini_of_eventually_le_sub {f : ℝ → ℝ} {d x : ℝ}
    (h : ∀ c > 0, ∀ᶠ y in 𝓝 x, d * (y - x) - c * |y - x| ≤ f y - f x) :
    upperLeftDini f x ≤ d ∧ d ≤ lowerRightDini f x := by
  refine ⟨upperLeftDini_le_of_eventually_le_sub fun c hc ↦ ?_,
    le_lowerRightDini_of_eventually_le_sub fun c hc ↦ ?_⟩ <;>
  filter_upwards [nhdsWithin_le_nhds (h c hc), self_mem_nhdsWithin] with y hy hxy
  · rw [abs_of_neg (sub_neg.2 hxy)] at hy
    linarith
  · rw [abs_of_pos (sub_pos.2 hxy)] at hy
    linarith

/-- The lower right Dini derivative of `f - g` is at least the lower right Dini derivative of `f`
minus the upper right one of `g`. There is no side condition: in `EReal`, `⊤ - ⊤ = ⊥ - ⊥ = ⊥`. -/
theorem lowerRightDini_sub_upperRightDini_le (f g : ℝ → ℝ) (x : ℝ) :
    lowerRightDini f x - upperRightDini g x ≤ lowerRightDini (f - g) x := by
  simpa only [sub_eq_add_neg, lowerRightDini_neg] using le_lowerRightDini_add f (-g) x

/-- The lower left Dini derivative of `f - g` is at least the lower left Dini derivative of `f`
minus the upper left one of `g`. There is no side condition: in `EReal`, `⊤ - ⊤ = ⊥ - ⊥ = ⊥`. -/
theorem lowerLeftDini_sub_upperLeftDini_le (f g : ℝ → ℝ) (x : ℝ) :
    lowerLeftDini f x - upperLeftDini g x ≤ lowerLeftDini (f - g) x := by
  simpa only [sub_eq_add_neg, lowerLeftDini_neg] using le_lowerLeftDini_add f (-g) x

/-- Young’s countability theorem: the upper right Dini derivative is strictly below the
lower left Dini derivative at only countably many points (Thomson, §59). -/
theorem countable_setOf_upperRightDini_lt_lowerLeftDini (f : ℝ → ℝ) :
    {x | upperRightDini f x < lowerLeftDini f x}.Countable := by
  let tilt (q : ℚ) (x : ℝ) := f x - (q : ℝ) * x
  have hcount (q : ℚ) : {x | ∀ᶠ y in 𝓝[≠] x, tilt q y < tilt q x}.Countable :=
    TauCeti.countable_setOf_eventually_nhdsNE_of_antisymm ((· < ·) on tilt q)
  refine (countable_iUnion hcount).mono ?_
  intro x hx
  obtain ⟨q, hqR, hqL⟩ := EReal.exists_rat_btwn_of_lt hx
  have hR : ∀ᶠ y in 𝓝[>] x, (slope f x y : EReal) < (q : ℝ) :=
    eventually_lt_of_limsup_lt (by rwa [← upperRightDini_def])
  have hL : ∀ᶠ y in 𝓝[<] x, ((q : ℝ) : EReal) < slope f x y :=
    eventually_lt_of_lt_liminf (by rwa [← lowerLeftDini_def])
  have htilt (y : ℝ) (hmul : (y - x) * slope f x y < (y - x) * (q : ℝ)) : tilt q y < tilt q x := by
    have hs : (y - x) * slope f x y = f y - f x := sub_smul_slope f x y
    dsimp only [tilt]
    linarith [mul_sub (q : ℝ) y x]
  have hmaxR : ∀ᶠ y in 𝓝[>] x, tilt q y < tilt q x := by
    filter_upwards [hR, self_mem_nhdsWithin (a := x) (s := Ioi x)] with y hxy hy
    have hmul := mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hxy) (sub_pos.mpr hy)
    exact htilt y hmul
  have hmaxL : ∀ᶠ y in 𝓝[<] x, tilt q y < tilt q x := by
    filter_upwards [hL, self_mem_nhdsWithin (a := x) (s := Iio x)] with y hxy hy
    have hmul := mul_lt_mul_of_neg_left (EReal.coe_lt_coe_iff.mp hxy) (sub_neg.mpr hy)
    exact htilt y hmul
  have hmax : ∀ᶠ y in 𝓝[≠] x, tilt q y < tilt q x :=
    nhdsLT_sup_nhdsGT x ▸ eventually_sup.mpr ⟨hmaxL, hmaxR⟩
  exact mem_iUnion.mpr ⟨q, hmax⟩

/-- The companion to Young’s countability theorem: the upper left Dini derivative is strictly
below the lower right Dini derivative at only countably many points (Thomson, §59). -/
theorem countable_setOf_upperLeftDini_lt_lowerRightDini (f : ℝ → ℝ) :
    {x | upperLeftDini f x < lowerRightDini f x}.Countable := by
  simpa only [upperRightDini_neg, lowerLeftDini_neg, EReal.neg_lt_neg_iff] using
    countable_setOf_upperRightDini_lt_lowerLeftDini (-f)

/-- A secant of a lower semicontinuous function on `[x, y]` has slope at most the lower right
Dini derivative somewhere in `[x, y)` (cf. Bruckner, Chapter IV, Theorem 1.2). -/
theorem exists_mem_Ico_slope_le_lowerRightDini {f : ℝ → ℝ} {x y : ℝ}
    (hf : LowerSemicontinuousOn f (Icc x y)) (hxy : x < y) :
    ∃ z ∈ Ico x y, (slope f x y : EReal) ≤ lowerRightDini f z := by
  let m := slope f x y
  let g (t : ℝ) := f t - t * m
  have hc : Continuous (fun t : ℝ ↦ -(t * m)) := by fun_prop
  have hg : LowerSemicontinuousOn g (Icc x y) := by
    simpa only [sub_eq_add_neg, g] using hf.add hc.continuousOn.lowerSemicontinuousOn
  obtain ⟨z, hz, hzmin⟩ : ∃ z ∈ Ico x y, IsMinOn g (Icc x y) z := by
    obtain ⟨w, hw, hwmin⟩ := hg.exists_isMinOn (nonempty_Icc.mpr hxy.le) isCompact_Icc
    rcases hw.2.lt_or_eq with hwy | hwy
    · exact ⟨w, ⟨hw.1, hwy⟩, hwmin⟩
    · -- The tilt agrees at the endpoints, so the left endpoint also minimizes it.
      have hs : (y - x) * m = f y - f x := sub_smul_slope f x y
      have hends : g x = g y := by
        dsimp only [g]
        linarith only [hs, sub_mul y x m]
      rw [hwy] at hwmin
      exact ⟨x, ⟨le_rfl, hxy⟩, isMinOn_iff.mpr fun t ht ↦
        hends.le.trans (isMinOn_iff.mp hwmin t ht)⟩
  refine ⟨z, hz, ?_⟩
  rw [lowerRightDini_def]
  refine le_liminf_of_le (h := ?_)
  filter_upwards [Ioc_mem_nhdsGT hz.2] with t ht
  have hgt : g z ≤ g t := isMinOn_iff.mp hzmin t ⟨hz.1.trans ht.1.le, ht.2⟩
  have hs : (t - z) * slope f z t = f t - f z := sub_smul_slope f z t
  have hmul : (t - z) * m ≤ (t - z) * slope f z t := by
    dsimp only [g] at hgt
    linarith only [hgt, hs, sub_mul t z m]
  exact EReal.coe_le_coe_iff.mpr (le_of_mul_le_mul_left hmul (sub_pos.mpr ht.1))

/-- The upper left Dini derivative of `t ↦ f (-t)` at `x` is the negative of the lower right Dini
derivative of `f` at `-x`. -/
@[simp] theorem upperLeftDini_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    upperLeftDini (fun t ↦ f (-t)) x = -lowerRightDini f (-x) := by
  have hslope (y : ℝ) :
      (slope (fun t ↦ f (-t)) x y : EReal) = -(slope f (-x) (-y) : EReal) := by
    rw [← EReal.coe_neg, slope_def_field, slope_def_field, show -y - -x = -(y - x) by ring,
      div_neg, neg_neg]
  rw [upperLeftDini_def, lowerRightDini_def, ← EReal.limsup_neg, ← Filter.neg_nhdsLT,
    ← Filter.map_neg, ← Filter.limsup_comp]
  simp only [hslope, Function.comp_def, Pi.neg_apply]

/-- The lower left Dini derivative of `t ↦ f (-t)` at `x` is the negative of the upper right Dini
derivative of `f` at `-x`. -/
@[simp] theorem lowerLeftDini_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    lowerLeftDini (fun t ↦ f (-t)) x = -upperRightDini f (-x) := by
  have h₁ := upperLeftDini_comp_neg (-f) x
  have h₂ := upperLeftDini_neg (fun t ↦ f (-t)) x
  simp only [Pi.neg_apply, lowerRightDini_neg, neg_neg] at h₁
  simp only [Pi.neg_def, h₁] at h₂
  rw [h₂, neg_neg]

/-- The upper right Dini derivative of `t ↦ f (-t)` at `x` is the negative of the lower left Dini
derivative of `f` at `-x`. -/
@[simp] theorem upperRightDini_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    upperRightDini (fun t ↦ f (-t)) x = -lowerLeftDini f (-x) := by
  have h := lowerLeftDini_comp_neg (fun t ↦ f (-t)) (-x)
  simp only [neg_neg] at h
  rw [h, neg_neg]

/-- The lower right Dini derivative of `t ↦ f (-t)` at `x` is the negative of the upper left Dini
derivative of `f` at `-x`. -/
@[simp] theorem lowerRightDini_comp_neg (f : ℝ → ℝ) (x : ℝ) :
    lowerRightDini (fun t ↦ f (-t)) x = -upperLeftDini f (-x) := by
  have h := upperLeftDini_comp_neg (fun t ↦ f (-t)) (-x)
  simp only [neg_neg] at h
  rw [h, neg_neg]

/-- A secant of an upper semicontinuous function on `[x, y]` has slope at least the upper right
Dini derivative somewhere in `[x, y)` (cf. Bruckner, Chapter IV, Theorem 1.2). -/
theorem exists_mem_Ico_upperRightDini_le_slope {f : ℝ → ℝ} {x y : ℝ}
    (hf : UpperSemicontinuousOn f (Icc x y)) (hxy : x < y) :
    ∃ z ∈ Ico x y, upperRightDini f z ≤ slope f x y := by
  obtain ⟨z, hz, h⟩ := exists_mem_Ico_slope_le_lowerRightDini hf.neg hxy
  refine ⟨z, hz, ?_⟩
  simpa only [lowerRightDini_neg, slope_neg_fun, Pi.neg_apply, EReal.coe_neg, EReal.neg_le_neg_iff]
    using h

/-- A secant of an upper semicontinuous function on `[x, y]` has slope at most the lower left
Dini derivative somewhere in `(x, y]` (cf. Bruckner, Chapter IV, Theorem 1.2). -/
theorem exists_mem_Ioc_slope_le_lowerLeftDini {f : ℝ → ℝ} {x y : ℝ}
    (hf : UpperSemicontinuousOn f (Icc x y)) (hxy : x < y) :
    ∃ z ∈ Ioc x y, (slope f x y : EReal) ≤ lowerLeftDini f z := by
  have hg : UpperSemicontinuousOn (fun t ↦ f (-t)) (Icc (-y) (-x)) :=
    hf.comp continuousOn_neg fun t ht ↦ ⟨le_neg.mpr ht.2, neg_le.mpr ht.1⟩
  obtain ⟨w, hw, h⟩ := exists_mem_Ico_upperRightDini_le_slope hg (neg_lt_neg hxy)
  have hs : slope (fun t ↦ f (-t)) (-y) (-x) = -slope f x y := by
    simp only [slope_def_field, neg_neg]
    ring
  refine ⟨-w, ⟨lt_neg.mpr hw.2, neg_le.mpr hw.1⟩, ?_⟩
  rwa [upperRightDini_comp_neg, hs, EReal.coe_neg, EReal.neg_le_neg_iff] at h

/-- A secant of a lower semicontinuous function on `[x, y]` has slope at least the upper left
Dini derivative somewhere in `(x, y]` (cf. Bruckner, Chapter IV, Theorem 1.2). -/
theorem exists_mem_Ioc_upperLeftDini_le_slope {f : ℝ → ℝ} {x y : ℝ}
    (hf : LowerSemicontinuousOn f (Icc x y)) (hxy : x < y) :
    ∃ z ∈ Ioc x y, upperLeftDini f z ≤ slope f x y := by
  obtain ⟨z, hz, h⟩ := exists_mem_Ioc_slope_le_lowerLeftDini hf.neg hxy
  refine ⟨z, hz, ?_⟩
  simpa only [lowerLeftDini_neg, slope_neg_fun, Pi.neg_apply, EReal.coe_neg, EReal.neg_le_neg_iff]
    using h

/-- The upper right Dini derivative at a point of `[a, b)` is at most the supremum of the slopes
of secants in `[a, b]`. -/
theorem upperRightDini_le_iSup_slope {f : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Ico a b) :
    upperRightDini f x ≤ ⨆ (p : Ico a b) (q : Ioc (p : ℝ) b), (slope f p q : EReal) := by
  rw [upperRightDini_def]
  refine limsup_le_of_le (h := ?_)
  filter_upwards [Ioc_mem_nhdsGT hx.2] with t ht
  exact le_iSup_of_le ⟨x, hx⟩ (le_iSup (fun y : Ioc x b ↦ (slope f x y : EReal)) ⟨t, ht⟩)

/-- The upper left Dini derivative at a point of `(a, b]` is at most the supremum of the slopes
of secants in `[a, b]`. -/
theorem upperLeftDini_le_iSup_slope {f : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Ioc a b) :
    upperLeftDini f x ≤ ⨆ (p : Ico a b) (q : Ioc (p : ℝ) b), (slope f p q : EReal) := by
  rw [upperLeftDini_def]
  refine limsup_le_of_le (h := ?_)
  filter_upwards [Ico_mem_nhdsLT hx.1] with t ht
  rw [slope_comm]
  exact le_iSup_of_le ⟨t, ht.1, ht.2.trans_le hx.2⟩
    (le_iSup (fun y : Ioc t b ↦ (slope f t y : EReal)) ⟨x, ht.2, hx.2⟩)

/-- The infimum of the slopes of secants in `[a, b]` is at most the lower right Dini derivative at
a point of `[a, b)`. -/
theorem iInf_slope_le_lowerRightDini {f : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Ico a b) :
    ⨅ (p : Ico a b) (q : Ioc (p : ℝ) b), (slope f p q : EReal) ≤ lowerRightDini f x := by
  rw [lowerRightDini_def]
  refine le_liminf_of_le (h := ?_)
  filter_upwards [Ioc_mem_nhdsGT hx.2] with t ht
  exact iInf_le_of_le ⟨x, hx⟩ (iInf_le (fun y : Ioc x b ↦ (slope f x y : EReal)) ⟨t, ht⟩)

/-- The infimum of the slopes of secants in `[a, b]` is at most the lower left Dini derivative at
a point of `(a, b]`. -/
theorem iInf_slope_le_lowerLeftDini {f : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Ioc a b) :
    ⨅ (p : Ico a b) (q : Ioc (p : ℝ) b), (slope f p q : EReal) ≤ lowerLeftDini f x := by
  rw [lowerLeftDini_def]
  refine le_liminf_of_le (h := ?_)
  filter_upwards [Ico_mem_nhdsLT hx.1] with t ht
  rw [slope_comm]
  exact iInf_le_of_le ⟨t, ht.1, ht.2.trans_le hx.2⟩
    (iInf_le (fun y : Ioc t b ↦ (slope f t y : EReal)) ⟨x, ht.2, hx.2⟩)

/-- The supremum of the lower right Dini derivative on `[a, b)` equals the supremum of the slopes
of secants in `[a, b]` for a lower semicontinuous function
(Bruckner, Chapter IV, Theorem 1.2). -/
theorem iSup_lowerRightDini_eq_iSup_slope {f : ℝ → ℝ} {a b : ℝ}
    (hf : LowerSemicontinuousOn f (Icc a b)) :
    (⨆ x : Ico a b, lowerRightDini f x) =
      ⨆ (x : Ico a b) (y : Ioc (x : ℝ) b), (slope f x y : EReal) := by
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun x ↦ iSup_le fun y ↦ ?_)
  · exact (lowerRightDini_le_upperRightDini f x).trans (upperRightDini_le_iSup_slope x.property)
  · obtain ⟨z, hz, hs⟩ := exists_mem_Ico_slope_le_lowerRightDini
      (hf.mono (Icc_subset_Icc x.property.1 y.property.2)) y.property.1
    exact le_iSup_of_le ⟨z, x.property.1.trans hz.1, hz.2.trans_le y.property.2⟩ hs

/-- The supremum of the upper right Dini derivative on `[a, b)` equals the supremum of the slopes
of secants in `[a, b]` for a lower semicontinuous function
(Bruckner, Chapter IV, Theorem 1.2). -/
theorem iSup_upperRightDini_eq_iSup_slope {f : ℝ → ℝ} {a b : ℝ}
    (hf : LowerSemicontinuousOn f (Icc a b)) :
    (⨆ x : Ico a b, upperRightDini f x) =
      ⨆ (x : Ico a b) (y : Ioc (x : ℝ) b), (slope f x y : EReal) :=
  le_antisymm (iSup_le fun x ↦ upperRightDini_le_iSup_slope x.property)
    ((iSup_lowerRightDini_eq_iSup_slope hf).ge.trans
      (iSup_mono fun x : Ico a b ↦ lowerRightDini_le_upperRightDini f x))

/-- The infimum of the upper right Dini derivative on `[a, b)` equals the infimum of the slopes of
secants in `[a, b]` for an upper semicontinuous function
(Bruckner, Chapter IV, Theorem 1.2). -/
theorem iInf_upperRightDini_eq_iInf_slope {f : ℝ → ℝ} {a b : ℝ}
    (hf : UpperSemicontinuousOn f (Icc a b)) :
    (⨅ x : Ico a b, upperRightDini f x) =
      ⨅ (x : Ico a b) (y : Ioc (x : ℝ) b), (slope f x y : EReal) := by
  refine le_antisymm (le_iInf fun x ↦ le_iInf fun y ↦ ?_) (le_iInf fun x ↦ ?_)
  · obtain ⟨z, hz, hs⟩ := exists_mem_Ico_upperRightDini_le_slope
      (hf.mono (Icc_subset_Icc x.property.1 y.property.2)) y.property.1
    exact iInf_le_of_le ⟨z, x.property.1.trans hz.1, hz.2.trans_le y.property.2⟩ hs
  · exact (iInf_slope_le_lowerRightDini x.property).trans (lowerRightDini_le_upperRightDini f x)

/-- The infimum of the lower right Dini derivative on `[a, b)` equals the infimum of the slopes of
secants in `[a, b]` for an upper semicontinuous function
(Bruckner, Chapter IV, Theorem 1.2). -/
theorem iInf_lowerRightDini_eq_iInf_slope {f : ℝ → ℝ} {a b : ℝ}
    (hf : UpperSemicontinuousOn f (Icc a b)) :
    (⨅ x : Ico a b, lowerRightDini f x) =
      ⨅ (x : Ico a b) (y : Ioc (x : ℝ) b), (slope f x y : EReal) :=
  le_antisymm ((iInf_mono fun x : Ico a b ↦ lowerRightDini_le_upperRightDini f x).trans
      (iInf_upperRightDini_eq_iInf_slope hf).le)
    (le_iInf fun x ↦ iInf_slope_le_lowerRightDini x.property)

/-- The supremum of the lower left Dini derivative on `(a, b]` equals the supremum of the slopes of
secants in `[a, b]` for an upper semicontinuous function
(Bruckner, Chapter IV, Theorem 1.2). -/
theorem iSup_lowerLeftDini_eq_iSup_slope {f : ℝ → ℝ} {a b : ℝ}
    (hf : UpperSemicontinuousOn f (Icc a b)) :
    (⨆ x : Ioc a b, lowerLeftDini f x) =
      ⨆ (x : Ico a b) (y : Ioc (x : ℝ) b), (slope f x y : EReal) := by
  refine le_antisymm (iSup_le fun x ↦ ?_) (iSup_le fun x ↦ iSup_le fun y ↦ ?_)
  · exact (lowerLeftDini_le_upperLeftDini f x).trans (upperLeftDini_le_iSup_slope x.property)
  · obtain ⟨z, hz, hs⟩ := exists_mem_Ioc_slope_le_lowerLeftDini
      (hf.mono (Icc_subset_Icc x.property.1 y.property.2)) y.property.1
    exact le_iSup_of_le ⟨z, x.property.1.trans_lt hz.1, hz.2.trans y.property.2⟩ hs

/-- The supremum of the upper left Dini derivative on `(a, b]` equals the supremum of the slopes of
secants in `[a, b]` for an upper semicontinuous function
(Bruckner, Chapter IV, Theorem 1.2). -/
theorem iSup_upperLeftDini_eq_iSup_slope {f : ℝ → ℝ} {a b : ℝ}
    (hf : UpperSemicontinuousOn f (Icc a b)) :
    (⨆ x : Ioc a b, upperLeftDini f x) =
      ⨆ (x : Ico a b) (y : Ioc (x : ℝ) b), (slope f x y : EReal) :=
  le_antisymm (iSup_le fun x ↦ upperLeftDini_le_iSup_slope x.property)
    ((iSup_lowerLeftDini_eq_iSup_slope hf).ge.trans
      (iSup_mono fun x : Ioc a b ↦ lowerLeftDini_le_upperLeftDini f x))

/-- The infimum of the upper left Dini derivative on `(a, b]` equals the infimum of the slopes of
secants in `[a, b]` for a lower semicontinuous function
(Bruckner, Chapter IV, Theorem 1.2). -/
theorem iInf_upperLeftDini_eq_iInf_slope {f : ℝ → ℝ} {a b : ℝ}
    (hf : LowerSemicontinuousOn f (Icc a b)) :
    (⨅ x : Ioc a b, upperLeftDini f x) =
      ⨅ (x : Ico a b) (y : Ioc (x : ℝ) b), (slope f x y : EReal) := by
  refine le_antisymm (le_iInf fun x ↦ le_iInf fun y ↦ ?_) (le_iInf fun x ↦ ?_)
  · obtain ⟨z, hz, hs⟩ := exists_mem_Ioc_upperLeftDini_le_slope
      (hf.mono (Icc_subset_Icc x.property.1 y.property.2)) y.property.1
    exact iInf_le_of_le ⟨z, x.property.1.trans_lt hz.1, hz.2.trans y.property.2⟩ hs
  · exact (iInf_slope_le_lowerLeftDini x.property).trans (lowerLeftDini_le_upperLeftDini f x)

/-- The infimum of the lower left Dini derivative on `(a, b]` equals the infimum of the slopes of
secants in `[a, b]` for a lower semicontinuous function
(Bruckner, Chapter IV, Theorem 1.2). -/
theorem iInf_lowerLeftDini_eq_iInf_slope {f : ℝ → ℝ} {a b : ℝ}
    (hf : LowerSemicontinuousOn f (Icc a b)) :
    (⨅ x : Ioc a b, lowerLeftDini f x) =
      ⨅ (x : Ico a b) (y : Ioc (x : ℝ) b), (slope f x y : EReal) :=
  le_antisymm ((iInf_mono fun x : Ioc a b ↦ lowerLeftDini_le_upperLeftDini f x).trans
      (iInf_upperLeftDini_eq_iInf_slope hf).le)
    (le_iInf fun x ↦ iInf_slope_le_lowerLeftDini x.property)

/-- Let `f` be continuous near `x` and `D` continuous at `x`. If, on every closed interval on which
`f` is continuous, each upper or lower bound of `D` bounds the secant slopes of `f` in the same
way, then all four Dini derivatives of `f` at `x` equal `D x`. -/
private theorem dini_eq_of_continuousAt_of_slope_bounds {f : ℝ → ℝ} {x : ℝ} {D : ℝ → EReal}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (hD : ContinuousAt D x)
    (hsup : ∀ a b u, ContinuousOn f (Icc a b) → (∀ y ∈ Icc a b, D y ≤ u) →
      ⨆ (p : Ico a b) (q : Ioc (p : ℝ) b), (slope f p q : EReal) ≤ u)
    (hinf : ∀ a b v, ContinuousOn f (Icc a b) → (∀ y ∈ Icc a b, v ≤ D y) →
      v ≤ ⨅ (p : Ico a b) (q : Ioc (p : ℝ) b), (slope f p q : EReal)) :
    upperRightDini f x = D x ∧ lowerRightDini f x = D x ∧
      upperLeftDini f x = D x ∧ lowerLeftDini f x = D x := by
  -- A bound on `D` near `x` bounds the slopes on a closed interval around `x`, hence the Dini
  -- derivatives at `x` on both sides.
  have hupper (u : EReal) (hu : D x < u) : upperRightDini f x ≤ u ∧ upperLeftDini f x ≤ u := by
    obtain ⟨ε, hε, hεs⟩ :=
      (nhds_basis_Icc_pos x).eventually_iff.mp (hf.and (hD.eventually (gt_mem_nhds hu)))
    have hS := hsup (x - ε) (x + ε) u (fun y hy ↦ (hεs hy).1.continuousWithinAt)
      fun y hy ↦ (hεs hy).2.le
    exact ⟨(upperRightDini_le_iSup_slope ⟨by linarith, by linarith⟩).trans hS,
      (upperLeftDini_le_iSup_slope ⟨by linarith, by linarith⟩).trans hS⟩
  have hlower (v : EReal) (hv : v < D x) : v ≤ lowerRightDini f x ∧ v ≤ lowerLeftDini f x := by
    obtain ⟨ε, hε, hεs⟩ :=
      (nhds_basis_Icc_pos x).eventually_iff.mp (hf.and (hD.eventually (lt_mem_nhds hv)))
    have hI := hinf (x - ε) (x + ε) v (fun y hy ↦ (hεs hy).1.continuousWithinAt)
      fun y hy ↦ (hεs hy).2.le
    exact ⟨hI.trans (iInf_slope_le_lowerRightDini ⟨by linarith, by linarith⟩),
      hI.trans (iInf_slope_le_lowerLeftDini ⟨by linarith, by linarith⟩)⟩
  have hUR := le_of_forall_gt_imp_ge_of_dense fun u hu ↦ (hupper u hu).1
  have hUL := le_of_forall_gt_imp_ge_of_dense fun u hu ↦ (hupper u hu).2
  have hLR := le_of_forall_lt_imp_le_of_dense fun v hv ↦ (hlower v hv).1
  have hLL := le_of_forall_lt_imp_le_of_dense fun v hv ↦ (hlower v hv).2
  have hR := lowerRightDini_le_upperRightDini f x
  have hL := lowerLeftDini_le_upperLeftDini f x
  exact ⟨hUR.antisymm (hLR.trans hR), (hR.trans hUR).antisymm hLR, hUL.antisymm (hLL.trans hL),
    (hL.trans hUL).antisymm hLL⟩

/-- If the upper right Dini derivative of a function continuous near `x` is continuous at `x`, as
an `EReal`-valued function, then the four Dini derivatives agree at `x`
(Bruckner, Chapter IV, Theorem 1.3). -/
theorem dini_eq_upperRightDini_of_continuousAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (hD : ContinuousAt (upperRightDini f) x) :
    lowerRightDini f x = upperRightDini f x ∧ upperLeftDini f x = upperRightDini f x ∧
      lowerLeftDini f x = upperRightDini f x := by
  refine (fun h ↦ ⟨h.2.1, h.2.2.1, h.2.2.2⟩) (dini_eq_of_continuousAt_of_slope_bounds hf hD ?_ ?_)
  · intro a b u hc hu
    rw [← iSup_upperRightDini_eq_iSup_slope hc.lowerSemicontinuousOn]
    exact iSup_le fun y ↦ hu y (Ico_subset_Icc_self y.property)
  · intro a b v hc hv
    rw [← iInf_upperRightDini_eq_iInf_slope hc.upperSemicontinuousOn]
    exact le_iInf fun y ↦ hv y (Ico_subset_Icc_self y.property)

/-- If the lower right Dini derivative of a function continuous near `x` is continuous at `x`, as
an `EReal`-valued function, then the four Dini derivatives agree at `x`
(Bruckner, Chapter IV, Theorem 1.3). -/
theorem dini_eq_lowerRightDini_of_continuousAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (hD : ContinuousAt (lowerRightDini f) x) :
    upperRightDini f x = lowerRightDini f x ∧ upperLeftDini f x = lowerRightDini f x ∧
      lowerLeftDini f x = lowerRightDini f x := by
  refine (fun h ↦ ⟨h.1, h.2.2.1, h.2.2.2⟩) (dini_eq_of_continuousAt_of_slope_bounds hf hD ?_ ?_)
  · intro a b u hc hu
    rw [← iSup_lowerRightDini_eq_iSup_slope hc.lowerSemicontinuousOn]
    exact iSup_le fun y ↦ hu y (Ico_subset_Icc_self y.property)
  · intro a b v hc hv
    rw [← iInf_lowerRightDini_eq_iInf_slope hc.upperSemicontinuousOn]
    exact le_iInf fun y ↦ hv y (Ico_subset_Icc_self y.property)

/-- If the upper left Dini derivative of a function continuous near `x` is continuous at `x`, as
an `EReal`-valued function, then the four Dini derivatives agree at `x`
(Bruckner, Chapter IV, Theorem 1.3). -/
theorem dini_eq_upperLeftDini_of_continuousAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (hD : ContinuousAt (upperLeftDini f) x) :
    upperRightDini f x = upperLeftDini f x ∧ lowerRightDini f x = upperLeftDini f x ∧
      lowerLeftDini f x = upperLeftDini f x := by
  refine (fun h ↦ ⟨h.1, h.2.1, h.2.2.2⟩) (dini_eq_of_continuousAt_of_slope_bounds hf hD ?_ ?_)
  · intro a b u hc hu
    rw [← iSup_upperLeftDini_eq_iSup_slope hc.upperSemicontinuousOn]
    exact iSup_le fun y ↦ hu y (Ioc_subset_Icc_self y.property)
  · intro a b v hc hv
    rw [← iInf_upperLeftDini_eq_iInf_slope hc.lowerSemicontinuousOn]
    exact le_iInf fun y ↦ hv y (Ioc_subset_Icc_self y.property)

/-- If the lower left Dini derivative of a function continuous near `x` is continuous at `x`, as
an `EReal`-valued function, then the four Dini derivatives agree at `x`
(Bruckner, Chapter IV, Theorem 1.3). -/
theorem dini_eq_lowerLeftDini_of_continuousAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (hD : ContinuousAt (lowerLeftDini f) x) :
    upperRightDini f x = lowerLeftDini f x ∧ lowerRightDini f x = lowerLeftDini f x ∧
      upperLeftDini f x = lowerLeftDini f x := by
  refine (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (dini_eq_of_continuousAt_of_slope_bounds hf hD ?_ ?_)
  · intro a b u hc hu
    rw [← iSup_lowerLeftDini_eq_iSup_slope hc.upperSemicontinuousOn]
    exact iSup_le fun y ↦ hu y (Ioc_subset_Icc_self y.property)
  · intro a b v hc hv
    rw [← iInf_lowerLeftDini_eq_iInf_slope hc.lowerSemicontinuousOn]
    exact le_iInf fun y ↦ hv y (Ioc_subset_Icc_self y.property)

/-- A function continuous near `x` whose upper right Dini derivative is continuous at `x` with the
finite value `d` has derivative `d` at `x` (Bruckner, Chapter IV, Theorem 1.3). -/
theorem hasDerivAt_of_continuousAt_upperRightDini {f : ℝ → ℝ} {d x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (hD : ContinuousAt (upperRightDini f) x)
    (hd : upperRightDini f x = d) : HasDerivAt f d x := by
  obtain ⟨h₁, h₂, h₃⟩ := dini_eq_upperRightDini_of_continuousAt hf hD
  exact hasDerivAt_iff_dini.mpr ⟨hd, h₁.trans hd, h₂.trans hd, h₃.trans hd⟩

/-- A function continuous near `x` whose lower right Dini derivative is continuous at `x` with the
finite value `d` has derivative `d` at `x` (Bruckner, Chapter IV, Theorem 1.3). -/
theorem hasDerivAt_of_continuousAt_lowerRightDini {f : ℝ → ℝ} {d x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (hD : ContinuousAt (lowerRightDini f) x)
    (hd : lowerRightDini f x = d) : HasDerivAt f d x := by
  obtain ⟨h₁, h₂, h₃⟩ := dini_eq_lowerRightDini_of_continuousAt hf hD
  exact hasDerivAt_iff_dini.mpr ⟨h₁.trans hd, hd, h₂.trans hd, h₃.trans hd⟩

/-- A function continuous near `x` whose upper left Dini derivative is continuous at `x` with the
finite value `d` has derivative `d` at `x` (Bruckner, Chapter IV, Theorem 1.3). -/
theorem hasDerivAt_of_continuousAt_upperLeftDini {f : ℝ → ℝ} {d x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (hD : ContinuousAt (upperLeftDini f) x)
    (hd : upperLeftDini f x = d) : HasDerivAt f d x := by
  obtain ⟨h₁, h₂, h₃⟩ := dini_eq_upperLeftDini_of_continuousAt hf hD
  exact hasDerivAt_iff_dini.mpr ⟨h₁.trans hd, h₂.trans hd, hd, h₃.trans hd⟩

/-- A function continuous near `x` whose lower left Dini derivative is continuous at `x` with the
finite value `d` has derivative `d` at `x` (Bruckner, Chapter IV, Theorem 1.3). -/
theorem hasDerivAt_of_continuousAt_lowerLeftDini {f : ℝ → ℝ} {d x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (hD : ContinuousAt (lowerLeftDini f) x)
    (hd : lowerLeftDini f x = d) : HasDerivAt f d x := by
  obtain ⟨h₁, h₂, h₃⟩ := dini_eq_lowerLeftDini_of_continuousAt hf hD
  exact hasDerivAt_iff_dini.mpr ⟨h₁.trans hd, h₂.trans hd, h₃.trans hd, hd⟩

/-! ### Comparison with a parametrized curve -/

/-- **A curve below a graph bounds a Dini derivative.** Let `y ↦ (T y, W y)` be a plane curve,
differentiable at `y₀` with derivative `(T', W')`, `T' ≠ 0`, that passes through the graph of `f` at
`y₀`. If, as `y` tends to `y₀` along a filter `l`, the curve lies on the right of `T y₀` and on or
below the graph, then the upper right Dini derivative of `f` at `T y₀` is at least the slope
`W' / T'` of the curve. -/
theorem div_le_upperRightDini_of_curve {f T W : ℝ → ℝ} {y₀ T' W' : ℝ} {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝 y₀) (hT : HasDerivAt T T' y₀) (hW : HasDerivAt W W' y₀) (hT' : T' ≠ 0)
    (h₀ : f (T y₀) = W y₀) (hlt : ∀ᶠ y in l, T y₀ < T y) (hle : ∀ᶠ y in l, W y ≤ f (T y)) :
    ((W' / T' : ℝ) : EReal) ≤ upperRightDini f (T y₀) := by
  -- `T y₀ < T y` along `l`, so `l` avoids `y₀`.
  replace hl : l ≤ 𝓝[≠] y₀ :=
    le_inf hl (le_principal_iff.2 (hlt.mono fun y hy he ↦ hy.ne (congrArg T he).symm))
  -- The slopes of the secants of the curve tend to `W' / T'`.
  have hlim : Tendsto (fun y ↦ ((slope W y₀ y / slope T y₀ y : ℝ) : EReal)) l
      (𝓝 ((W' / T' : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp
      ((((hasDerivAt_iff_tendsto_slope.1 hW).mono_left hl).div
        ((hasDerivAt_iff_tendsto_slope.1 hT).mono_left hl)) hT')
  have hTl : Tendsto T l (𝓝[>] (T y₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hT.continuousAt.tendsto.mono_left (hl.trans nhdsWithin_le_nhds)) hlt
  rw [← hlim.limsup_eq, upperRightDini_def]
  refine (limsup_le_limsup ?_).trans hTl.limsup_comp_le_limsup
  filter_upwards [hlt, hle, hl self_mem_nhdsWithin] with y hy hy' hne
  rw [Function.comp_apply, EReal.coe_le_coe_iff, slope_def_field, slope_def_field, slope_def_field,
    div_div_div_cancel_right₀ (sub_ne_zero.2 hne), h₀]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hy' _) (sub_pos.2 hy).le

/-- **A curve above a graph bounds a Dini derivative.** Let `y ↦ (T y, W y)` be a plane curve,
differentiable at `y₀` with derivative `(T', W')`, `T' ≠ 0`, that passes through the graph of `f` at
`y₀`. If, as `y` tends to `y₀` along a filter `l`, the curve lies on the right of `T y₀` and on or
above the graph, then the lower right Dini derivative of `f` at `T y₀` is at most the slope
`W' / T'` of the curve. -/
theorem lowerRightDini_le_div_of_curve {f T W : ℝ → ℝ} {y₀ T' W' : ℝ} {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝 y₀) (hT : HasDerivAt T T' y₀) (hW : HasDerivAt W W' y₀) (hT' : T' ≠ 0)
    (h₀ : f (T y₀) = W y₀) (hlt : ∀ᶠ y in l, T y₀ < T y) (hle : ∀ᶠ y in l, f (T y) ≤ W y) :
    lowerRightDini f (T y₀) ≤ ((W' / T' : ℝ) : EReal) := by
  have h := div_le_upperRightDini_of_curve (f := -f) (W := -W) hl hT hW.neg hT' (by simp [h₀]) hlt
    (hle.mono fun y hy ↦ neg_le_neg hy)
  rwa [upperRightDini_neg, neg_div, EReal.coe_neg, EReal.neg_le_neg_iff] at h

end TauCeti.Real
