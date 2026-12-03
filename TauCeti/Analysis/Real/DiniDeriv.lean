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

/-!
# Dini derivatives of real functions

The four one-sided Dini derivatives are the `limsup` and `liminf` of the
`EReal`-valued difference quotient, formed using `slope`.
The one-sided characterizations `hasDerivWithinAt_Ioi_iff_dini` and
`hasDerivWithinAt_Iio_iff_dini` combine to give `hasDerivAt_iff_dini`:
the ordinary derivative exists with value `d` exactly when all four Dini derivatives agree at `d`.
The theorem `measurable_dini_of_continuous` proves Borel measurability for continuous functions
using semicontinuity of the slope bounds over fixed sets of increments.

The four definitions adapt the Dini derivatives in `CKMA/Analysis/Real/Dini/Basic.lean` from
[lean-CKMA](https://github.com/bjbraams/lean-CKMA) (commit `f4bd822`, Apache 2.0).
Where CKMA uses increments approaching zero from one side,
these definitions use `slope` with the second point approaching `x` from that side.

## References

- E. Hewitt and K. Stromberg, *Real and Abstract Analysis*, Springer-Verlag, 1965,
  §17, (17.1)–(17.2).
- A. M. Bruckner, *Differentiation of Real Functions*, 2nd ed., CRM Monograph Series 5,
  American Mathematical Society, 1994, Chapter IV, Theorem 1.1.
-/

public section

open Filter Set
open scoped Topology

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

end TauCeti.Real
