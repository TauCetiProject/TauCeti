/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Lattice.Basic

/-!
# Admissible window lengths for renewal theorems

Local renewal theorems describe the renewal mass of a window `(x - h, x]` of fixed length `h` for
large `x`. Let the gap law `μ` be not concentrated at `0`. If `μ` is lattice, it has a greatest span
`g`, and the renewal measure is carried by the multiples of `g`. The number of multiples of `g` in
the window is the same for every `x` if `h` is a multiple of `g`, but otherwise depends on the
position of `x` modulo `g`. The natural choice is `h = g`, for which the window holds exactly one
multiple of `g` (`MeasureTheory.Measure.IsLatticeSpan.measure_preimage_Ioc_sub_eq`). If `μ` is
nonlattice, every length `h > 0` is allowed.

`MeasureTheory.Measure.IsRenewalWindow μ h` is this condition on `h`. It allows the two cases to be
stated together.

## Main definitions

* `MeasureTheory.Measure.IsRenewalWindow μ h`: `h` is the greatest lattice span of `μ`, or `μ` is
  nonlattice and `h > 0`.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electron. J.
  Probab. 24 (2019), paper no. 72, (1.7).
-/

public section

open Set
open scoped NNReal

namespace MeasureTheory.Measure

variable {μ : Measure ℝ≥0} {h h' : ℝ≥0}

/-- `h` is an admissible window length for a gap law `μ` on `ℝ≥0`: the greatest lattice span of `μ`,
or any positive number if `μ` is nonlattice. -/
def IsRenewalWindow (μ : Measure ℝ≥0) (h : ℝ≥0) : Prop :=
  IsGreatest {b | μ.IsLatticeSpan b} h ∨ (¬ μ.IsLattice ∧ 0 < h)

/-- Unfolding `IsRenewalWindow`. -/
theorem isRenewalWindow_def : μ.IsRenewalWindow h ↔
    IsGreatest {b | μ.IsLatticeSpan b} h ∨ (¬ μ.IsLattice ∧ 0 < h) :=
  Iff.rfl

/-- For a nonlattice law every positive length is admissible. -/
theorem isRenewalWindow_iff_pos (hμ : ¬ μ.IsLattice) : μ.IsRenewalWindow h ↔ 0 < h :=
  ⟨fun H ↦ H.elim (fun hg ↦ (hμ hg.1.isLattice).elim) And.right, fun hh ↦ .inr ⟨hμ, hh⟩⟩

/-- For a lattice law the only admissible length is the greatest span. -/
theorem IsLattice.isRenewalWindow_iff (hμ : μ.IsLattice) :
    μ.IsRenewalWindow h ↔ IsGreatest {b | μ.IsLatticeSpan b} h :=
  ⟨fun H ↦ H.resolve_right fun hn ↦ hn.1 hμ, .inl⟩

/-- An admissible window length is positive. -/
theorem IsRenewalWindow.pos (hh : μ.IsRenewalWindow h) : 0 < h :=
  hh.elim (fun hg ↦ hg.1.pos) And.right

/-- The admissible window length of a lattice law is unique. -/
theorem IsLattice.isRenewalWindow_unique (hμ : μ.IsLattice) (hh : μ.IsRenewalWindow h)
    (hh' : μ.IsRenewalWindow h') : h = h' :=
  (hμ.isRenewalWindow_iff.1 hh).unique (hμ.isRenewalWindow_iff.1 hh')

/-- A law that is not concentrated at `0` has an admissible window length. -/
theorem exists_isRenewalWindow (h0 : μ {0}ᶜ ≠ 0) : ∃ h, μ.IsRenewalWindow h := by
  by_cases hμ : μ.IsLattice
  · exact (hμ.exists_isGreatest h0).imp fun _ ↦ .inl
  · exact ⟨1, .inr ⟨hμ, one_pos⟩⟩

end MeasureTheory.Measure
