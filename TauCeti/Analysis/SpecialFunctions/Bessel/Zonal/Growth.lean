/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Sphere
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.PhragmenLindelof.TwoLines

/-!
# Bounded zonal Bessel functions

For every positive dimension, `TauCeti.bounded_besselZonal_iff` characterizes the frequencies
giving bounded radial functions on the Euclidean motion group. The entire function
`z ↦ Ω_n(z, 1)` has exponential type and is bounded on the real axis. If it were bounded
on another line through zero, the two-line Phragmén–Lindelöf estimate and Liouville's theorem
would make it constant, contrary to the dependence of its radial slices on the squared frequency.

## References

* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, §16, pp. 55–57.
* B. Braams, [lean-SFVK](https://github.com/bjbraams/lean-SFVK),
  `SFVK/MotionGroups/Spherical.lean` for the boundedness criterion.
* The Phragmén–Lindelöf and Liouville argument is adapted from the Tau Ceti contributors,
  <https://github.com/TauCetiProject/TauCeti/pull/54071>, using iterated horizontal estimates.
-/

public section

open Complex

namespace TauCeti

/-- In positive dimension, the zonal Bessel function is bounded on the nonnegative real
axis exactly for real frequencies. In that case `norm_besselZonal_le_one` gives the sharp bound. -/
theorem bounded_besselZonal_iff {n : ℕ} (hn : 1 ≤ n) (lam : ℂ) :
    (∃ C, ∀ r : ℝ, 0 ≤ r → ‖besselZonal n lam r‖ ≤ C) ↔ lam.im = 0 := by
  refine ⟨?_, fun h => ⟨1, fun r _ => norm_besselZonal_le_one n h r⟩⟩
  rintro ⟨C, hC⟩
  by_contra him
  let F (z : ℂ) := besselZonal n z 1
  have hf : Differentiable ℂ F := fun z => (analyticAt_besselZonal n 1 z).differentiableAt
  have hg (z : ℂ) : ‖F z‖ ≤ 1 * Real.exp (1 * ‖z‖) := by
    simp only [one_mul]
    exact (norm_besselZonal_le_exp n z 1).trans (Real.exp_le_exp.mpr (by
      simpa using abs_im_le_norm z))
  have hs (r : ℝ) : F (lam * r) = besselZonal n lam r := by
    simpa [F] using (besselZonal_mul_right n lam r 1).symm
  have hreal (r : ℝ) : ‖F r‖ ≤ max C 1 :=
    (norm_besselZonal_le_one n (ofReal_im r) 1).trans (le_max_right _ _)
  have hline (r : ℝ) : ‖F (lam * r)‖ ≤ max C 1 := by
    rw [hs, ← besselZonal_abs n lam r]
    exact (hC _ (abs_nonneg r)).trans (le_max_left _ _)
  have hall := PhragmenLindelof.norm_le_of_norm_le_on_two_lines him hf hg hreal hline
  have hb : Bornology.IsBounded (Set.range F) :=
    isBounded_iff_forall_norm_le.mpr ⟨_, Set.forall_mem_range.mpr hall⟩
  have heq : besselZonal n lam = besselZonal n 0 := funext fun r => by
    rw [← hs, hf.apply_eq_apply_of_bounded hb _ 0, besselZonal_zero_left hn]
    exact besselZonal_zero_left hn 1
  have hzero := (besselZonal_eq_besselZonal_iff hn).mp heq
  simp only [zero_pow two_ne_zero, pow_eq_zero_iff two_ne_zero] at hzero
  exact him (by simp [hzero])

end TauCeti
