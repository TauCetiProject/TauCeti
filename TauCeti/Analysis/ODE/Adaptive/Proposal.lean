/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Clipped step-size proposals

After an accepted step of length `h` with normalised error indicator `w ≥ 0`, an
I-controller for an indicator that behaves like a power `C * h ^ r` proposes the next step
`h * G w`, where

`G w = min gmax (max gmin (σ * w ^ (-1 / r)))`

for a safety factor `σ` and limits `gmin ≤ gmax` on the change of the step, and `G 0 = gmax`
(no division by zero). This file defines the factor `G` and the resulting proposal and proves
the bounds that the termination theory of adaptive step selection uses.

## Main definitions

* `TauCeti.proposalFactor σ gmin gmax r w`: the clipped factor `G w` above.
* `TauCeti.indicatorProposal w σ gmin gmax r t u h`: the I-controller proposal
  `h * G (w t u h)` after an accepted step of length `h` from the time `t` and the state `u`, for a
  normalised indicator `w`.

## Main results

* `TauCeti.le_proposalFactor`, `TauCeti.proposalFactor_le`: `gmin ≤ G w ≤ gmax`.
* `TauCeti.proposalFactor_of_le`: for `gmax ≤ gmin` the factor is constantly `gmax`.
* `TauCeti.one_le_proposalFactor`: for `σ > 0`, `gmax ≥ 1` and `0 ≤ w ≤ σ ^ r`, the factor is at
  least one, so the proposal does not shrink the step.
* `TauCeti.mul_mul_proposalFactor_pow`: if the normalised indicator is exactly the power law
  `w = c * h ^ r` with `c > 0` and the factor is not clipped, then the proposed step `h' = h * G w`
  has normalised indicator `c * h' ^ r = σ ^ r`. This is a calculation under the power law, not a
  statement about the stability of the controller. For an error per unit time `η h / h` with
  `η h = C * h ^ r`, it applies with exponent `r - 1`, which requires `r ≥ 2`.
* `TauCeti.mul_le_indicatorProposal`, `TauCeti.indicatorProposal_le_mul`,
  `TauCeti.le_indicatorProposal`: `gmin * h ≤ h * G w ≤ gmax * h` for `h ≥ 0`, and the proposal
  is at least `h` when `0 ≤ w ≤ σ ^ r`.

## References

* E. Süli, *B6.1 Numerical Solution of Differential Equations I: Initial-value problems*,
  lecture notes, University of Oxford, 25 February 2022, Section 5, equations (94)–(96):
  local step-size proposals from an error indicator. <https://people.maths.ox.ac.uk/suli/nsde.pdf>
* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*,
  2nd edition, Springer, 1993, Section II.4: safety factor and bounds on the step change.
-/

public section

namespace TauCeti

variable {σ gmin gmax w c h : ℝ} {r : ℕ}

/-- The clipped proposal factor `G w = min gmax (max gmin (σ * w ^ (-1 / r)))` of an I-controller
with safety factor `σ`, limits `gmin`, `gmax` and indicator exponent `r`, at the normalised
indicator `w`; for `w = 0` the factor is the maximal growth `gmax`. -/
noncomputable def proposalFactor (σ gmin gmax : ℝ) (r : ℕ) (w : ℝ) : ℝ :=
  if w = 0 then gmax else min gmax (max gmin (σ * w ^ (-(r : ℝ)⁻¹)))

/-- A zero indicator requests the maximal growth factor. -/
@[simp]
theorem proposalFactor_zero (σ gmin gmax : ℝ) (r : ℕ) : proposalFactor σ gmin gmax r 0 = gmax := by
  simp [proposalFactor]

/-- The proposal factor at a nonzero indicator. -/
theorem proposalFactor_of_ne_zero (σ gmin gmax : ℝ) (r : ℕ) (hw : w ≠ 0) :
    proposalFactor σ gmin gmax r w = min gmax (max gmin (σ * w ^ (-(r : ℝ)⁻¹))) := by
  simp [proposalFactor, hw]

/-- If the unclipped factor `σ * w ^ (-1 / r)` at a nonzero indicator lies between the limits,
the proposal factor is the unclipped factor. -/
theorem proposalFactor_of_mem_Icc (hw : w ≠ 0)
    (hG : σ * w ^ (-(r : ℝ)⁻¹) ∈ Set.Icc gmin gmax) :
    proposalFactor σ gmin gmax r w = σ * w ^ (-(r : ℝ)⁻¹) := by
  rw [proposalFactor_of_ne_zero σ gmin gmax r hw, max_eq_right hG.1, min_eq_right hG.2]

/-- If the limits are in the reverse order, `gmax ≤ gmin`, the proposal factor is constantly
`gmax`. -/
theorem proposalFactor_of_le (σ : ℝ) (r : ℕ) (w : ℝ) (hg : gmax ≤ gmin) :
    proposalFactor σ gmin gmax r w = gmax := by
  unfold proposalFactor
  split_ifs
  exacts [rfl, min_eq_left (hg.trans (le_max_left _ _))]

/-- The proposal factor is at most `gmax`. -/
theorem proposalFactor_le (σ gmin gmax : ℝ) (r : ℕ) (w : ℝ) :
    proposalFactor σ gmin gmax r w ≤ gmax := by
  unfold proposalFactor
  split_ifs
  exacts [le_rfl, min_le_left _ _]

/-- The proposal factor is at least `gmin` when `gmin ≤ gmax`. -/
theorem le_proposalFactor (σ : ℝ) (r : ℕ) (w : ℝ) (hg : gmin ≤ gmax) :
    gmin ≤ proposalFactor σ gmin gmax r w := by
  unfold proposalFactor
  split_ifs
  exacts [hg, le_min hg (le_max_left _ _)]

/-- For a positive safety factor `σ`, `gmax ≥ 1` and `r ≠ 0`, a normalised indicator with
`0 ≤ w ≤ σ ^ r` gives a proposal factor of at least one. -/
theorem one_le_proposalFactor (gmin : ℝ) (hσ : 0 < σ) (hg : 1 ≤ gmax) (hr : r ≠ 0)
    (hw : 0 ≤ w) (hwσ : w ≤ σ ^ r) : 1 ≤ proposalFactor σ gmin gmax r w := by
  rcases hw.eq_or_lt with rfl | hw
  · simpa using hg
  rw [proposalFactor_of_ne_zero σ gmin gmax r hw.ne']
  refine le_min hg (le_max_of_le_right ?_)
  -- `w ^ (1 / r) ≤ (σ ^ r) ^ (1 / r) = σ`, so `σ * w ^ (-1 / r) ≥ σ * σ⁻¹ = 1`.
  have hroot : w ^ (r : ℝ)⁻¹ ≤ σ := by
    simpa [Real.pow_rpow_inv_natCast hσ.le hr] using
      Real.rpow_le_rpow hw.le hwσ (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)
  rw [Real.rpow_neg hw.le, ← div_eq_mul_inv, one_le_div (by positivity)]
  exact hroot

/-- The proposal factor is positive when `0 < gmin ≤ gmax`. -/
theorem proposalFactor_pos (σ : ℝ) (r : ℕ) (w : ℝ) (hgmin : 0 < gmin) (hg : gmin ≤ gmax) :
    0 < proposalFactor σ gmin gmax r w :=
  hgmin.trans_le (le_proposalFactor σ r w hg)

/-- The power-law calculation for the proposal: if the normalised indicator of a step of length
`h > 0` is `w = c * h ^ r` with `c > 0` and `r ≠ 0`, and the factor `G w` is not clipped, then
the proposed step `h * G w` has normalised indicator `c * (h * G w) ^ r = σ ^ r` under the same
power law. -/
theorem mul_mul_proposalFactor_pow (hc : 0 < c) (hh : 0 < h) (hr : r ≠ 0)
    (hG : σ * (c * h ^ r) ^ (-(r : ℝ)⁻¹) ∈ Set.Icc gmin gmax) :
    c * (h * proposalFactor σ gmin gmax r (c * h ^ r)) ^ r = σ ^ r := by
  have hw : 0 < c * h ^ r := by positivity
  rw [proposalFactor_of_mem_Icc hw.ne' hG, Real.rpow_neg hw.le, mul_pow, mul_pow, inv_pow,
    Real.rpow_inv_natCast_pow hw.le hr]
  field_simp

variable {E : Type*}

/-- The I-controller proposal `h * G (w t u h)` after an accepted step of length `h` from the time
`t` and the state `u`, for the normalised indicator `w` and the clipped factor
`G = proposalFactor σ gmin gmax r`. -/
noncomputable def indicatorProposal (w : ℝ → E → ℝ → ℝ) (σ gmin gmax : ℝ) (r : ℕ) (t : ℝ) (u : E)
    (h : ℝ) : ℝ :=
  h * proposalFactor σ gmin gmax r (w t u h)

theorem indicatorProposal_def (w : ℝ → E → ℝ → ℝ) (σ gmin gmax : ℝ) (r : ℕ) (t : ℝ) (u : E)
    (h : ℝ) :
    indicatorProposal w σ gmin gmax r t u h = h * proposalFactor σ gmin gmax r (w t u h) :=
  (rfl)

/-- For `h ≥ 0` and `gmin ≤ gmax`, the proposal is at least `gmin * h`. -/
theorem mul_le_indicatorProposal (w : ℝ → E → ℝ → ℝ) (σ : ℝ) (r : ℕ) (t : ℝ) (u : E)
    (hh : 0 ≤ h) (hg : gmin ≤ gmax) : gmin * h ≤ indicatorProposal w σ gmin gmax r t u h := by
  rw [indicatorProposal_def, mul_comm gmin]
  exact mul_le_mul_of_nonneg_left (le_proposalFactor σ r _ hg) hh

/-- For `h ≥ 0` and `0 ≤ gmin ≤ gmax`, the proposal is nonnegative. -/
theorem indicatorProposal_nonneg (w : ℝ → E → ℝ → ℝ) (σ : ℝ) (r : ℕ) (t : ℝ) (u : E)
    (hh : 0 ≤ h) (hgmin : 0 ≤ gmin) (hg : gmin ≤ gmax) :
    0 ≤ indicatorProposal w σ gmin gmax r t u h :=
  (mul_nonneg hgmin hh).trans (mul_le_indicatorProposal w σ r t u hh hg)

/-- For `h ≥ 0`, the proposal is at most `gmax * h`. -/
theorem indicatorProposal_le_mul (w : ℝ → E → ℝ → ℝ) (σ gmin gmax : ℝ) (r : ℕ) (t : ℝ) (u : E)
    (hh : 0 ≤ h) : indicatorProposal w σ gmin gmax r t u h ≤ gmax * h := by
  rw [indicatorProposal_def, mul_comm gmax]
  exact mul_le_mul_of_nonneg_left (proposalFactor_le σ gmin gmax r _) hh

/-- For `h ≥ 0`, a positive safety factor `σ`, `gmax ≥ 1` and `r ≠ 0`, the proposal does not
shrink the step when the normalised indicator satisfies `0 ≤ w t u h ≤ σ ^ r`. -/
theorem le_indicatorProposal {w : ℝ → E → ℝ → ℝ} (gmin : ℝ) {t : ℝ} {u : E} (hh : 0 ≤ h)
    (hσ : 0 < σ) (hg : 1 ≤ gmax) (hr : r ≠ 0) (hw : 0 ≤ w t u h) (hwσ : w t u h ≤ σ ^ r) :
    h ≤ indicatorProposal w σ gmin gmax r t u h := by
  rw [indicatorProposal_def]
  exact le_mul_of_one_le_right hh (one_le_proposalFactor gmin hσ hg hr hw hwσ)

end TauCeti
