/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.L1Ball
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# The ℓ¹ ball in a finite ℓᵖ space

`PiLp.l1Ball` transports the coordinate cross-polytope to the ambient space in which
approximation errors are measured. Its defining constraint is independent of the ambient
exponent, including at infinity.
-/

public noncomputable section

open scoped ENNReal Pointwise

namespace PiLp

variable (p : ℝ≥0∞) (ι : Type*) [Fintype ι]

/-- The closed real ℓ¹ unit ball, viewed in ℓᵖ. -/
def l1Ball : Set (PiLp p fun _ : ι ↦ ℝ) :=
  WithLp.ofLp ⁻¹' TauCeti.l1Ball ι

/-- The ℓ¹ constraint is imposed on the underlying coordinates. -/
theorem l1Ball_def : l1Ball p ι = WithLp.ofLp ⁻¹' TauCeti.l1Ball ι := (rfl)

/-- The ℓ¹ ball is convex for every ambient exponent. -/
theorem convex_l1Ball : Convex ℝ (l1Ball p ι) := by
  rw [l1Ball_def, ← WithLp.coe_linearEquiv p ℝ (ι → ℝ)]
  exact (TauCeti.convex_l1Ball ι).linear_preimage (WithLp.linearEquiv p ℝ (ι → ℝ)).toLinearMap

/-- The Minkowski sum of two copies of the ball is its dilation by two. -/
theorem l1Ball_add_self : l1Ball p ι + l1Ball p ι = (2 : ℝ) • l1Ball p ι := by
  simpa [one_add_one_eq_two] using
    ((convex_l1Ball p ι).add_smul (by norm_num : (0 : ℝ) ≤ 1) zero_le_one).symm

variable {p ι}

/-- Membership is the bound on the sum of absolute coordinates. -/
@[simp]
theorem mem_l1Ball (x : PiLp p fun _ : ι ↦ ℝ) : x ∈ l1Ball p ι ↔ ∑ i, |x i| ≤ 1 := by
  rw [l1Ball_def, Set.mem_preimage, TauCeti.mem_l1Ball]

/-- At exponent one the coordinate constraint gives the ambient closed unit ball. -/
theorem l1Ball_one (ι : Type*) [Fintype ι] : l1Ball 1 ι = Metric.closedBall 0 1 := by
  ext x
  simp [norm_eq_of_L1]

/-- The ball is centrally symmetric. -/
theorem neg_mem_l1Ball (x : PiLp p fun _ : ι ↦ ℝ) : -x ∈ l1Ball p ι ↔ x ∈ l1Ball p ι := by
  simp

/-- The ambient norm is bounded by one throughout the ball. -/
theorem norm_le_one_of_mem_l1Ball [Fact (1 ≤ p)] {x : PiLp p fun _ : ι ↦ ℝ}
    (hx : x ∈ l1Ball p ι) : ‖x‖ ≤ 1 :=
  (norm_le_sum_norm x).trans (by simpa using hx)

end PiLp
