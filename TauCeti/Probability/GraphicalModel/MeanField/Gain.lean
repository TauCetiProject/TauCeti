/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Majorization.Entropy
public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
public import TauCeti.GameTheory.CorrelatedEquilibrium.Defs
import TauCeti.Algebra.Group.Pi.Lemmas
import TauCeti.Analysis.SpecialFunctions.Log.Basic

/-!
# Exact gain of a mean-field coordinate update

For a family of probability vectors in `TauCeti.productSimplex`, the mean-field free entropy
`meanFieldFreeEntropy` is the expected log weight under the product distribution plus the sum
of the factor entropies. The coordinate ascent variational inference (CAVI) update replaces
one factor by the softmax of the expected log weights with that coordinate fixed.

* `caviCoord_update` and `caviUpdate_update` show that changing the discarded factor
  affects neither the replacement nor the updated family. In particular, a second
  step at the same vertex changes nothing (`caviUpdate_caviUpdate`).
* `caviCoord_mem_simplex` shows that the replacement is a probability vector when the
  chosen state space is nonempty. Then only the untouched factors need to be probability
  vectors for the updated family to lie in the product simplex
  (`caviUpdate_mem_productSimplex_of_mem_simplex`). In particular,
  `caviUpdate_mem_productSimplex` gives preservation of the product simplex.
* `meanFieldFreeEntropy_update` separates the contribution of an arbitrary replacement factor.
* `meanFieldFreeEntropy_caviUpdate_sub` identifies the gain as the relative entropy of the old
  factor from the new one, even when some old entries vanish. The algebraic identity only
  requires the old factor to sum to one.

The sums use `Real.log 0 = 0`. At vanishing target weights the free entropy can differ
from the measure-theoretic evidence lower bound.

## References

* D. M. Blei, A. Kucukelbir and J. D. McAuliffe, *Variational inference: a review for
  statisticians*, arXiv:1601.00670v9, §2.4, equations (18)–(19), for the coordinate update
  and the objective up to an additive constant. Here we compute the exact difference.
-/

public section

noncomputable section

open Finset Function
open scoped NNReal

namespace TauCeti.GraphicalModel

variable {V : Type*} {X : V → Type*}

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  (p : (∀ v, X v) → ℝ≥0) (q : ∀ v, X v → ℝ)

/-- The product-weighted log target plus the sum of the individual factor entropies. -/
def meanFieldFreeEntropy : ℝ :=
  ∑ x : ∀ v, X v, (∏ w, q w (x w)) * Real.log (p x) +
    ∑ w, entropy (q w)

/-- The mean-field free entropy as sums over configurations and individual variables. -/
theorem meanFieldFreeEntropy_def :
    meanFieldFreeEntropy p q = ∑ x : ∀ v, X v, (∏ w, q w (x w)) * Real.log (p x) +
      ∑ w, entropy (q w) := (rfl)

variable (v : V)

open scoped Classical in
/-- The sum of log weights with `v` fixed to `a`, weighted by the other factors of `q`.
When those factors are probability vectors, this is the expected log weight. -/
def expectedLog (a : X v) : ℝ :=
  expectedUtility (fun _ y ↦ Real.log (p y)) (update q v (Pi.single a 1)) v

/-- The expected log weight is the expected utility for the log payoff with a point mass
at `a` in coordinate `v`, for any decidable equality on `X v`. -/
theorem expectedLog_eq_expectedUtility [DecidableEq (X v)] (a : X v) :
    expectedLog p q v a =
      expectedUtility (fun _ y ↦ Real.log (p y)) (update q v (Pi.single a 1)) v := by
  simp only [expectedLog, Pi.single_decidableEq]

/-- Fixing a coordinate replaces its factor by a point mass in the configuration sum. -/
theorem expectedLog_apply [DecidableEq (X v)] (a : X v) :
    expectedLog p q v a =
      ∑ y : ∀ w, X w, (∏ w, update q v (Pi.single a 1) w (y w)) * Real.log (p y) := by
  rw [expectedLog_eq_expectedUtility, expectedUtility_def]

/-- The expected log weights at a coordinate are independent of its current factor. -/
@[simp]
theorem expectedLog_update (r : X v → ℝ) :
    expectedLog p (update q v r) v = expectedLog p q v := by
  classical
  funext a
  simp only [expectedLog_apply, update_idem]

/-- The CAVI factor at `v`, proportional to the exponential of the expected log weight. -/
def caviCoord : X v → ℝ := softmax (expectedLog p q v)

/-- The CAVI factor is the softmax of the expected log weights. -/
theorem caviCoord_def : caviCoord p q v = softmax (expectedLog p q v) := (rfl)

/-- Changing the old factor at `v` leaves its CAVI replacement unchanged. -/
@[simp]
theorem caviCoord_update (r : X v → ℝ) :
    caviCoord p (update q v r) v = caviCoord p q v := by
  simp only [caviCoord_def, expectedLog_update]

/-- The normalized exponential formula for each entry of the CAVI factor. -/
theorem caviCoord_apply (a : X v) :
    caviCoord p q v a = Real.exp (expectedLog p q v a) / ∑ b, Real.exp (expectedLog p q v b) := by
  rw [caviCoord_def, softmax_apply]

/-- The new factor is strictly positive at every value of the coordinate. -/
theorem caviCoord_pos (a : X v) : 0 < caviCoord p q v a := by
  rw [caviCoord_def]
  exact softmax_pos _ _

/-- On a nonempty state space the CAVI factor has total mass one. -/
@[simp]
theorem sum_caviCoord [Nonempty (X v)] : ∑ a, caviCoord p q v a = 1 := by
  rw [caviCoord_def, sum_softmax]

-- The dependent sum rule does not match a constant family. Simplify before sums over
-- concrete state spaces such as Bool expand into individual terms.
/-- For a common nonempty state space, the CAVI factor has total mass one. -/
@[simp↓]
theorem sum_caviCoord_const {A : Type*} [Fintype A] [Nonempty A]
    (p : (V → A) → ℝ≥0) (q : V → A → ℝ) (v : V) : ∑ a, caviCoord p q v a = 1 :=
  sum_caviCoord p q v

/-- On a nonempty state space the CAVI factor is a probability vector, regardless of
the weights in the original family. -/
theorem caviCoord_mem_simplex [Nonempty (X v)] : caviCoord p q v ∈ simplex (X v) :=
  mem_simplex_iff.mpr ⟨fun a ↦ (caviCoord_pos p q v a).le, sum_caviCoord p q v⟩

/-- Replace just the factor at `v` by its CAVI update. -/
def caviUpdate : ∀ w, X w → ℝ := update q v (caviCoord p q v)

/-- The full family after the coordinate update. -/
theorem caviUpdate_def : caviUpdate p q v = update q v (caviCoord p q v) := (rfl)

/-- The family after a CAVI step at `v` is independent of the old factor at `v`. -/
@[simp]
theorem caviUpdate_update (r : X v → ℝ) :
    caviUpdate p (update q v r) v = caviUpdate p q v := by
  simp only [caviUpdate_def, caviCoord_update, update_idem]

/-- A CAVI step at `v` leaves the expected log weights at `v` unchanged. -/
@[simp]
theorem expectedLog_caviUpdate :
    expectedLog p (caviUpdate p q v) v = expectedLog p q v := by
  rw [caviUpdate_def, expectedLog_update]

/-- A CAVI step at `v` leaves the proposed factor at `v` unchanged. -/
@[simp]
theorem caviCoord_caviUpdate :
    caviCoord p (caviUpdate p q v) v = caviCoord p q v := by
  rw [caviUpdate_def, caviCoord_update]

/-- Repeating a CAVI step at the same vertex has no further effect. -/
@[simp]
theorem caviUpdate_caviUpdate :
    caviUpdate p (caviUpdate p q v) v = caviUpdate p q v := by
  simpa only [← caviUpdate_def] using caviUpdate_update p q v (caviCoord p q v)

/-- The updated coordinate carries the CAVI factor. -/
@[simp]
theorem caviUpdate_self : caviUpdate p q v v = caviCoord p q v := by
  rw [caviUpdate_def, update_self]

-- A concrete sum can expand before the summand simplifies by caviUpdate_self.
/-- For a common nonempty state space, the updated family has mass one at `v`. -/
@[simp↓]
theorem sum_caviUpdate_self_const {A : Type*} [Fintype A] [Nonempty A]
    (p : (V → A) → ℝ≥0) (q : V → A → ℝ) (v : V) : ∑ a, caviUpdate p q v v a = 1 := by
  rw [caviUpdate_self, sum_caviCoord_const]

/-- Every other factor is unchanged. -/
@[simp]
theorem caviUpdate_of_ne {w : V} (h : w ≠ v) : caviUpdate p q v w = q w := by
  rw [caviUpdate_def, update_of_ne h]

/-- When the state space at `v` is nonempty, the updated family lies in the product
simplex if every factor away from `v` is a probability vector. -/
theorem caviUpdate_mem_productSimplex_of_mem_simplex [Nonempty (X v)]
    (hq : ∀ w, w ≠ v → q w ∈ simplex (X w)) : caviUpdate p q v ∈ productSimplex := by
  rw [caviUpdate_def, productSimplex_def, Set.update_mem_pi_iff]
  refine ⟨?_, fun _ ↦ caviCoord_mem_simplex p q v⟩
  simpa [Set.mem_pi] using hq

/-- A CAVI step preserves the product simplex. -/
theorem caviUpdate_mem_productSimplex (hq : q ∈ productSimplex) :
    caviUpdate p q v ∈ productSimplex := by
  have h := mem_productSimplex_iff.mp hq
  have := nonempty_of_mem_simplex (h v)
  exact caviUpdate_mem_productSimplex_of_mem_simplex p q v fun w _ ↦ h w

/-- The contribution of an arbitrary replacement `r` is the sum of the fixed-coordinate
log scores weighted by `r`, plus its entropy. The other entropy terms are unchanged. -/
theorem meanFieldFreeEntropy_update (r : X v → ℝ) :
    meanFieldFreeEntropy p (update q v r) =
      (∑ a, r a * expectedLog p q v a) + entropy r +
        ∑ w ∈ univ.erase v, entropy (q w) := by
  rw [meanFieldFreeEntropy_def, add_assoc]
  refine congrArg₂ (· + ·) ?_ ?_
  · -- The payoff is the log weight, with the identity action at the selected coordinate.
    classical
    simpa only [id_eq, update_eq_self, update_self, update_idem, expectedLog_eq_expectedUtility]
      using sum_prod_mul_update_eq (fun _ y ↦ Real.log (p y)) (update q v r) v id
  · simp only [apply_update (fun i (s : X i → ℝ) ↦ entropy s) q v r,
      sum_update_of_mem (mem_univ v), sdiff_singleton_eq_erase]

/-- Exact gain of a CAVI step when the old factor sums to one. For probability vectors
this is the relative entropy of the old factor from its replacement. -/
theorem meanFieldFreeEntropy_caviUpdate_sub (hq : ∑ a, q v a = 1) :
    meanFieldFreeEntropy p (caviUpdate p q v) - meanFieldFreeEntropy p q =
      ∑ a, q v a * Real.log (q v a / caviCoord p q v a) := by
  have : Nonempty (X v) := univ_nonempty_iff.mp (nonempty_of_sum_ne_zero (hq.trans_ne one_ne_zero))
  have hold := meanFieldFreeEntropy_update p q v (q v)
  rw [update_eq_self] at hold
  rw [caviUpdate_def, meanFieldFreeEntropy_update, hold, add_sub_add_right_eq_sub]
  -- Split the weighted log ratio before expanding the softmax. The old mass may be zero.
  simp only [Real.mul_log_div _ (caviCoord_pos p q v _).ne']
  simp only [entropy_def, Real.negMulLog_eq_neg, caviCoord_def, log_softmax, mul_sub,
    sum_sub_distrib, sum_neg_distrib, ← sum_mul, hq, sum_softmax]
  ring

end TauCeti.GraphicalModel
