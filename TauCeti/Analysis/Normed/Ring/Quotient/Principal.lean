/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Analysis.Normed.Ring.Lipschitz

/-!
# Principal ideals from norm lower bounds

In a normed commutative ring a positive lower bound for multiplication by `ξ` implies
regularity (`TauCeti.isRegular_of_bound`). In a complete ring the principal ideal is closed
(`TauCeti.isClosed_span_singleton_of_bound`).
-/

public section

namespace TauCeti

variable {A : Type*} [NormedCommRing A] {ξ : A} {c : ℝ}

/-- A multiplier bounded below by a positive constant is regular. -/
theorem isRegular_of_bound (hc : 0 < c) (h : ∀ a, c * ‖a‖ ≤ ‖ξ * a‖) : IsRegular ξ :=
  (Commute.isRegular_iff (Commute.all ξ)).mpr
    (antilipschitzWith_mul_left_of_bound hc h).injective

/-- Lower bounds for multiplication compose with the product of their constants.
The indices may carry equal generators. -/
theorem prod_mul_norm_le_norm_prod_mul {ι : Type*} (s : Finset ι) (f : ι → A) (b : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (h : ∀ i x, b i * ‖x‖ ≤ ‖f i * x‖) (x : A) :
    (∏ i ∈ s, b i) * ‖x‖ ≤ ‖(∏ i ∈ s, f i) * x‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (hb i)).trans (h i _)

variable [CompleteSpace A]

/-- A positive lower bound on multiplication by a generator makes the principal ideal closed. -/
theorem isClosed_span_singleton_of_bound (hc : 0 < c) (h : ∀ a, c * ‖a‖ ≤ ‖ξ * a‖) :
    IsClosed (Ideal.span {ξ} : Set A) := by
  rw [← Ideal.range_mul' ξ]
  exact (isClosedEmbedding_mul_left_of_bound hc h).isClosed_range

end TauCeti
