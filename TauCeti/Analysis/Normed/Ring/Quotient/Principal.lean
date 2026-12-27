/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.Topology.Algebra.UniformRing
import TauCeti.Analysis.Normed.Ring.Lipschitz

/-!
# Principal ideals from norm lower bounds

In a normed commutative ring a positive lower bound for multiplication by `ξ` implies
regularity (`TauCeti.isRegular_of_bound`). In a complete ring the principal ideal is closed
(`TauCeti.isClosed_span_singleton_of_bound`). For any closed ideal the quotient then maps
bijectively to its completion (`TauCeti.bijective_coeRingHom_quotient`).
-/

public section

open UniformSpace

namespace TauCeti

variable {A : Type*} [NormedCommRing A] {ξ : A} {c : ℝ}

/-- A multiplier bounded below by a positive constant is regular. -/
theorem isRegular_of_bound (hc : 0 < c) (h : ∀ a, c * ‖a‖ ≤ ‖ξ * a‖) : IsRegular ξ :=
  (Commute.isRegular_iff (Commute.all ξ)).mpr
    (antilipschitzWith_mul_left_of_bound hc h).injective

variable [CompleteSpace A]

/-- A positive lower bound on multiplication by a generator makes the principal ideal closed. -/
theorem isClosed_span_singleton_of_bound (hc : 0 < c) (h : ∀ a, c * ‖a‖ ≤ ‖ξ * a‖) :
    IsClosed (Ideal.span {ξ} : Set A) := by
  rw [← Ideal.range_mul' ξ]
  exact (isClosedEmbedding_mul_left_of_bound hc h).isClosed_range

/-- The quotient by a closed ideal of a complete normed commutative ring is already complete
and Hausdorff, so its canonical map to the completion is bijective. -/
theorem bijective_coeRingHom_quotient (I : Ideal A) [IsClosed (I : Set A)] :
    Function.Bijective (Completion.coeRingHom (α := A ⧸ I)) :=
  Completion.bijective_coeRingHom (A ⧸ I)

end TauCeti
