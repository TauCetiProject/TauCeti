/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Oriented.HopfClaspInsertion

/-!
# Signed Hopf-clasp insertion examples

Small downstream consumers of the signed-clasp API for distinct selected components, a selected
self-component, and the closed two-circle boundary.
-/

public section

noncomputable section

namespace TauCeti.OrientedPDCode

open PDCode

variable {n : ℕ} (D : OrientedPDCode n) (p q : Fin (4 * n)) (hqp : q ≠ p)
  (hqe : q ≠ D.edgePair.val p)

/-- A consumer can read the positive `p`-over-`q` update directly. -/
example
    (hpq : (.inl (D.crossingComponentOfHalfEdge p) : D.Component) ≠
      .inl (D.crossingComponentOfHalfEdge q)) :
    (D.positiveHopfClasp p q hqp hqe).overLinkingNumber
        (D.positiveHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge p)))
        (D.positiveHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge q))) =
      D.overLinkingNumber (.inl (D.crossingComponentOfHalfEdge p))
          (.inl (D.crossingComponentOfHalfEdge q)) + 1 :=
  D.overLinkingNumber_positiveHopfClasp_pq p q hqp hqe hpq

/-- The matching negative consumer reads the `p`-over-`q` decrement directly. -/
example
    (hpq : (.inl (D.crossingComponentOfHalfEdge p) : D.Component) ≠
      .inl (D.crossingComponentOfHalfEdge q)) :
    (D.negativeHopfClasp p q hqp hqe).overLinkingNumber
        (D.negativeHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge p)))
        (D.negativeHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge q))) =
      D.overLinkingNumber (.inl (D.crossingComponentOfHalfEdge p))
          (.inl (D.crossingComponentOfHalfEdge q)) - 1 :=
  D.overLinkingNumber_negativeHopfClasp_pq p q hqp hqe hpq

/-- A same-component consumer receives the complete negative self-update. -/
example
    (hpq : (.inl (D.crossingComponentOfHalfEdge p) : D.Component) =
      .inl (D.crossingComponentOfHalfEdge q)) :
    (D.negativeHopfClasp p q hqp hqe).overLinkingNumber
        (D.negativeHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge p)))
        (D.negativeHopfClaspComponentEquiv p q hqp hqe
          (.inl (D.crossingComponentOfHalfEdge p))) =
      D.overLinkingNumber (.inl (D.crossingComponentOfHalfEdge p))
          (.inl (D.crossingComponentOfHalfEdge p)) - 2 :=
  D.overLinkingNumber_negativeHopfClasp_self p q hqp hqe hpq

/-- The closed boundary exposes its comparison with the standard positive Hopf-link code. -/
example (o₁ o₂ : Bool) :
    (positiveTwoCircleHopfClasp o₁ o₂).writhe = positiveHopfLinkPDCode.writhe :=
  positiveTwoCircleHopfClasp_compare_positiveHopfLinkPDCode o₁ o₂

end TauCeti.OrientedPDCode
