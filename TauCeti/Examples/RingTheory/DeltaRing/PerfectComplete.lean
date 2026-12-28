/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RingTheory.DeltaRing.WittVector
public import TauCeti.RingTheory.DeltaRing.PadicInt
public import TauCeti.RingTheory.DeltaRing.PerfectComplete

import TauCeti.RingTheory.WittVector.Defs

/-!
# Checks for Witt vector reconstruction of perfect `δ`-rings

* `ℤ_p` with the identity Frobenius lift is reconstructed as `W(ℤ_p ⧸ (p))`.
* `ℚ` with the identity Frobenius lift is a perfect `δ`-ring which is not isomorphic to
  `W(ℚ ⧸ (p)) = 0`, so completeness cannot be omitted in
  `TauCeti.DeltaRing.IsPerfect.exists_ringEquiv_wittVector`.
-/

public section

namespace TauCeti.Examples.DeltaRingPerfectComplete

open DeltaRing

variable (p : ℕ) [Fact p.Prime]

/-- The ring `ℤ_p` is `W(ℤ_p ⧸ (p))`, compatibly with reduction and Frobenius. -/
example :
    ∃ e : ℤ_[p] ≃+* WittVector p (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}),
      (∀ x, WittVector.constantCoeff (e x) = Ideal.Quotient.mk _ x) ∧
        ∀ x, e (frobenius p ℤ_[p] x) = WittVector.frobenius (e x) := by
  have : IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  exact isPerfect_padicInt.exists_ringEquiv_wittVector

/-- The perfect `δ`-ring `ℚ` is not `W(ℚ ⧸ (p))`: the latter is zero. -/
example : IsEmpty (ℚ ≃+* WittVector p (ℚ ⧸ Ideal.span {(p : ℚ)})) := by
  have : Subsingleton (ℚ ⧸ Ideal.span {(p : ℚ)}) := by
    rw [DeltaRingWittVector.span_natCast_rat_eq_top]
    infer_instance
  exact ⟨fun e ↦ not_subsingleton ℚ e.injective.subsingleton⟩

end TauCeti.Examples.DeltaRingPerfectComplete
