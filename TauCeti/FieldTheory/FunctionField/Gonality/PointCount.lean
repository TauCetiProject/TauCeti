/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Gonality.Basic
-- Proof-only: rational places in a finite extension, of `k(x)`, and their finiteness.
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# The point-count bound by the gonality over a finite field

Let `F / k` be an algebraic function field over a finite field `k` with `q` elements. A curve with
a map of degree `d` to the projective line has at most `d (q + 1)` rational points: this file proves

`#{P : deg P = 1} ≤ [F : k(x)] · (q + 1)`

for every transcendental `x ∈ F`, and hence `#X(𝔽_q) ≤ gonality k F · (q + 1)`.

The rational function field `k(x)` has exactly `q + 1` rational places, one for each point of
`ℙ¹(k)` (`TauCeti.Place.encard_setOf_degree_eq_one_adjoin`). A rational place of `F` lies over a
rational place of `k(x)`, and each place of `k(x)` has at most `[F : k(x)]` places of `F` above it
(`TauCeti.Place.encard_setOf_degree_eq_one_le_finrank_mul`).

Neither bound needs exactness of the constant field. A point count is a lower bound for the
gonality: a curve over `𝔽_q` with more than `d (q + 1)` rational points has gonality greater
than `d`.

## Main results

* `TauCeti.card_degree_eq_one_le`: `#X(𝔽_q) ≤ [F : k(x)] · (q + 1)`.
* `TauCeti.card_degree_eq_one_le_gonality`: `#X(𝔽_q) ≤ gonality k F · (q + 1)`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Corollary 1.2.3 and Corollary 3.1.12.
* B. Poonen, *Gonality of modular curves in characteristic `p`*, Math. Res. Lett. 14 (2007),
  Appendix A.
-/

public section

open scoped IntermediateField

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **A curve of degree `d` over the line has at most `d (q + 1)` rational points**: over a finite
field `k`, the rational places of an algebraic function field `F` number at most
`[F : k(x)] · (#k + 1)` for every transcendental `x ∈ F`. -/
theorem card_degree_eq_one_le [Finite k] (hF : IsFunctionField k F) {x : F}
    (hx : Transcendental k x) :
    Nat.card {P : Place k F // P.degree = 1} ≤ Module.finrank k⟮x⟯ F * (Nat.card k + 1) := by
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have h := Place.encard_setOf_degree_eq_one_le_finrank_mul (F' := F) k k⟮x⟯
  rw [Place.encard_setOf_degree_eq_one_adjoin hx, ENat.card_eq_coe_natCard k,
    ← (Place.finite_setOf_degree_eq hF 1).cast_ncard_eq] at h
  rw [← Set.coe_ofPred, Nat.card_coe_set_eq]
  exact_mod_cast h

/-- **The point-count bound by the gonality**: over a finite field `k`, an algebraic function
field has at most `gonality k F · (#k + 1)` rational places. -/
theorem card_degree_eq_one_le_gonality [Finite k] (hF : IsFunctionField k F) :
    Nat.card {P : Place k F // P.degree = 1} ≤ gonality k F * (Nat.card k + 1) := by
  obtain ⟨x, hx, hrank⟩ := exists_finrank_adjoin_eq_gonality hF
  exact hrank ▸ card_degree_eq_one_le hF hx

end TauCeti
