/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Cycle.Enumeration
public import TauCeti.LowDimTopology.Heegaard.Domain

/-!
# The position of a point along an `α`-curve

The points of an `α`-curve of a Heegaard region system are cyclically ordered by the successor
`alphaNext` along the curves (`TauCeti.HeegaardRegionSystem.alphaNext_isCycleOn`). Cutting this
cyclic order after a chosen point `c` of the curve orders the points linearly, from `alphaNext c`
to `c`. This file records the position of a point in that order
(`TauCeti.HeegaardRegionSystem.alphaPosition`), as an index into the enumeration of the cycle of
`alphaNext` through `alphaNext c` (`Equiv.Perm.cycleIterateEquiv`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.alphaPosition`: the position of a point of the `α`-curve through
  `c`, counted from `alphaNext c`.

## Main results

* `TauCeti.HeegaardRegionSystem.alphaNext_pow_alphaPosition`: going along the curve from
  `alphaNext c` as many steps as the position of a point reaches that point.
* `TauCeti.HeegaardRegionSystem.alphaPosition_eq_symm_add_one`: the position increases by one along
  every arc of the curve but the one starting at `c`.
* `TauCeti.HeegaardRegionSystem.alphaPosition_alphaNext`,
  `TauCeti.HeegaardRegionSystem.alphaPosition_le_alphaPosition_self`: the point `alphaNext c` comes
  first and `c` comes last.
-/

public section

open Function

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint) {c : Point}

/-- The position of a point `q` of the `α`-curve through `c`, counted along the curve from
`alphaNext c`, which has position `0`; the last point is `c`. -/
noncomputable def alphaPosition (q : {q // H.alpha q = H.alpha c}) : ℕ :=
  have := H.pointFintype
  (H.alphaNext.cycleIterateEquiv (H.alphaNext c) (H.alphaNext.minimalPeriod_pos _)).symm
    ⟨q, (H.alphaNext_isCycleOn (H.alpha c)).2 (by simp) q.property⟩

/-- **The position of a point along its `α`-curve**: going along the curve from `alphaNext c` as
many steps as the position of `q` reaches `q`. -/
@[simp]
theorem alphaNext_pow_alphaPosition (q : {q // H.alpha q = H.alpha c}) :
    (H.alphaNext ^ H.alphaPosition q) (H.alphaNext c) = q := by
  have := H.pointFintype
  exact H.alphaNext.pow_cycleIterateEquiv_symm_apply (H.alphaNext c)
    (H.alphaNext.minimalPeriod_pos _) _

/-- Distinct points of an `α`-curve have distinct positions. -/
theorem alphaPosition_injective : Injective (H.alphaPosition (c := c)) := fun p q hpq =>
  Subtype.ext ((H.alphaNext_pow_alphaPosition p).symm.trans
    (hpq ▸ H.alphaNext_pow_alphaPosition q))

@[simp]
theorem alphaPosition_inj {p q : {q // H.alpha q = H.alpha c}} :
    H.alphaPosition p = H.alphaPosition q ↔ p = q :=
  H.alphaPosition_injective.eq_iff

/-- The position increases by one along every `α`-arc of the curve but the one starting at `c`. -/
theorem alphaPosition_eq_symm_add_one {q : {q // H.alpha q = H.alpha c}}
    (hq : q.val ≠ H.alphaNext c) :
    H.alphaPosition q =
      H.alphaPosition (c := c) ⟨H.alphaNext.symm q, by simp [q.property]⟩ + 1 := by
  have := H.pointFintype
  have h := H.alphaNext.cycleIterateEquiv_symm_apply_right_val (H.alphaNext c)
    (H.alphaNext.minimalPeriod_pos _) ⟨H.alphaNext.symm q,
      (H.alphaNext_isCycleOn (H.alpha c)).2 (by simp) (by simp [q.property])⟩ (by simpa using hq)
  simpa [alphaPosition] using h

/-- The point `alphaNext c` comes first. -/
@[simp]
theorem alphaPosition_alphaNext :
    H.alphaPosition (c := c) ⟨H.alphaNext c, by simp⟩ = 0 := by
  have := H.pointFintype
  exact (H.alphaNext.cycleIterateEquiv_symm_eq_zero_iff (H.alphaNext c)
    (H.alphaNext.minimalPeriod_pos _) _).mpr rfl

/-- The point `c` comes last. -/
theorem alphaPosition_le_alphaPosition_self (q : {q // H.alpha q = H.alpha c}) :
    H.alphaPosition q ≤ H.alphaPosition ⟨c, rfl⟩ := by
  have := H.pointFintype
  have h := H.alphaNext.cycleIterateEquiv_symm_le_symm_apply_symm (H.alphaNext c)
    (H.alphaNext.minimalPeriod_pos _)
    ⟨q, (H.alphaNext_isCycleOn (H.alpha c)).2 (by simp) q.property⟩
  simpa [alphaPosition] using h

end HeegaardRegionSystem

end TauCeti
