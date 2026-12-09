/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.PositiveDegrees.Grading
public import TauCeti.Algebra.PositiveDegrees.Scale

/-!
# Scaling a positive degree function on a grading

Multiplying a positive degree function by a positive integer `c` preserves positivity of
gradings and replaces the order-`k` degree submodule by the order-`⌊k / c⌋` degree submodule.

Adapted from `Mei/Algebra/PositiveDegrees/Scale.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Claude.
-/

public section

namespace TauCeti

variable {N R M : Type*} [AddCommMonoid N] [Semiring R] [AddCommMonoid M] [Module R M]
  (d : PositiveDegrees N) (ℳ : N → Submodule R M) (c : ℕ) [NeZero c]

/-- Scaling the degree function preserves the vanishing pieces of a positive grading. -/
instance IsPositiveGrading.scale [IsPositiveGrading d ℳ] :
    IsPositiveGrading (d.scale c) ℳ where
  eq_bot n hn := IsPositiveGrading.eq_bot (d := d) n (by simpa only [d.scale_monoid c] using hn)

/-- The pieces of scaled degree greater than `k` are those of original degree greater
than `⌊k / c⌋`. -/
theorem PositiveDegrees.degreeSubmodule_scale (k : ℕ) :
    (d.scale c).degreeSubmodule ℳ k = d.degreeSubmodule ℳ (k / c) := by
  simp only [degreeSubmodule_def, iSup_subtype, d.lt_scale_degree_iff c]

end TauCeti
