/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum
public import TauCeti.RingTheory.Huber.Basic

import TauCeti.RingTheory.Huber.Normed

/-!
# Berkovich points on power-bounded elements

A point of the Berkovich spectrum of a seminormed ring `A` with a pseudouniformiser is at most one
on the power-bounded elements of `A`.

The pseudouniformiser is needed. In `ℤ` with its usual norm every element is power-bounded, since
the topology is discrete, and the usual absolute value is a point with the value `2` at `2`.

## Main results

* `TauCeti.Spectrum.apply_le_one_of_isPowerBounded`: the bound on power-bounded elements.
-/

public section

namespace TauCeti.Spectrum

/-- In a ring with a pseudouniformiser, every point of the Berkovich spectrum is at most one on the
power-bounded elements. -/
theorem apply_le_one_of_isPowerBounded {A : Type*} [SeminormedRing A] {ϖ a : A}
    (hϖ : Huber.IsPseudoUniformizer ϖ) (ha : Huber.IsPowerBounded a) (x : Spectrum A) :
    x a ≤ 1 := by
  obtain ⟨C, hC⟩ := hϖ.isBounded_iff_forall_norm_le.mp (Huber.isPowerBounded_iff.mp ha)
  exact x.apply_le_of_forall_norm_pow_le one_pos fun n ↦ by
    simpa only [one_pow, mul_one] using hC _ (Set.mem_range_self n)

end TauCeti.Spectrum
