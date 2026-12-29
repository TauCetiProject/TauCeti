/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Ring.BooleanRing.Free
import TauCeti.RingTheory.VonNeumannRegular.ProjectiveDimension

/-!
# Tests: upper bounds for the global dimension of Boolean rings

Every Boolean ring is von Neumann regular, so a Boolean ring of cardinality at most `ℵₙ` has
global dimension at most `n + 1` (`TauCeti.globalDimension_le_succ_of_mk_le_aleph`). The free
Boolean ring `𝔽₂[x_j : j ∈ J] ⧸ (x_j² - x_j)` on `|J| ≤ ℵₙ` generators has cardinality at most
`ℵₙ`. Pierce showed that on exactly `ℵₙ` generators its global dimension is exactly `n + 1`; this
file tests the upper bound, in particular that the free Boolean ring on `ℵ₂` generators has global
dimension at most `3`.

## References

* R. S. Pierce, *The global dimension of Boolean rings*, J. Algebra 7 (1967), 91–99, Corollary
  2.2, p. 92, and Corollary 5.2, p. 97.
-/

namespace TauCeti

universe u

open Cardinal

/-- *globalDimension_freeBooleanRing_le*: the free Boolean ring on at most `ℵₙ` generators has
global dimension at most `n + 1`, as it has cardinality at most `ℵₙ`. -/
example (J : Type u) {n : ℕ} (hJ : #J ≤ ℵ_ n) :
    globalDimension.{u} (FreeBooleanRing J) ≤ (n + 1 : ℕ) :=
  globalDimension_le_succ_of_mk_le_aleph
    (FreeBooleanRing.cardinalMk_le_max.trans (max_le hJ (aleph0_le_aleph _)))

/-- *globalDimension_freeBooleanRing_aleph_two_le*: the free Boolean ring on `ℵ₂` generators has
global dimension at most `3`. -/
example (J : Type u) (hJ : #J = ℵ_ 2) : globalDimension.{u} (FreeBooleanRing J) ≤ 3 :=
  globalDimension_le_succ_of_mk_le_aleph (n := 2)
    (FreeBooleanRing.cardinalMk_le_max.trans (max_le hJ.le (aleph0_le_aleph _)))

/-- *globalDimension_freeBooleanRing_nat_le*: the free Boolean ring on countably many generators is
hereditary: its global dimension is at most `1`, since countably generated ideals of a von Neumann
regular ring are projective. -/
example : globalDimension.{0} (FreeBooleanRing ℕ) ≤ 1 :=
  globalDimension_le_succ_of_mk_le_aleph (n := 0) (FreeBooleanRing.cardinalMk_le_max.trans
    (max_le (by simp) (aleph0_le_aleph _)))

end TauCeti
