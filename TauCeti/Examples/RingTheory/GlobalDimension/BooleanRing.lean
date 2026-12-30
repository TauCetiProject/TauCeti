/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Ring.BooleanRing.Free
import TauCeti.RingTheory.BooleanRing.GlobalDimension
import TauCeti.RingTheory.VonNeumannRegular.ProjectiveDimension

/-!
# Tests: the global dimension of free Boolean rings

Every Boolean ring is von Neumann regular, so a Boolean ring of cardinality at most `ℵₙ` has
global dimension at most `n + 1` (`TauCeti.globalDimension_le_succ_of_mk_le_aleph`). The free
Boolean ring `𝔽₂[x_j : j ∈ J] ⧸ (x_j² - x_j)` on `|J| = ℵₙ` generators has cardinality `ℵₙ`, and
by Pierce's Theorem 5.1 and Corollary 5.2 its global dimension is exactly `n + 1`
(`TauCeti.FreeBooleanRing.globalDimension_eq_succ`); on `ℵ₂` generators it is `3`, and when
`ℵₙ ≤ #J` for every `n : ℕ` it is `⊤` (`TauCeti.FreeBooleanRing.globalDimension_eq_top`).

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

/-- *globalDimension_freeBooleanRing_eq*: the free Boolean ring on `ℵₙ` generators has global
dimension `n + 1`. -/
example (J : Type u) {n : ℕ} (hJ : #J = ℵ_ n) :
    globalDimension.{u} (FreeBooleanRing J) = (n + 1 : ℕ) :=
  FreeBooleanRing.globalDimension_eq_succ.{u, u} hJ

/-- *globalDimension_freeBooleanRing_aleph_two*: the free Boolean ring on `ℵ₂` generators has
global dimension `3`. -/
example (J : Type u) (hJ : #J = ℵ_ 2) : globalDimension.{u} (FreeBooleanRing J) = 3 :=
  FreeBooleanRing.globalDimension_eq_succ.{u, u} (n := 2) hJ

/-- *globalDimension_freeBooleanRing_nat*: the free Boolean ring on countably many generators is
hereditary and not semisimple: its global dimension is `1`. -/
example : globalDimension.{0} (FreeBooleanRing ℕ) = 1 :=
  FreeBooleanRing.globalDimension_eq_succ (n := 0) (by simp)

/-- *globalDimension_freeBooleanRing_eq_top*: a free Boolean ring on at least `ℵ_ ω₀` generators
has infinite global dimension. -/
example (J : Type u) (hJ : ℵ_ Ordinal.omega0 ≤ #J) :
    globalDimension.{u} (FreeBooleanRing J) = ⊤ :=
  FreeBooleanRing.globalDimension_eq_top.{u, u} fun n ↦
    (aleph_le_aleph.2 (Ordinal.natCast_lt_omega0 n).le).trans hJ

end TauCeti
