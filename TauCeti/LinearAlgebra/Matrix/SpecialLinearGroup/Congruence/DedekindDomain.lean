/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Kernel
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Index
import TauCeti.RingTheory.MennickeSymbol.RelativeK1.FiniteRank

/-!
# The congruence kernel of `SLₙ` over a Dedekind domain, `n ≥ 3`

Let `A` be an infinite Dedekind domain with finite quotients, such as a ring of `S`-integers of a
global field, and let `n ≥ 3`. This file shows that the congruence kernel of `SLₙ(A)` lies in the
center of the profinite completion. For `n = 2` this fails, for instance over `ℤ`.

A finite-index subgroup of `SLₙ(A)` contains the relative elementary subgroup `Eₙ(A, I)` of some
nonzero ideal `I`, and `Eₙ(A, I) = ⁅SLₙ(A), SLₙ(A, I)⁆`. So the principal congruence subgroup of
level `I` is central modulo every finite-index normal subgroup that contains `Eₙ(A, I)`, and an
element of the congruence kernel has its coordinates in the images of these subgroups.

An infinite ring is needed: if `A` is a finite field, then the profinite completion of `SLₙ(A)` is
`SLₙ(A)` itself, and the only nonzero level is `A`, so the congruence kernel is the whole group.

## Main results

* `TauCeti.SpecialLinearGroup.congruenceKernel_le_center`: the congruence kernel is central.

## References

* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137, Corollary 4.3 and §14.
-/

public section

namespace TauCeti.SpecialLinearGroup

/-- **The congruence kernel is central.** For an infinite Dedekind domain `A` with finite quotients
and `n ≥ 3`, the congruence kernel of `SLₙ(A)` lies in the center of the profinite completion. -/
theorem congruenceKernel_le_center {A : Type*} [CommRing A] [IsDedekindDomain A] [Infinite A]
    [Ring.HasFiniteQuotients A] {n : ℕ} (hn : 3 ≤ n) :
    congruenceKernel (Fin n) A ≤ Subgroup.center _ := by
  refine congruenceKernel_le_center_of_forall_exists_commutator_le fun N _ _ ↦ ?_
  simp only [commutator_top_ker_map_quotientMk_eq_comap_toGL_relativeElementarySubgroupGL hn]
  exact N.exists_ne_bot_comap_toGL_relativeElementarySubgroupGL_le (by simpa using hn)

end TauCeti.SpecialLinearGroup
