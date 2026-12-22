/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Weights.Killing
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.Weights.Killing

/-!
# `sl₂` triples in nonabelian reductive Lie algebras

Over an algebraically closed field of characteristic zero, a nonzero Lie algebra with nondegenerate
Killing form contains an `sl₂` triple, because it has a root with respect to each of its Cartan
subalgebras. A finite-dimensional reductive Lie algebra that is not abelian has a nonzero derived
ideal, whose Killing form is nondegenerate, so it contains an `sl₂` triple as well.

## Main results

* `TauCeti.exists_isSl2Triple_of_isKilling`: `sl₂` triples in Lie algebras with nondegenerate
  Killing form.
* `TauCeti.exists_isSl2Triple_of_hasCentralRadical`: `sl₂` triples in nonabelian reductive Lie
  algebras.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §8.
-/

public section

open LieAlgebra LieModule

namespace TauCeti

variable (K L : Type*) [Field K] [IsAlgClosed K] [CharZero K] [LieRing L] [LieAlgebra K L]

/-- **A nonzero Lie algebra with nondegenerate Killing form contains an `sl₂` triple.** Such a Lie
algebra is automatically finite-dimensional. -/
theorem exists_isSl2Triple_of_isKilling [IsKilling K L] [Nontrivial L] :
    ∃ h e f : L, IsSl2Triple h e f := by
  have := finite_of_isKilling (R := K) (L := L)
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K L
  obtain hempty | ⟨⟨α, hα⟩⟩ := isEmpty_or_nonempty (LieSubalgebra.engel K x).root
  · exact absurd (subsingleton_of_isEmpty_root (H := LieSubalgebra.engel K x))
      (not_subsingleton L)
  · obtain ⟨h, e, f, t, -⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero
      (by simpa [LieSubalgebra.root] using hα)
    exact ⟨h, e, f, t⟩

/-- **A reductive Lie algebra that is not abelian contains an `sl₂` triple**, which lies in its
derived ideal. -/
theorem exists_isSl2Triple_of_hasCentralRadical [FiniteDimensional K L] [HasCentralRadical K L]
    (hL : ¬ IsLieAbelian L) :
    ∃ h e f : L, IsSl2Triple h e f := by
  have : Nontrivial (derivedSeries K L 1) := by
    rw [LieSubmodule.nontrivial_iff_ne_bot]
    intro hbot
    exact hL ((lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv).mp
      ((abelian_iff_derived_one_eq_bot (⊤ : LieIdeal K L)).mpr hbot))
  obtain ⟨h, e, f, t⟩ := exists_isSl2Triple_of_isKilling K (derivedSeries K L 1)
  exact ⟨h, e, f, t.map (derivedSeries K L 1).incl fun h0 ↦ t.h_ne_zero (Subtype.ext h0)⟩

end TauCeti
