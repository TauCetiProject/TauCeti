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
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# `sl₂` triples in nonabelian reductive Lie algebras

Over an algebraically closed field of characteristic zero, a nonzero finite-dimensional Lie algebra
with nondegenerate Killing form contains an `sl₂` triple, because it has a root with respect to
each of its Cartan subalgebras. A reductive Lie algebra that is not abelian has a nonzero derived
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
  [FiniteDimensional K L]

/-- **A nonzero Lie algebra with nondegenerate Killing form contains an `sl₂` triple.** -/
theorem exists_isSl2Triple_of_isKilling [IsKilling K L] [Nontrivial L] :
    ∃ h e f : L, IsSl2Triple h e f := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel K L
  set H := LieSubalgebra.engel K x
  by_cases hroot : ∃ α : Weight K H L, α.IsNonZero
  · obtain ⟨α, hα⟩ := hroot
    obtain ⟨h, e, f, t, -⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
    exact ⟨h, e, f, t⟩
  · -- Without roots the Cartan subalgebra is zero, and it is its own normalizer.
    exfalso
    have hspan := IsKilling.span_weight_isNonZero_eq_top (K := K) (L := L) (H := H)
    have hempty : {α : Weight K H L | α.IsNonZero} = ∅ :=
      Set.eq_empty_of_forall_notMem fun α hα ↦ hroot ⟨α, hα⟩
    rw [hempty, Set.image_empty, Submodule.span_empty] at hspan
    have hdual : Subsingleton (Module.Dual K H) :=
      (Submodule.subsingleton_iff K).mp (subsingleton_of_bot_eq_top hspan)
    have hH : Subsingleton H := (Module.subsingleton_dual_iff K).mp hdual
    refine not_subsingleton L ⟨fun y z ↦ ?_⟩
    have hmem (y : L) : y ∈ H := by
      rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H),
        LieSubalgebra.mem_normalizer_iff]
      intro z hz
      obtain rfl : z = 0 := congrArg Subtype.val (Subsingleton.elim (⟨z, hz⟩ : H) 0)
      simp
    exact congrArg Subtype.val (Subsingleton.elim (⟨y, hmem y⟩ : H) ⟨z, hmem z⟩)

/-- **A reductive Lie algebra that is not abelian contains an `sl₂` triple**, which lies in its
derived ideal. -/
theorem exists_isSl2Triple_of_hasCentralRadical [HasCentralRadical K L] (hL : ¬ IsLieAbelian L) :
    ∃ h e f : L, IsSl2Triple h e f := by
  have : Nontrivial (derivedSeries K L 1) := by
    rw [LieSubmodule.nontrivial_iff_ne_bot]
    intro hbot
    exact hL ((lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv).mp
      ((abelian_iff_derived_one_eq_bot (⊤ : LieIdeal K L)).mpr hbot))
  obtain ⟨h, e, f, t⟩ := exists_isSl2Triple_of_isKilling K (derivedSeries K L 1)
  exact ⟨h, e, f, t.map (derivedSeries K L 1).incl fun h0 ↦ t.h_ne_zero (Subtype.ext h0)⟩

end TauCeti
