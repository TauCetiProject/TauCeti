/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Defs
public import TauCeti.CategoryTheory.Profunctor.Center

/-!
# A non-flatness witness for profunctors

The identity profunctor on the one-object category of the additive natural numbers has distinct
endomorphisms, giving a concrete witness that the double category of profunctors is not flat.
-/

public section

namespace TauCeti.CategoryTheory.Profunctor

open _root_.CategoryTheory Opposite

/-- The globular endomorphisms of `Profunctor.id` on `SingleObj (Multiplicative ℕ)` do not form a
subsingleton. -/
theorem not_subsingleton_id_hom_singleObj_multiplicative_nat :
    ¬ Subsingleton (_root_.CategoryTheory.Profunctor.id (C := SingleObj (Multiplicative ℕ)) ⟶
      _root_.CategoryTheory.Profunctor.id) := by
  have : Nontrivial (Submonoid.center (Multiplicative ℕ)) := by
    refine ⟨⟨⟨Multiplicative.ofAdd 0, Submonoid.one_mem _⟩,
      ⟨Multiplicative.ofAdd 1, Submonoid.mem_center_iff.mpr fun g ↦ mul_comm g _⟩, ?_⟩⟩
    intro h
    have h' : (0 : ℕ) = 1 := congrArg (fun x : Submonoid.center (Multiplicative ℕ) ↦
      Multiplicative.toAdd (x : Multiplicative ℕ)) h
    omega
  exact not_subsingleton_id_hom_singleObj_of_nontrivial_center (Multiplicative ℕ)

end TauCeti.CategoryTheory.Profunctor
