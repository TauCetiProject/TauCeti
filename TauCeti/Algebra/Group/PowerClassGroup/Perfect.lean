/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Group.PowerClassGroup.Basic

/-!
# `p`-th power classes of units of a perfect ring

In a perfect ring `R` of exponential characteristic `p` the Frobenius map `x ↦ x ^ p` is
bijective, so every unit of `R` is a `p`-th power and the power-class group `Rˣ ⧸ (Rˣ)ᵖ` is trivial
(`TauCeti.subsingleton_powerClassQuotient_units_of_perfectRing`). Examples are finite fields such
as `𝔽_p`, and more generally perfect fields of characteristic `p`.
-/

public section

namespace TauCeti

/-- In a perfect ring of exponential characteristic `p`, every unit is a `p`-th power: it is the
Frobenius image of its inverse Frobenius image. -/
instance subsingleton_powerClassQuotient_units_of_perfectRing (R : Type*) [CommSemiring R]
    (p : ℕ) [ExpChar R p] [PerfectRing R p] : Subsingleton (powerClassQuotient Rˣ p) := by
  refine subsingleton_of_forall_eq 1 fun a ↦ ?_
  obtain ⟨u, rfl⟩ := powerClassHom_surjective Rˣ p a
  exact (Units.powerClassHom_eq_one_iff_exists_pow u).2
    ⟨(frobeniusEquiv R p).symm u, frobenius_apply_frobeniusEquiv_symm R p u⟩

end TauCeti
