/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
import TauCeti.RepresentationTheory.Character.Basic

/-!
# Vanishing of finite coset sums of characters

For an actual character in characteristic zero, a vanishing sum over a finite group acting
through a homomorphism implies vanishing on all translates of that sum. The reason is that
the sum at the identity detects the dimension of the invariant subspace.
-/

public section

namespace Representation

variable {k G H V : Type*} [Field k] [CharZero k] [Group G] [Fintype G] [Monoid H]
  [AddCommGroup V] [Module k V]

/-- If the sum of an actual character along a homomorphism from a finite group vanishes,
it also vanishes after right translation by an arbitrary element of the ambient group.
The homomorphism need not be injective. -/
theorem sum_character_comp_mul_eq_zero (ρ : Representation k H V) (f : G →* H)
    (h : ∑ u : G, ρ.character (f u) = 0) (t : H) :
    ∑ u : G, ρ.character (f u * t) = 0 := by
  by_cases hV : FiniteDimensional k V
  swap
  · simp [ρ.character_eq_zero_of_not_finite hV]
  let σ : Representation k G V := ρ.comp f
  let : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hd := σ.card_inv_mul_sum_char_eq_finrank
  simp only [σ, character_comp, Function.comp_apply, h, mul_zero] at hd
  have hbot : σ.invariants = ⊥ := Submodule.finrank_eq_zero.mp
    (Nat.cast_eq_zero.mp hd.symm)
  have hn : σ.norm = 0 := by
    ext v
    have hv : σ.norm v ∈ σ.invariants := fun u ↦ σ.self_norm_apply u v
    simpa [hbot] using hv
  calc
    ∑ u : G, ρ.character (f u * t) = LinearMap.trace k V (σ.norm * ρ t) := by
      simp only [Representation.norm, Finset.sum_mul, map_sum, character, map_mul,
        σ, MonoidHom.comp_apply]
    _ = 0 := by simp [hn]

end Representation
