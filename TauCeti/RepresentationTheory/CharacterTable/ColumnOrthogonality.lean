/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.Algebra.Group.Conj

/-!
# Column orthogonality as a count of conjugators

For a finite group `G` and an algebraically closed field `k` in which `|G|` is invertible, the
second orthogonality relation says that `∑ χ, χ g * χ h⁻¹` is `|G| / |C|` when `g` and `h` lie in
the same conjugacy class `C`, and `0` otherwise
(`TauCeti.ClassFunction.sum_char_mul_char_inv`). Either way this is the number of `x` in `G` with
`x * g * x⁻¹ = h` (`IsConj.natCard_conj_mul_natCard_carrier`): a form without case distinction,
which can be summed over `g` and `h`.

## Main results

* `TauCeti.ClassFunction.sum_char_mul_char_inv_eq_natCard`: column orthogonality as a count of
  conjugators.
-/

public section

namespace TauCeti

universe u v w

namespace ClassFunction

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G] [IsAlgClosed k]
  [Invertible (Nat.card G : k)] {ι : Type*} [Fintype ι] {V : ι → Type w}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
  (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
  (hcard : Nat.card ι = Nat.card (ConjClasses G))

include hind hcard

/-- **Column orthogonality as a count of conjugators.** The columns of the character table at `g`
and at `h` pair to the number of elements `x` with `x * g * x⁻¹ = h`. -/
theorem sum_char_mul_char_inv_eq_natCard (g h : G) :
    ∑ i, (ρ i).character g * (ρ i).character h⁻¹ = Nat.card {x : G // x * g * x⁻¹ = h} := by
  classical
  rw [sum_char_mul_char_inv ρ hind hcard]
  split_ifs with hgh
  · have hc := hgh.natCard_conj_mul_natCard_carrier
    have hne : (Nat.card (ConjClasses.mk g).carrier : k) ≠ 0 := fun h0 ↦
      Invertible.ne_zero (Nat.card G : k) (by rw [← hc, Nat.cast_mul, h0, mul_zero])
    rw [div_eq_iff hne, ← Nat.cast_mul, hc]
  · have : IsEmpty {x : G // x * g * x⁻¹ = h} := ⟨fun x ↦ hgh (isConj_iff.2 ⟨x, x.property⟩)⟩
    simp

end ClassFunction

end TauCeti
