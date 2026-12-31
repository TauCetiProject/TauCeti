/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.GroupTheory.ClassEquation

/-!
# Column orthogonality as a count of conjugators

For a finite group `G` and an algebraically closed field `k` in which `|G|` is invertible, the
second orthogonality relation says that `∑ χ, χ g * χ h⁻¹` is `|G| / |C|` when `g` and `h` lie in
the same conjugacy class `C`, and `0` otherwise
(`TauCeti.ClassFunction.sum_char_mul_char_inv`). Either way this is the number of `x` in `G` with
`x * g * x⁻¹ = h`: a form without case distinction, which can be summed over `g` and `h`.

## Main results

* `TauCeti.natCard_conj_eq_mul_natCard_carrier`: the number of elements conjugating `g` to a given
  conjugate, times the size of the class of `g`, is `|G|`.
* `TauCeti.ClassFunction.sum_char_mul_char_inv_eq_natCard`: column orthogonality as a count of
  conjugators.
-/

public section

namespace TauCeti

universe u v w

/-- **Counting conjugators**: if `g` and `h` are conjugate, the elements `x` with `x * g * x⁻¹ = h`
form a coset of the centralizer of `g`, so their number times the size of the conjugacy class of `g`
is the order of the group. -/
theorem natCard_conj_eq_mul_natCard_carrier {G : Type*} [Group G] {g h : G} (hgh : IsConj g h) :
    Nat.card {x : G // x * g * x⁻¹ = h} * Nat.card (ConjClasses.mk g).carrier = Nat.card G := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 hgh
  let e : {x : G // x * g * x⁻¹ = c * g * c⁻¹} ≃ Subgroup.centralizer {g} :=
    (Equiv.mulLeft c⁻¹).subtypeEquiv fun x ↦ by
      rw [Equiv.coe_mulLeft, Subgroup.mem_centralizer_singleton_iff]
      constructor <;> intro hx
      · have := congrArg (fun y ↦ c⁻¹ * y * x) hx
        simpa [mul_assoc, commute_iff_eq, eq_comm] using this
      · have := congrArg (fun y ↦ c * y * x⁻¹) hx
        simpa [mul_assoc] using this
  rw [Nat.card_congr e, Nat.card_coe_set_eq, ConjClasses.ncard_carrier_mk,
    Subgroup.card_mul_index]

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
  · have hc := natCard_conj_eq_mul_natCard_carrier hgh
    have hne : (Nat.card (ConjClasses.mk g).carrier : k) ≠ 0 := fun h0 ↦
      Invertible.ne_zero (Nat.card G : k) (by rw [← hc, Nat.cast_mul, h0, mul_zero])
    rw [div_eq_iff hne, ← Nat.cast_mul, hc]
  · have : IsEmpty {x : G // x * g * x⁻¹ = h} := ⟨fun x ↦ hgh (isConj_iff.2 ⟨x, x.property⟩)⟩
    simp

end ClassFunction

end TauCeti
