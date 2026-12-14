/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Points of the hyperbola `x y = r` over a finite field

Over a finite field `F` with `q` elements, the equation `x y = r` has `q - 1` solutions when
`r ≠ 0`, one for each nonzero `x`, and `2 q - 1` solutions when `r = 0`, the union of the two
coordinate axes. Both cases are recorded together as `q - 1 + (if r = 0 then q else 0)`
(`TauCeti.FiniteField.ncard_setOf_fst_mul_snd_eq`), the form in which the count is summed over a
family of right-hand sides. For instance, a `2 × 2` matrix of determinant one and trace `t` with
diagonal `(a, t - a)` has off-diagonal entries `b, c` with `b c = a (t - a) - 1`, so summing over
`a` counts the elements of `SL₂(𝔽_q)` of a given trace.

The count only needs multiplication, zero and inverses of nonzero elements. In particular,
it holds for groups with zero without any commutativity assumption.
-/

public section

namespace TauCeti.FiniteField

variable {F : Type*} [GroupWithZero F]

/-- **Points of the hyperbola `x y = r` in a finite group with zero `F`.** There are
`q - 1` solutions when `r ≠ 0` and `2 q - 1` when `r = 0`, where `q = Nat.card F`. For infinite
`F` both sides vanish. -/
theorem ncard_setOf_fst_mul_snd_eq (r : F) [Decidable (r = 0)] :
    {p : F × F | p.1 * p.2 = r}.ncard = Nat.card F - 1 + if r = 0 then Nat.card F else 0 := by
  classical
  rcases finite_or_infinite F with hF | hF
  · have := Fintype.ofFinite F
    -- Count fibrewise over the first coordinate: the fibre over `x ≠ 0` is the single point
    -- `x⁻¹ r`, and the fibre over `0` is everything or nothing according as `r = 0`.
    have hfib (x : F) : Nat.card {y // x * y = r} =
        if x = 0 then (if r = 0 then Nat.card F else 0) else 1 := by
      split_ifs with hx hr
      · subst hx hr
        simp
      · subst hx
        simp [Ne.symm hr]
      · exact Nat.card_eq_one_iff_exists.2 ⟨⟨x⁻¹ * r, mul_inv_cancel_left₀ hx r⟩,
          fun y ↦ Subtype.ext ((eq_inv_mul_iff_mul_eq₀ hx).2 y.property)⟩
    rw [← Nat.card_coe_set_eq, Set.coe_ofPred,
      Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun x y ↦ x * y = r), Nat.card_sigma]
    simp_rw [hfib]
    rw [Fintype.sum_eq_add_sum_compl 0]
    simp [Finset.sum_ite_of_false, Finset.card_compl, Nat.card_eq_fintype_card, add_comm]
  -- For infinite `F`, `x ↦ (x, x⁻¹ r)` embeds the nonzero elements in the hyperbola.
  have : Infinite ({0}ᶜ : Set F) := (Set.finite_singleton (0 : F)).infinite_compl.to_subtype
  rw [Set.Infinite.ncard (Set.infinite_of_injective_forall_mem
    (f := fun x : ({0}ᶜ : Set F) ↦ ((x : F), (x : F)⁻¹ * r))
    (fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h))
    fun x ↦ mul_inv_cancel_left₀ (Set.mem_compl_singleton_iff.1 x.property) r),
    Nat.card_eq_zero_of_infinite]
  simp

end TauCeti.FiniteField
