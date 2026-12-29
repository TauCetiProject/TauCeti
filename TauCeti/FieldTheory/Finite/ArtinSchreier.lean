/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Galois.Hilbert90
import TauCeti.GroupTheory.Coset.Fiber

/-!
# Fibers of the relative Artin–Schreier map

For finite fields `E/F`, the map `y ↦ y ^ #F - y` has kernel `F` and image the
trace-zero subspace (`TauCeti.FiniteField.exists_pow_card_sub_eq_iff_trace_eq_zero`).
A nontrivial additive character of `F` detects the size of each fiber, and the number of
solutions of `y ^ #F - y = g(x)` is `#F` times the number of `x` with `Tr_{E/F}(g(x)) = 0`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Theorem 2.25 (additive Hilbert 90).
-/

public section

namespace TauCeti

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

/-- The fiber of the relative Artin–Schreier map has `#F` elements exactly at trace zero. -/
theorem FiniteField.natCard_pow_card_sub_eq (c : E) [Decidable (Algebra.trace F E c = 0)] :
    Nat.card {y : E // y ^ Fintype.card F - y = c} =
      if Algebra.trace F E c = 0 then Fintype.card F else 0 := by
  classical
  let g := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic F E
  let f : E →+ E := g.toLinearMap.toAddMonoidHom - AddMonoidHom.id E
  have hf (y : E) : f y = y ^ Fintype.card F - y := by
    simp only [f, sub_apply, AddMonoidHom.id_apply, LinearMap.toAddMonoidHom_coe,
      AlgEquiv.toLinearMap_apply, g, _root_.FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  have hmem : c ∈ Set.range f ↔ Algebra.trace F E c = 0 := by
    apply exists_apply_sub_eq_iff_trace_eq_zero (g := g)
    intro σ
    obtain ⟨n, rfl⟩ := (_root_.FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 σ
    exact Subgroup.npow_mem_zpowers g n.val
  have hker (x : E) : x ∈ f.ker ↔ x ∈ Set.range (algebraMap F E) := by
    rw [AddMonoidHom.mem_ker, hf, sub_eq_zero,
      FiniteField.pow_card_eq_self_iff_mem_range_algebraMap]
  have e := (Equiv.subtypeEquivRight hker).trans
    (Equiv.ofInjective (algebraMap F E) (algebraMap F E).injective).symm
  simp_rw [← hf]
  rw [f.natCard_fiber_eq_ite, Nat.card_congr e, Nat.card_eq_fintype_card]
  rw [if_congr hmem rfl rfl]

/-- The relative Artin–Schreier equation over a finite field is solvable exactly at trace zero. -/
theorem FiniteField.exists_pow_card_sub_eq_iff_trace_eq_zero (c : E) :
    (∃ y, y ^ Fintype.card F - y = c) ↔ Algebra.trace F E c = 0 := by
  classical
  rw [← nonempty_subtype, ← Finite.card_pos_iff, FiniteField.natCard_pow_card_sub_eq]
  split <;> simp [*, Fintype.card_pos]

/-- Additive characters detect the relative Artin–Schreier fibers. -/
theorem FiniteField.natCard_pow_card_sub_eq_sum_addChar {R : Type*} [CommRing R] [IsDomain R]
    {ψ : AddChar F R} (hψ : ψ ≠ 1) (c : E) :
    (Nat.card {y : E // y ^ Fintype.card F - y = c} : R) =
      ∑ t : F, ψ (t * Algebra.trace F E c) := by
  classical
  rw [FiniteField.natCard_pow_card_sub_eq, AddChar.sum_mulShift _ (.of_ne_one hψ)]

omit [Finite E] in
open Finset in
/-- The number of pairs `(x, y)` with `y ^ #F - y = g(x)` is `#F` times the number of `x` with
`Tr_{E/F}(g(x)) = 0`, for any function `g` into a finite extension `E` of `F`. -/
theorem FiniteField.card_filter_pow_sub_eq_mul_card_filter_trace [Fintype E] [DecidableEq E]
    [DecidableEq F] {α : Type*} [Fintype α] (g : α → E) :
    #{z : α × E | z.2 ^ Fintype.card F - z.2 = g z.1} =
      Fintype.card F * #{x | Algebra.trace F E (g x) = 0} := by
  rw [card_filter, Fintype.sum_prod_type, card_filter, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  have h := natCard_pow_card_sub_eq (F := F) (g x)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  rw [← card_filter, h]
  split_ifs <;> simp

end TauCeti
