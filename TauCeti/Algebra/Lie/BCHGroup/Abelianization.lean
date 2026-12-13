/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BCHGroup

/-!
# BCH products modulo brackets

The logarithm of a product in a BCH subgroup agrees with the sum of the factor
logarithms modulo any submodule containing the brackets of its Lie subalgebra.

Adapted from `Mei/Algebra/Lie/BCH/Subgroup.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979`
(Apache 2.0, original copyright 2026 Mei contributors).
-/

public section

open TauCeti TauCeti.BCHGroup

namespace LieSubalgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing.IsNilpotent L]
  (K : LieSubalgebra ℚ L) (J : Submodule ℚ L)

/-- The difference between BCH and addition lies in any submodule containing the brackets
of the Lie subalgebra. -/
theorem bch_sub_add_mem (hJ : ∀ x ∈ K, ∀ y ∈ K, ⁅x, y⁆ ∈ J)
    {x y : L} (hx : x ∈ K) (hy : y ∈ K) : TauCeti.bch x y - (x + y) ∈ J := by
  let I : LieIdeal ℚ K :=
    { carrier := {z | (z : L) ∈ J}
      add_mem' := J.add_mem
      zero_mem' := J.zero_mem
      smul_mem' := fun c _ hz => J.smul_mem c hz
      lie_mem := fun {a b} _ => hJ a a.property b b.property }
  let x' : K := ⟨x, hx⟩
  let y' : K := ⟨y, hy⟩
  have : LieRing.IsNilpotent K :=
    Function.Injective.lieAlgebra_isNilpotent (f := K.incl) Subtype.val_injective
  have hzero : ⁅I.mkQ x', I.mkQ y'⁆ = 0 := by
    rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
    exact hJ x hx y hy
  have hmem : TauCeti.bch x' y' - (x' + y') ∈ I := by
    rw [← LieIdeal.mkQ_eq_zero, map_sub, LieHom.map_bch,
      TauCeti.bch_eq_add_of_lie_eq_zero hzero, map_add, sub_self]
  -- The carrier of I consists of the elements of K whose images under K.incl lie in J.
  have hcoe : K.incl (TauCeti.bch x' y' - (x' + y')) ∈ J := hmem
  simpa only [map_sub, LieHom.map_bch, map_add, LieSubalgebra.coe_incl] using hcoe

/-- Modulo a submodule containing the brackets of the Lie subalgebra, the logarithm of a
product in its BCH subgroup is the sum of the factor logarithms. -/
theorem log_list_prod_sub_sum_mem (hJ : ∀ x ∈ K, ∀ y ∈ K, ⁅x, y⁆ ∈ J)
    {l : List (BCHGroup L)} (hl : ∀ g ∈ l, g ∈ K.bchSubgroup) :
    log l.prod - (l.map log).sum ∈ J := by
  induction l with
  | nil => simp
  | cons g l ih =>
    have hg : log g ∈ K := mem_bchSubgroup.mp (hl g List.mem_cons_self)
    have hl' : ∀ g ∈ l, g ∈ K.bchSubgroup := fun g hg => hl g (List.mem_cons_of_mem _ hg)
    have hprod : log l.prod ∈ K := mem_bchSubgroup.mp (K.bchSubgroup.list_prod_mem hl')
    have h := J.add_mem (K.bch_sub_add_mem J hJ hg hprod) (ih hl')
    rw [List.prod_cons, List.map_cons, List.sum_cons, log_mul]
    convert h using 1
    abel

end LieSubalgebra
