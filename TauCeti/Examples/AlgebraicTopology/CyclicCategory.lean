/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Factorization
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Checks for Connes' cyclic category

Checks for `TauCeti.CyclicCategory`:

* the cyclic operator `τ_n` of `[n]` has order `n + 1`; for `n = 0` it is the identity;
* in the paracyclic category `τ_n` has infinite order;
* the constant simplicial object at `c`, with `t_n = id`, is the underlying simplicial object of
  the constant cyclic object at `c`;
* unique factorisation: `τ_n` is `τ_n ^ 1 ≫ 𝟙` in `Λ_∞`, `Λ([0], [0])` is trivial, and
  `|Λ([m], [n])| = (m + 1) |Δ([m], [n])|`.
-/

public section

open CategoryTheory Simplicial

namespace TauCeti.Examples.CyclicCategory

/-- The cyclic operator of `[n]` has order `n + 1`. -/
example (n : ℕ) : orderOf (End.of (TauCeti.CyclicCategory.τ n)) = n + 1 :=
  TauCeti.CyclicCategory.orderOf_τ n

/-- For `n = 0` the cyclic operator is the identity of `[0]`. -/
example : TauCeti.CyclicCategory.τ 0 = 𝟙 (TauCeti.CyclicCategory.mk 0) := by
  simpa using congrArg End.asHom (TauCeti.CyclicCategory.τ_pow_len_succ 0)

/-- For `n = 2`, `τ_2 ^ 2` is not the identity of `[2]`. -/
example : End.of (TauCeti.CyclicCategory.τ 2) ^ 2 ≠ 1 := by
  rw [Ne, TauCeti.CyclicCategory.τ_pow_eq_one_iff]
  decide

/-- In the paracyclic category the cyclic operator has infinite order. -/
example (n : ℕ) : ¬ IsOfFinOrder (End.of (TauCeti.ParacyclicCategory.τ n)) :=
  not_isOfFinOrder_of_injective_pow (TauCeti.ParacyclicCategory.τ_pow_injective n)

variable {C : Type*} [Category C] (c : C)

/-- The constant cyclic object at `c` restricts to the constant simplicial object at `c`. -/
example : (TauCeti.ConnesCyclicObject.toSimplicial C).obj ((Functor.const _).obj c) =
    (SimplicialObject.const C).obj c :=
  rfl

/-- In the constant cyclic object at `c`, the cyclic operator `t_n` is the identity. -/
example (n : ℕ) :
    ((Functor.const _).obj c : TauCeti.ConnesCyclicObject C).map
      (TauCeti.CyclicCategory.τ n).op = 𝟙 c :=
  rfl

/-- In `Λ_∞`, the factorisation of the cyclic operator `τ_n` is `τ_n ^ 1 ≫ 𝟙`. -/
example (n : ℕ) :
    TauCeti.ParacyclicCategory.homEquiv n n (TauCeti.ParacyclicCategory.τ n) = (1, 𝟙 ⦋n⦌) := by
  rw [← Equiv.eq_symm_apply, TauCeti.ParacyclicCategory.homEquiv_symm_apply,
    TauCeti.ParacyclicCategory.ofSimplex_id, Category.comp_id,
    TauCeti.ParacyclicCategory.τZPow_one]

/-- `Λ([0], [0])` is trivial: the only endomorphism of `[0]` is the identity. -/
example : Subsingleton (TauCeti.CyclicCategory.mk 0 ⟶ TauCeti.CyclicCategory.mk 0) := by
  have : Subsingleton (⦋0⦌ ⟶ ⦋0⦌) := ⟨fun φ ψ ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))⟩
  have : Subsingleton (ZMod (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  exact (TauCeti.CyclicCategory.homEquiv 0 0).subsingleton

/-- `Λ([m], [n])` has `m + 1` times as many morphisms as `Δ([m], [n])`. -/
example (m n : ℕ) : Nat.card (TauCeti.CyclicCategory.mk m ⟶ TauCeti.CyclicCategory.mk n) =
    (m + 1) * Nat.card (⦋m⦌ ⟶ ⦋n⦌) := by
  rw [Nat.card_congr (TauCeti.CyclicCategory.homEquiv m n), Nat.card_prod, Nat.card_zmod]

end TauCeti.Examples.CyclicCategory
