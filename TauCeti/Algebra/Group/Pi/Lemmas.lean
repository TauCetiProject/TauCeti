/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.Logic.Function.Extend

/-!
# Post-composition with a monoid homomorphism, one-point families and restriction

`MonoidHom.compLeft f I` applies `f : α →* β` coordinatewise to a family `I → α`. It sends the
one-point family `Pi.mulSingle i a` to the one-point family `Pi.mulSingle i (f a)`, since `f` sends
`1` to `1`; more generally, `f ∘ Pi.mulSingle i a = Pi.mulSingle i (f a)` holds for any
`1`-preserving map `f` (`TauCeti.map_comp_mulSingle`, `TauCeti.map_comp_single`).

Restriction `g ↦ fun i ↦ g (f i)` of a product of monoids along an injective map `f`, the monoid
homomorphism `MonoidHom.pi fun i ↦ Pi.evalMonoidHom G (f i)`, is surjective: extend by `1` off the
range of `f`.

## Main results

* `TauCeti.map_comp_mulSingle`, `TauCeti.map_comp_single`: composing a `1`- or `0`-preserving map
  with a one-point family gives the mapped one-point family.
* `TauCeti.single_ne_neg_single`: if `x ≠ -x`, then `Pi.single a x ≠ -Pi.single b x`.
* `TauCeti.neg_single_left_injective`: if `x ≠ 0`, then `a ↦ -Pi.single a x` is injective.
* `MonoidHom.compLeft_mulSingle`, `AddMonoidHom.compLeft_single`: post-composition maps
  one-point families to one-point families.
* `MonoidHom.pi_evalMonoidHom_surjective_of_injective`,
  `AddMonoidHom.pi_evalAddMonoidHom_surjective_of_injective`: restriction of a product of monoids
  along an injective map is surjective.
* `Function.extend_const_eq_mulSingle`, `Function.extend_const_eq_single`: extending a constant
  family from a unique index type yields `Pi.mulSingle` / `Pi.single`.
-/

public section

namespace TauCeti

/-- A map preserving `1` applied coordinatewise to `Pi.mulSingle i a` gives
`Pi.mulSingle i (f a)`. -/
@[to_additive (attr := simp) /-- A map preserving `0` applied coordinatewise to `Pi.single i a`
gives `Pi.single i (f a)`. -/]
theorem map_comp_mulSingle {F α β I : Type*} [One α] [One β] [DecidableEq I] [FunLike F α β]
    [OneHomClass F α β] (f : F) (i : I) (a : α) :
    f ∘ Pi.mulSingle i a = Pi.mulSingle i (f a) :=
  (Pi.mulSingle_op (fun _ ↦ f) (fun _ ↦ map_one f) i a).symm

/-- If `x ≠ -x`, no one-point family `Pi.single a x` is the negative of another, `-Pi.single b x`:
over `ℤ`, the coordinate vectors `eₐ` and `-e_b` are distinct. -/
theorem single_ne_neg_single {ι M : Type*} [DecidableEq ι] [NegZeroClass M] {x : M}
    (hx : x ≠ -x) (a b : ι) : (Pi.single a x : ι → M) ≠ -Pi.single b x := by
  intro h
  have := congr_fun h a
  rcases eq_or_ne a b with rfl | hab
  · exact hx (by simpa using this)
  · rw [Pi.neg_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab, neg_zero] at this
    exact hx (by rw [this, neg_zero])

/-- If `x ≠ 0`, the negated one-point families `a ↦ -Pi.single a x` are pairwise distinct. -/
theorem neg_single_left_injective {ι M : Type*} [DecidableEq ι] [AddGroup M] {x : M}
    (hx : x ≠ 0) : Function.Injective (fun a ↦ -Pi.single a x : ι → ι → M) :=
  neg_injective.comp (Pi.single_left_injective hx)

end TauCeti

namespace MonoidHom

variable {α β I : Type*} [MulOneClass α] [MulOneClass β] [DecidableEq I]

/-- Post-composition with `f` sends the one-point family `Pi.mulSingle i a` to
`Pi.mulSingle i (f a)`. -/
@[to_additive (attr := simp) /-- Post-composition with `f` sends the one-point family
`Pi.single i a` to `Pi.single i (f a)`. -/]
theorem compLeft_mulSingle (f : α →* β) (i : I) (a : α) :
    f.compLeft I (Pi.mulSingle i a) = Pi.mulSingle i (f a) :=
  TauCeti.map_comp_mulSingle f i a

/-- Restriction `g ↦ fun i ↦ g (f i)` of a product of monoids along an injective map `f` is
surjective: extend by `1` off the range of `f`. -/
@[to_additive /-- Restriction `g ↦ fun i ↦ g (f i)` of a product of additive monoids along an
injective map `f` is surjective: extend by `0` off the range of `f`. -/]
theorem pi_evalMonoidHom_surjective_of_injective {σ τ : Type*} {G : τ → Type*}
    [∀ j, MulOneClass (G j)] {f : σ → τ} (hf : Function.Injective f) :
    Function.Surjective (MonoidHom.pi fun i ↦ Pi.evalMonoidHom G (f i)) :=
  hf.surjective_pi_comp_right 1

end MonoidHom

/-- Extending a constant family on a unique index type `κ` along `f : κ → ι` with fallback `1`
produces `Pi.mulSingle (f default) x`. -/
@[to_additive /-- Extending a constant family on a unique index type `κ` along `f : κ → ι` with
fallback `0` produces `Pi.single (f default) x`. -/]
theorem Function.extend_const_eq_mulSingle {κ ι α : Type*} [Unique κ] [DecidableEq ι]
    [One α] (f : κ → ι) (x : α) :
    Function.extend f (fun _ ↦ x) 1 = Pi.mulSingle (f default) x := by
  rw [← Subsingleton.pi_mulSingle_eq default x,
    (Function.injective_of_subsingleton f).extend_mulSingle]

/-- Prepending a coordinate is a multiplicative equivalence for dependent tuples. -/
@[to_additive /-- Prepending a coordinate is an additive equivalence for dependent tuples. -/]
def Fin.consMulEquiv {n : ℕ} (G : Fin (n + 1) → Type*) [∀ i, Mul (G i)] :
    G 0 × (∀ i : Fin n, G i.succ) ≃* (∀ i, G i) where
  toEquiv := Fin.consEquiv G
  map_mul' _ _ := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- Evaluation of the multiplicative tuple equivalence prepends the first entry to the tail. -/
@[to_additive (attr := simp) /-- Evaluation of the additive tuple equivalence prepends its head. -/]
theorem Fin.consMulEquiv_apply {n : ℕ} (G : Fin (n + 1) → Type*) [∀ i, Mul (G i)]
    (v : G 0 × (∀ i : Fin n, G i.succ)) : Fin.consMulEquiv G v = Fin.cons v.1 v.2 := by
  rfl
