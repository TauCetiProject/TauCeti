/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.IsApply
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.AddChar

/-!
# Automorphisms as permutations, inner automorphisms, and powers of endomorphism families

The permutation underlying an automorphism, `MulAut.toPerm`, acts as the automorphism does, and
it determines the automorphism by `MulEquiv.toEquiv_injective`. This moves `orderOf` and cycle
arguments from automorphisms to permutations.

For groups, conjugating the inner automorphism `MulAut.conj g` by an automorphism `φ` gives
`MulAut.conj (φ g)`, and transport of automorphisms along an isomorphism, `MulAut.congr`, is
functorial and carries `MulAut.conj g` to `MulAut.conj (e g)`.

A permutation representation `ρ : Γ →* Equiv.Perm α` restricts, through Mathlib's
`Equiv.Perm.subtypePerm`, to every subset that each `ρ g` preserves (`MonoidHom.subtypePerm`).

A family `f : ℕ → M →* M` of endomorphisms of a type with multiplication and a distinguished
one, indexed additively so that `f 0` is the identity and `f (a + b)` is the composite of `f a`
and `f b`, is an additive character `AddChar ℕ (Monoid.End M)`. Thus multiplication of indices
corresponds to powers in the endomorphism monoid: the `m`-th power of `f k` is `f (k * m)`.
No associativity or identity laws for multiplication on `M` are needed.

This is the shape of the iteration laws of an iterated Frobenius, `Frob_0 = id` and
`Frob_(a + b) = Frob_a ∘ Frob_b`, and the lemma packages Mathlib's `AddChar.map_nsmul_eq_pow`
for that shape once, so that each Chevalley carrier only supplies its two iteration laws.

Over `ℤ`, a family `f : ℤ → M →* M` with `f 0 = id` and `f k ∘ f l = f (k + l)` consists of
automorphisms, `TauCeti.MulAut.ofHomFamily`, whose products, inverses and powers are again members
of the family.

Mathlib states multiplication and the identity of the monoid `Function.End α` of self-maps of
`α` only as equalities of functions (`Function.End.mul_def`, `Function.End.one_def`), and states
nothing about its powers, which are iterates by definition. This file adds the pointwise forms as
simp lemmas, mirroring `Equiv.Perm.mul_apply`, `Equiv.Perm.one_apply` and `Equiv.Perm.coe_pow`,
so that `simp` evaluates `(f * g) a`, `(1 : Function.End α) a` and `(f ^ n) a`, for instance
after `map_mul`, `map_one` or `map_pow` has rewritten the image under a monoid homomorphism to
`Function.End α`.

## Main definitions

* `MonoidHom.subtypePerm`: the restriction of a permutation representation to an invariant
  subset.
* `MonoidHom.restrictMulAut`: restriction of a group action to a stable subgroup.
* `MonoidHom.piMulAut`: the coordinatewise action on a product, for an action on every factor.
* `TauCeti.MulAut.ofHomFamily`: the automorphisms given by a `ℤ`-indexed family of endomorphisms
  that is additive in the index.

## Main results

* `MulAut.toPerm_apply`: the permutation underlying an automorphism applies as the automorphism.
* `MonoidHom.iterate_mulAut_orderOf_apply`: iterating the automorphism `φ g` for `orderOf g` steps
  is the identity.
* `MulAut.mul_conj_mul_inv`: `φ * conj g * φ⁻¹ = conj (φ g)`.
* `MulAut.congr_conj`: transport along an isomorphism `e` sends `conj g` to `conj (e g)`.
* `MulAut.congr_refl`, `MulAut.congr_symm`, `MulAut.congr_trans`: functoriality of `MulAut.congr`.
* `Monoid.End.one_eq_id`, `Monoid.End.mul_eq_comp`: identification of the monoid unit and
  multiplication on `Monoid.End M` with `MonoidHom.id` and `MonoidHom.comp`.
* `Function.End.mul_apply`, `Function.End.one_apply`, `Function.End.pow_apply`:
  `(f * g) a = f (g a)`, `(1 : Function.End α) a = a` and `(f ^ n) a = f^[n] a`.
* `TauCeti.iterate_map_pow_eq_pow_pow_mul`: if `f z = z ^ a`, then
  `f^[k] (z ^ n) = z ^ (a ^ k * n)`.
* `IsOfFinOrder.iterate_map_eq_self_iff_modEq`: if `f z = z ^ a` and `z` has finite order, then
  `f^[k]` fixes `z` exactly when `a ^ k ≡ 1 [MOD orderOf z]`.
* `TauCeti.Monoid.End.pow_eq_of_add_eq_comp`: `f k ^ m = f (k * m)` in `Monoid.End M`.
* `TauCeti.MulAut.ofHomFamily_mul`, `TauCeti.MulAut.ofHomFamily_inv`,
  `TauCeti.MulAut.ofHomFamily_pow`: products, inverses and powers within such a family.
-/

public section

/-- A multiplicative equivalence transports multiplicative automorphisms by conjugation. -/
def MulEquiv.mulAutCongr {M N : Type*} [Mul M] [Mul N] (e : M ≃* N) :
    MulAut M ≃* MulAut N where
  toFun f := e.symm.trans (f.trans e)
  invFun f := e.trans (f.trans e.symm)
  left_inv _ := by ext x; simp
  right_inv _ := by ext x; simp
  map_mul' _ _ := by ext x; simp

/-- Transporting an automorphism amounts to conjugating by the equivalence. -/
@[simp]
theorem MulEquiv.mulAutCongr_apply_apply {M N : Type*} [Mul M] [Mul N]
    (e : M ≃* N) (f : MulAut M) (x : N) :
    e.mulAutCongr f x = e (f (e.symm x)) := by
  unfold MulEquiv.mulAutCongr
  rfl

/-- Inverse transport amounts to conjugating by the inverse equivalence. -/
@[simp]
theorem MulEquiv.mulAutCongr_symm_apply_apply {M N : Type*} [Mul M] [Mul N]
    (e : M ≃* N) (f : MulAut N) (x : M) :
    e.mulAutCongr.symm f x = e.symm (f (e x)) := by
  unfold MulEquiv.mulAutCongr
  rfl

namespace MulAut

/-- The permutation underlying an automorphism acts as the automorphism does. -/
@[simp]
theorem toPerm_apply {M : Type*} [Mul M] (f : MulAut M) (x : M) : toPerm M f x = f x := rfl

instance {M : Type*} [Mul M] : IsOneApplyEqSelf (MulAut M) where
  one_apply_eq_self _ := rfl

instance {M : Type*} [Mul M] : IsMulApplyEqComp (MulAut M) where
  mul_apply_eq_comp := mul_apply M

/-- Iterating the automorphism `φ g` for `orderOf g` steps is the identity. -/
@[simp]
theorem _root_.MonoidHom.iterate_mulAut_orderOf_apply {G M : Type*} [Monoid G] [Mul M]
    (φ : G →* MulAut M) (g : G) (x : M) :
    (φ g)^[orderOf g] x = x := by
  simp [← pow_apply_eq_iterate, ← map_pow]

section Group

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Conjugating the inner automorphism by `g` by an automorphism `φ` gives the inner automorphism
by `φ g`. -/
theorem mul_conj_mul_inv (φ : MulAut G) (g : G) : φ * conj g * φ⁻¹ = conj (φ g) := by
  ext x
  simp

/-- Transporting the inner automorphism by `g` along an isomorphism `e` gives the inner
automorphism by `e g`. -/
theorem congr_conj (e : G ≃* H) (g : G) : congr e (conj g) = conj (e g) := by
  ext x
  simp

@[simp]
theorem congr_refl : congr (MulEquiv.refl G) = MulEquiv.refl (MulAut G) := by
  ext φ x
  simp

@[simp]
theorem congr_symm (e : G ≃* H) : (congr e).symm = congr e.symm :=
  (rfl)

@[simp]
theorem congr_trans (e : G ≃* H) (f : H ≃* K) : congr (e.trans f) = (congr e).trans (congr f) := by
  ext φ x
  simp

end Group

end MulAut

namespace MonoidHom

open Equiv

variable {Γ α : Type*} [MulOneClass Γ]

/-- The restriction of a permutation representation to a subset that every `ρ g` preserves. -/
def subtypePerm (ρ : Γ →* Perm α) (p : α → Prop) (h : ∀ g x, p (ρ g x) ↔ p x) :
    Γ →* Perm {x // p x} where
  toFun g := (ρ g).subtypePerm (h g)
  map_one' := by ext; simp
  map_mul' g g' := by ext x; exact DFunLike.congr_fun (map_mul ρ g g') (x : α)

@[simp]
theorem subtypePerm_apply (ρ : Γ →* Perm α) (p : α → Prop) (h : ∀ g x, p (ρ g x) ↔ p x)
    (g : Γ) : ρ.subtypePerm p h g = (ρ g).subtypePerm (h g) :=
  (rfl)

theorem subtypePerm_apply_coe (ρ : Γ →* Perm α) (p : α → Prop) (h : ∀ g x, p (ρ g x) ↔ p x)
    (g : Γ) (x : {x // p x}) : (ρ.subtypePerm p h g x : α) = ρ g x :=
  (rfl)

variable {N Q : Type*} [Group N] [Group Q]

/-- Restrict a group action `φ : Q →* MulAut N` to a `φ`-stable subgroup `H ≤ N`. -/
def restrictMulAut (φ : Q →* MulAut N) (H : Subgroup N)
    (hH : ∀ (q : Q) {x : N}, x ∈ H → φ q x ∈ H) : Q →* MulAut H where
  toFun q :=
    { toFun x := ⟨φ q x, hH q x.property⟩
      invFun x := ⟨(φ q)⁻¹ x, by
        have hinv : (φ q)⁻¹ x = φ q⁻¹ x := by simp
        rw [hinv]
        exact hH q⁻¹ x.property⟩
      left_inv x := Subtype.ext ((φ q).symm_apply_apply x)
      right_inv x := Subtype.ext ((φ q).apply_symm_apply x)
      map_mul' x y := Subtype.ext ((φ q).map_mul x y) }
  map_one' := by ext x; exact congrArg (· x.val) (map_one φ)
  map_mul' q₁ q₂ := by ext x; simp

/-- Evaluating `MonoidHom.restrictMulAut` agrees with `φ` on the underlying group `N`. -/
@[simp]
theorem restrictMulAut_apply_coe (φ : Q →* MulAut N) (H : Subgroup N)
    (hH : ∀ (q : Q) {x : N}, x ∈ H → φ q x ∈ H) (q : Q) (x : H) :
    (φ.restrictMulAut H hH q x : N) = φ q x :=
  (rfl)

/-- Evaluating the inverse of `MonoidHom.restrictMulAut` agrees with `(φ q).symm` on the
underlying group `N`. -/
@[simp]
theorem restrictMulAut_symm_apply_coe (φ : Q →* MulAut N) (H : Subgroup N)
    (hH : ∀ (q : Q) {x : N}, x ∈ H → φ q x ∈ H) (q : Q) (x : H) :
    ((φ.restrictMulAut H hH q).symm x : N) = (φ q).symm x :=
  (rfl)

section Pi

variable {ι G : Type*} {N : ι → Type*} [∀ i, Mul (N i)] [MulOneClass G]

/-- **The coordinatewise action** of `G` on a product, for an action of `G` on every factor by
multiplicative automorphisms. -/
def piMulAut (φ : ∀ i, G →* MulAut (N i)) : G →* MulAut (∀ i, N i) where
  toFun g := MulEquiv.piCongrRight fun i ↦ φ i g
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

@[simp]
theorem piMulAut_apply_apply (φ : ∀ i, G →* MulAut (N i)) (g : G) (n : ∀ i, N i) (i : ι) :
    piMulAut φ g n i = φ i g (n i) :=
  (rfl)

@[simp]
theorem piMulAut_symm_apply_apply (φ : ∀ i, G →* MulAut (N i)) (g : G) (n : ∀ i, N i) (i : ι) :
    (piMulAut φ g).symm n i = (φ i g).symm (n i) :=
  (rfl)

end Pi

end MonoidHom

namespace Monoid.End

variable {M : Type*} [MulOne M]

/-- The identity element of `Monoid.End M` is `MonoidHom.id M`. -/
@[to_additive one_eq_id /-- The identity element of `AddMonoid.End M` is `AddMonoidHom.id M`. -/]
theorem one_eq_id : (1 : Monoid.End M) = MonoidHom.id M := rfl

/-- Multiplication in `Monoid.End M` is composition `MonoidHom.comp`. -/
@[to_additive mul_eq_comp
  /-- Multiplication in `AddMonoid.End M` is composition `AddMonoidHom.comp`. -/]
theorem mul_eq_comp (f g : Monoid.End M) : f * g = f.comp g := rfl

end Monoid.End

namespace Function.End

variable {α : Type*}

/-- Multiplication in `Function.End α` is composition: `(f * g) a = f (g a)`. -/
@[simp]
theorem mul_apply (f g : Function.End α) (a : α) : (f * g) a = f (g a) := rfl

/-- The identity of `Function.End α` is the identity map: `(1 : Function.End α) a = a`. -/
@[simp]
theorem one_apply (a : α) : (1 : Function.End α) a = a := rfl

/-- Powers in `Function.End α` are iterates: `(f ^ n) a = f^[n] a`. -/
@[simp]
theorem pow_apply (f : Function.End α) (n : ℕ) (a : α) : (f ^ n) a = f^[n] a := rfl

end Function.End

namespace TauCeti

variable {M : Type*} [MulOne M]

/-- **Indices multiply under taking powers** in the endomorphism monoid: if `f 0` is the identity
and `f (a + b) = f a ∘ f b`, then the `m`-th power of `f k` is `f (k * m)`. -/
-- `Monoid.End` is definitionally a bundled `MonoidHom`; the `show` picks its composition monoid
-- structure before the power is elaborated.
theorem Monoid.End.pow_eq_of_add_eq_comp (f : ℕ → M →* M) (h0 : f 0 = MonoidHom.id M)
    (hadd : ∀ a b, f (a + b) = (f a).comp (f b)) (k m : ℕ) :
    (show Monoid.End M from f k) ^ m = f (k * m) := by
  let ψ : AddChar ℕ (Monoid.End M) :=
    { toFun := fun j => f j
      map_zero_eq_one' := h0
      map_add_eq_mul' := hadd }
  have hpow := AddChar.map_nsmul_eq_pow ψ m k
  -- Expose the function supplied to `AddChar.mk` and the natural-number scalar action.
  change f (m * k) = (show Monoid.End M from f k) ^ m at hpow
  rw [Nat.mul_comm] at hpow
  exact hpow.symm

section HomFamily

variable {N : Type*} [MulOneClass N] (f : ℤ → N →* N)
  (hf : ∀ k l, (f k).comp (f l) = f (k + l)) (h0 : f 0 = MonoidHom.id N)

/-- A family of endomorphisms `f k` with `f k ∘ f l = f (k + l)` and `f 0 = id` consists of
automorphisms, with `f (-k)` inverse to `f k`. -/
def MulAut.ofHomFamily (k : ℤ) : MulAut N :=
  MonoidHom.toMulEquiv (f k) (f (-k)) (by rw [hf, neg_add_cancel, h0])
    (by rw [hf, add_neg_cancel, h0])

@[simp]
theorem MulAut.ofHomFamily_apply (k : ℤ) (x : N) : MulAut.ofHomFamily f hf h0 k x = f k x :=
  (rfl)

@[simp]
theorem MulAut.ofHomFamily_mul (k l : ℤ) :
    MulAut.ofHomFamily f hf h0 k * MulAut.ofHomFamily f hf h0 l =
      MulAut.ofHomFamily f hf h0 (k + l) :=
  MulEquiv.ext fun x ↦ DFunLike.congr_fun (hf k l) x

@[simp]
theorem MulAut.ofHomFamily_zero : MulAut.ofHomFamily f hf h0 0 = 1 :=
  MulEquiv.ext fun x ↦ DFunLike.congr_fun h0 x

@[simp]
theorem MulAut.ofHomFamily_inv (k : ℤ) :
    (MulAut.ofHomFamily f hf h0 k)⁻¹ = MulAut.ofHomFamily f hf h0 (-k) :=
  inv_eq_of_mul_eq_one_right (by rw [ofHomFamily_mul, add_neg_cancel, ofHomFamily_zero])

@[simp]
theorem MulAut.ofHomFamily_symm (k : ℤ) :
    (MulAut.ofHomFamily f hf h0 k).symm = MulAut.ofHomFamily f hf h0 (-k) := by
  rw [← MulAut.inv_def, ofHomFamily_inv]

@[simp]
theorem MulAut.ofHomFamily_pow (k : ℤ) (n : ℕ) :
    MulAut.ofHomFamily f hf h0 k ^ n = MulAut.ofHomFamily f hf h0 (n * k) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, ofHomFamily_zero]
  | succ n ih => rw [pow_succ, ih, ofHomFamily_mul, Nat.cast_succ, add_one_mul]

end HomFamily

/-- If a monoid endomorphism `f` sends `z` to `z ^ a`, then its `k`-th iterate sends `z ^ n` to
`z ^ (a ^ k * n)`. -/
theorem iterate_map_pow_eq_pow_pow_mul {M F : Type*} [Monoid M] [FunLike F M M]
    [MonoidHomClass F M M] (f : F) {z : M} {a : ℕ} (hz : f z = z ^ a) (k n : ℕ) :
    f^[k] (z ^ n) = z ^ (a ^ k * n) := by
  induction k with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply', ih, hz, ← pow_mul, pow_succ', mul_assoc]

/-- Let `f` be a monoid endomorphism that sends an element `z` of finite order to `z ^ a`. Then the
`k`-th iterate of `f` fixes `z` exactly when `a ^ k ≡ 1` modulo the order of `z`. -/
theorem _root_.IsOfFinOrder.iterate_map_eq_self_iff_modEq {M F : Type*} [Monoid M] [FunLike F M M]
    [MonoidHomClass F M M] (f : F) {z : M} {a : ℕ} (hz : IsOfFinOrder z) (hfz : f z = z ^ a)
    (k : ℕ) : f^[k] z = z ↔ a ^ k ≡ 1 [MOD orderOf z] := by
  have h := iterate_map_pow_eq_pow_pow_mul f hfz k 1
  rw [pow_one, mul_one] at h
  rw [h, ← hz.pow_eq_pow_iff_modEq, pow_one]

end TauCeti
