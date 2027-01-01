/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Tactic.Abel

/-!
# Multiplicative maps, ring homomorphisms, and ring equivalences

The element `-1` squares to `1`, so its image under any multiplicative map that sends `1` to `1`
does too. Such a map into a ring without zero divisors therefore sends `-1` to `1` or `-1`. This
applies to ordinary ring-valued maps as well as to unit-valued characters after composing with
the coercion homomorphism.
Similarly, a ring homomorphism sends a square root of an integer `D` to a square root of `D`, and
a square root of `-1` to a square root of `-1`.

Any multiplicative map `f` from a unital magma into a (possibly non-associative) ring sends `1` to
an idempotent `f 1`, and the complementary idempotent `1 - f 1` annihilates every image `f a` on
both sides (`TauCeti.one_sub_map_one_mul_apply` and `TauCeti.apply_mul_one_sub_map_one`).
In a monoid-to-ring map, `a ↦ f a + (1 - f 1)` is a monoid homomorphism (`MulHom.unitize`): it
acts as `f` on the range of `f 1` and as the identity on the range of `1 - f 1`. This is how a
nonunital representation of a unital algebra still lets its invertible elements act by invertible
operators.

A ring homomorphism fixes natural number casts, so it preserves membership statements of the form
`n ^ k * x ∈ A`: if it maps `A` into `B`, then `n ^ k * x ∈ A` implies `n ^ k * f x ∈ B`. This
controls denominators under ring endomorphisms that preserve a subring, as in integrality arguments
for Hazewinkel's functional equation. If `σ` preserves a subring `A` and `b - n w σ(b) ∈ A` for some
`w ∈ A`, then `b ∈ A` as soon as some `n ^ k * b` lies in `A`, as in Dwork's integrality criterion.

A ring equivalence `e : R ≃+* S` transports polynomial equations in both directions by applying
`e` and `e.symm`. In particular, it preserves solvability of the binary quadratic norm equation
`b = x² - a y²`, which transports Hilbert symbols and local and global quadratic norm equations
along field and completion isomorphisms.

A ring homomorphism `χ : R →+* L` whose image lies in the range of an injective ring homomorphism
`ι : K →+* L` restricts uniquely across `ι` to a ring homomorphism `R →+* K`
(`RingHom.codRestrictOfInjective`).

## Main results

* `AddHomClass.map_mul_add_mul_of_map_mul_self`: for products distributive on both sides in
  source and target, an additive map that preserves the squares of `x`, `y`, and `x + y` preserves
  the anticommutator of `x` and `y` when target addition is associative and cancellative.
* `AddHomClass.map_mul_of_map_mul_self`: for commutative products distributive on both sides in
  source and target, a square-preserving additive map preserves multiplication when target
  addition is a cancellative commutative monoid and doubling is injective. In particular, a
  real-linear map between real Jordan algebras preserves the Jordan product if it preserves
  squares.
* `TauCeti.map_neg_one_mul_self`: the image of `-1` under a multiplicative map that sends `1` to
  `1` squares to `1`.
* `TauCeti.map_neg_one_eq_one_or_eq_neg_one`: the image of `-1` under a multiplicative map that
  sends `1` to `1`, into a ring without zero divisors, is `1` or `-1`.
* `TauCeti.map_neg_one_eq_neg_one_of_ne_one`: a unit-valued character over a domain sends
  `-1` to `-1` if it does not send it to `1`.
* `TauCeti.sq_map_of_sq_eq_intCast`: the image of a square root of an integer `D` under a ring
  homomorphism is a square root of `D`.
* `TauCeti.mul_self_map_of_mul_self_eq_neg_one`: the image of a square root of `-1` under a ring
  homomorphism is a square root of `-1`.
* `TauCeti.map_eq_self_of_mul_self_eq_one`: an additive map from a ring without zero divisors to
  itself that fixes `1` fixes the square roots of `1`.
* `TauCeti.one_sub_map_one_mul_apply` and `TauCeti.apply_mul_one_sub_map_one`: `1 - f 1`
  annihilates `f a` on the left and right for any multiplicative map `f`.
* `MulHom.unitize`: the unitization `a ↦ f a + (1 - f 1)` of a multiplicative map from a monoid
  to a ring, which is a monoid homomorphism.
* `NonUnitalRingHom.unitsMap`: the induced group homomorphism `Kˣ →* Rˣ` (`Units.map
  f.toMulHom.unitize`) sending `u ↦ f u + (1 - f 1)` (equal to `1 + f (u - 1)` when `K` is a ring),
  with evaluation (`val_unitsMap`, `val_unitsMap_inv`, `val_unitsMap_eq_one_add_sub`),
  functoriality (`unitsMap_id`, `unitsMap_comp`), unital compatibility
  (`RingHom.unitsMap_toNonUnitalRingHom`), and injectivity (`unitsMap_injective`).
* `TauCeti.val_inv_add_map_val_inv`: for a ring endomorphism `σ` of a commutative semiring,
  `z⁻¹ + σ z⁻¹ = (z + σ z) * (z⁻¹ * σ z⁻¹)` for every unit `z`.
* `TauCeti.map_units_inv_of_map_eq` and `TauCeti.map_units_inv_of_map_eq_neg`: a monoid
  endomorphism that fixes or negates a unit does the same to its inverse.
* `TauCeti.apply_eq_iterate_of_eq_pow`: a ring endomorphism equal to `σ ^ n` acts as the
  `n`-th iterate of `σ`.
* `Set.MapsTo.natCast_pow_mul_apply_mem`: if a ring homomorphism `f` maps `A` into `B`, then
  `n ^ k * x ∈ A` implies `n ^ k * f x ∈ B`.
* `Set.MapsTo.mem_of_sub_natCast_mul_mem`: if a ring endomorphism `σ` maps a subring `A` into
  itself, `w ∈ A` and `b - n * w * σ b ∈ A`, then `n ^ k * b ∈ A` implies `b ∈ A`.
* `Set.MapsTo.ringHom_pow`: if a ring endomorphism `f` maps `A` into itself, so does `f ^ n`.
* `RingHomSurjective.pow`: the powers of a surjective ring endomorphism are surjective.
* `RingEquiv.exists_eq_sq_sub_mul_sq_map_iff`: a ring equivalence preserves solvability of
  `b = x² - a y²`.
* `RingEquiv.instSubsingleton`: when there is at most one ring homomorphism `R →+* S`, there is at
  most one ring equivalence `R ≃+* S`.
* `RingHom.toMonoidHom_comp`: converting a composite ring homomorphism to a monoid homomorphism
  gives the composite of the converted monoid homomorphisms.
* `RingHom.comp_symm_eq_symm_comp`: if ring homomorphisms `f` and `g` intertwine ring
  isomorphisms `σ` and `τ` (`g ∘ σ = τ ∘ f`), they also intertwine the inverses
  (`f ∘ σ⁻¹ = τ⁻¹ ∘ g`).
* `RingHom.isDomain_of_forall_map_pow_mul_map_pow_eq_one`: a nontrivial ring admitting two
  homomorphisms into a nontrivial commutative semiring satisfying `g x ^ d * g' x ^ n = 1`
  (`d ≠ 0 ∨ n ≠ 0`) on nonzero elements is a domain.
* `RingHom.codRestrictOfInjective`, `RingHom.codRestrictOfInjective_comp_apply`,
  `RingHom.codRestrictOfInjective_comp`, `RingHom.eq_codRestrictOfInjective`: unique codomain
  restriction of a ring homomorphism across an injective ring homomorphism whose range contains
  its image.

## Provenance

`NonUnitalRingHom.unitsMap` is adapted from `New.unitsMapNonUnital` in
`grh/src/Lib/General/Measure/HaarModulus.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Measure/HaarModulus.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to semiring sources and
expressed via `MulHom.unitize`.
-/

public section

namespace AddHomClass

/-- An additive map preserves the anticommutator of `x` and `y` if it preserves the squares
of `x`, `y`, and `x + y`, multiplication is distributive on both sides in the source and target,
and the target has associative, cancellative addition.

This generalizes the polarization argument of `AddMonoidHom.map_mul_add_mul_of_isSelfAdjoint`. -/
theorem map_mul_add_mul_of_map_mul_self {F A B : Type*}
    [Add A] [Mul A] [LeftDistribClass A] [RightDistribClass A]
    [AddSemigroup B] [IsCancelAdd B] [Mul B] [LeftDistribClass B] [RightDistribClass B]
    [FunLike F A B] [AddHomClass F A B] (f : F) {x y : A}
    (hx : f (x * x) = f x * f x) (hy : f (y * y) = f y * f y)
    (hxy : f ((x + y) * (x + y)) = f (x + y) * f (x + y)) :
    f (x * y + y * x) = f x * f y + f y * f x := by
  rw [map_add]
  apply add_left_cancel (a := f x * f x)
  apply add_right_cancel (b := f y * f y)
  simp only [map_add, add_mul] at hxy
  simpa only [mul_add, map_add, hx, hy, add_assoc] using hxy

/-- A square-preserving additive map between commutative products, each distributive on both
sides, preserves multiplication if codomain addition is a cancellative commutative monoid and
doubling is injective.
This uses the polarization argument of `AddMonoidHom.map_mul_add_mul_of_isSelfAdjoint`
in the form of `AddHomClass.map_mul_add_mul_of_map_mul_self`. -/
theorem map_mul_of_map_mul_self {F A B : Type*}
    [Add A] [CommMagma A] [LeftDistribClass A]
    [AddCommMonoid B] [IsLeftCancelAdd B] [CommMagma B] [LeftDistribClass B]
    [FunLike F A B] [AddHomClass F A B] (f : F) (h2 : IsSMulRegular B (2 : ℕ))
    (hf : ∀ x, f (x * x) = f x * f x) (x y : A) : f (x * y) = f x * f y := by
  have : RightDistribClass A :=
    ⟨fun a b c => by rw [mul_comm (a + b), mul_add, mul_comm c a, mul_comm c b]⟩
  have : RightDistribClass B :=
    ⟨fun a b c => by rw [mul_comm (a + b), mul_add, mul_comm c a, mul_comm c b]⟩
  have := AddCommMagma.IsLeftCancelAdd.toIsCancelAdd B
  have h : f (x * y + y * x) = f x * f y + f y * f x :=
    map_mul_add_mul_of_map_mul_self f (hf x) (hf y) (hf (x + y))
  exact h2 (by simpa only [map_add, mul_comm y x, mul_comm (f y) (f x), two_nsmul] using h)

end AddHomClass

namespace TauCeti

/-- A multiplicative map that sends `1` to `1` sends `-1` to an element squaring to `1`, as
`(-1) * (-1) = 1`. Only distributive negation and a multiplicative identity are required in the
source. -/
theorem map_neg_one_mul_self {F M N : Type*} [MulOneClass M] [HasDistribNeg M]
    [MulOneClass N] [FunLike F M N] [MonoidHomClass F M N] (f : F) : f (-1) * f (-1) = 1 := by
  rw [← map_mul, neg_one_mul, neg_neg, map_one]

/-- A multiplicative map that sends `1` to `1`, into a ring without zero divisors, sends `-1` to `1`
or `-1`.
Only distributive negation and a multiplicative identity are required in the source; the target
ring need not be associative. -/
theorem map_neg_one_eq_one_or_eq_neg_one {F M R : Type*} [MulOneClass M] [HasDistribNeg M]
    [NonAssocRing R] [NoZeroDivisors R] [FunLike F M R] [MonoidHomClass F M R] (f : F) :
    f (-1) = 1 ∨ f (-1) = -1 :=
  mul_self_eq_one_iff.mp (map_neg_one_mul_self f)

/-- A multiplicative map into the units of a ring without zero divisors sends `-1` to
`-1` whenever it does not send it to `1`. -/
theorem map_neg_one_eq_neg_one_of_ne_one {F M R : Type*} [MulOneClass M] [HasDistribNeg M]
    [Ring R] [NoZeroDivisors R] [FunLike F M Rˣ] [MonoidHomClass F M Rˣ] {f : F}
    (hf : f (-1) ≠ 1) : f (-1) = -1 := by
  have h : (f (-1) : R) * (f (-1) : R) = 1 := by
    simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (map_neg_one_mul_self f)
  apply Units.ext
  rw [Units.coe_neg_one]
  exact (mul_self_eq_one_iff.mp h).resolve_left (mt Units.val_eq_one.mp hf)

/-- A ring homomorphism sends a square root of an integer `D` to a square root of `D`. -/
theorem sq_map_of_sq_eq_intCast {R S F : Type*} [Ring R] [Ring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) {D : ℤ} {δ : R} (hδ : δ ^ 2 = (D : R)) : f δ ^ 2 = (D : S) := by
  rw [← map_pow, hδ, map_intCast]

/-- A ring homomorphism sends a square root of `-1` to a square root of `-1`. -/
theorem mul_self_map_of_mul_self_eq_neg_one {R S F : Type*} [NonAssocRing R] [NonAssocRing S]
    [FunLike F R S] [RingHomClass F R S] (f : F) {i : R} (hi : i * i = -1) : f i * f i = -1 := by
  rw [← map_mul, hi, map_neg, map_one]

/-- An additive map from a ring without zero divisors to itself that fixes `1`, such as a ring
endomorphism, fixes the square roots of `1`, which are `1` and `-1`. -/
theorem map_eq_self_of_mul_self_eq_one {R F : Type*} [NonAssocRing R] [NoZeroDivisors R]
    [FunLike F R R] [AddMonoidHomClass F R R] [OneHomClass F R R] (σ : F) {ε : R}
    (hε : ε * ε = 1) : σ ε = ε := by
  rcases mul_self_eq_one_iff.mp hε with rfl | rfl <;> simp

/-- For any multiplicative map `f` from a unital magma into a (possibly non-associative) ring,
the complementary idempotent `1 - f 1` annihilates `f a` on the left. -/
@[simp]
theorem one_sub_map_one_mul_apply {F M R : Type*} [MulOneClass M] [NonAssocRing R]
    [FunLike F M R] [MulHomClass F M R] (f : F) (a : M) :
    (1 - f 1) * f a = 0 := by
  rw [sub_mul, one_mul, ← map_mul, one_mul, sub_self]

/-- For any multiplicative map `f` from a unital magma into a (possibly non-associative) ring,
the complementary idempotent `1 - f 1` annihilates `f a` on the right. -/
@[simp]
theorem apply_mul_one_sub_map_one {F M R : Type*} [MulOneClass M] [NonAssocRing R]
    [FunLike F M R] [MulHomClass F M R] (f : F) (a : M) :
    f a * (1 - f 1) = 0 := by
  rw [mul_sub, mul_one, ← map_mul, mul_one, sub_self]

/-- For any ring endomorphism `σ` of a commutative semiring, the trace `z⁻¹ + σ z⁻¹` of a unit's
inverse equals the trace `z + σ z` of the unit multiplied by the norm `z⁻¹ * σ z⁻¹` of its
inverse. -/
theorem val_inv_add_map_val_inv {R F : Type*} [CommSemiring R] [FunLike F R R]
    [RingHomClass F R R] (σ : F) (z : Rˣ) :
    ((z⁻¹ : Rˣ) : R) + σ ((z⁻¹ : Rˣ) : R) =
      ((z : R) + σ (z : R)) * (((z⁻¹ : Rˣ) : R) * σ ((z⁻¹ : Rˣ) : R)) := by
  have h1 : (z : R) * ((z⁻¹ : Rˣ) : R) = 1 := z.mul_inv
  have h2 : σ (z : R) * σ ((z⁻¹ : Rˣ) : R) = 1 := map_mul_eq_one σ z.mul_inv
  have hs1 : (z : R) * (((z⁻¹ : Rˣ) : R) * σ ((z⁻¹ : Rˣ) : R)) = σ ((z⁻¹ : Rˣ) : R) := by
    calc (z : R) * (((z⁻¹ : Rˣ) : R) * σ ((z⁻¹ : Rˣ) : R))
        = (z : R) * ((z⁻¹ : Rˣ) : R) * σ ((z⁻¹ : Rˣ) : R) := by ac_rfl
      _ = σ ((z⁻¹ : Rˣ) : R) := by simp [h1]
  have hs2 : σ (z : R) * (((z⁻¹ : Rˣ) : R) * σ ((z⁻¹ : Rˣ) : R)) = ((z⁻¹ : Rˣ) : R) := by
    calc σ (z : R) * (((z⁻¹ : Rˣ) : R) * σ ((z⁻¹ : Rˣ) : R))
        = (σ (z : R) * σ ((z⁻¹ : Rˣ) : R)) * ((z⁻¹ : Rˣ) : R) := by ac_rfl
      _ = ((z⁻¹ : Rˣ) : R) := by simp [h2]
  symm
  rw [add_mul, hs1, hs2]
  ac_rfl

/-- A monoid endomorphism that fixes a unit `u` fixes `u⁻¹`. -/
theorem map_units_inv_of_map_eq {M F : Type*} [Monoid M] [FunLike F M M] [MonoidHomClass F M M]
    {σ : F} {u : Mˣ} (hu : σ u = u) : σ ↑u⁻¹ = ↑u⁻¹ :=
  Units.eq_inv_of_mul_eq_one_left (by rw [← hu, ← map_mul, Units.mul_inv, map_one])

/-- A monoid endomorphism that sends a unit `u` to `-u` sends `u⁻¹` to `-u⁻¹`. -/
theorem map_units_inv_of_map_eq_neg {M F : Type*} [Monoid M] [HasDistribNeg M] [FunLike F M M]
    [MonoidHomClass F M M] {σ : F} {u : Mˣ} (hu : σ u = -u) : σ ↑u⁻¹ = -↑u⁻¹ :=
  neg_eq_iff_eq_neg.mp <| Units.eq_inv_of_mul_eq_one_left <| by
    rw [← neg_mul_comm, ← hu, ← map_mul, Units.mul_inv, map_one]

/-- A ring endomorphism equal to `σ ^ n` acts as the `n`-th iterate of `σ`. -/
theorem apply_eq_iterate_of_eq_pow {R : Type*} [NonAssocSemiring R] {τ σ : R →+* R} {n : ℕ}
    (h : τ = σ ^ n) (a : R) : τ a = σ^[n] a := by
  rw [h, RingHom.coe_pow]

end TauCeti

namespace Set.MapsTo

/-- If a ring endomorphism `f` maps `A` into itself, then so does its power `f ^ n`, which is the
`n`-th iterate of `f`. -/
theorem ringHom_pow {R : Type*} [NonAssocSemiring R] {f : R →+* R} {A : Set R}
    (hf : MapsTo f A A) (n : ℕ) : MapsTo (f ^ n) A A := by
  rw [RingHom.coe_pow]
  exact hf.iterate n

/-- If a ring homomorphism `f` maps `A` into `B`, then `n ^ k * x ∈ A` implies `n ^ k * f x ∈ B`
for all natural numbers `n` and `k`, since `f` fixes `n ^ k`. No closure properties of `A` or `B`
are needed. -/
theorem natCast_pow_mul_apply_mem {R S F : Type*} [Semiring R] [Semiring S]
    [FunLike F R S] [RingHomClass F R S] {f : F} {A : Set R} {B : Set S} (hf : MapsTo f A B)
    {n k : ℕ} {x : R} (hx : (n : R) ^ k * x ∈ A) : (n : S) ^ k * f x ∈ B := by
  simpa only [map_mul, map_pow, map_natCast] using hf hx

/-- **Descent of denominators.** Let the ring endomorphism `σ` map the subring `A` into itself. If
`b - n * w * σ b` lies in `A` for some `w ∈ A`, then so does `b`, provided some `n ^ k * b` does. -/
theorem mem_of_sub_natCast_mul_mem {R S : Type*} [Ring R] [SetLike S R] [SubringClass S R]
    {σ : R →+* R} {A : S} (hσ : MapsTo σ A A) {n : ℕ} {w b : R} (hw : w ∈ A)
    (hb : b - n * w * σ b ∈ A) {k : ℕ} (hk : (n : R) ^ k * b ∈ A) : b ∈ A := by
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    refine ih ?_
    -- `n ^ k * b = n ^ k * (b - n * w * σ b) + w * (n ^ (k + 1) * σ b)`.
    have hcomm : w * ((n : R) ^ (k + 1) * σ b) = (n : R) ^ k * (n * w * σ b) := by
      rw [← mul_assoc, ← ((Nat.cast_commute n w).pow_left (k + 1)).eq, pow_succ]
      simp only [mul_assoc]
    have := add_mem (mul_mem (pow_mem (natCast_mem A n) k) hb)
      (mul_mem hw (hσ.natCast_pow_mul_apply_mem hk))
    rwa [hcomm, ← mul_add, sub_add_cancel] at this

end Set.MapsTo

/-- The powers of a surjective ring endomorphism are surjective. -/
instance RingHomSurjective.pow {R : Type*} [Semiring R] (σ : R →+* R) [RingHomSurjective σ]
    (n : ℕ) : RingHomSurjective (σ ^ n) :=
  ⟨by simpa using σ.surjective.iterate n⟩

namespace MulHom

variable {M R : Type*} [MulOneClass M] [NonAssocRing R]

/-- The **unitization** `a ↦ f a + (1 - f 1)` of a multiplicative map `f` from a monoid to a
ring: it agrees with `f` on the range of the idempotent `f 1` and is the identity on the range of
`1 - f 1`, so it is multiplicative and unital even when `f` does not preserve `1`. -/
def unitize (f : M →ₙ* R) : M →* R where
  toFun a := f a + (1 - f 1)
  map_one' := add_sub_cancel _ _
  map_mul' a b := by
    have h₁ : f a * f 1 = f a := by rw [← map_mul, mul_one]
    have h₂ : f 1 * f b = f b := by rw [← map_mul, one_mul]
    have h₃ : f 1 * f 1 = f 1 := by rw [← map_mul, mul_one]
    simp only [map_mul, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, h₁, h₂, h₃]
    abel

/-- The unitization of `f` sends `a` to `f a + (1 - f 1)`. -/
@[simp]
theorem unitize_apply (f : M →ₙ* R) (a : M) : f.unitize a = f a + (1 - f 1) :=
  (rfl)

end MulHom

namespace NonUnitalRingHom

section Semiring

variable {K R S : Type*} [Semiring K] [Ring R] [Ring S]

/-- For a non-unital ring homomorphism `f : K →ₙ+* R` from a semiring to a ring, the induced group
homomorphism `Kˣ →* Rˣ` obtained from `MulHom.unitize`, sending `u` to `f u + (1 - f 1)`. -/
def unitsMap (f : K →ₙ+* R) : Kˣ →* Rˣ :=
  Units.map f.toMulHom.unitize

/-- The underlying ring element of `f.unitsMap u` is `f u + (1 - f 1)`. -/
@[simp]
theorem val_unitsMap (f : K →ₙ+* R) (u : Kˣ) :
    ((f.unitsMap u : Rˣ) : R) = f (u : K) + (1 - f 1) := by
  rw [unitsMap, Units.coe_map, MulHom.unitize_apply, NonUnitalRingHom.coe_toMulHom]

/-- The underlying ring element of `(f.unitsMap u)⁻¹` is `f ↑u⁻¹ + (1 - f 1)`. -/
@[simp]
theorem val_unitsMap_inv (f : K →ₙ+* R) (u : Kˣ) :
    (((f.unitsMap u)⁻¹ : Rˣ) : R) = f ((u⁻¹ : Kˣ) : K) + (1 - f 1) := by
  rw [← map_inv, val_unitsMap]

/-- The induced maps on units compose in the same order as the non-unital ring homomorphisms. -/
@[simp]
theorem unitsMap_comp (g : R →ₙ+* S) (f : K →ₙ+* R) :
    (g.comp f).unitsMap = g.unitsMap.comp f.unitsMap := by
  rw [unitsMap, unitsMap, unitsMap, ← Units.map_comp]
  congr 1
  ext x
  simp only [MonoidHom.comp_apply, MulHom.unitize_apply, NonUnitalRingHom.coe_toMulHom,
    NonUnitalRingHom.comp_apply, map_add, map_sub]
  abel

/-- Injectivity of `f` implies injectivity of the induced homomorphism `f.unitsMap` on units. -/
theorem unitsMap_injective {f : K →ₙ+* R} (hf : Function.Injective f) :
    Function.Injective f.unitsMap := by
  rw [unitsMap]
  refine Units.map_injective ?_
  intro x y hxy
  simp only [MulHom.unitize_apply, NonUnitalRingHom.coe_toMulHom, add_left_inj] at hxy
  exact hf hxy

end Semiring

section Ring

variable {K R : Type*} [Ring K] [Ring R]

/-- When `K` is a ring, the underlying ring element of `f.unitsMap u` equals `1 + f (u - 1)`. -/
theorem val_unitsMap_eq_one_add_sub (f : K →ₙ+* R) (u : Kˣ) :
    ((f.unitsMap u : Rˣ) : R) = 1 + f ((u : K) - 1) := by
  rw [val_unitsMap, map_sub]
  abel

/-- When `K` is a ring, the underlying ring element of `(f.unitsMap u)⁻¹` equals
`1 + f (↑u⁻¹ - 1)`. -/
theorem val_unitsMap_inv_eq_one_add_sub (f : K →ₙ+* R) (u : Kˣ) :
    (((f.unitsMap u)⁻¹ : Rˣ) : R) = 1 + f (((u⁻¹ : Kˣ) : K) - 1) := by
  rw [← map_inv, val_unitsMap_eq_one_add_sub]

/-- The identity non-unital ring homomorphism induces the identity homomorphism on units. -/
@[simp]
theorem unitsMap_id : (NonUnitalRingHom.id K).unitsMap = MonoidHom.id Kˣ := by
  rw [unitsMap, ← Units.map_id]
  congr 1
  ext x
  simp only [MulHom.unitize_apply, NonUnitalRingHom.coe_toMulHom, NonUnitalRingHom.id_apply,
    sub_self, add_zero, MonoidHom.id_apply]

end Ring

end NonUnitalRingHom

namespace RingEquiv

/-- If there is at most one ring homomorphism from `R` to `S`, there is at most one ring
isomorphism from `R` to `S`. -/
instance instSubsingleton {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    [Subsingleton (R →+* S)] : Subsingleton (R ≃+* S) :=
  toRingHom_injective.subsingleton

-- Not `@[simp]`: the left-hand side is headed by `Exists`, which would index under a wildcard key.
/-- A ring isomorphism preserves solvability of the binary quadratic norm equation
`b = x² - a y²`. -/
theorem exists_eq_sq_sub_mul_sq_map_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (a b : R) :
    (∃ x y : S, e b = x ^ 2 - e a * y ^ 2) ↔ ∃ x y : R, b = x ^ 2 - a * y ^ 2 := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨e.symm x, e.symm y, e.injective (by simpa using h)⟩
  · rintro ⟨x, y, h⟩
    exact ⟨e x, e y, by simp [h]⟩

end RingEquiv

namespace RingHom

/-- For a unital ring homomorphism `f : K →+* R` from a semiring to a ring, `unitsMap` on
`f.toNonUnitalRingHom` agrees with `Units.map f.toMonoidHom`. -/
@[simp]
theorem unitsMap_toNonUnitalRingHom {K R : Type*} [Semiring K] [Ring R] (f : K →+* R) :
    f.toNonUnitalRingHom.unitsMap = Units.map f.toMonoidHom := by
  rw [NonUnitalRingHom.unitsMap]
  congr 1
  ext x
  simp [MulHom.unitize_apply]

/-- Viewing a composite ring homomorphism as a monoid homomorphism gives the composite of the
converted monoid homomorphisms. -/
theorem toMonoidHom_comp {R S T : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    [NonAssocSemiring T] (g : S →+* T) (f : R →+* S) :
    (g.comp f).toMonoidHom = g.toMonoidHom.comp f.toMonoidHom :=
  MonoidHom.ext fun _ ↦ by simp [RingHom.toMonoidHom_eq_coe]

/-- If ring homomorphisms `f` and `g` intertwine ring isomorphisms `σ` and `τ`, that is
`g ∘ σ = τ ∘ f`, then they also intertwine the inverses: `f ∘ σ⁻¹ = τ⁻¹ ∘ g`. -/
theorem comp_symm_eq_symm_comp {R R' S S' : Type*} [NonAssocSemiring R] [NonAssocSemiring R']
    [NonAssocSemiring S] [NonAssocSemiring S'] {f : R →+* S} {g : R' →+* S'} {σ : R ≃+* R'}
    {τ : S ≃+* S'} (h : g.comp (σ : R →+* R') = (τ : S →+* S').comp f) :
    f.comp (σ.symm : R' →+* R) = (τ.symm : S' →+* S).comp g :=
  RingHom.ext fun x ↦ τ.injective <| by
    simpa using (RingHom.congr_fun h (σ.symm x)).symm

/-- Two commutative squares of ring homomorphisms side by side form a commutative square. For
example, the composite of two ring homomorphisms intertwining endomorphisms intertwines them. -/
theorem comp_intertwines {R S T R' S' T' : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    [NonAssocSemiring T] [NonAssocSemiring R'] [NonAssocSemiring S'] [NonAssocSemiring T']
    {σ : R →+* R'} {τ : S →+* S'} {υ : T →+* T'} {f : R →+* S} {g : S →+* T} {f' : R' →+* S'}
    {g' : S' →+* T'} (hf : f'.comp σ = τ.comp f) (hg : g'.comp τ = υ.comp g) :
    (g'.comp f').comp σ = υ.comp (g.comp f) := by
  rw [comp_assoc, hf, ← comp_assoc f τ g', hg, comp_assoc]

/-- If two ring homomorphisms `g, g' : R →+* S` into a nontrivial commutative semiring satisfy
`g x ^ d * g' x ^ n = 1` (`d ≠ 0 ∨ n ≠ 0`) on every nonzero element `x` of a nontrivial ring `R`,
then `R` is a domain. -/
theorem isDomain_of_forall_map_pow_mul_map_pow_eq_one {R S : Type*} [Ring R]
    [Nontrivial R] [CommSemiring S] [Nontrivial S] (g g' : R →+* S) {d n : ℕ}
    (hdn : d ≠ 0 ∨ n ≠ 0) (h : ∀ x : R, x ≠ 0 → g x ^ d * g' x ^ n = 1) : IsDomain R :=
  let _ : NoZeroDivisors R := ⟨fun {a b} hab => by_contra fun hne => by
    rw [not_or] at hne
    have h1 : (g a ^ d * g' a ^ n) * (g b ^ d * g' b ^ n) = 1 := by
      rw [h a hne.1, h b hne.2, mul_one]
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, ← map_mul, ← map_mul, hab, map_zero,
      map_zero] at h1
    rcases hdn with hd | hn
    · rw [zero_pow hd, zero_mul] at h1; exact zero_ne_one h1
    · rw [zero_pow hn, mul_zero] at h1; exact zero_ne_one h1⟩
  NoZeroDivisors.to_isDomain R

/-- Given a ring homomorphism `χ : R →+* L` whose image lies in the range of an injective ring
homomorphism `ι : K →+* L`, the unique ring homomorphism `R →+* K` factoring `χ` through `ι`. -/
noncomputable def codRestrictOfInjective {R K L : Type*} [NonAssocSemiring R] [NonAssocSemiring K]
    [NonAssocSemiring L] (χ : R →+* L) (ι : K →+* L) (hι : Function.Injective ι)
    (h : ∀ x, ∃ y, ι y = χ x) : R →+* K :=
  (RingEquiv.ofLeftInverseS (Function.leftInverse_invFun hι)).symm.toRingHom.comp
    (χ.codRestrict ι.rangeS h)

/-- Pointwise defining property of `RingHom.codRestrictOfInjective`:
`ι (χ.codRestrictOfInjective ι hι h x) = χ x`. -/
@[simp]
theorem codRestrictOfInjective_comp_apply {R K L : Type*} [NonAssocSemiring R] [NonAssocSemiring K]
    [NonAssocSemiring L] (χ : R →+* L) (ι : K →+* L) (hι : Function.Injective ι)
    (h : ∀ x, ∃ y, ι y = χ x) (x : R) :
    ι (χ.codRestrictOfInjective ι hι h x) = χ x := by
  simp only [codRestrictOfInjective, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, RingEquiv.ofLeftInverseS_symm_apply]
  exact Function.invFun_eq (h x)

/-- Bundled factoring property of `RingHom.codRestrictOfInjective`:
`ι.comp (χ.codRestrictOfInjective ι hι h) = χ`. -/
@[simp]
theorem codRestrictOfInjective_comp {R K L : Type*} [NonAssocSemiring R] [NonAssocSemiring K]
    [NonAssocSemiring L] (χ : R →+* L) (ι : K →+* L) (hι : Function.Injective ι)
    (h : ∀ x, ∃ y, ι y = χ x) :
    ι.comp (χ.codRestrictOfInjective ι hι h) = χ :=
  RingHom.ext (codRestrictOfInjective_comp_apply χ ι hι h)

/-- Uniqueness of `RingHom.codRestrictOfInjective`: any ring homomorphism `φ : R →+* K` satisfying
`ι.comp φ = χ` equals `χ.codRestrictOfInjective ι hι h`. -/
theorem eq_codRestrictOfInjective {R K L : Type*} [NonAssocSemiring R] [NonAssocSemiring K]
    [NonAssocSemiring L] (χ : R →+* L) (ι : K →+* L) (hι : Function.Injective ι)
    (h : ∀ x, ∃ y, ι y = χ x) (φ : R →+* K) (hφ : ι.comp φ = χ) :
    φ = χ.codRestrictOfInjective ι hι h :=
  (RingHom.cancel_left hι).mp (hφ.trans (codRestrictOfInjective_comp χ ι hι h).symm)

end RingHom
