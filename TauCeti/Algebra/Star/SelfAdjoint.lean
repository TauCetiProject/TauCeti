/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Nilpotent self-adjoint elements, anticommutation and star transposition

In a star monoid with zero whose star is proper (`IsProperStar`: `star x * x = 0` forces
`x = 0`), such as a matrix ring over a star-ordered ring like `ℝ` or `ℂ`, a self-adjoint element
`x` with `x * x = star x * x = 0` is zero. Since the powers of a self-adjoint element are
self-adjoint, peeling off squares shows that a nilpotent self-adjoint element is zero. This is
what rules out nonzero nilpotent ideals in an algebra of matrices closed under conjugate
transposition.

In a star ring, taking adjoints shows that an element anticommuting with a self-adjoint `γ` has an
adjoint anticommuting with `γ`, as needed for gradings. Similarly, taking stars transposes
one-sided relations with a self-adjoint element: `x * q = x` becomes `q * x = x` for self-adjoint
`x`, and `q * u = 0` becomes `star u * q = 0`. For a self-adjoint `p`, the
element `2 p - 1` is again self-adjoint, and its commutator `ξ p - p ξ` with a skew-adjoint `ξ`
is self-adjoint. For a self-adjoint `x` in an additive group with a star-additive involution,
`Fact (IsSelfAdjoint (-x))` is packaged from `Fact (IsSelfAdjoint x)`.

An infinite commutative ring without zero divisors has infinitely many self-adjoint elements: if
the involution is the identity every element is self-adjoint, and otherwise, for `z` not fixed by
`star`, an element `x` is determined by the self-adjoint elements `x + star x` and
`z * x + star (z * x)`.

Preservation of self-adjoint squares by an additive homomorphism also implies preservation
of anticommutators on the self-adjoint part when the codomain has cancellative addition.

## Main results

* `IsSelfAdjoint.eq_zero_of_isNilpotent`: a nilpotent self-adjoint element is zero.
* `IsSelfAdjoint.of_add_right`: if `e + x` and `e` are self-adjoint, then so is `x`.
* `IsSelfAdjoint.mul_star_eq_neg_star_mul`: if `γ * x = -(x * γ)` for a self-adjoint `γ`, then
  `γ * star x = -(star x * γ)`.
* `IsSelfAdjoint.mul_eq_right_of_mul_eq_left`: for self-adjoint `x` and `q`, `x * q = x` implies
  `q * x = x`.
* `IsSelfAdjoint.star_mul_eq_zero_of_mul_eq_zero`: for self-adjoint `q`, `q * u = 0` implies
  `star u * q = 0`.
* `IsSelfAdjoint.two_mul_sub_one`: `2 p - 1` is self-adjoint for a self-adjoint `p`.
* `IsSelfAdjoint.of_mul_eq_one`: a right inverse of a self-adjoint element is self-adjoint.
* `IsSelfAdjoint.mul_sub_mul_of_mem_skewAdjoint`: the commutator `ξ H - H ξ` of a skew-adjoint
  `ξ` with a self-adjoint `H` is self-adjoint.
* `IsSelfAdjoint.eq_zero_of_mem_skewAdjoint`: if `2` is invertible in the scalars, an element
  that is both self-adjoint and skew-adjoint is zero.
* `Units.inv_mem_skewAdjoint`: the inverse of a skew-adjoint unit is skew-adjoint.
* `Units.star_coe_map_eq_neg`: a star-preserving ring map preserves skew-adjoint units.
* `IsSelfAdjoint.eq_zero_of_add_smul_eq_zero`: if `2` is invertible in the scalars, `p` and `q`
  are self-adjoint and `t` is a skew-adjoint unit, then `p + t • q = 0` forces `p = q = 0`.
* `IsSelfAdjoint.eq_of_mul_eq_right`: uniqueness from mutual multiplication identities.
* `TauCeti.infinite_selfAdjoint`: an infinite commutative ring without zero divisors has
  infinitely many self-adjoint elements.
* `TauCeti.selfAdjointProdEquiv`: over a field `k` with a nontrivial involution (`star a ≠ a`),
  `(x, y) ↦ x + a * y` is a bijection `selfAdjoint k × selfAdjoint k ≃ k`, with `@[simp]`
  coordinate formulas (`selfAdjointProdEquiv_apply`, `coe_selfAdjointProdEquiv_symm_fst`,
  `coe_selfAdjointProdEquiv_symm_snd`).
* `TauCeti.natCard_selfAdjoint_sq`: `Nat.card (selfAdjoint k) ^ 2 = Nat.card k` whenever `k` is a
  field with a nontrivial involution.
* `TauCeti.not_isSquare_neg_one_selfAdjoint`: in a commutative ring without zero divisors whose
  involution moves a square root of `-1`, `-1` is not a square in `selfAdjoint k`.
* `TauCeti.isSelfAdjoint_neg_fact`: packages `Fact (IsSelfAdjoint (-x))` from
  `Fact (IsSelfAdjoint x)`.
* `AddMonoidHom.map_mul_add_mul_of_isSelfAdjoint`: polarization of the self-adjoint square law.

## Provenance

`TauCeti.selfAdjointProdEquiv`, `TauCeti.natCard_selfAdjoint_sq`, and
`TauCeti.not_isSquare_neg_one_selfAdjoint` are adapted from `New.card_selfAdjoint` in
`grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to arbitrary nontrivial
field involutions (`selfAdjointProdEquiv`, `natCard_selfAdjoint_sq`) and commutative rings without
zero divisors (`not_isSquare_neg_one_selfAdjoint`).
-/

public section

section Nilpotent

variable {R : Type*} [MonoidWithZero R] [StarMul R] [IsProperStar R]

/-- **A nilpotent self-adjoint element is zero** when the star is proper. Some such hypothesis is
needed: over `ZMod 2` the symmetric matrix `!![1, 1; 1, 1]` squares to zero. -/
theorem IsSelfAdjoint.eq_zero_of_isNilpotent {x : R} (hx : IsSelfAdjoint x)
    (hnil : IsNilpotent x) : x = 0 := by
  obtain ⟨m, hm⟩ := hnil
  -- `x ^ 2 ^ (j + 1) = star (x ^ 2 ^ j) * x ^ 2 ^ j`, so each vanishing power of the form `2 ^ j`
  -- forces the previous one to vanish
  have key (j : ℕ) (hj : x ^ 2 ^ j = 0) : x = 0 := by
    induction j with
    | zero => simpa using hj
    | succ j ih =>
      refine ih (star_mul_self_eq_zero.mp ?_)
      rwa [(hx.pow (2 ^ j)).star_eq, ← pow_add, ← two_mul, ← pow_succ']
  exact key m (pow_eq_zero_of_le m.lt_two_pow_self.le hm)

end Nilpotent

/-- If `e + x` and `e` are self-adjoint, then so is `x`. -/
theorem IsSelfAdjoint.of_add_right {R : Type*} [AddCommGroup R] [StarAddMonoid R] {e x : R}
    (hex : IsSelfAdjoint (e + x)) (he : IsSelfAdjoint e) : IsSelfAdjoint x := by
  simpa using hex.sub he

/-- An element anticommuting with a self-adjoint `γ` has an adjoint anticommuting with `γ`. -/
theorem IsSelfAdjoint.mul_star_eq_neg_star_mul {R : Type*} [NonUnitalNonAssocRing R]
    [StarRing R] {γ x : R} (hγ : IsSelfAdjoint γ) (h : γ * x = -(x * γ)) :
    γ * star x = -(star x * γ) := by
  have h' := congrArg star h
  rw [star_mul, star_neg, star_mul, hγ.star_eq] at h'
  rw [h', neg_neg]

/-- For self-adjoint `x` and `q`, taking stars turns `x * q = x` into `q * x = x`. -/
theorem IsSelfAdjoint.mul_eq_right_of_mul_eq_left {R : Type*} [Mul R] [StarMul R] {x q : R}
    (hx : IsSelfAdjoint x) (hq : IsSelfAdjoint q) (h : x * q = x) : q * x = x := by
  simpa only [star_mul, hq.star_eq, hx.star_eq] using congrArg star h

/-- For self-adjoint `q`, taking stars turns `q * u = 0` into `star u * q = 0`. -/
theorem IsSelfAdjoint.star_mul_eq_zero_of_mul_eq_zero {R : Type*} [NonUnitalNonAssocSemiring R]
    [StarRing R] {q u : R} (hq : IsSelfAdjoint q) (h : q * u = 0) : star u * q = 0 := by
  simpa only [star_mul, hq.star_eq, star_zero] using congrArg star h

/-- For a self-adjoint `p`, `2 p - 1` is self-adjoint. -/
theorem IsSelfAdjoint.two_mul_sub_one {R : Type*} [Ring R] [StarRing R] {p : R}
    (hp : IsSelfAdjoint p) : IsSelfAdjoint (2 * p - 1) := by
  rw [two_mul]
  exact (hp.add hp).sub (.one _)

/-- A right inverse of a self-adjoint element is self-adjoint. -/
theorem IsSelfAdjoint.of_mul_eq_one {A : Type*} [Monoid A] [StarMul A] {R Rinv : A}
    (hR : IsSelfAdjoint R) (hRRinv : R * Rinv = 1) : IsSelfAdjoint Rinv := by
  have hstar : star Rinv * R = 1 := by
    simpa only [star_mul, hR.star_eq, star_one] using congrArg star hRRinv
  exact left_inv_eq_right_inv hstar hRRinv

/-- The commutator `ξ H - H ξ` of a skew-adjoint `ξ` with a self-adjoint `H` is self-adjoint. -/
theorem IsSelfAdjoint.mul_sub_mul_of_mem_skewAdjoint {R : Type*} [NonUnitalRing R] [StarRing R]
    {ξ H : R} (hH : IsSelfAdjoint H) (hξ : ξ ∈ skewAdjoint R) : IsSelfAdjoint (ξ * H - H * ξ) := by
  simp [IsSelfAdjoint, hH.star_eq, skewAdjoint.mem_iff.mp hξ, neg_add_eq_sub]

/-- If `2` is invertible in a ring of scalars, an element that is both self-adjoint and
skew-adjoint is zero. -/
theorem IsSelfAdjoint.eq_zero_of_mem_skewAdjoint (R : Type*) {A : Type*} [Semiring R]
    [Invertible (2 : R)] [AddCommGroup A] [Module R A] [StarAddMonoid A] {x : A}
    (hx : IsSelfAdjoint x) (h : x ∈ skewAdjoint A) : x = 0 := by
  have hxx : x + x = 0 := by
    rw [skewAdjoint.mem_iff, hx.star_eq, eq_neg_iff_add_eq_zero] at h
    exact h
  rw [← one_smul R x, ← invOf_mul_self (2 : R), mul_smul, two_smul, hxx, smul_zero]

/-- A ring homomorphism commuting with the involutions maps a unit `j` with `star j = -j` to a unit
with the same property. This is the condition on the parameter `j` of the unipotent elements of a
splitting (`TauCeti.IsotropicSplitting.unipotent`) after base change. -/
theorem Units.star_coe_map_eq_neg {R S : Type*} [Ring R] [StarRing R] [Ring S]
    [StarRing S] {f : R →+* S} (hf : ∀ r, f (star r) = star (f r)) {j : Rˣ}
    (hj : star (j : R) = -j) :
    star ((Units.map (f : R →* S) j : Sˣ) : S) = -(Units.map (f : R →* S) j : Sˣ) := by
  rw [Units.coe_map, MonoidHom.coe_ofClass, ← hf, hj, map_neg]

/-- The inverse of a skew-adjoint unit is skew-adjoint. -/
theorem Units.inv_mem_skewAdjoint {R : Type*} [Ring R] [StarRing R] {u : Rˣ}
    (hu : (u : R) ∈ skewAdjoint R) : ((u⁻¹ : Rˣ) : R) ∈ skewAdjoint R := by
  rw [skewAdjoint.mem_iff] at hu ⊢
  rw [← neg_eq_iff_eq_neg]
  refine Units.eq_inv_of_mul_eq_one_left ?_
  rw [mul_neg, ← neg_mul, ← hu, ← star_mul, Units.inv_mul, star_one]

/-- **Self-adjoint coordinates along a skew-adjoint unit are unique**: if `2` is invertible in the
scalars, `p` and `q` are self-adjoint and `t` is a skew-adjoint unit, then `p + t • q = 0` forces
`p = 0` and `q = 0`. -/
theorem IsSelfAdjoint.eq_zero_of_add_smul_eq_zero (R : Type*) {E A : Type*} [Semiring R]
    [Invertible (2 : R)] [Ring E] [StarRing E] [AddCommGroup A] [Module R A] [Module E A]
    [StarAddMonoid A] [StarModule E A] {p q : A} {t : Eˣ} (hp : IsSelfAdjoint p)
    (hq : IsSelfAdjoint q) (ht : (t : E) ∈ skewAdjoint E) (h : p + (t : E) • q = 0) :
    p = 0 ∧ q = 0 := by
  have hp0 : p = 0 := hp.eq_zero_of_mem_skewAdjoint R <| by
    rw [eq_neg_of_add_eq_zero_left h]
    exact neg_mem (hq.smul_mem_skewAdjoint ht)
  rw [hp0, zero_add] at h
  exact ⟨hp0, by rw [← one_smul E q, ← t.inv_mul, mul_smul, h, smul_zero]⟩

/-- Two self-adjoint elements agreeing in range with an element `e` are equal.
For idempotents in a ring, the equations express equality of their principal right ideals. -/
theorem IsSelfAdjoint.eq_of_mul_eq_right {A : Type*} [Semigroup A] [StarMul A] {e p q : A}
    (hp : IsSelfAdjoint p) (hq : IsSelfAdjoint q)
    (hep : e * p = p) (hpe : p * e = e) (heq : e * q = q) (hqe : q * e = e) :
    p = q := by
  have hpq : p * q = q := by rw [← heq, ← mul_assoc, hpe, heq]
  have hqp : q * p = p := by rw [← hep, ← mul_assoc, hqe, hep]
  have hpq' : q * p = q := by
    simpa only [star_mul, hp.star_eq, hq.star_eq] using congrArg star hpq
  exact hqp.symm.trans hpq'

namespace TauCeti

/-- Package `IsSelfAdjoint (-x)` as a `Fact` from `Fact (IsSelfAdjoint x)`. Kept as a theorem
rather than a global instance (for use via `have` or `attribute [local instance]`) so
`Fact (IsSelfAdjoint ?x)` cannot loop on `-?y`. -/
theorem isSelfAdjoint_neg_fact {R : Type*} [AddGroup R] [StarAddMonoid R] (x : R)
    [h : Fact (IsSelfAdjoint x)] : Fact (IsSelfAdjoint (-x)) :=
  ⟨h.out.neg⟩

/-- An infinite commutative ring without zero divisors has infinitely many self-adjoint
elements. -/
theorem infinite_selfAdjoint {R : Type*} [CommRing R] [NoZeroDivisors R] [StarRing R]
    [Infinite R] : Infinite (selfAdjoint R) := by
  by_cases h : ∃ z : R, star z ≠ z
  · obtain ⟨z, hz⟩ := h
    -- An element `x` is determined by the self-adjoint elements `x + star x` and
    -- `z * x + star (z * x)`.
    let T : R → selfAdjoint R := fun x ↦ ⟨x + star x, IsSelfAdjoint.add_star_self x⟩
    have hinj : Function.Injective (fun x ↦ (T x, T (z * x))) := by
      intro x y hxy
      have h₁ : x + star x = y + star y := congrArg (fun p ↦ (p.1 : R)) hxy
      have h₂ : z * x + star z * star x = z * y + star z * star y := by
        simpa only [T, star_mul'] using congrArg (fun p ↦ (p.2 : R)) hxy
      exact mul_left_cancel₀ (sub_ne_zero.mpr hz.symm) (by linear_combination h₂ - star z * h₁)
    have : Infinite (selfAdjoint R × selfAdjoint R) := Infinite.of_injective _ hinj
    exact (infinite_prod.mp inferInstance).elim And.left And.right
  · -- If `star` is the identity, every element is self-adjoint.
    push Not at h
    exact Infinite.of_injective (fun x : R ↦ (⟨x, h x⟩ : selfAdjoint R))
      fun _ _ hxy ↦ congrArg Subtype.val hxy

section InvolutionCard

/-- If a field `k` has a ring involution moving `a : k` (`star a ≠ a`), then
`(x, y) ↦ (x : k) + a * (y : k)` is a bijection `selfAdjoint k × selfAdjoint k ≃ k`, valid in all
characteristics. -/
def selfAdjointProdEquiv {k : Type*} [Field k] [StarRing k] {a : k} (ha : star a ≠ a) :
    selfAdjoint k × selfAdjoint k ≃ k :=
  have hd : a - star a ≠ 0 := sub_ne_zero.mpr ha.symm
  let toF : selfAdjoint k × selfAdjoint k → k := fun p ↦ (p.1 : k) + a * (p.2 : k)
  let invFst : k → selfAdjoint k := fun z ↦
    ⟨(a * star z - star a * z) / (a - star a), selfAdjoint.mem_iff.mpr <| by
      simp only [star_div₀, star_sub, star_mul', star_star]
      rw [mul_comm (star a) z, mul_comm z (star a), ← neg_sub (a * star z) (star a * z),
        ← neg_sub a (star a), neg_div_neg_eq]⟩
  let invSnd : k → selfAdjoint k := fun z ↦
    ⟨(z - star z) / (a - star a), selfAdjoint.mem_iff.mpr <| by
      simp only [star_div₀, star_sub, star_star]
      rw [← neg_sub z (star z), ← neg_sub a (star a), neg_div_neg_eq]⟩
  let invF : k → selfAdjoint k × selfAdjoint k := fun z ↦ (invFst z, invSnd z)
  { toFun := toF
    invFun := invF
    left_inv := by
      rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      apply Prod.ext <;> apply Subtype.ext
      · simp only [invF, invFst, toF, star_add, star_mul', hx.star_eq, hy.star_eq]
        field_simp [hd]
        ring
      · simp only [invF, invSnd, toF, star_add, star_mul', hx.star_eq, hy.star_eq]
        field_simp [hd]
        ring
    right_inv := fun z ↦ by
      simp only [toF, invF, invFst, invSnd]
      field_simp [hd]
      ring }

/-- Forward formula for `selfAdjointProdEquiv`: `(x, y) ↦ (x : k) + a * (y : k)`. -/
@[simp]
theorem selfAdjointProdEquiv_apply {k : Type*} [Field k] [StarRing k] {a : k} (ha : star a ≠ a)
    (p : selfAdjoint k × selfAdjoint k) :
    selfAdjointProdEquiv ha p = (p.1 : k) + a * (p.2 : k) := by
  rw [selfAdjointProdEquiv]
  rfl

/-- First coordinate of the inverse of `selfAdjointProdEquiv`. -/
@[simp]
theorem coe_selfAdjointProdEquiv_symm_fst {k : Type*} [Field k] [StarRing k] {a : k}
    (ha : star a ≠ a) (z : k) :
    (((selfAdjointProdEquiv ha).symm z).1 : k) = (a * star z - star a * z) / (a - star a) := by
  rw [selfAdjointProdEquiv]
  rfl

/-- Second coordinate of the inverse of `selfAdjointProdEquiv`. -/
@[simp]
theorem coe_selfAdjointProdEquiv_symm_snd {k : Type*} [Field k] [StarRing k] {a : k}
    (ha : star a ≠ a) (z : k) :
    (((selfAdjointProdEquiv ha).symm z).2 : k) = (z - star z) / (a - star a) := by
  rw [selfAdjointProdEquiv]
  rfl

/-- If a field `k` has a nontrivial ring involution, then
`Nat.card (selfAdjoint k) ^ 2 = Nat.card k`. -/
theorem natCard_selfAdjoint_sq {k : Type*} [Field k] [StarRing k] (h : ∃ a : k, star a ≠ a) :
    Nat.card (selfAdjoint k) ^ 2 = Nat.card k := by
  obtain ⟨a, ha⟩ := h
  rw [sq, ← Nat.card_prod]
  exact Nat.card_congr (selfAdjointProdEquiv ha)

/-- In a commutative ring `k` without zero divisors, if a ring involution moves a square root `i`
of `-1`, then `-1` is not a square in `selfAdjoint k`. -/
theorem not_isSquare_neg_one_selfAdjoint {k : Type*} [CommRing k] [NoZeroDivisors k] [StarRing k]
    {i : k} (hi_sq : i * i = -1) (hi_moved : star i ≠ i) :
    ¬IsSquare (-1 : selfAdjoint k) := by
  rintro ⟨⟨x, hx⟩, hx_sq⟩
  have hx_val : x * x = (-1 : k) := by
    have hval := congrArg Subtype.val hx_sq
    simp only [selfAdjoint.val_mul, AddSubgroup.coe_neg] at hval
    exact hval.symm
  have hx_eq : x * x = i * i := hx_val.trans hi_sq.symm
  rcases mul_self_eq_mul_self_iff.mp hx_eq with rfl | rfl
  · exact hi_moved hx.star_eq
  · exact hi_moved (by simpa only [star_neg, neg_inj] using hx.star_eq)

end InvolutionCard

end TauCeti

namespace AddMonoidHom

/-- An additive homomorphism preserving self-adjoint squares preserves anticommutators of
self-adjoint elements when addition in the codomain is cancellative. -/
theorem map_mul_add_mul_of_isSelfAdjoint
    {A B : Type*} [NonUnitalNonAssocSemiring A] [StarAddMonoid A]
    [NonUnitalNonAssocSemiring B] [IsCancelAdd B] (f : A →+ B)
    (hf : ∀ x, IsSelfAdjoint x → f (x * x) = f x * f x)
    {x y : A} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    f (x * y + y * x) = f x * f y + f y * f x := by
  have h := hf (x + y) (hx.add hy)
  simp only [add_mul, mul_add, map_add, hf x hx, hf y hy] at h
  rw [map_add]
  -- Collect the two common square terms on the left before cancelling them.
  apply add_left_cancel (a := f x * f x + f y * f y)
  convert h using 1 <;> ac_rfl

end AddMonoidHom
