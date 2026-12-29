/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Hom
import TauCeti.Algebra.Ring.Involution
import TauCeti.Algebra.Ring.Units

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

For self-adjoint `A` and `ω`, elements `M` and `B` with `M * B = A` satisfy the energy identity
`A - star (1 - ω • B) * A * (1 - ω • B) = star B * (ω • (M + star M) - (ω * ω) • A) * B` of a
relaxed splitting. For square matrices, `star` is the conjugate transpose, and this identity gives
the energy identities of the Householder–John theorem and of the successive over-relaxation
iteration.

Preservation of self-adjoint squares by an additive homomorphism also implies preservation
of anticommutators on the self-adjoint part when the codomain has cancellative addition.
Finally, in a star module over a star division ring `L` with nontrivial involution, any element `w`
satisfying `w = x • star w` for some `x : L` becomes self-adjoint after scaling by a unit `y : Lˣ`.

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
* `IsSelfAdjoint.sub_star_one_sub_smul_mul_mul_one_sub_smul`: the identity
  `A - star (1 - ω • B) * A * (1 - ω • B) = star B * (ω • (M + star M) - (ω * ω) • A) * B` for
  self-adjoint `A` and `ω` and `M * B = A`.
* `IsSelfAdjoint.mul_sub_mul_of_mem_skewAdjoint`: the commutator `ξ H - H ξ` of a skew-adjoint
  `ξ` with a self-adjoint `H` is self-adjoint.
* `IsSelfAdjoint.eq_zero_of_mem_skewAdjoint`: if `2` is invertible in the scalars, an element
  that is both self-adjoint and skew-adjoint is zero.
* `Units.inv_mem_skewAdjoint`: the inverse of a skew-adjoint unit is skew-adjoint.
* `Units.isSelfAdjoint_coe_inv`, `Units.isSelfAdjoint_coe_inv_iff`: the inverse of a self-adjoint
  unit is self-adjoint, and conversely.
* `Units.star_mul_inv_star_of_star_eq_neg`: in a commutative star ring, for a skew-adjoint `a`
  and a unit `u`, `star (a (star u)⁻¹) = -a u⁻¹`.
* `Units.star_coe_map_eq_neg`: a star-preserving ring map preserves skew-adjoint units.
* `TauCeti.exists_unit_star_eq_neg`: a division ring with nontrivial involution has a skew-adjoint
  unit.
* `TauCeti.exists_isSelfAdjoint_unit_smul`: in a star module over a star division ring `L` with
  nontrivial involution, any element `w` with `w = x • star w` becomes self-adjoint after scaling
  by a unit `y : Lˣ`.
* `TauCeti.star_algebraMap_inv_of_star_eq_neg`: over a field with involution, the image of `x⁻¹`
  under `algebraMap` is skew-adjoint if `x` is.
* `IsSelfAdjoint.eq_zero_of_add_smul_eq_zero`: if `2` is invertible in the scalars, `p` and `q`
  are self-adjoint and `t` is a skew-adjoint unit, then `p + t • q = 0` forces `p = q = 0`.
* `IsSelfAdjoint.eq_of_mul_eq_right`: uniqueness from mutual multiplication identities.
* `TauCeti.infinite_selfAdjoint`: an infinite commutative ring without zero divisors has
  infinitely many self-adjoint elements.
* `TauCeti.isSelfAdjoint_neg_fact`: packages `Fact (IsSelfAdjoint (-x))` from
  `Fact (IsSelfAdjoint x)`.
* `IsSelfAdjoint.mulSkewAdjoint`, `IsSelfAdjoint.coe_mulSkewAdjoint`: left multiplication of a
  skew-adjoint element by a self-adjoint element in a non-unital non-associative commutative star
  ring.
* `AddMonoidHom.map_mul_add_mul_of_isSelfAdjoint`: polarization of the self-adjoint square law.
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

/-- A self-adjoint unit in a nontrivial star-ordered ring has nonzero sum with its inverse. -/
theorem IsSelfAdjoint.val_add_val_inv_ne_zero {R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Nontrivial R] {q : Rˣ} (hq : IsSelfAdjoint (q : R)) :
    (q : R) + ↑q⁻¹ ≠ 0 := by
  apply right_ne_zero_of_mul (a := (q : R))
  rw [q.val_mul_val_add_val_inv]
  exact (add_pos_of_pos_of_nonneg zero_lt_one hq.sq_nonneg).ne'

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

/-- The energy identity of a relaxed splitting: if `A` and `ω` are self-adjoint and `M * B = A`,
then `A - star (1 - ω • B) * A * (1 - ω • B) = star B * (ω • (M + star M) - (ω * ω) • A) * B`. -/
theorem IsSelfAdjoint.sub_star_one_sub_smul_mul_mul_one_sub_smul {S T : Type*} [Monoid S]
    [Star S] [Ring T] [StarRing T] [DistribMulAction S T] [StarModule S T] [IsScalarTower S T T]
    [SMulCommClass S T T] {A M B : T} (hA : IsSelfAdjoint A) (hMB : M * B = A) {ω : S}
    (hω : IsSelfAdjoint ω) :
    A - star (1 - ω • B) * A * (1 - ω • B) = star B * (ω • (M + star M) - (ω * ω) • A) * B := by
  -- `star B * A = star B * M * B` and `A * B = star B * star M * B`, from `M * B = A` and
  -- `star A = A`.
  have hBA : ω • (star B * A) = ω • (star B * M * B) := by rw [mul_assoc, hMB]
  have hAB : ω • (A * B) = ω • (star B * star M * B) := by
    conv_lhs => rw [← hA.star_eq, ← hMB, star_mul]
  calc A - star (1 - ω • B) * A * (1 - ω • B)
      = ω • (A * B) + ω • (star B * A) - (ω * ω) • (star B * A * B) := by
        simp only [star_sub, star_one, star_smul, hω.star_eq, sub_mul, mul_sub, one_mul, mul_one,
          smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_smul]
        abel
    _ = star B * (ω • (M + star M) - (ω * ω) • A) * B := by
        rw [hAB, hBA]
        simp only [smul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
          mul_assoc]
        abel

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

/-- The inverse of a self-adjoint unit is self-adjoint. -/
theorem Units.isSelfAdjoint_coe_inv {R : Type*} [Monoid R] [StarMul R] {u : Rˣ}
    (hu : IsSelfAdjoint (u : R)) : IsSelfAdjoint ((u⁻¹ : Rˣ) : R) :=
  hu.of_mul_eq_one u.mul_inv

/-- A unit is self-adjoint exactly when its inverse is. -/
@[simp]
theorem Units.isSelfAdjoint_coe_inv_iff {R : Type*} [Monoid R] [StarMul R] {u : Rˣ} :
    IsSelfAdjoint ((u⁻¹ : Rˣ) : R) ↔ IsSelfAdjoint (u : R) :=
  ⟨fun h ↦ inv_inv u ▸ Units.isSelfAdjoint_coe_inv h, Units.isSelfAdjoint_coe_inv⟩

/-- In a commutative star ring, for a skew-adjoint `a` (`star a = -a`) and a unit `u`,
`star (a (star u)⁻¹) = -a u⁻¹`. -/
theorem Units.star_mul_inv_star_of_star_eq_neg {R : Type*} [CommRing R] [StarRing R] {a : R}
    (ha : star a = -a) (u : Rˣ) : star (a * ↑(star u)⁻¹) = -a * ↑u⁻¹ := by
  rw [star_mul', ha, ← Units.coe_star_inv, star_star, mul_comm]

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

/-- A division ring with a nontrivial involution has a nonzero skew-adjoint element. For complex
conjugation on a CM field this is a purely imaginary unit. -/
theorem exists_unit_star_eq_neg {F : Type*} [DivisionRing F] [StarRing F]
    (hstar : ∃ z : F, star z ≠ z) : ∃ j : Fˣ, star (j : F) = -j := by
  obtain ⟨z, hz⟩ := hstar
  exact ⟨Units.mk0 (z - star z) (sub_ne_zero.mpr hz.symm), by simp⟩

/-- In a star module `A` over a star division ring `L` with nontrivial involution, any `w : A`
satisfying `w = x • star w` for some `x : L` becomes self-adjoint after scaling by a unit `y : Lˣ`.

Adapted from `New.exists_isSelfAdjoint_principalIdele_mul` in
`src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from
finite adeles of a CM field to an arbitrary star module over a star division ring. -/
theorem exists_isSelfAdjoint_unit_smul {L A : Type*} [DivisionRing L] [StarRing L]
    [AddCommMonoid A] [StarAddMonoid A] [Module L A] [StarModule L A]
    (hstar : ∃ z : L, star z ≠ z) {x : L} {w : A} (hw : w = x • star w) :
    ∃ y : Lˣ, IsSelfAdjoint ((y : L) • w) := by
  have h_star : star x • w = star w := by
    simpa only [star_smul, star_star] using (congrArg star hw).symm
  obtain ⟨d, hd⟩ := hstar
  obtain ⟨z, hz⟩ := exists_add_mul_apply_ne_zero (star_one L) hd x
  refine ⟨Units.mk0 (star (z + x * star z)) (star_ne_zero.mpr hz), ?_⟩
  have h_scalar : (Units.mk0 (star (z + x * star z)) (star_ne_zero.mpr hz) : L) =
      star z + z * star x := by
    simp only [Units.val_mk0, star_add, star_mul, star_star]
  rw [h_scalar, add_smul, mul_smul, h_star]
  simpa only [star_smul, star_star] using IsSelfAdjoint.add_star_self (star z • w)

/-- The image of a skew-adjoint scalar under `algebraMap` is skew-adjoint. -/
theorem algebraMap_mem_skewAdjoint {R A : Type*} [CommRing R] [StarRing R] [Ring A] [StarRing A]
    [Algebra R A] [StarModule R A] {t : R} (ht : t ∈ skewAdjoint R) :
    algebraMap R A t ∈ skewAdjoint A := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (IsSelfAdjoint.one A).smul_mem_skewAdjoint ht

/-- The image of the inverse of a skew-adjoint scalar under `algebraMap` is skew-adjoint. -/
theorem star_algebraMap_inv_of_star_eq_neg {K A : Type*} [Field K] [StarRing K] [Ring A]
    [StarRing A] [Algebra K A] [StarModule K A] {x : K} (hx : star x = -x) :
    star (algebraMap K A x⁻¹) = -algebraMap K A x⁻¹ :=
  skewAdjoint.mem_iff.1 <| algebraMap_mem_skewAdjoint <| skewAdjoint.mem_iff.2 <| by
    rw [star_inv₀, hx, inv_neg]

end TauCeti

/-- Left multiplication of a skew-adjoint element by a self-adjoint element in a non-unital
non-associative commutative star ring. -/
def IsSelfAdjoint.mulSkewAdjoint {A : Type*} [NonUnitalNonAssocCommRing A] [StarRing A] {u : A}
    (hu : IsSelfAdjoint u) (β : skewAdjoint A) : skewAdjoint A :=
  ⟨u * β, by rw [skewAdjoint.mem_iff, star_mul, hu.star_eq, skewAdjoint.star_val_eq, neg_mul,
    mul_comm]⟩

/-- The underlying element of `hu.mulSkewAdjoint β` is `u * β`. -/
@[simp]
theorem IsSelfAdjoint.coe_mulSkewAdjoint {A : Type*} [NonUnitalNonAssocCommRing A] [StarRing A]
    {u : A} (hu : IsSelfAdjoint u) (β : skewAdjoint A) :
    (hu.mulSkewAdjoint β : A) = u * β :=
  (rfl)

namespace AddMonoidHom

/-- An additive homomorphism preserving self-adjoint squares preserves anticommutators of
self-adjoint elements when addition in the codomain is cancellative. -/
theorem map_mul_add_mul_of_isSelfAdjoint
    {A B : Type*} [NonUnitalNonAssocSemiring A] [StarAddMonoid A]
    [NonUnitalNonAssocSemiring B] [IsCancelAdd B] (f : A →+ B)
    (hf : ∀ x, IsSelfAdjoint x → f (x * x) = f x * f x)
    {x y : A} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    f (x * y + y * x) = f x * f y + f y * f x :=
  AddHomClass.map_mul_add_mul_of_map_mul_self f (hf x hx) (hf y hy) (hf (x + y) (hx.add hy))

end AddMonoidHom
