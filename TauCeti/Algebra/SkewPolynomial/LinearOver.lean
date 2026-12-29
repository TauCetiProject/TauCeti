/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import TauCeti.Algebra.SkewPolynomial.Expand
public import TauCeti.FieldTheory.Finite.LinearOver
import TauCeti.Algebra.SkewPolynomial.Coeff
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.LinearPow
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Twisted polynomials over a finite field and linear polynomials

Let `K` be a finite field with `q` elements and `R` a commutative `K`-algebra. The ring `R{τ}` of
twisted polynomials is Mathlib's `SkewPolynomial R` for an action of `Multiplicative ℕ` whose
generator acts by `a ↦ a ^ q`, so that `τ * a = a ^ q * τ`. Its element `f = ∑ aᵢ τⁱ` acts on every
commutative `R`-algebra by the twisted evaluation `x ↦ ∑ aᵢ x ^ q ^ i`
(`SkewPolynomial.twistedEval`).

This action is `K`-linear and turns products into composition. At the variable of `R[X]` it
identifies `R{τ}` with the `K`-linear polynomials (`Polynomial.IsLinearOver`), the polynomials with
`f(X + Y) = f(X) + f(Y)` and `f(c X) = c f(X)` for `c ∈ K`, under addition and composition. The
derivative of `∑ aᵢ X ^ q ^ i` is the constant `a₀`, so it is separable exactly when `a₀` is a unit.

If `q = p ^ r`, then `R{τ}` embeds by `τ ↦ F ^ r` in the ring `R{F}` of twisted polynomials
with `F * a = a ^ p * F` (`SkewPolynomial.expandRingHom`). The image consists of the
elements of `R{F}` whose polynomial is `K`-linear, and it is the centralizer of `K` in `R{F}`.

## Main definitions

* `SkewPolynomial.twistedEnd`: the ring homomorphism from `R{τ}` to the `K`-linear endomorphisms of
  a commutative `R`-algebra.
* `SkewPolynomial.linearOverEquiv`: the `R`-linear isomorphism between `R{τ}` and the `K`-linear
  polynomials over `R`.

## Main statements

* `Polynomial.isLinearOver_iff_exists_twistedEval_X_right_eq`: the `K`-linear polynomials are the
  `∑ aᵢ X ^ q ^ i` with `∑ aᵢ τⁱ` in `R{τ}`.
* `SkewPolynomial.twistedEval_natCard_mul_X_right`: the polynomial of a product in `R{τ}` is the
  composite of the polynomials of the factors.
* `SkewPolynomial.derivative_twistedEval_natCard_X_right`: the polynomial `∑ aᵢ X ^ q ^ i` has
  derivative `a₀`.
* `SkewPolynomial.separable_twistedEval_natCard_X_right_iff`: `∑ aᵢ X ^ q ^ i` is separable exactly
  when `a₀` is a unit.
* `SkewPolynomial.isLinearOver_twistedEval_X_right_iff`: the polynomial of an element of `R{F}` is
  `K`-linear exactly when the element lies in the image of `R{τ}`.
* `SkewPolynomial.range_expandRingHom`: the image of the ring homomorphism `R{τ} → R{F}` is the
  centralizer of `K` in `R{F}`.

## References

* B. Poonen, *Introduction to Drinfeld modules*, Contemp. Math. 779 (2022), §3.1.
* D. Goss, *Basic Structures of Function Field Arithmetic*, Springer, 1996, Chapter 1.
-/

public section

noncomputable section

open Multiplicative TauCeti
open scoped Polynomial

namespace SkewPolynomial

section CommSemiring

variable (K : Type*) {R A : Type*} [Field K] [Finite K] [CommSemiring R] [CommRing A] [Algebra R A]
  [Algebra K A]

/-- For a finite field `K` with `q` elements, the twisted evaluation `x ↦ ∑ aᵢ x ^ q ^ i` is
`K`-linear on every commutative `R`-algebra that is also a `K`-algebra. -/
theorem isLinearMap_twistedEval (f : SkewPolynomial R) :
    IsLinearMap K fun x : A ↦ twistedEval (Nat.card K) f x where
  map_add := twistedEval_add_right_of_add_pow _
    (FiniteField.isLinearMap_pow_of_mem_powers K (Submonoid.mem_powers _)).map_add f
  map_smul c x := by
    have h (n : ℕ) : (c • x) ^ Nat.card K ^ n = c • x ^ Nat.card K ^ n :=
      (FiniteField.isLinearMap_pow_of_mem_powers K ⟨n, rfl⟩).map_smul c x
    simp only [twistedEval_def, h, mul_smul_comm, Finset.smul_sum]

variable [MulSemiringAction (Multiplicative ℕ) R]

/-- **The product of `R{τ}` is composition.** If the generator `τ` acts on `R` by `a ↦ a ^ q`, for
`q` the number of elements of the finite field `K`, then `(f * g)(x) = f(g(x))` in every commutative
`R`-algebra that is also a `K`-algebra. -/
theorem twistedEval_natCard_mul
    (hτ : ∀ a : R, (ofAdd 1 : Multiplicative ℕ) • a = a ^ Nat.card K) (f g : SkewPolynomial R)
    (x : A) :
    twistedEval (Nat.card K) (f * g) x =
      twistedEval (Nat.card K) f (twistedEval (Nat.card K) g x) :=
  twistedEval_mul_of_add_pow _ hτ
    (FiniteField.isLinearMap_pow_of_mem_powers K (Submonoid.mem_powers _)).map_add f g x

variable (A) in
/-- **The action of `R{τ}` by `K`-linear endomorphisms.** If the generator `τ` acts on `R` by
`a ↦ a ^ q`, for `q` the number of elements of the finite field `K`, then `f = ∑ aᵢ τⁱ` acts on
every commutative `R`-algebra that is also a `K`-algebra by the `K`-linear map
`x ↦ ∑ aᵢ x ^ q ^ i`. This is a homomorphism of rings. -/
def twistedEnd (hτ : ∀ a : R, (ofAdd 1 : Multiplicative ℕ) • a = a ^ Nat.card K) :
    SkewPolynomial R →+* Module.End K A where
  toFun f := (isLinearMap_twistedEval K f).mk'
  map_one' := by ext; simp
  map_mul' f g := by ext x; simp [twistedEval_natCard_mul K hτ]
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

@[simp]
theorem twistedEnd_apply (hτ : ∀ a : R, (ofAdd 1 : Multiplicative ℕ) • a = a ^ Nat.card K)
    (f : SkewPolynomial R) (x : A) : twistedEnd K A hτ f x = twistedEval (Nat.card K) f x :=
  (rfl)

end CommSemiring

variable (K : Type*) {R : Type*} [Field K] [Finite K] [CommRing R] [Algebra K R]

/-- **The polynomial of a product in `R{τ}` is the composite of the polynomials.** Here the
generator `τ` acts on the `K`-algebra `R` by `a ↦ a ^ q`, for `q` the number of elements of the
finite field `K`. -/
theorem twistedEval_natCard_mul_X_right [MulSemiringAction (Multiplicative ℕ) R]
    (hτ : ∀ a : R, (ofAdd 1 : Multiplicative ℕ) • a = a ^ Nat.card K) (f g : SkewPolynomial R) :
    twistedEval (Nat.card K) (f * g) (Polynomial.X : R[X]) =
      (twistedEval (Nat.card K) f Polynomial.X).comp (twistedEval (Nat.card K) g Polynomial.X) := by
  rw [twistedEval_natCard_mul K hτ, Polynomial.comp_eq_aeval, aeval_twistedEval_X_right]

/-- The polynomial `∑ aᵢ X ^ q ^ i` is linear over the finite field `K` with `q` elements. -/
@[simp]
theorem isLinearOver_twistedEval_natCard_X_right (f : SkewPolynomial R) :
    (twistedEval (Nat.card K) f (Polynomial.X : R[X])).IsLinearOver K :=
  Polynomial.isLinearOver_iff_mem_span.2 ((range_twistedEval _ Polynomial.X).subset ⟨f, rfl⟩)

/-- The derivative of `∑ aᵢ X ^ q ^ i` is the constant `a₀`. -/
@[simp]
theorem derivative_twistedEval_natCard_X_right (f : SkewPolynomial R) :
    Polynomial.derivative (twistedEval (Nat.card K) f (Polynomial.X : R[X])) =
      Polynomial.C (f.coeff 0) := by
  have hq : (Nat.card K : R) = 0 := by
    have := Fintype.ofFinite K
    rw [← map_natCast (algebraMap K R), Nat.card_eq_fintype_card, Nat.cast_card_eq_zero,
      map_zero]
  induction f using SkewPolynomial.induction with
  | h0 => simp
  | ha n a f _ _ ih =>
    rw [twistedEval_add, Polynomial.derivative_add, ih, twistedEval_monomial, coeff_add,
      Polynomial.C_add, Polynomial.algebraMap_eq, Polynomial.derivative_C_mul_X_pow,
      coeff_monomial]
    rcases n with _ | n <;> simp [hq]

variable {K} in
/-- The polynomial `∑ aᵢ X ^ q ^ i` is separable exactly when `a₀` is a unit. -/
theorem separable_twistedEval_natCard_X_right_iff {f : SkewPolynomial R} :
    (twistedEval (Nat.card K) f (Polynomial.X : R[X])).Separable ↔ IsUnit (f.coeff 0) := by
  rw [Polynomial.separable_def, derivative_twistedEval_natCard_X_right]
  refine ⟨fun ⟨a, b, h⟩ ↦ ?_, fun h ↦ ?_⟩
  swap
  · obtain ⟨b, hb⟩ := (h.map Polynomial.C).exists_left_inv
    exact ⟨0, b, by rw [zero_mul, zero_add, hb]⟩
  -- The polynomial vanishes at `0`, so evaluating the Bézout identity there inverts `a₀`.
  have : NeZero (Nat.card K) := ⟨Nat.card_pos.ne'⟩
  have h0 := congrArg (Polynomial.aeval (0 : R)) h
  rw [map_add, map_mul, map_mul, aeval_twistedEval_X_right, twistedEval_zero_right, mul_zero,
    zero_add, Polynomial.aeval_C, map_one] at h0
  exact .of_mul_eq_one_right _ h0

end SkewPolynomial

/-- **The linear polynomials over a finite field are the twisted evaluations.** Over a commutative
algebra `R` over a finite field `K` with `q` elements, a polynomial is `K`-linear exactly when it is
`∑ aᵢ X ^ q ^ i` for a twisted polynomial `∑ aᵢ τⁱ`, which is then unique
(`SkewPolynomial.linearOverEquiv`). -/
theorem Polynomial.isLinearOver_iff_exists_twistedEval_X_right_eq {K R : Type*} [Field K] [Finite K]
    [CommRing R] [Algebra K R] {f : R[X]} :
    f.IsLinearOver K ↔ ∃ g : SkewPolynomial R, g.twistedEval (Nat.card K) X = f := by
  rw [isLinearOver_iff_mem_span, ← SetLike.mem_coe, ← SkewPolynomial.range_twistedEval,
    Set.mem_range]

namespace SkewPolynomial

variable (K : Type*) {R : Type*} [Field K] [Finite K] [CommRing R] [Algebra K R]

/-- **The twisted polynomials `R{τ}` are the `K`-linear polynomials.** For a finite field `K` with
`q` elements and a commutative `K`-algebra `R`, sending `∑ aᵢ τⁱ` to `∑ aᵢ X ^ q ^ i` is an
`R`-linear isomorphism onto the `K`-linear polynomials over `R`. It carries products in `R{τ}` to
composites of polynomials (`SkewPolynomial.twistedEval_natCard_mul_X_right`). -/
def linearOverEquiv : SkewPolynomial R ≃ₗ[R] Polynomial.linearOver K R :=
  .ofBijective
    ({ toFun f := ⟨twistedEval (Nat.card K) f Polynomial.X,
          Polynomial.mem_linearOver.2 (isLinearOver_twistedEval_natCard_X_right K f)⟩
       map_add' _ _ := Subtype.ext (twistedEval_add _)
       map_smul' _ _ := Subtype.ext (twistedEval_smul _ _) } :
      SkewPolynomial R →ₗ[R] Polynomial.linearOver K R)
    ⟨fun _ _ h ↦ twistedEval_X_right_injective _ Finite.one_lt_card (congrArg Subtype.val h),
      fun f ↦ (Polynomial.isLinearOver_iff_exists_twistedEval_X_right_eq.1
        (Polynomial.mem_linearOver.1 f.property)).imp fun _ h ↦ Subtype.ext h⟩

@[simp]
theorem coe_linearOverEquiv_apply (f : SkewPolynomial R) :
    (linearOverEquiv K f : R[X]) = twistedEval (Nat.card K) f Polynomial.X :=
  (rfl)

/-- The twisted polynomial of a `K`-linear polynomial `f` is read off from its coefficients: the
coefficient of `τⁿ` is the coefficient of `X ^ q ^ n` in `f`. -/
@[simp]
theorem coeff_linearOverEquiv_symm_apply (f : Polynomial.linearOver K R) (n : ℕ) :
    ((linearOverEquiv K).symm f).coeff n = (f : R[X]).coeff (Nat.card K ^ n) := by
  rw [← coeff_twistedEval_X_right_pow _ (Finite.one_lt_card (α := K)), ← coe_linearOverEquiv_apply,
    LinearEquiv.apply_symm_apply]

variable {K} {p r : ℕ} {f : SkewPolynomial R}

/-- **The `K`-linear elements of `R{F}`.** Let `K` be a finite field with `p ^ r` elements. The
polynomial `∑ aᵢ X ^ p ^ i` of `f = ∑ aᵢ Fⁱ` is `K`-linear exactly when `f` is an expansion
`∑ bᵢ F^(i r)`, that is, when `f` lies in the image of `R{τ}`. -/
theorem isLinearOver_twistedEval_X_right_iff (hK : Nat.card K = p ^ r) :
    (twistedEval p f (Polynomial.X : R[X])).IsLinearOver K ↔
      f ∈ LinearMap.range (expand r : SkewPolynomial R →ₗ[R] SkewPolynomial R) := by
  have hp : 1 < p := one_lt_of_natCard_eq_pow ((pow_ne_zero_iff
    (ne_zero_of_natCard_eq_pow hK)).1 (hK ▸ Nat.card_pos.ne')) hK
  constructor
  · intro h
    rw [mem_range_expand_iff]
    intro n hn
    obtain ⟨m, hm⟩ := Polynomial.isLinearOver_iff_forall_mem_support.1 h (p ^ n) (by
      rwa [Polynomial.mem_support_iff, coeff_twistedEval_X_right_pow p hp, ← mem_support_iff])
    exact ⟨m, Nat.pow_right_injective hp (by simpa only [hK, ← pow_mul] using hm.symm)⟩
  · rintro ⟨g, rfl⟩
    rw [twistedEval_expand, ← hK]
    exact isLinearOver_twistedEval_natCard_X_right K g

/-- **The centralizer of `K` in `R{F}`.** Let `K` be a finite field with `p ^ r` elements, and let
the generator `F` act on the commutative `K`-algebra `R` by `a ↦ a ^ p`. The elements of `R{F}`
commuting with the constants from `K` are the expansions `∑ bᵢ F^(i r)`, that is, the image
of `R{τ}` under `τ ↦ F ^ r`. -/
theorem coe_centralizer_range_C_algebraMap [MulSemiringAction (Multiplicative ℕ) R]
    (hK : Nat.card K = p ^ r) (hF : ∀ a : R, (ofAdd 1 : Multiplicative ℕ) • a = a ^ p) :
    (Subring.centralizer (Set.range fun c : K ↦ (C (algebraMap K R c) : SkewPolynomial R)) :
        Set (SkewPolynomial R)) =
      LinearMap.range (expand r : SkewPolynomial R →ₗ[R] SkewPolynomial R) := by
  have hp : 1 < p := one_lt_of_natCard_eq_pow ((pow_ne_zero_iff
    (ne_zero_of_natCard_eq_pow hK)).1 (hK ▸ Nat.card_pos.ne')) hK
  ext f
  -- Compare the coefficients of `Fⁿ` in `c f` and `f c`.
  simp only [SetLike.mem_coe, Subring.mem_centralizer_iff, Set.forall_mem_range,
    mem_range_expand_iff, SkewPolynomial.ext_iff, coeff_C_mul, coeff_mul_C,
    φ_iterate_apply_eq_pow p hF]
  rw [forall_comm]
  refine forall_congr' fun n ↦ ?_
  rw [mem_support_iff, ← FiniteField.forall_pow_pow_eq_self_iff_dvd hp hK]
  by_cases ha : f.coeff n = 0
  · simp [ha]
  · rw [forall_prop_of_true ha]
    refine forall_congr' fun c ↦ ?_
    rw [← map_pow, mul_comm (f.coeff n), ← Algebra.smul_def, ← Algebra.smul_def,
      (smul_left_injective K ha).eq_iff, eq_comm]

/-- **`R{τ}` is the centralizer of `K` in `R{F}`.** Let `K` be a finite field with `q = p ^ r`
elements and `R` a commutative `K`-algebra. Let `F` act on `R` by `a ↦ a ^ p`, and let `τ` be an
action whose generator acts by `a ↦ a ^ q`. The image of the ring homomorphism `R{τ} → R{F}`,
`τ ↦ F ^ r`, is the centralizer of the constants from `K`. The homomorphism is injective by
`SkewPolynomial.expand_injective`. -/
theorem range_expandRingHom (τ : MulSemiringAction (Multiplicative ℕ) R)
    [MulSemiringAction (Multiplicative ℕ) R] (hK : Nat.card K = p ^ r)
    (hF : ∀ a : R, (ofAdd 1 : Multiplicative ℕ) • a = a ^ p)
    (hτ : ∀ a : R, τ.smul (ofAdd 1) a = a ^ Nat.card K) :
    Set.range (expandRingHom τ r fun a ↦ by rw [hτ, hK, φ_iterate_apply_eq_pow p hF]) =
      Subring.centralizer
        (Set.range fun c : K ↦ (C (algebraMap K R c) : SkewPolynomial R)) := by
  rw [coe_centralizer_range_C_algebraMap hK hF]
  ext f
  simp

end SkewPolynomial
