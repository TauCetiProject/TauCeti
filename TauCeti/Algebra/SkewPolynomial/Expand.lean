/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SkewPolynomial.TwistedEval
import Mathlib.Algebra.Group.Nat.TypeTags

/-!
# Expansion of skew polynomials

For `r : ℕ` the *expansion* of a skew polynomial replaces the variable by its `r`-th power:
`∑ aᵢ Xⁱ ↦ ∑ aᵢ X^(i r)`. It is the analogue of Mathlib's `Polynomial.expand`.

The twist of `SkewPolynomial R` is read off from an action of `Multiplicative ℕ` on `R`. If `σ` is
the twist, then `X ^ r * a = σ^r(a) * X ^ r`, so expansion is a homomorphism of rings from the skew
polynomials with twist `σ ^ r` to those with twist `σ`. These are two ring structures on the same
additive group `SkewPolynomial R`. We therefore define the expansion as an `R`-linear map, which
does not see the twists, and take the action giving the twist `σ ^ r` as an explicit argument in the
statements about multiplication.

For `σ` the `p`-th power map on a ring in which `p = 0`, and `q = p ^ r`, this is the
embedding `R{τ} → R{F}`, `τ ↦ F ^ r`, of the twisted polynomials in the `q`-th power map `τ` into
those in the `p`-th power map `F`. It is compatible with twisted evaluation.

## Main definitions

* `SkewPolynomial.expand r`: the `R`-linear map `∑ aᵢ Xⁱ ↦ ∑ aᵢ X^(i r)`.
* `SkewPolynomial.expandRingHom`: the same map, as a ring homomorphism from the skew polynomials
  with twist `σ ^ r` to those with twist `σ`.

## Main statements

* `SkewPolynomial.expand_injective`: for `r > 0` the expansion is injective.
* `SkewPolynomial.mem_range_expand_iff`: its image consists of the skew polynomials all of whose
  exponents are multiples of `r`.
* `SkewPolynomial.twistedEval_expand`: the twisted evaluation `∑ aᵢ x ^ p ^ i` of the expansion of
  `f` is the twisted evaluation `∑ aᵢ x ^ q ^ i` of `f`, for `q = p ^ r`.

## References

* B. Poonen, *Introduction to Drinfeld modules*, Contemp. Math. 779 (2022), §3.1.
-/

public section

noncomputable section

open Multiplicative

namespace SkewPolynomial

variable {R : Type*} [Semiring R] {r : ℕ} {f : SkewPolynomial R}

/-- The **expansion** `∑ aᵢ Xⁱ ↦ ∑ aᵢ X^(i r)` of skew polynomials, as an `R`-linear map. For its
multiplicativity see `SkewPolynomial.expandRingHom`. -/
def expand (r : ℕ) : SkewPolynomial R →ₗ[R] SkewPolynomial R where
  __ := SkewMonoidAlgebra.mapDomain (powMonoidHom r : Multiplicative ℕ →* Multiplicative ℕ)
  map_smul' _ _ := SkewMonoidAlgebra.mapDomain_smul

/-- The expansion is `SkewMonoidAlgebra.mapDomain` along the `r`-th power map. -/
theorem expand_apply (r : ℕ) (f : SkewPolynomial R) :
    expand r f =
      SkewMonoidAlgebra.mapDomain (powMonoidHom r : Multiplicative ℕ →* Multiplicative ℕ) f :=
  (rfl)

@[simp]
theorem expand_monomial (r n : ℕ) (a : R) : expand r (monomial n a) = monomial (n * r) a := by
  rw [expand_apply, monomial_def, SkewMonoidAlgebra.mapDomain_single, powMonoidHom_apply,
    ← Nat.ofAdd_mul, monomial_def]

@[simp]
theorem expand_C (r : ℕ) (a : R) : expand r (C a) = C a := by
  rw [← monomial_zero_left, expand_monomial, zero_mul]

@[simp]
theorem expand_apply_one (r : ℕ) : expand r (1 : SkewPolynomial R) = 1 := by
  rw [← C_1, expand_C]

@[simp]
theorem expand_X [MulSemiringAction (Multiplicative ℕ) R] (r : ℕ) :
    expand r (X : SkewPolynomial R) = X ^ r := by
  rw [← monomial_one_one_eq_X, expand_monomial, one_mul, monomial_one_right_eq_X_pow,
    monomial_one_one_eq_X]

/-- Expansion by `1` is the identity. -/
@[simp]
theorem expand_one (f : SkewPolynomial R) : expand 1 f = f := by
  have h : ⇑(powMonoidHom 1 : Multiplicative ℕ →* Multiplicative ℕ) = id := funext pow_one
  rw [expand_apply, h, SkewMonoidAlgebra.mapDomain_id]

/-- Expanding by `s` and then by `r` is expanding by `r * s`. -/
theorem expand_expand (r s : ℕ) (f : SkewPolynomial R) :
    expand r (expand s f) = expand (r * s) f := by
  have h : ⇑(powMonoidHom (r * s) : Multiplicative ℕ →* Multiplicative ℕ) =
      powMonoidHom r ∘ powMonoidHom s := funext fun n ↦ pow_mul' n r s
  rw [expand_apply, expand_apply, expand_apply, h, SkewMonoidAlgebra.mapDomain_comp]

/-- The coefficient of `X ^ (n r)` in the expansion of `f` is the coefficient of `X ^ n` in `f`. -/
@[simp]
theorem coeff_expand_mul (hr : 0 < r) (f : SkewPolynomial R) (n : ℕ) :
    (expand r f).coeff (n * r) = f.coeff n := by
  have hinj : Function.Injective (powMonoidHom r : Multiplicative ℕ →* Multiplicative ℕ) := by
    intro a b h
    have h' : a.toAdd * r = b.toAdd * r := by
      simpa only [powMonoidHom_apply, Nat.toAdd_pow] using congrArg toAdd h
    exact toAdd.injective (Nat.eq_of_mul_eq_mul_right hr h')
  rw [coeff, coeff, expand_apply, SkewMonoidAlgebra.coeff_mapDomain_apply, Nat.ofAdd_mul,
    ← powMonoidHom_apply, Finsupp.mapDomain_apply_of_injective hinj]

/-- The coefficient of `X ^ n` in an expansion by `r` vanishes when `r ∤ n`. -/
theorem coeff_expand_of_not_dvd (f : SkewPolynomial R) {n : ℕ} (hn : ¬r ∣ n) :
    (expand r f).coeff n = 0 := by
  rw [coeff, expand_apply, SkewMonoidAlgebra.coeff_mapDomain_apply]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨m, hm⟩
  have h : m.toAdd * r = n := by
    simpa only [powMonoidHom_apply, Nat.toAdd_pow, toAdd_ofAdd] using congrArg toAdd hm
  exact hn (h ▸ dvd_mul_left r m.toAdd)

/-- Expansion by a positive integer is injective. -/
theorem expand_injective (hr : 0 < r) :
    Function.Injective (expand r : SkewPolynomial R →ₗ[R] SkewPolynomial R) := fun f g h ↦ by
  ext n
  rw [← coeff_expand_mul hr, h, coeff_expand_mul hr]

/-- A skew polynomial is an expansion `∑ aᵢ X^(i r)` exactly when all its exponents are multiples
of `r`. -/
theorem mem_range_expand_iff :
    f ∈ LinearMap.range (expand r : SkewPolynomial R →ₗ[R] SkewPolynomial R) ↔
      ∀ n ∈ f.support, r ∣ n := by
  constructor
  · rintro ⟨g, rfl⟩ n hn
    by_contra h
    exact mem_support_iff.1 hn (coeff_expand_of_not_dvd g h)
  · intro h
    rw [← sum_monomial f, sum_def]
    refine Submodule.sum_mem _ fun n hn ↦ ?_
    obtain ⟨m, rfl⟩ := h n hn
    exact ⟨monomial m (f.coeff (r * m)), by rw [expand_monomial, mul_comm]⟩

section Mul

/-! Here `τ` is an action giving the twist of the source of the expansion, and the instance is the
one giving the twist `φ` of the target. The instance is bound last, so that it and not `τ` is found
by instance synthesis. -/

variable (τ : MulSemiringAction (Multiplicative ℕ) R) [MulSemiringAction (Multiplicative ℕ) R]

/-- If the generator of an action `τ` of `Multiplicative ℕ` acts by the `r`-th iterate of the twist
`φ`, then every element `n` acts through `τ` as `n ^ r`. -/
private theorem smul_eq_pow_smul (hτ : ∀ a : R, τ.smul (ofAdd 1) a = φ^[r] a)
    (n : Multiplicative ℕ) (a : R) : τ.smul n a = n ^ r • a := by
  obtain ⟨n, rfl⟩ := ofAdd.surjective n
  induction n with
  | zero => rw [ofAdd_zero, one_pow, one_smul]; exact τ.toMulAction.one_smul a
  | succ n ih =>
    rw [add_comm, ofAdd_add, mul_pow, mul_smul, ← ih, ← ofAdd_nsmul, nsmul_one, Nat.cast_id,
      ← φ_iterate_apply, ← hτ]
    exact τ.toMulAction.mul_smul _ _ a

/-- **Expansion is a ring homomorphism from the twist `φ ^ r` to the twist `φ`.** Here
`Multiplicative ℕ` acts on `R` through the powers of the twist `φ`, and `τ` is a second action,
whose generator acts by the iterate `φ^[r]`. The source has the ring structure given by `τ`, in
which `X * a = φ^[r] a * X`, and the target the one in which `X * a = φ a * X`.

If `φ` is `a ↦ a ^ p`, then `hτ` says that `τ` acts by `a ↦ a ^ p ^ r`; see
`SkewPolynomial.φ_iterate_apply_eq_pow`. -/
def expandRingHom (r : ℕ) (hτ : ∀ a : R, τ.smul (ofAdd 1) a = φ^[r] a) :
    @RingHom (SkewPolynomial R) (SkewPolynomial R)
      (@SkewMonoidAlgebra.instSemiring _ _ _ _ τ).toNonAssocSemiring _ :=
  @SkewMonoidAlgebra.mapDomainRingHom _ _ R _ _ _ _ _ τ _ _ (powMonoidHom r)
    (smul_eq_pow_smul τ hτ)

@[simp]
theorem expandRingHom_apply (hτ : ∀ a : R, τ.smul (ofAdd 1) a = φ^[r] a) (f : SkewPolynomial R) :
    expandRingHom τ r hτ f = expand r f :=
  (rfl)

end Mul

/-- **Expansion is compatible with twisted evaluation.** For `q = p ^ r`, the value
`∑ aᵢ x ^ p ^ (i r)` of the expansion of `f = ∑ aᵢ Xⁱ` is the value `∑ aᵢ x ^ q ^ i` of `f`. -/
@[simp]
theorem twistedEval_expand {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (p r : ℕ) (f : SkewPolynomial R) (x : A) :
    twistedEval p (expand r f) x = twistedEval (p ^ r) f x := by
  induction f using SkewPolynomial.induction with
  | h0 => simp
  | ha n a f _ _ ih => simp [ih, pow_mul, mul_comm n r]

end SkewPolynomial
