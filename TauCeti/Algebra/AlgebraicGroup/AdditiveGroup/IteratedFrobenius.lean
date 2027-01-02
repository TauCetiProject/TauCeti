/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Frobenius
import TauCeti.Algebra.CharP.Lemmas

/-!
# The iterated Frobenius endomorphisms of the additive group

Let `R` be a commutative semiring of exponential characteristic `p`. The `n`-th power of the
Frobenius endomorphism of `𝔾ₐ` is `a ↦ a ^ p ^ n`. In characteristic zero `p = 1`, and all these
endomorphisms are the identity.

They describe the lowest term of a homomorphism `x : 𝔾ₐ → G` to an affine monoid. Let `m` be the
lowest positive degree in which some function `a ∘ x` on `𝔾ₐ` has a nonzero coefficient. If `R` has
no zero divisors, then `m` is a power of `p`. Indeed the coefficients of `x` form a divided power
system, so `(m choose i)` times the coefficient in degree `m` is a sum of products of coefficients
in the degrees `i` and `m - i`. These vanish for `0 < i < m`, so `(m choose i) = 0` in `R`.

## Main results

* `TauCeti.AdditiveGroup.frobeniusBialgHom_pow_ι`: on the coordinate bialgebra `R[x]` the `n`-th
  power of the Frobenius endomorphism is `x ↦ x ^ p ^ n`.
* `TauCeti.AdditiveGroup.mapDomain_frobeniusBialgHom_pow_gaPointsMulEquiv_symm`: on points it is
  `a ↦ a ^ p ^ n`.
* `TauCeti.AdditiveGroup.mapDomain_frobeniusBialgHom_pow_comp`: its composite with a homomorphism
  `x : 𝔾ₐ → G` is `a ↦ x(a ^ p ^ n)`.
* `TauCeti.AdditiveGroup.coeff_frobeniusBialgHom_pow`: its effect on coefficients.
* `BialgHom.HasConjugationWeight.frobeniusBialgHom_pow_comp`: if a torus acts on `x` through
  `α ^ p ^ n`, then it acts on `a ↦ x(a ^ p ^ n)` through `α`.
* `BialgHom.exists_coeff_expChar_pow_ne_zero_and_forall_lt`: **the lowest positive degree of a
  nontrivial homomorphism `𝔾ₐ → G` is a power of the exponential characteristic**.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques*, II, §3, no. 4 (endomorphisms of `𝔾ₐ`).
-/

public section

open SymmetricAlgebra WithConv

namespace TauCeti.AdditiveGroup

variable (R : Type*) [CommSemiring R] (p : ℕ) [ExpChar R p]

/-- The `n`-th power of the Frobenius endomorphism maps the generator `x` of the coordinate
bialgebra to `x ^ p ^ n`. -/
theorem frobeniusBialgHom_pow_ι_one (n : ℕ) :
    (frobeniusBialgHom R p ^ n) (ι R R 1) = ι R R 1 ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, BialgHom.mul_apply, frobeniusBialgHom_ι_one, map_pow, ih, ← pow_mul, pow_succ]

/-- The `n`-th power of the Frobenius endomorphism maps `r x` to `r x ^ p ^ n`. -/
@[simp]
theorem frobeniusBialgHom_pow_ι (n : ℕ) (r : R) :
    (frobeniusBialgHom R p ^ n) (ι R R r) = r • ι R R 1 ^ p ^ n := by
  rw [← frobeniusBialgHom_pow_ι_one, ← map_smul, ← map_smul, smul_eq_mul, mul_one]

/-- If `p ^ n = 1`, that is, if `n = 0` or `R` has characteristic zero, then the iterated Frobenius
endomorphism is the identity. -/
theorem frobeniusBialgHom_pow_eq_id {n : ℕ} (h : p ^ n = 1) :
    frobeniusBialgHom R p ^ n = BialgHom.id R (SymmetricAlgebra R R) := by
  refine BialgHom.coe_toAlgHom_injective (SymmetricAlgebra.algHom_ext (LinearMap.ext_ring ?_))
  simp [h]

/-- The coefficient of `a(x ^ p ^ n)` in degree `m` is that of `a(x)` in degree `m / p ^ n` if
`p ^ n` divides `m`, and zero otherwise. -/
@[simp]
theorem coeff_frobeniusBialgHom_pow (n m : ℕ) (a : SymmetricAlgebra R R) :
    coeff R m ((frobeniusBialgHom R p ^ n) a) =
      if p ^ n ∣ m then coeff R (m / p ^ n) a else 0 := by
  -- In polynomials this is the substitution `X ↦ X ^ p ^ n`.
  have h := equivPolynomial_algHom_apply (frobeniusBialgHom R p ^ n : _ →ₐ[R] _) a
  rw [BialgHom.coe_toAlgHom, frobeniusBialgHom_pow_ι_one, map_pow, equivPolynomial_ι_one,
    ← Polynomial.expand_eq_comp_X_pow] at h
  rw [← coeff_equivPolynomial, h, Polynomial.coeff_expand (pow_pos (expChar_pos R p) n),
    coeff_equivPolynomial]

/-- **On points, `frobeniusBialgHom R p ^ n` is `a ↦ a ^ p ^ n`.** -/
theorem mapDomain_frobeniusBialgHom_pow_gaPointsMulEquiv_symm {A : Type*} [CommSemiring A]
    [Algebra R A] (n : ℕ) (a : A) :
    (frobeniusBialgHom R p ^ n).mapDomain ((gaPointsMulEquiv (R := R)).symm (.ofAdd a)) =
      gaPointsMulEquiv.symm (.ofAdd (a ^ p ^ n)) := by
  refine gaPointsMulEquiv.injective (Multiplicative.toAdd.injective ?_)
  simp only [toAdd_gaPointsMulEquiv, BialgHom.mapDomain_apply_apply, frobeniusBialgHom_pow_ι_one,
    map_pow, gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd]

variable {R} {H : Type*} [Semiring H] [Bialgebra R H]

/-- The composite of a homomorphism `x : 𝔾ₐ → G` with the iterated Frobenius endomorphism is
`a ↦ x(a ^ p ^ n)` on points. -/
theorem mapDomain_frobeniusBialgHom_pow_comp {A : Type*} [CommSemiring A] [Algebra R A]
    (x : H →ₐc[R] SymmetricAlgebra R R) (n : ℕ) (a : A) :
    ((frobeniusBialgHom R p ^ n).comp x).mapDomain
        ((gaPointsMulEquiv (R := R)).symm (.ofAdd a)) =
      x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (a ^ p ^ n))) := by
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    mapDomain_frobeniusBialgHom_pow_gaPointsMulEquiv_symm]

end TauCeti.AdditiveGroup

namespace BialgHom

open TauCeti TauCeti.AdditiveGroup

/-- If a diagonalizable monoid acts on `x : 𝔾ₐ → G` through the character `α ^ p ^ n`, then it acts
on the composite `a ↦ x(a ^ p ^ n)` with the iterated Frobenius endomorphism through `α`. -/
theorem HasConjugationWeight.frobeniusBialgHom_pow_comp {R H X : Type*} [CommSemiring R]
    [Semiring H] [Bialgebra R H] [CommMonoid X] (p : ℕ) [ExpChar R p]
    {x : H →ₐc[R] SymmetricAlgebra R R} {π : H →ₐc[R] MonoidAlgebra R X} {α : X} {n : ℕ}
    (h : x.HasConjugationWeight π (α ^ p ^ n)) :
    ((frobeniusBialgHom R p ^ n).comp x).HasConjugationWeight π α := by
  refine hasConjugationWeight_iff_forall.mpr fun A _ _ t a ↦ ?_
  rw [mapDomain_frobeniusBialgHom_pow_comp, mapDomain_frobeniusBialgHom_pow_comp,
    h.mapDomain_mul_mapDomain, mul_pow, ← map_pow, MonoidAlgebra.single_pow, one_pow]

/-- **The lowest positive degree of a nontrivial homomorphism `x : 𝔾ₐ → G` is a power of the
exponential characteristic `p`.** Here `G` is an affine monoid over a commutative semiring `R`
without zero divisors. In characteristic zero `p = 1`, and the differential of `x` is nonzero. -/
theorem exists_coeff_expChar_pow_ne_zero_and_forall_lt {R H : Type*} [CommSemiring R]
    [NoZeroDivisors R] (p : ℕ) [ExpChar R p] [Semiring H] [Bialgebra R H]
    {x : H →ₐc[R] SymmetricAlgebra R R}
    (hx : x ≠ (Bialgebra.unitBialgHom R _).comp (Bialgebra.counitBialgHom R H)) :
    ∃ n, (∃ a, coeff R (p ^ n) (x a) ≠ 0) ∧ ∀ m ≠ 0, m < p ^ n → ∀ a, coeff R m (x a) = 0 := by
  obtain ⟨m, hm, ⟨a, ha⟩, hlt⟩ := exists_coeff_ne_zero_and_forall_lt hx
  have hchoose (i : ℕ) (hi : 0 < i) (hi' : i < m) : (m.choose i : R) = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = i + j := ⟨m - i, by lia⟩
    -- The coefficients in the degrees `i` and `j` vanish.
    have h0 : LinearMap.tensorComponent (coeff R j) (Coalgebra.comul (R := R) (x a)) = 0 := by
      rw [← CoalgHomClass.map_comp_comul_apply]
      induction Coalgebra.comul (R := R) a using TensorProduct.inductionOn with
      | tmul b c => simp [hlt j (by lia) (by lia)]
      | add b c hb hc => rw [map_add, map_add, hb, hc, add_zero]
    have h := LinearMap.congr_fun (coeff_comp_tensorComponent_comp_comul R i j) (x a)
    simp only [LinearMap.comp_apply, h0, map_zero, LinearMap.smul_apply, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_right ha
  obtain ⟨n, hle, hne⟩ := exists_natCast_choose_pow_ne_zero R p hm
  obtain rfl : p ^ n = m :=
    hle.eq_of_not_lt fun h ↦ hne (hchoose _ (pow_pos (expChar_pos R p) n) h)
  exact ⟨n, ⟨a, ha⟩, hlt⟩

end BialgHom
