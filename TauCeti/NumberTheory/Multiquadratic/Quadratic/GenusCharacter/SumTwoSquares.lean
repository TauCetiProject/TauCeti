/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.OrdinaryTwoRank
import TauCeti.NumberTheory.FundamentalDiscriminant
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Factorization

/-!
# The narrow class of `(√d)` in the principal genus

Let `K = ℚ(√d)` be a real quadratic field, `d > 0` squarefree, presented by `θ² = d`, with
fundamental discriminant `D`, and let `J = [θ]⁺` be the narrow class of the principal ideal `(θ)`.
It generates the kernel of the forgetful map `Cl⁺(K) → Cl(K)`. By genus theory `J` is a square
exactly when every prime discriminant dividing `D` is positive
(`TauCeti.Multiquadratic.isSquare_mkPrincipal_gen_iff`). This file turns that criterion into
arithmetic:

`J ∈ Cl⁺(K)²  ↔  no prime p ≡ 3 (mod 4) divides D  ↔  D = x² + y² for some integers x, y`.

The first equivalence is the sign rule for prime discriminants
(`TauCeti.Multiquadratic.forall_pos_iff_forall_prime_dvd_mod_four_ne_three`), the second the
two-square theorem for fundamental discriminants (`Int.IsFundamentalDiscr.eq_sq_add_sq_iff`).

The criterion says that `J` is a square, not that `J = 1`: for `ℚ(√34)`, `D = 136 = 6² + 10²`,
yet no unit has norm `-1`, so `J ≠ 1`. If on the other hand some prime `p ≡ 3 (mod 4)` divides `D`,
then `J` is not a square, so `J ≠ 1`: no unit of `𝓞 K` has norm `-1`, and the narrow class number
is twice the class number.

## Main results

* `TauCeti.Multiquadratic.isSquare_mkPrincipal_gen_iff_forall_prime_dvd_mod_four_ne_three`:
  `J` is a square exactly when no prime `p ≡ 3 (mod 4)` divides `D`.
* `TauCeti.Multiquadratic.isSquare_mkPrincipal_gen_iff_exists_eq_sq_add_sq`: `J` is a square
  exactly when `D` is a sum of two integer squares.
* `mkPrincipal_gen_ne_one_of_prime_dvd_of_mod_four_eq_three`,
  `norm_ne_neg_one_of_prime_dvd_of_mod_four_eq_three` and
  `card_narrowClassGroup_eq_two_mul_card_classGroup_of_prime_dvd_of_mod_four_eq_three`, all in
  `TauCeti.Multiquadratic`: a prime `p ≡ 3 (mod 4)` dividing `D` forces `J ≠ 1`, rules out units
  of norm `-1`, and gives `h⁺ = 2 h`.

## References

* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*, Ann. of
  Math. 184 (2016), §2, p. 951, and §4, p. 960.
-/

public section

open Polynomial NumberField
open scoped NumberField

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- **The narrow class of `(√d)` is a square exactly when no prime `p ≡ 3 (mod 4)` divides the
discriminant.** For a real quadratic field `K = ℚ(√d)`, `d > 0` squarefree, presented by `θ² = d`,
the narrow class `[θ]⁺` lies in `Cl⁺(K)²` if and only if no prime `p ≡ 3 (mod 4)` divides the
fundamental discriminant `D` of `K`. -/
theorem isSquare_mkPrincipal_gen_iff_forall_prime_dvd_mod_four_ne_three
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : 0 < d) :
    IsSquare (NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin))) ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ fundamentalDiscriminant d → p % 4 ≠ 3 := by
  obtain ⟨s, hs, heven, hprod⟩ :=
    (isFundamentalDiscr_fundamentalDiscriminant hsf).exists_finset_primeDiscriminant
  rw [isSquare_mkPrincipal_gen_iff hs hprod hmin hgen hsf hd]
  exact forall_pos_iff_forall_prime_dvd_mod_four_ne_three hs heven hprod
    (fundamentalDiscriminant_pos_iff.mpr hd)

/-- **The narrow class of `(√d)` is a square exactly when the discriminant is a sum of two
squares.** For a real quadratic field `K = ℚ(√d)`, `d > 0` squarefree, presented by `θ² = d`, the
narrow class `[θ]⁺` lies in `Cl⁺(K)²` if and only if the fundamental discriminant `D` of `K` is
`x² + y²` for some integers `x`, `y`. This does not make `[θ]⁺` trivial: for `d = 34`,
`D = 136 = 6² + 10²` but `[θ]⁺ ≠ 1`
(`TauCeti.Multiquadratic.mkPrincipal_gen_ne_one_of_minpoly_eq_X_sq_sub_thirty_four`). -/
theorem isSquare_mkPrincipal_gen_iff_exists_eq_sq_add_sq
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : 0 < d) :
    IsSquare (NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin))) ↔
      ∃ x y : ℤ, fundamentalDiscriminant d = x ^ 2 + y ^ 2 := by
  rw [isSquare_mkPrincipal_gen_iff_forall_prime_dvd_mod_four_ne_three hmin hgen hsf hd,
    (isFundamentalDiscr_fundamentalDiscriminant hsf).eq_sq_add_sq_iff,
    and_iff_right (fundamentalDiscriminant_pos_iff.mpr hd)]

/-- **A prime `p ≡ 3 (mod 4)` dividing the discriminant makes the narrow class of `(√d)`
nontrivial.** For a real quadratic field `K = ℚ(√d)`, `d > 0` squarefree, presented by `θ² = d`,
if such a prime divides the fundamental discriminant then `[θ]⁺` is not even a square, so
`[θ]⁺ ≠ 1` and `Cl⁺(K) → Cl(K)` is not injective. -/
theorem mkPrincipal_gen_ne_one_of_prime_dvd_of_mod_four_eq_three
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : 0 < d) {p : ℕ} (hp : p.Prime)
    (hpD : (p : ℤ) ∣ fundamentalDiscriminant d) (hp3 : p % 4 = 3) :
    NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin)) ≠ 1 := fun h =>
  (isSquare_mkPrincipal_gen_iff_forall_prime_dvd_mod_four_ne_three hmin hgen hsf hd).mp
    (h ▸ IsSquare.one) p hp hpD hp3

/-- **A prime `p ≡ 3 (mod 4)` dividing the discriminant rules out units of norm `-1`.** For a real
quadratic field `K = ℚ(√d)`, `d > 0` squarefree, presented by `θ² = d`, if such a prime divides
the fundamental discriminant then no unit of `𝓞 K` has norm `-1`. -/
theorem norm_ne_neg_one_of_prime_dvd_of_mod_four_eq_three
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : 0 < d) {p : ℕ} (hp : p.Prime)
    (hpD : (p : ℤ) ∣ fundamentalDiscriminant d) (hp3 : p % 4 = 3) (u : (𝓞 K)ˣ) :
    Algebra.norm ℚ ((u : 𝓞 K) : K) ≠ -1 := fun hu =>
  mkPrincipal_gen_ne_one_of_prime_dvd_of_mod_four_eq_three hmin hgen hsf hd hp hpD hp3
    ((NarrowClassGroup.mkPrincipal_gen_eq_one_iff_exists_norm_eq_neg_one hmin hgen hd).mpr
      ⟨u, hu⟩)

/-- **A prime `p ≡ 3 (mod 4)` dividing the discriminant doubles the class number.** For a real
quadratic field `K = ℚ(√d)`, `d > 0` squarefree, presented by `θ² = d`, if such a prime divides
the fundamental discriminant then the narrow class number is twice the class number. -/
theorem card_narrowClassGroup_eq_two_mul_card_classGroup_of_prime_dvd_of_mod_four_eq_three
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : 0 < d) {p : ℕ} (hp : p.Prime)
    (hpD : (p : ℤ) ∣ fundamentalDiscriminant d) (hp3 : p % 4 = 3) :
    Nat.card (NarrowClassGroup K) = 2 * Nat.card (ClassGroup (𝓞 K)) :=
  TauCeti.NumberField.NarrowClassGroup.card_eq_two_mul_card_classGroup_of_forall_norm_ne_neg_one
    hmin hgen hd (norm_ne_neg_one_of_prime_dvd_of_mod_four_eq_three hmin hgen hsf hd hp hpD hp3)

end TauCeti.Multiquadratic
