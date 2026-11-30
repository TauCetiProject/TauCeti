/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.BinaryForm
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.NarrowClassGroup
import TauCeti.NumberTheory.BinaryQuadraticForm.PositiveRepresentative
import TauCeti.NumberTheory.NumberField.Quadratic.CoefficientIdeal
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.NarrowClassGroup

/-!
# Form genus characters as narrow ideal genus characters

Let `K = ℚ(√d)` be a real quadratic field, `d > 0` squarefree, with fundamental discriminant
`D = ∏ P ∈ s, P` written as a product of prime discriminants, and let `t ⊆ s`. To an integral
binary quadratic form `Q = [a, b, c]` of discriminant `D` and a square root `ω` of `D` in `K` is
attached the coefficient ideal `𝔞 = aℤ + ((-b + ω)/2)ℤ` of `𝓞 K`. This file proves that the
total form genus character `binaryFormGenusChar t Q` is the narrow ideal genus character
`genusCharFunNarrowClassGroupHom` of the *oriented* class of `𝔞`: the narrow class `[𝔞]⁺` when
`a > 0`, and `J [𝔞]⁺` when `a < 0`, where `J = [θ]⁺` is the narrow class of `(θ)`, `θ² = d`.
For `D = 12` the forms `x² - 3y²` and `-x² + 3y²` have the same coefficient ideal `𝓞 K` but form
characters `1` and `-1` at `t = {-4}`; the factor `J` accounts for the difference.

The proof follows Duke–Imamoglu–Tóth. The coefficient generator `β = (-b + ω)/2` satisfies
`𝓞 K = ℤ + βℤ` (`TauCeti.NumberField.exists_eq_intCast_add_mul_coeffGen`), so `𝔞` is an integral
ideal of absolute norm `|a|`, and `N(ua + vβ) = a Q(u, -v)` for integers `u, v`.
Choose a positive integer `m = Q(x, y)` coprime to `δ = ∏ P ∈ t, P`; it exists because `Q` is
primitive and indefinite. The element `α = xa - yβ ∈ 𝔞` has norm `am`, so `(α) = 𝔞 𝔟` with
`𝔟` integral of absolute norm `m`. A generator of positive norm has trivial narrow class and one
of negative norm has class `J`, so in both cases the oriented class of `𝔞` is `[𝔟]⁺⁻¹`. The genus
character of `𝔟` is the arithmetic genus character at `m`, which is also the form character.

## Main results

* `TauCeti.Multiquadratic.binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom`: the form
  genus character is the narrow ideal genus character of the oriented coefficient-ideal class.
* `TauCeti.Multiquadratic.binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom_mk_of_pos` and
  `TauCeti.Multiquadratic.binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom_mul_mk_of_neg`:
  its two sign cases.

## References

* W. Duke, Ö. Imamoglu and Á. Tóth, *Geometric invariants for real quadratic fields*, Ann. of
  Math. 184 (2016), 949–990: §2, pp. 951–952, for the narrow class attached to a form, and §9,
  p. 978, the sentence before Proposition 5, for the comparison of genus characters.
* B. Gross, W. Kohnen and D. Zagier, *Heegner points and derivatives of L-series. II*, Math. Ann.
  278 (1987), 497–562: Ch. I §2, pp. 508–509, for the genus character of a form.
-/

public section

open Polynomial NumberField
open scoped NumberField nonZeroDivisors

namespace TauCeti.Multiquadratic

open BinaryQuadraticForm TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- **The oriented class of a factor of a principal ideal.** If `(α) = I J` for nonzero integral
ideals `I, J` of `ℚ(√d)` and `N(α) = a m` with `a ≠ 0` and `m > 0`, then the narrow class of `I`
for `a > 0`, and `[θ]⁺` times it for `a < 0`, is the inverse of the narrow class of `J`. -/
private theorem ite_mk0_eq_inv_mk0 (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {α : 𝓞 K} (hα0 : α ≠ 0) {I J : (Ideal (𝓞 K))⁰}
    (hIJ : Ideal.span {α} = (I : Ideal (𝓞 K)) * J) {a m : ℤ} (ha : a ≠ 0) (hm : 0 < m)
    (hnorm : Algebra.norm ℤ α = a * m) :
    (if 0 < a then NarrowClassGroup.mk0 I
      else NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin)) *
        NarrowClassGroup.mk0 I) = (NarrowClassGroup.mk0 J)⁻¹ := by
  have hprin : NarrowClassGroup.mkPrincipal
      (Units.mk0 (α : K) (RingOfIntegers.coe_ne_zero_iff.mpr hα0)) =
      NarrowClassGroup.mk0 I * NarrowClassGroup.mk0 J := by
    rw [NarrowClassGroup.mkPrincipal_coe_eq_mk0 hα0 (I := I * J) (by rw [Submonoid.coe_mul, hIJ]),
      map_mul]
  have hnormQ : Algebra.norm ℚ (α : K) = ((a * m : ℤ) : ℚ) := by
    rw [← Algebra.coe_norm_int, hnorm]
  refine eq_inv_of_mul_eq_one_left ?_
  split_ifs with hapos
  · rw [← hprin, NarrowClassGroup.mkPrincipal_eq_one_iff]
    refine exists_unit_isTotallyPositive_smul_of_norm_pos hmin hgen ?_
    rw [Units.val_mk0, hnormQ]
    exact_mod_cast mul_pos hapos hm
  · have hneg : Algebra.norm ℚ (α : K) < 0 := by
      rw [hnormQ]
      exact_mod_cast mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.mp hapos) ha) hm
    rw [mul_assoc, ← hprin, mkPrincipal_eq_mkPrincipal_gen_of_norm_neg hmin hgen
      (x := Units.mk0 _ (RingOfIntegers.coe_ne_zero_iff.mpr hα0)) (by rwa [Units.val_mk0]), ← sq,
      NarrowClassGroup.mkPrincipal_sq]

/-- The narrow genus character at `t` of a nonzero integral ideal of absolute norm `m` coprime to
`∏ P ∈ t, P` is `genusCharFun t m`, and so is its value on the inverse class. -/
private theorem genusCharFunNarrowClassGroupHom_inv_mk0 {s t : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ P' ∈ s, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ s, P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hts : t ⊆ s) {J : (Ideal (𝓞 K))⁰} {m : ℤ}
    (hJ : (Ideal.absNorm (J : Ideal (𝓞 K)) : ℤ) = m) (hcop : IsCoprime m (∏ P ∈ t, P)) :
    ((genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf hts
      (NarrowClassGroup.mk0 J)⁻¹ : ℤˣ) : ℤ) = genusCharFun t m := by
  have hJcop : J ∈ genusCharFunCoprimeIdealSubmonoid (K := K) t := by
    rw [mem_genusCharFunCoprimeIdealSubmonoid_iff, hJ]
    exact hcop
  rw [map_inv, Int.units_inv_eq_self,
    genusCharFunNarrowClassGroupHom_mk0 hs heven hprod hmin hgen hsf hts ⟨J, hJcop⟩,
    genusCharFunCoprimeIdealHom_apply, hJ]

/-! ### Comparison of the form and ideal genus characters -/

/-- **The form genus character is the narrow ideal genus character of the oriented coefficient
ideal.** Let `K = ℚ(√d)`, `d > 0` squarefree, with prime-discriminant factorization `s` of its
fundamental discriminant `D`, let `t ⊆ s`, and let `ω ∈ K` with `ω² = D`. If `Q = [a, b, c]` has
discriminant `D` and `𝔞` is an invertible fractional ideal whose elements are exactly the integral
combinations of `a` and `(-b + ω)/2`, then `binaryFormGenusChar t Q` is the genus character at `t`
of the narrow class of `𝔞` when `a > 0`, and of `J` times that class otherwise, where `J` is the
narrow class of `(θ)`. Since `D` is fundamental and greater than one, `a ≠ 0`, so the second case
is `a < 0`. -/
theorem binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom {s t : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ P' ∈ s, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ s, P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : 0 < d) (hts : t ⊆ s) {ω : K}
    (hω : ω ^ 2 = (fundamentalDiscriminant d : K)) {Q : BinaryQuadraticForm ℤ}
    (hD : Q.discrim = fundamentalDiscriminant d) (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (h𝔞 : ∀ z : K, z ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ↔
      ∃ u v : ℤ, z = u * Q.a + v * ((-(Q.b : K) + ω) / 2)) :
    binaryFormGenusChar t Q =
      ((genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf hts
        (if 0 < Q.a then NarrowClassGroup.mk 𝔞
          else NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin)) *
            NarrowClassGroup.mk 𝔞) : ℤˣ) : ℤ) := by
  -- `𝓞 K = ℤ + βℤ` for the coefficient generator `β = (-b + ω)/2`, and `𝔞` is an integral ideal
  -- `I` of absolute norm `|a|`.
  have hωD : ω ^ 2 = (Q.discrim : K) := by rw [hω, hD]
  have ha := a_ne_zero_of_discrim_eq_fundamentalDiscriminant hmin hD
  obtain ⟨I, hI, hmemI⟩ := exists_coeIdeal_eq_and_forall_mem_iff (β := coeffGen hωD)
    (by simpa using h𝔞)
  have hnormI := absNorm_eq_natAbs_of_forall_mem_iff
    (exists_eq_intCast_add_mul_coeffGen hmin hgen hsf hD hωD)
    (fun _ _ => eq_zero_of_intCast_add_mul_coeffGen_eq_zero hmin hD hωD) ha hmemI
  have hI0 : I ∈ (Ideal (𝓞 K))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, ne_eq, Ideal.zero_eq_bot, ← Ideal.absNorm_eq_zero_iff,
      hnormI]
    exact Int.natAbs_ne_zero.mpr ha
  have hmk : NarrowClassGroup.mk 𝔞 = NarrowClassGroup.mk0 ⟨I, hI0⟩ := by
    rw [← NarrowClassGroup.mk_mk0]
    exact congrArg _ (Units.ext (by rw [FractionalIdeal.coe_mk0, hI]))
  -- A positive value `Q(x, y)` coprime to `δ = ∏ P ∈ t, P`, and the element `α = xa - yβ`.
  have hδ0 := prod_ne_zero_of_forall_isPrimeDiscriminant fun P hP => hs P (hts hP)
  obtain ⟨x₀, y₀, -, hcop₀⟩ := (isPrimitive_of_isFundamentalDiscr
    (hD ▸ isFundamentalDiscr_fundamentalDiscriminant hsf)).exists_isCoprime_eval hδ0
  obtain ⟨x, y, hpos, hcop⟩ := Q.exists_eval_pos_and_isCoprime
    (by rw [hD, fundamentalDiscriminant_def]; split_ifs <;> omega) hδ0 hcop₀
  have hnormα : Algebra.norm ℤ ((x : 𝓞 K) * Q.a - y * coeffGen hωD) = Q.a * Q.eval x y := by
    simpa [sub_eq_add_neg] using norm_intCast_mul_add_mul_coeffGen hmin hgen hD hωD x (-y)
  obtain ⟨hα0, J, hJ, hnormJ⟩ := exists_span_singleton_eq_mul hmemI ha hnormI hpos hnormα
  have hJ0 : J ∈ (Ideal (𝓞 K))⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, ne_eq, Ideal.zero_eq_bot, ← Ideal.absNorm_eq_zero_iff]
    omega
  -- Both characters are the arithmetic genus character at `Q(x, y)`.
  have hδ' : (∏ P ∈ s \ t, P) % 4 = 0 ∨ (∏ P ∈ s \ t, P) % 4 = 1 :=
    (isFundamentalDiscr_prod (D := id) (fun P hP => hs P (Finset.sdiff_subset hP))
    (Set.injOn_id _) fun P hP P' hP' => heven P (Finset.sdiff_subset hP) P'
      (Finset.sdiff_subset hP')).emod_four_eq_zero_or_one
  rw [binaryFormGenusChar_eq_of_represents (fun P hP => hs P (hts hP))
      (fun P hP P' hP' => heven P (hts hP) P' (hts hP')) hδ'
      (by rw [hD, ← hprod, mul_comm]; exact (Finset.prod_sdiff hts).symm) hcop, hmk,
    ite_mk0_eq_inv_mk0 hmin hgen hα0 (I := ⟨I, hI0⟩) (J := ⟨J, hJ0⟩) hJ ha hpos hnormα,
    genusCharFunNarrowClassGroupHom_inv_mk0 hs heven hprod hmin hgen hsf hts hnormJ hcop]

/-- **The positive case of the form-ideal character comparison.** If `a > 0`, the form genus
character of `Q` is the genus character of the narrow class of its coefficient ideal `𝔞`. -/
theorem binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom_mk_of_pos {s t : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ P' ∈ s, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ s, P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : 0 < d) (hts : t ⊆ s) {ω : K}
    (hω : ω ^ 2 = (fundamentalDiscriminant d : K)) {Q : BinaryQuadraticForm ℤ}
    (hD : Q.discrim = fundamentalDiscriminant d) (ha : 0 < Q.a)
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (h𝔞 : ∀ z : K, z ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ↔
      ∃ u v : ℤ, z = u * Q.a + v * ((-(Q.b : K) + ω) / 2)) :
    binaryFormGenusChar t Q =
      ((genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf hts
        (NarrowClassGroup.mk 𝔞) : ℤˣ) : ℤ) := by
  simpa only [ha, ↓reduceIte] using binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom hs
    heven hprod hmin hgen hsf hd hts hω hD 𝔞 h𝔞

/-- **The negative case of the form-ideal character comparison.** If `a < 0`, the form genus
character of `Q` is the genus character of `J` times the narrow class of its coefficient ideal
`𝔞`, where `J` is the narrow class of `(θ)`. -/
theorem binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom_mul_mk_of_neg {s t : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ P' ∈ s, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant P' → P = P')
    (hprod : ∏ P ∈ s, P = fundamentalDiscriminant d)
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd : 0 < d) (hts : t ⊆ s) {ω : K}
    (hω : ω ^ 2 = (fundamentalDiscriminant d : K)) {Q : BinaryQuadraticForm ℤ}
    (hD : Q.discrim = fundamentalDiscriminant d) (ha : Q.a < 0)
    (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (h𝔞 : ∀ z : K, z ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ↔
      ∃ u v : ℤ, z = u * Q.a + v * ((-(Q.b : K) + ω) / 2)) :
    binaryFormGenusChar t Q =
      ((genusCharFunNarrowClassGroupHom hs heven hprod hmin hgen hsf hts
        (NarrowClassGroup.mkPrincipal (Units.mk0 (θ : K) (coe_gen_ne_zero hmin)) *
          NarrowClassGroup.mk 𝔞) : ℤˣ) : ℤ) := by
  simpa only [ha.not_gt, ↓reduceIte] using binaryFormGenusChar_eq_genusCharFunNarrowClassGroupHom
    hs heven hprod hmin hgen hsf hd hts hω hD 𝔞 h𝔞

end TauCeti.Multiquadratic
