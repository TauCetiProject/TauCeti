/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.MultiplicationTable
public import TauCeti.NumberTheory.HeckeRing.GLn.PolynomialRing.Localization

/-!
# Checks: the polynomial presentation of the `p`-local Hecke ring of `GL_n`

Small cases of Shimura's Theorem 3.20: for `p` prime, evaluation of `ℤ[X₀, …, X_{n-1}]` at the
generators `HeckeRing.GLn.heckeGen n p k = T(1, …, 1, p, …, p)`, with `k + 1` entries equal to
`p`, is an isomorphism onto the `p`-local Hecke ring `R_p` (`HeckeRing.GLn.evalHomLocal_injective`,
`HeckeRing.GLn.evalHomLocal_surjective`, `HeckeRing.GLn.polynomialRingEquiv`). Also small cases of
its localization `HeckeRing.GLn.laurentPolynomialRingEquiv`, which inverts the last variable
`T(p, …, p)`:

* in rank one, `XᵃXᵇ` maps to the double coset of `p^(a+b)`, with coefficient `1`;
* in rank two, the monomial `X₀ᵃ X₁ᵇ = T(1, p)ᵃ T(p, p)ᵇ` has leading exponent vector `(b, a + b)`,
  where its leading coset has coefficient `1`, and a monotone vector `(e₁, e₂)` is the leading
  exponent vector of `(e₂ - e₁, e₁)`;
* at `p = 2` in rank two, `T(1, 2)² = T(1, 4) + 3 T(2, 2)`: the leading coefficient is `1`, and
  `T(1, 4)` is the image of `X₀² - 3 X₁`, so the lower term cannot be dropped;
* at `p = 1` every generator is the identity, so evaluation is not injective in positive rank;
  in rank zero there are no variables and both rings are `ℤ`, so the presentation holds without
  a rank hypothesis, and only the Laurent presentation, which inverts the last variable, needs
  `n ≥ 1`;
* in rank one, the polynomial-to-Laurent inclusion sends `X` to `T(p)` and `X⁻¹` to the double
  coset of `p⁻¹`, not the other way round.
-/

public section

open HeckeRing.GLn HeckeRing.GL2 MvPolynomial

namespace TauCeti.Examples.HeckePolynomialRing

/-- **Rank one**: `XᵃXᵇ` maps to the double coset of `p^(a+b)`. At `p = 0` both sides are `1`,
the value of `diagElem` off positive tuples. -/
theorem evalHom_rank_one_X_pow_mul_X_pow (p a b : ℕ) :
    evalHom 1 p (X 0 ^ a * X 0 ^ b) = diagElem fun _ ↦ p ^ (a + b) := by
  have h₀ : heckeGen 1 p 0 = diagElem fun _ ↦ p := heckeGen_rev_zero 1 p
  rw [← pow_add, map_pow, evalHom_X, h₀]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rcases Nat.eq_zero_or_pos (a + b) with h | h
    · rw [h, pow_zero, pow_zero, diagElem_one]
    · rw [zero_pow h.ne', diagElem_of_not_pos (a := fun _ : Fin 1 ↦ 0) fun h0 ↦ lt_irrefl 0 (h0 0),
        one_pow]
  · exact diagElem_const_pow 1 p hp _

/-- **Rank one**: the coefficient of the double coset of `p^(a+b)` in the image of `XᵃXᵇ` is `1`. -/
example (p a b : ℕ) :
    evalHom 1 p (X 0 ^ a * X 0 ^ b) (diagCoset fun _ ↦ p ^ (a + b)) = 1 := by
  classical
  rw [evalHom_rank_one_X_pow_mul_X_pow, diagElem_def, HeckeCosetModule.single_apply,
    ite_eq_left rfl]

/-- **Rank two**: the monomial `X₀ᵃ X₁ᵇ` has leading exponent vector `(b, a + b)`. -/
theorem leadingExponent_rank_two (a b : ℕ) : leadingExponent ![a, b] = ![b, a + b] := by
  ext i
  fin_cases i <;>
    simp [leadingExponent_eq_sum_smul_heckeGenExponent, Fin.sum_univ_two, heckeGenExponent_apply]

/-- **Rank two, the inverse**: for `e₁ ≤ e₂`, the vector `(e₁, e₂)` is the leading exponent
vector of the exponents `a = e₂ - e₁` and `b = e₁`. -/
example (e₁ e₂ : ℕ) (h : e₁ ≤ e₂) : leadingExponent ![e₂ - e₁, e₁] = ![e₁, e₂] := by
  rw [leadingExponent_rank_two, Nat.sub_add_cancel h]

/-- **Rank two**: in `T(1, p)ᵃ T(p, p)ᵇ` the leading coset `T(p^b, p^(a+b))` has coefficient `1`. -/
example {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    (heckeGen 2 p 0 ^ a * heckeGen 2 p 1 ^ b) (diagCoset (primePowDiag 2 p ![b, a + b])) = 1 := by
  simpa [Fin.prod_univ_two, leadingExponent_rank_two] using
    prod_heckeGen_pow_apply_diagCoset_leadingExponent hp ![a, b]

/-- **`T(1, 2)² = T(1, 4) + 3 T(2, 2)`**, Shimura's Theorem 3.24(5) at `p = 2`: the leading
coefficient is `1`, not `2` or `3`. -/
theorem heckeTDiag_one_two_mul_self :
    heckeTDiag 1 2 * heckeTDiag 1 2 = heckeTDiag 1 4 + (3 : ℤ) • heckeTDiag 2 2 := by
  simpa using heckeTDiag_one_prime_mul_heckeTDiag_one_prime_pow 2 Nat.prime_two 1

/-- **At `p = 2`, `T(1, 4)` is the image of `X₀² - 3 X₁`**: the lower term `3 T(2, 2)` of
`T(1, 2)²` cannot be dropped in an integral presentation. -/
example : evalHom 2 2 (X 0 ^ 2 - 3 * X 1) = heckeTDiag 1 4 := by
  have h : evalHom 2 2 (X 0 ^ 2 - 3 * X 1) = heckeTDiag 1 2 ^ 2 - 3 * heckeTDiag 2 2 := by
    simp [map_ofNat, evalHom_X, heckeGen_zero_eq_heckeTDiag 2 two_pos,
      heckeGen_one_eq_heckeTScalar 2 two_pos, heckeTScalar_def]
  rw [h, sq, heckeTDiag_one_two_mul_self]
  simp [zsmul_eq_mul]

/-- **At `p = 1` evaluation is not injective** in positive rank: every generator is the identity
(`heckeGen_p_one`), so `X₀` and `1` have the same image. -/
example (n : ℕ) [NeZero n] : ¬Function.Injective (evalHom n 1) := fun h ↦ by
  have hX := h ((evalHom_X n 1 0).trans ((heckeGen_p_one n 0).trans (map_one _).symm))
  simpa using congrArg totalDegree hX

/-- **Rank zero**: there are no variables and both rings are `ℤ`, so the presentation needs no
rank hypothesis. Nor does it need `p` prime: in rank zero neither `evalHom` nor `R_p` involves `p`,
so the case `p = 2` gives every `p`. -/
example (p : ℕ) : Function.Bijective (evalHomLocal 0 p) := by
  have hev : evalHom 0 p = evalHom 0 2 :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i ↦ i.elim0
  have hR : pLocalSubring 0 p = pLocalSubring 0 2 := by
    have he (e : Fin 0 → ℕ) : primePowDiag 0 p e = primePowDiag 0 2 e := Subsingleton.elim _ _
    simp only [pLocalSubring_def, he]
  refine ⟨fun P Q hPQ ↦ evalHom_injective 0 Nat.prime_two ?_, ?_⟩
  · rw [← hev, ← evalHomLocal_coe, ← evalHomLocal_coe, hPQ]
  · rintro ⟨y, hy⟩
    rw [hR] at hy
    obtain ⟨f, hf⟩ := (range_evalHom 0 Nat.prime_two).ge hy
    exact ⟨f, Subtype.ext ((evalHomLocal_coe 0 p f).trans (hev ▸ hf))⟩

/-- **Rank one, the polynomial-to-Laurent inclusion**: `X` is sent to the double coset `T(p)`. -/
example {p : ℕ} (hp : p.Prime) :
    (laurentPolynomialRingEquiv 1 hp (algebraMap (MvPolynomial (Fin 1) ℤ)
        (Localization.Away (X 0 : MvPolynomial (Fin 1) ℤ)) (X 0)) : RationalHeckeRing 1) =
      integralToRational 1 (diagElem fun _ ↦ p) := by
  have h₀ : heckeGen 1 p 0 = diagElem fun _ ↦ p := heckeGen_rev_zero 1 p
  have h := congrArg Subtype.val
    ((laurentPolynomialRingEquiv_apply 1 hp _).trans (laurentEvalHomLocal_algebraMap 1 p (X 0)))
  rwa [integralToRationalLocal_coe, evalHomLocal_coe, evalHom_X, h₀] at h

/-- **Rank one, the formal inverse**: `X⁻¹` is sent to the double coset of `p⁻¹`. -/
example {p : ℕ} (hp : p.Prime) :
    (laurentPolynomialRingEquiv 1 hp (IsLocalization.Away.invSelf
        (S := Localization.Away (X 0 : MvPolynomial (Fin 1) ℤ)) (X 0 : MvPolynomial (Fin 1) ℤ)) :
        RationalHeckeRing 1) = intPowDiagElem 1 p fun _ ↦ -1 := by
  rw [intPowDiagElem_const_neg_one, ← coe_inv_scalarLocalUnit]
  exact congrArg Subtype.val
    ((laurentPolynomialRingEquiv_apply 1 hp _).trans (laurentEvalHomLocal_invSelf 1 p))

end TauCeti.Examples.HeckePolynomialRing
