/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.Data.Nat.Factorization.Basic
public import TauCeti.NumberTheory.DirichletCharacter.CoprimeLevel
public import TauCeti.NumberTheory.DirichletCharacter.LocalFactor
public import TauCeti.NumberTheory.KloostermanSum.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Twisted multiplicativity of Kloosterman sums

For a Dirichlet character `χ` modulo `c` and `m, n ∈ ZMod c`, the Kloosterman sum
`S_χ(m, n; c) = K(χ, ψ_c; m, n) = ∑_{x ∈ (ZMod c)ˣ} χ(x) e((m x + n x⁻¹) / c)` is
`TauCeti.kloostermanSum χ ZMod.stdAddChar m n`, with `ψ_c = ZMod.stdAddChar`. This file factors it
along the Chinese remainder theorem.

For coprime `c₁, c₂` and `c = c₁ c₂`, let `χ₁, χ₂` be the two Chinese remainder factors of `χ`
(`DirichletCharacter.coprimeLevelEquiv`). Then

  `S_χ(m, n; c) = S_{χ₁}(c₂' m, c₂' n; c₁) · S_{χ₂}(c₁' m, c₁' n; c₂)`,

where `c₂' c₂ ≡ 1 (mod c₁)`, `c₁' c₁ ≡ 1 (mod c₂)`, and `m, n` are read modulo `c₁` and `c₂` on the
right. The summation variable is split by `ZMod.chineseRemainder`, and the additive character by
`ZMod.stdAddChar_eq_mul_of_coprime`; the shifts by `c₂'` and `c₁'` come from the latter. Along the
whole prime factorization of `c`, the same argument with `ZMod.equivPi` and
`ZMod.stdAddChar_eq_prod_primeFactors` writes `S_χ(m, n; c)` as a product over the prime-power
parts `q_p = p ^ v_p(c)` of `c`, with shifts by the inverses of the cofactors `c / q_p` modulo
`q_p`. This reduces bounds for Kloosterman sums modulo `c` to bounds modulo prime powers.

Both factorizations apply `TauCeti.kloostermanSum_eq_mul_of_ringEquiv` and
`TauCeti.kloostermanSum_eq_prod_of_ringEquiv`, which factor Kloosterman sums over a product of
finite commutative rings for characters that split along the factors. The characters split by
`DirichletCharacter.coprimeLevelEquiv` and by the local factors `DirichletCharacter.localFactor`
(`DirichletCharacter.apply_eq_prod_localFactor`).

## Main results

* `TauCeti.kloostermanSum_zmod_mul`: twisted multiplicativity of `S_χ(m, n; c₁ c₂)` for coprime
  `c₁, c₂`, with the Chinese remainder factors of `χ`.
* `TauCeti.kloostermanSum_one_zmod_mul`: the untwisted case
  `S(m, n; c₁ c₂) = S(c₂' m, c₂' n; c₁) S(c₁' m, c₁' n; c₂)`.
* `TauCeti.kloostermanSum_zmod_eq_prod`: `S_χ(m, n; c)` as a product over the prime-power parts
  of `c`, with the local factors `χ_p` of `χ`.
* `TauCeti.kloostermanSum_one_zmod_eq_prod`: the untwisted case of the prime-power product.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004,
  Chapter 12, §12.3 (Kloosterman sums to prime-power moduli and twisted multiplicativity).
-/

public section

namespace TauCeti

open DirichletCharacter

/-- **Twisted multiplicativity of Kloosterman sums.** For coprime `c₁, c₂` and a Dirichlet character
`χ` modulo `c₁ c₂` with Chinese remainder factors `χ₁, χ₂`,
`S_χ(m, n; c₁ c₂) = S_{χ₁}(c₂' m, c₂' n; c₁) · S_{χ₂}(c₁' m, c₁' n; c₂)`, where
`S_χ(m, n; c)` is the Kloosterman sum with the standard additive character, `c₂' = c₂⁻¹` modulo
`c₁`, `c₁' = c₁⁻¹` modulo `c₂`, and `m, n` are reduced modulo `c₁` and `c₂`. -/
theorem kloostermanSum_zmod_mul {c₁ c₂ : ℕ} [NeZero c₁] [NeZero c₂] (h : c₁.Coprime c₂)
    (χ : DirichletCharacter ℂ (c₁ * c₂)) (m n : ZMod (c₁ * c₂)) :
    kloostermanSum χ ZMod.stdAddChar m n =
      kloostermanSum ((coprimeLevelEquiv h).symm χ).1 ZMod.stdAddChar
          ((c₂ : ZMod c₁)⁻¹ * ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁) m)
          ((c₂ : ZMod c₁)⁻¹ * ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁) n) *
        kloostermanSum ((coprimeLevelEquiv h).symm χ).2 ZMod.stdAddChar
          ((c₁ : ZMod c₂)⁻¹ * ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂) m)
          ((c₁ : ZMod c₂)⁻¹ * ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂) n) := by
  let e := ZMod.chineseRemainder h
  have hχ (x : ZMod (c₁ * c₂)) :
      χ x = ((coprimeLevelEquiv h).symm χ).1 (e x).1 *
        ((coprimeLevelEquiv h).symm χ).2 (e x).2 := by
    conv_lhs => rw [← (coprimeLevelEquiv h).apply_symm_apply χ, ← e.symm_apply_apply x]
    exact coprimeLevelEquiv_apply_chineseRemainder_symm _ _ h (e x)
  have hψ (x : ZMod (c₁ * c₂)) :
      ZMod.stdAddChar x = (ZMod.stdAddChar.mulShift (c₂ : ZMod c₁)⁻¹) (e x).1 *
        (ZMod.stdAddChar.mulShift (c₁ : ZMod c₂)⁻¹) (e x).2 := by
    simp only [AddChar.mulShift_apply, e, ZMod.chineseRemainder_apply_eq_castHom]
    exact ZMod.stdAddChar_eq_mul_of_coprime h x
  rw [kloostermanSum_eq_mul_of_ringEquiv e hχ hψ, kloostermanSum_mulShift,
    kloostermanSum_mulShift]
  simp only [e, ZMod.chineseRemainder_apply_eq_castHom]

/-- **Multiplicativity of untwisted Kloosterman sums.** For coprime `c₁, c₂`,
`S(m, n; c₁ c₂) = S(c₂' m, c₂' n; c₁) · S(c₁' m, c₁' n; c₂)`, where `c₂' = c₂⁻¹` modulo `c₁` and
`c₁' = c₁⁻¹` modulo `c₂`. For instance `S(1, 1; 15) = S(2, 2; 3) · S(2, 2; 5)`. -/
theorem kloostermanSum_one_zmod_mul {c₁ c₂ : ℕ} [NeZero c₁] [NeZero c₂] (h : c₁.Coprime c₂)
    (m n : ZMod (c₁ * c₂)) :
    kloostermanSum 1 ZMod.stdAddChar m n =
      kloostermanSum 1 ZMod.stdAddChar
          ((c₂ : ZMod c₁)⁻¹ * ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁) m)
          ((c₂ : ZMod c₁)⁻¹ * ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁) n) *
        kloostermanSum 1 ZMod.stdAddChar
          ((c₁ : ZMod c₂)⁻¹ * ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂) m)
          ((c₁ : ZMod c₂)⁻¹ * ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂) n) := by
  simpa using kloostermanSum_zmod_mul h 1 m n

/-- **Kloosterman sums along the prime factorization of the modulus.** Let `c ≠ 0`, with prime-power
parts `q_p = p ^ v_p(c)` and cofactors `r_p = c / q_p`, and let `χ_p` be the local factors of the
Dirichlet character `χ` modulo `c` (`DirichletCharacter.localFactor`). Then
`S_χ(m, n; c) = ∏_p S_{χ_p}(r_p' m, r_p' n; q_p)`, with `r_p' = r_p⁻¹` modulo `q_p` and `m, n`
reduced modulo `q_p`. -/
theorem kloostermanSum_zmod_eq_prod {c : ℕ} [NeZero c] (χ : DirichletCharacter ℂ c)
    (m n : ZMod c) :
    kloostermanSum χ ZMod.stdAddChar m n = ∏ p ∈ c.primeFactors,
      kloostermanSum (localFactor p χ) ZMod.stdAddChar
        (((ordCompl[p] c : ℕ) : ZMod (ordProj[p] c))⁻¹ *
          ZMod.castHom (Nat.ordProj_dvd c p) (ZMod (ordProj[p] c)) m)
        (((ordCompl[p] c : ℕ) : ZMod (ordProj[p] c))⁻¹ *
          ZMod.castHom (Nat.ordProj_dvd c p) (ZMod (ordProj[p] c)) n) := by
  -- Split along `ZMod.equivPi`, indexed by the subtype of prime factors of `c`.
  let e := ZMod.equivPi c (NeZero.ne c)
  have hχ (x : ZMod c) : χ x = ∏ p : c.primeFactors, localFactor (p : ℕ) χ (e x p) := by
    simp only [e, ZMod.equivPi_apply]
    rw [χ.apply_eq_prod_localFactor x, ← Finset.prod_coe_sort]
  have hψ (x : ZMod c) : ZMod.stdAddChar x = ∏ p : c.primeFactors,
      (ZMod.stdAddChar.mulShift ((ordCompl[(p : ℕ)] c : ℕ) : ZMod (ordProj[(p : ℕ)] c))⁻¹)
        (e x p) := by
    simp only [AddChar.mulShift_apply, e, ZMod.equivPi_apply]
    rw [ZMod.stdAddChar_eq_prod_primeFactors x, ← Finset.prod_coe_sort]
  rw [kloostermanSum_eq_prod_of_ringEquiv e hχ hψ, ← Finset.prod_coe_sort c.primeFactors]
  simp only [kloostermanSum_mulShift, e, ZMod.equivPi_apply]

/-- **Untwisted Kloosterman sums along the prime factorization of the modulus.** For `c ≠ 0`, with
prime-power parts `q_p = p ^ v_p(c)` and cofactors `r_p = c / q_p`,
`S(m, n; c) = ∏_p S(r_p' m, r_p' n; q_p)`, with `r_p' = r_p⁻¹` modulo `q_p` and `m, n` reduced
modulo `q_p`. -/
theorem kloostermanSum_one_zmod_eq_prod {c : ℕ} [NeZero c] (m n : ZMod c) :
    kloostermanSum 1 ZMod.stdAddChar m n = ∏ p ∈ c.primeFactors,
      kloostermanSum 1 ZMod.stdAddChar
        (((ordCompl[p] c : ℕ) : ZMod (ordProj[p] c))⁻¹ *
          ZMod.castHom (Nat.ordProj_dvd c p) (ZMod (ordProj[p] c)) m)
        (((ordCompl[p] c : ℕ) : ZMod (ordProj[p] c))⁻¹ *
          ZMod.castHom (Nat.ordProj_dvd c p) (ZMod (ordProj[p] c)) n) := by
  simpa using kloostermanSum_zmod_eq_prod 1 m n

end TauCeti
