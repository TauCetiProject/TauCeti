/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.DiscriminantCharacter
public import TauCeti.Algebra.Module.ZLattice.RootLattice
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Reciprocity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Milgram's formula for a positive definite even lattice

Let `L` be an even full lattice in a real inner product space `E` of even dimension `n = 2k`, with
discriminant group `A_L = L^∨ / L` and quadratic phase `e(q_L(γ)) = exp (π i ‖γ‖²)` on `A_L`
(`ZLattice.IsEven.discriminantQuadraticChar`). **Milgram's formula** evaluates the Gauss sum of
the discriminant form:

`∑_{γ ∈ A_L} e(q_L(γ)) = √|A_L| · e(n/8)`,

where `e(n/8) = i^k`. It is the case `a = c = 1` of the reciprocity law for the Gauss sums of `L`
(`ZLattice.IsEven.gaussSum_eq_mul_dualGaussSum`), whose left side is then `1`: the law reads
`1 = (covol L)⁻¹ i^k ∑_{γ ∈ A_L} e(-q_L(γ))`, and complex conjugation, together with
`covol L = √|A_L|`, turns it into the formula. The formula thus comes from the asymptotics of theta
series near the cusps, as in Milnor–Husemoller, and is independent of the finite arithmetic of the
rational model behind
`TauCeti.IntegralLattice.gaussSign_discriminantQuadraticModule_eq_sigPos_sub_sigNeg`.

Since `√|A_L| > 0`, the formula determines `n` modulo `8` from the discriminant form: `8 ∣ n`
exactly when the Gauss sum is the positive real number `√|A_L|`. For an even unimodular lattice of
even rank the group `A_L` is trivial and the sum is `1`, so `8 ∣ n`; the general statement for even
unimodular lattices of any rank is `ZLattice.IsEven.eight_dvd_finrank`. The root lattice `A₂`, of
rank `2` with `|A_L| = 3`, has Gauss sum `i √3`, and `D₄`, of rank `4` with `|A_L| = 4`, has Gauss
sum `-2`.

The Gauss sum of the discriminant form of an orthogonal sum is the product of the Gauss sums of the
summands (`ZLattice.IsEven.sum_discriminantQuadraticChar_orthSum`), since `q_{L ⊕ M}` is the sum of
`q_L` and `q_M`. Both sides of Milgram's formula are multiplicative, and the orthogonal sums
`A₂ ⊕ A₂` and `D₄ ⊕ D₄` check this against the formula in ranks `4` and `8`: their Gauss sums are
`(i √3)² = -3 = √9 · i²` and `(-2)² = 4 = √16 · i⁴`.

## Main statements

* `ZLattice.IsEven.sum_discriminantQuadraticChar`: Milgram's formula
  `∑_{γ ∈ A_L} e(q_L(γ)) = √|A_L| · i^k` for an even lattice of rank `2k`.
* `ZLattice.IsEven.eight_dvd_finrank_iff_sum_discriminantQuadraticChar_eq`: for an even lattice of
  even rank `n`, `8 ∣ n` if and only if `∑_{γ ∈ A_L} e(q_L(γ)) = √|A_L|`.
* `TauCeti.IntegralLattice.finsum_discriminantQuadraticChar_realModel_typeARootLattice_two`: the
  Gauss sum of the discriminant form of the root lattice `A₂` is `i √3`.
* `TauCeti.IntegralLattice.finsum_discriminantQuadraticChar_realModel_checkerboardLattice_four`:
  the Gauss sum of the discriminant form of the root lattice `D₄` is `-2`.
* `TauCeti.IntegralLattice.finsum_discriminantQuadraticChar_orthSum_realModel_typeARootLattice_two`
  and its analogue `…_orthSum_realModel_checkerboardLattice_four` for `D₄`: the Gauss sums of
  `A₂ ⊕ A₂` and `D₄ ⊕ D₄` are `-3` and `4`, the products of the sums of their summands.

## References

* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Springer, 1973, Appendix 4.
* B. Schoeneberg, *Elliptic Modular Functions*, Springer, 1974, Chapter IX.
-/

public section

open Complex Module
open scoped Pointwise Real

namespace ZLattice

namespace IsEven

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ} (hL : IsEven L)
include hL

/-- **Milgram's formula.** If `L` is an even lattice and `dim E = 2k`, then
`∑_{γ ∈ L^∨/L} e(q_L(γ)) = √|L^∨/L| · i^k`, where `i^k = e(n/8)` for `n = 2k`. -/
theorem sum_discriminantQuadraticChar (hk : finrank ℝ E = 2 * k)
    [Fintype (DiscriminantGroup L)] :
    ∑ γ, hL.discriminantQuadraticChar γ = √(Nat.card (DiscriminantGroup L) : ℝ) * I ^ k := by
  -- The statement involves no measure; the reciprocity law uses the Borel volume.
  borelize E
  have := hL.isIntegral.finite_quotient_smul_submoduleOf_dual 1
  let _ : Fintype (dual L ⧸ (((1 : ℕ) : ℝ) • L).submoduleOf (dual L)) := Fintype.ofFinite _
  have h := gaussSum_eq_mul_dualGaussSum hL hk 1 1
  rw [gaussSum_one] at h
  -- At `a = c = 1` the law reads `1 = (covol L)⁻¹ i^k ∑_γ e(-q_L(γ))`; conjugate it.
  have h' : dualGaussSum L hL (-1) 1 = covolume L * (-I) ^ k := by
    rw [Nat.cast_one, div_one, one_pow, one_mul] at h
    have hcov : (covolume L : ℂ) ≠ 0 := ofReal_ne_zero.mpr (covolume_pos L).ne'
    have hI : I ^ k * (-I) ^ k = 1 := by rw [← mul_pow]; simp
    calc _ = (covolume L : ℂ) * (-I) ^ k * ((covolume L : ℂ)⁻¹ * I ^ k *
          dualGaussSum L hL (-1) 1) := by
          field_simp
          linear_combination (-(dualGaussSum L hL (-1) 1)) * hI
      _ = _ := by push_cast at h; rw [← h, mul_one]
  have hconj := conj_dualGaussSum hL (-1) 1
  rw [neg_neg, h', map_mul, conj_ofReal, map_pow, map_neg, conj_I, neg_neg] at hconj
  -- On a representative `v ∈ L^∨`, `e(q_L(v)) = exp (π i ‖v‖²)` is the summand of `G_{L^∨}(1, 1)`.
  have hq (v : dual L) : hL.discriminantQuadraticChar (Submodule.Quotient.mk v) =
      cexp (2 * π * I * (((1 : ℤ) * ‖(v : E)‖ ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [discriminantQuadraticChar_mk]
    congr 1
    push_cast
    ring
  rw [← dualGaussSum_one hL 1 _ hq, ← hconj, hL.isIntegral.covolume_eq_sqrt_card_discriminantGroup]

/-- **The rank modulo `8` from Milgram's formula.** For an even lattice of even rank `n`, `8 ∣ n`
if and only if the Gauss sum `∑_{γ ∈ L^∨/L} e(q_L(γ))` is the positive real number `√|L^∨/L|`. -/
theorem eight_dvd_finrank_iff_sum_discriminantQuadraticChar_eq (hn : Even (finrank ℝ E))
    [Fintype (DiscriminantGroup L)] :
    8 ∣ finrank ℝ E ↔
      ∑ γ, hL.discriminantQuadraticChar γ = √(Nat.card (DiscriminantGroup L) : ℝ) := by
  obtain ⟨k, hk⟩ := hn
  rw [hL.sum_discriminantQuadraticChar (k := k) (by omega)]
  have hA : (√(Nat.card (DiscriminantGroup L) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne'
  rw [mul_eq_left₀ hA, isPrimitiveRoot_I.pow_eq_one_iff_dvd, hk]
  omega

end IsEven

end ZLattice

namespace TauCeti.IntegralLattice

/-- **Milgram's formula for `A₂`.** The Gauss sum of the discriminant form of the real model of
the root lattice `A₂`, of rank `2` and determinant `3`, is `i √3`. The discriminant group is
finite, so the `finsum` is its finite sum. -/
theorem finsum_discriminantQuadraticChar_realModel_typeARootLattice_two :
    ∑ᶠ γ, ((isEven_realModel_iff _ (isPosDef_typeARootLattice 2)).mpr
      (isEven_typeARootLattice 2)).discriminantQuadraticChar γ = √3 * I := by
  -- Finiteness of the discriminant group is proved through the covolume, for the Borel volume.
  borelize ((typeARootLattice 2).RealModelSpace (isPosDef_typeARootLattice 2))
  have := (isIntegral_realModel _ (isPosDef_typeARootLattice 2)).finite_discriminantGroup
  let _ := Fintype.ofFinite
    (ZLattice.DiscriminantGroup ((typeARootLattice 2).realModel (isPosDef_typeARootLattice 2)))
  rw [finsum_eq_sum_of_fintype, ZLattice.IsEven.sum_discriminantQuadraticChar _ (k := 1)
      (by simp [RealModelSpace.finrank_eq, finrank_carrier]),
    natCard_discriminantGroup_realModel_typeARootLattice_two, pow_one]
  norm_num

/-- **Milgram's formula for `D₄`.** The Gauss sum of the discriminant form of the real model of
the root lattice `D₄`, of rank `4` and determinant `4`, is `√4 · i² = -2`: the three nonzero
classes of `(ℤ/2)²` have `q = 1/2`. -/
theorem finsum_discriminantQuadraticChar_realModel_checkerboardLattice_four :
    ∑ᶠ γ, ((isEven_realModel_iff _ (isPosDef_checkerboardLattice 4)).mpr
      (isEven_checkerboardLattice 4)).discriminantQuadraticChar γ = -2 := by
  have := (isIntegral_realModel _ (isPosDef_checkerboardLattice 4)).finite_discriminantGroup
  let _ := Fintype.ofFinite (ZLattice.DiscriminantGroup
    ((checkerboardLattice 4).realModel (isPosDef_checkerboardLattice 4)))
  rw [finsum_eq_sum_of_fintype, ZLattice.IsEven.sum_discriminantQuadraticChar _ (k := 2)
      (by simp [finrank_carrier]),
    natCard_discriminantGroup_realModel_checkerboardLattice_four, Nat.cast_ofNat,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  simp

/-- **The discriminant Gauss sum of `A₂ ⊕ A₂`.** The Gauss sum of the discriminant form of the
orthogonal sum of two copies of the real model of `A₂` is the product `(i √3)² = -3` of the sums
of the summands. This is the value `√9 · i²` of Milgram's formula in rank `4`. -/
theorem finsum_discriminantQuadraticChar_orthSum_realModel_typeARootLattice_two :
    ∑ᶠ γ, (ZLattice.isEven_orthSum_iff.mpr
      ⟨(isEven_realModel_iff _ (isPosDef_typeARootLattice 2)).mpr (isEven_typeARootLattice 2),
        (isEven_realModel_iff _ (isPosDef_typeARootLattice 2)).mpr
          (isEven_typeARootLattice 2)⟩).discriminantQuadraticChar γ = -3 := by
  set L := (typeARootLattice 2).realModel (isPosDef_typeARootLattice 2)
  have hL := isIntegral_realModel _ (isPosDef_typeARootLattice 2)
  have := hL.finite_discriminantGroup
  have := (ZLattice.isIntegral_orthSum_iff.mpr ⟨hL, hL⟩).finite_discriminantGroup
  let _ := Fintype.ofFinite (ZLattice.DiscriminantGroup L)
  let _ := Fintype.ofFinite (ZLattice.DiscriminantGroup (ZLattice.orthSum L L))
  have h := finsum_discriminantQuadraticChar_realModel_typeARootLattice_two
  rw [finsum_eq_sum_of_fintype] at h ⊢
  rw [ZLattice.IsEven.sum_discriminantQuadraticChar_orthSum, h, mul_mul_mul_comm, ← ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  simp

/-- **The discriminant Gauss sum of `D₄ ⊕ D₄`.** The Gauss sum of the discriminant form of the
orthogonal sum of two copies of the real model of `D₄` is the product `(-2)² = 4` of the sums of
the summands: on `(ℤ/2)⁴`, `q` is `1/2` on the `6` pairs with exactly one nonzero entry and `0` on
the other `10` classes. This is the value `√16 · i⁴` of Milgram's formula in rank `8`. -/
theorem finsum_discriminantQuadraticChar_orthSum_realModel_checkerboardLattice_four :
    ∑ᶠ γ, (ZLattice.isEven_orthSum_iff.mpr
      ⟨(isEven_realModel_iff _ (isPosDef_checkerboardLattice 4)).mpr (isEven_checkerboardLattice 4),
        (isEven_realModel_iff _ (isPosDef_checkerboardLattice 4)).mpr
          (isEven_checkerboardLattice 4)⟩).discriminantQuadraticChar γ = 4 := by
  set L := (checkerboardLattice 4).realModel (isPosDef_checkerboardLattice 4)
  have hL := isIntegral_realModel _ (isPosDef_checkerboardLattice 4)
  have := hL.finite_discriminantGroup
  have := (ZLattice.isIntegral_orthSum_iff.mpr ⟨hL, hL⟩).finite_discriminantGroup
  let _ := Fintype.ofFinite (ZLattice.DiscriminantGroup L)
  let _ := Fintype.ofFinite (ZLattice.DiscriminantGroup (ZLattice.orthSum L L))
  have h := finsum_discriminantQuadraticChar_realModel_checkerboardLattice_four
  rw [finsum_eq_sum_of_fintype] at h ⊢
  rw [ZLattice.IsEven.sum_discriminantQuadraticChar_orthSum, h]
  norm_num

end TauCeti.IntegralLattice
