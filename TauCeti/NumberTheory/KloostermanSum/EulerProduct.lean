/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KloostermanSum.Angle
public import TauCeti.NumberTheory.KloostermanSum.Integrality
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.NumberTheory.LSeries.ClosedPoint
import TauCeti.NumberTheory.LucasSequence.Specializations
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Integral coefficients of the Kloosterman moment series

At a closed point of the multiplicative group with residue field `F`, write `α, β` for the
reciprocal roots of the Kloosterman polynomial. The symmetric power has local weights
`α ^ i * β ^ (k - i)` for `0 ≤ i ≤ k`. The Kloosterman lifting formula raises these weights
to the relative extension degree. Thus the logarithm of the product of the corresponding
polynomial L-series recovers the symmetric-power moments over every finite extension.

All local weights are algebraic integers, so the Euler product has algebraic integer
coefficients by the monic polynomial expansion of `TauCeti.Polynomial.lSeries`.
Rationality of the moment series then gives integer coefficients. This works
even for the nonpolynomial zeroth moment series.

## References

* J. Fresán, C. Sabbah and J.-D. Yu, *Hodge theory of Kloosterman connections*, Duke Math.
  J. 171 (2022), 1649–1747, §1.1, for the moment series and its integrality.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1997,
  Chapter 5, §5.5, for the lifting identity used in `TauCeti.kloostermanSum_lift`.
-/

public section

open Finset UniqueFactorizationMonoid
open scoped ComplexConjugate PowerSeries Polynomial

namespace TauCeti

variable {F : Type*} [Field F] [Finite F]

open _root_.Polynomial in
/-- The root selected by the Kloosterman angle is an algebraic integer whenever the
character is nontrivial and the frequencies are not both zero. -/
theorem isIntegral_kloostermanRoot {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F}
    (hab : a ≠ 0 ∨ b ≠ 0) : IsIntegral ℤ (ψ.kloostermanRoot a b) := by
  classical
  let O := integralClosure ℤ ℂ
  let c : O := kloostermanSum 1 ψ.toIntegralClosure a b
  have hc : (c : ℂ) = kloostermanSum 1 ψ a b := by
    let := Fintype.ofFinite F
    simp [c, O, kloostermanSum_def]
  refine isIntegral_trans (A := O) _ ⟨X ^ 2 + (C c * X + C (Nat.card F : O)),
    monic_X_pow_add ?_, ?_⟩
  · exact (degree_add_le _ _).trans_lt (max_lt ((degree_C_mul_X_le _).trans_lt (by norm_num))
      (degree_C_le.trans_lt (by norm_num)))
  · have h := (sq_add_kloostermanSum_one_mul_add_card_eq_zero_iff hψ hab).mpr (Or.inl rfl)
    simpa [eval₂_add, eval₂_mul, eval₂_pow, hc, add_assoc] using h

section Local

open TauCeti.FiniteField

/-- The local symmetric-power weight at a monic irreducible polynomial. Setting the
weight at the origin to zero removes that Euler factor, including for `k = 0`. -/
private noncomputable def localWeight (k i : ℕ) (P : F[X]) : ℂ := by
  classical
  exact if h : Irreducible P then
    letI := Fact.mk h
    letI := AdjoinRoot.finite_of_ne_zero h.ne_zero
    let a := AdjoinRoot.root P
    let α := (stdAddChar (AdjoinRoot P)).kloostermanRoot 1 a
    if a = 0 then 0 else α ^ i * conj α ^ (k - i)
  else 0

private theorem isIntegral_localWeight (k i : ℕ) (P : F[X]) :
    IsIntegral ℤ (localWeight k i P) := by
  classical
  by_cases h : Irreducible P
  · have := Fact.mk h
    have := AdjoinRoot.finite_of_ne_zero h.ne_zero
    have hα := isIntegral_kloostermanRoot (stdAddChar_ne_one (AdjoinRoot P))
      (a := 1) (b := AdjoinRoot.root P) (Or.inl one_ne_zero)
    simp only [localWeight, dite_eq_left h]
    split
    · exact isIntegral_zero
    · exact (hα.pow _).mul (hα.star.pow _)
  · simp [localWeight, h, isIntegral_zero]

variable (E : Type*) [Field E] [Finite E]

/-- Over a residue field extension the trace on the symmetric power is the power sum
of the local weights, with exponent the relative degree. -/
private theorem sum_localWeight_pow [DecidableEq E] {P : F[X]} [hi : Fact (Irreducible P)]
    [Algebra (AdjoinRoot P) E] (k : ℕ) :
    ∑ i ∈ range (k + 1), localWeight k i P ^ Module.finrank (AdjoinRoot P) E =
      if algebraMap (AdjoinRoot P) E (AdjoinRoot.root P) = 0 then 0 else
        lucasU (-kloostermanSum 1 (stdAddChar E) 1
          (algebraMap (AdjoinRoot P) E (AdjoinRoot.root P))) (Nat.card E) (k + 1) := by
  classical
  have := AdjoinRoot.finite_of_ne_zero hi.out.ne_zero
  have : Module.Finite (AdjoinRoot P) E := .of_finite
  simp only [localWeight, dite_eq_left hi.out, map_eq_zero]
  by_cases ha : AdjoinRoot.root P = 0
  · simp [ha, zero_pow (Module.finrank_pos.ne' : Module.finrank (AdjoinRoot P) E ≠ 0)]
  let ψ := stdAddChar (AdjoinRoot P)
  let α := ψ.kloostermanRoot 1 (AdjoinRoot.root P)
  have hsum := kloostermanRoot_pow_add_conj_pow_eq_neg_kloostermanSum_one_liftTrace E
    (stdAddChar_ne_one (AdjoinRoot P)) (a := 1) one_ne_zero ha
  rw [liftTrace_stdAddChar, map_one] at hsum
  have hprod : α ^ Module.finrank (AdjoinRoot P) E * conj α ^ Module.finrank (AdjoinRoot P) E =
      Nat.card E := by
    rw [← mul_pow, AddChar.kloostermanRoot_mul_conj,
      Module.natCard_eq_pow_finrank (K := AdjoinRoot P) (V := E), Nat.cast_pow]
  rw [ite_eq_right ha, ← hsum, ← hprod, lucasU_add_mul_succ]
  simp [ha, mul_pow, ← pow_mul, mul_comm]

/-- Embed the residue field of the closed point under `x` by sending its canonical
generator to `x`. The relative degree is the exponent in the lifted sum. -/
private theorem sum_localWeight_minpoly_pow [Algebra F E] [DecidableEq E] (k : ℕ) (x : E) :
    ∑ i ∈ range (k + 1), localWeight k i (minpoly F x) ^
        (Module.finrank F E / (minpoly F x).natDegree) =
      if x = 0 then 0 else lucasU (-kloostermanSum 1 (stdAddChar E) 1 x) (Nat.card E) (k + 1) := by
  let P := minpoly F x
  have hi : Irreducible P := minpoly.irreducible (.of_finite F x)
  have := Fact.mk hi
  let ι := AdjoinRoot.liftAlgHom P (Algebra.ofId F E) x (by
    rw [Algebra.toRingHom_ofId, ← Polynomial.aeval_def]
    exact minpoly.aeval F x)
  let := ι.toRingHom.toAlgebra
  have hx : algebraMap (AdjoinRoot P) E (AdjoinRoot.root P) = x := by
    rw [RingHom.algebraMap_toAlgebra]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have hd : Module.finrank F E / P.natDegree = Module.finrank (AdjoinRoot P) E := by
    have hdim : Module.finrank F (AdjoinRoot P) = P.natDegree :=
      finrank_quotient_span_eq_natDegree
    rw [← hdim]
    exact Module.finrank_div_finrank_cancel_left F (AdjoinRoot P) E
      (hdim.trans_ne hi.natDegree_pos.ne')
  rw [hd, sum_localWeight_pow E, hx]

/-- The lifted sums of the individual weights add to the symmetric-power moment.
The omitted point at the origin contributes zero. -/
private theorem sum_extensionSum_localWeight (F : Type*) [Field F] [Finite F] [Algebra F E]
    (k : ℕ) :
    ∑ i ∈ range (k + 1), Polynomial.extensionSum E (localWeight (F := F) k i) =
      symPowerKloostermanMoment (stdAddChar E) k := by
  classical
  let := Fintype.ofFinite E
  simp only [Polynomial.extensionSum_def]
  rw [sum_comm]
  simp_rw [sum_localWeight_minpoly_pow E]
  rw [Fintype.sum_eq_add_sum_units, symPowerKloostermanMoment_def]
  simp

end Local

section Series

open PowerSeries

variable (p : ℕ) [Fact p.Prime] (k : ℕ)

/-- The moment series is a product of `k + 1` L-series. The `i`-th series collects the
reciprocal linear factors with weight `α ^ i * β ^ (k - i)` at all nonzero closed points. -/
private theorem symPowerKloostermanMomentSeries_eq_prod_lSeries :
    symPowerKloostermanMomentSeries p k =
      ∏ i ∈ range (k + 1), Polynomial.lSeries fun g : (ZMod p)[X] ↦
        ((normalizedFactors g).map (localWeight k i)).prod := by
  have h₀ (i : ℕ) := Polynomial.constantCoeff_lSeries_of_isMonicMultiplicative
    (Polynomial.isMonicMultiplicative_prod_normalizedFactors (localWeight (F := ZMod p) k i))
  rw [← logOf_inj (constantCoeff_symPowerKloostermanMomentSeries p k)
    (by rw [map_prod]; exact prod_eq_one fun i _ ↦ h₀ i),
    logOf_symPowerKloostermanMomentSeries, logOf_prod fun i _ ↦ h₀ i]
  ext m
  rw [coeff_mk, map_sum]
  by_cases hm : m = 0
  · subst m
    simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf, h₀]
  · rw [symPowerKloostermanMomentAt_def, ← sum_extensionSum_localWeight _ (ZMod p),
      Finset.smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simpa only [GaloisField.finrank p hm] using
      (Polynomial.coeff_logOf_lSeries_prod_normalizedFactors (GaloisField p m)
        (localWeight (F := ZMod p) k i)).symm

/-- Every coefficient of the Kloosterman moment series is a rational integer, for every
prime and every symmetric power, including the zeroth. -/
theorem exists_intCast_eq_coeff_symPowerKloostermanMomentSeries (n : ℕ) :
    ∃ z : ℤ, (z : ℂ) = coeff n (symPowerKloostermanMomentSeries p k) := by
  have hint : IsIntegral ℤ (coeff n (symPowerKloostermanMomentSeries p k)) := by
    rw [symPowerKloostermanMomentSeries_eq_prod_lSeries, coeff_prod]
    refine IsIntegral.sum _ fun l _ ↦ IsIntegral.prod _ fun i _ ↦ ?_
    rw [Polynomial.coeff_lSeries_eq_sum_monicOfCoeff]
    refine IsIntegral.sum _ fun c _ ↦ IsIntegral.multiset_prod fun y hy ↦ ?_
    obtain ⟨P, -, rfl⟩ := Multiset.mem_map.mp hy
    exact isIntegral_localWeight k i P
  obtain ⟨Q, hQ⟩ := exists_map_eq_symPowerKloostermanMomentSeries p k
  rw [← hQ, coeff_map, isIntegral_algebraMap_iff, IsIntegrallyClosed.isIntegral_iff] at hint
  obtain ⟨z, hz⟩ := hint
  exact ⟨z, by rw [← hQ, coeff_map, ← hz, eq_intCast, map_intCast]⟩

end Series

end TauCeti
