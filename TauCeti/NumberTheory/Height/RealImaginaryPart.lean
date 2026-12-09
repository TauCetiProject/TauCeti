/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.NumberTheory.Height.NumberField
import Mathlib.FieldTheory.Relrank
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.Analysis.Complex.Minpoly

/-!
# Heights and degrees of the real and imaginary parts of an algebraic number

The real and imaginary parts of an algebraic complex number `x` are real algebraic numbers. Their
absolute logarithmic heights and their degrees over `ℚ` are controlled by those of `x`:

* `h(Re x) ≤ 2 h(x) + 2 log 2` and `h(Im x) ≤ 2 h(x) + 2 log 2`;
* `[ℚ(Re x) : ℚ] ≤ [ℚ(x) : ℚ] ^ 2` and `[ℚ(Im x) : ℚ] ≤ [ℚ(x) : ℚ] ^ 2`.

These bounds let a point of `ℂⁿ` with algebraic coordinates be measured through the real point of
`ℝ²ⁿ` formed by the real and imaginary parts of its coordinates, at the cost of a bounded change
of height and degree, as in counting arguments for algebraic points on definable sets.

The height bounds come from `Re x = (x + conj x) / 2` and `Im x = (x - conj x) / (2 i)`, since
complex conjugation preserves absolute heights, together with the absolute bounds
`NumberField.absLogHeight₁_add_le` and `NumberField.absLogHeight₁_mul_le`. For the degree, both
parts are real numbers in the field `L = ℚ(x, conj x, i)` of degree at most `2 [ℚ(x) : ℚ] ^ 2`.
Since `i ∈ L` is not real, a real element of `L` generates a proper subfield of `L`, of degree at
most `[L : ℚ] / 2`.

## Main results

* `Complex.isAlgebraic_re`, `Complex.isAlgebraic_im`: the parts of an algebraic number are
  algebraic.
* `Complex.absLogHeight₁_re_le`, `Complex.absLogHeight₁_im_le`: the height bounds.
* `Complex.natDegree_minpoly_re_le`, `Complex.natDegree_minpoly_im_le`: the degree bounds.
* `Complex.two_mul_natDegree_minpoly_le_finrank`: a real number in a finite extension `L` of `ℚ`
  inside `ℂ` containing `i` has degree at most `[L : ℚ] / 2`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §9, for the height inequalities.
* J. Tsimerman, *The André–Oort conjecture for `A_g`*, Ann. of Math. 187 (2018), §6.2, for the
  passage to real and imaginary parts in point counting.
-/

public section

open ComplexConjugate IntermediateField Module NumberField Polynomial

namespace Complex

/-- The real part of an algebraic complex number is algebraic. -/
theorem isAlgebraic_re (x : ℂ) (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ x.re := by
  have hc : IsAlgebraic ℚ (conj x) := hx.algHom (starRingEnd ℂ).toRatAlgHom
  have h : IsAlgebraic ℚ ((x + conj x) * 2⁻¹) :=
    (hx.add hc).mul (isAlgebraic_algebraMap (2 : ℚ)).inv
  rw [← div_eq_mul_inv, ← re_eq_add_conj] at h
  exact (isAlgebraic_algHom_iff ofRealHom.toRatAlgHom ofReal_injective).mp h

/-- The imaginary part of an algebraic complex number is algebraic. -/
theorem isAlgebraic_im (x : ℂ) (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ x.im := by
  have hc : IsAlgebraic ℚ (conj x) := hx.algHom (starRingEnd ℂ).toRatAlgHom
  have h : IsAlgebraic ℚ ((x - conj x) * (2 * I)⁻¹) :=
    (hx.sub hc).mul ((isAlgebraic_algebraMap (2 : ℚ)).mul (isIntegral_I ℚ).isAlgebraic).inv
  rw [← div_eq_mul_inv, ← im_eq_sub_conj] at h
  exact (isAlgebraic_algHom_iff ofRealHom.toRatAlgHom ofReal_injective).mp h

/-- **Height of the real part.** The real part of an algebraic complex number `x` has absolute
logarithmic height at most `2 h(x) + 2 log 2`. -/
theorem absLogHeight₁_re_le (x : ℂ) (hx : IsAlgebraic ℚ x) :
    absLogHeight₁ x.re ≤ 2 * absLogHeight₁ x + 2 * Real.log 2 := by
  have hc : IsAlgebraic ℚ (conj x) := hx.algHom (starRingEnd ℂ).toRatAlgHom
  have h2 : IsAlgebraic ℚ (2 : ℂ) := isAlgebraic_algebraMap (2 : ℚ)
  have h₁ := absLogHeight₁_add_le hx hc
  have h₂ := absLogHeight₁_mul_le (hx.add hc) h2.inv
  rw [← absLogHeight₁_map ofRealHom, ofRealHom_eq_coe, re_eq_add_conj, div_eq_mul_inv]
  rw [absLogHeight₁_inv, absLogHeight₁_ofNat] at h₂
  rw [absLogHeight₁_map] at h₁
  linarith

/-- **Height of the imaginary part.** The imaginary part of an algebraic complex number `x` has
absolute logarithmic height at most `2 h(x) + 2 log 2`. -/
theorem absLogHeight₁_im_le (x : ℂ) (hx : IsAlgebraic ℚ x) :
    absLogHeight₁ x.im ≤ 2 * absLogHeight₁ x + 2 * Real.log 2 := by
  have hc : IsAlgebraic ℚ (conj x) := hx.algHom (starRingEnd ℂ).toRatAlgHom
  have h2 : IsAlgebraic ℚ (2 : ℂ) := isAlgebraic_algebraMap (2 : ℚ)
  have hI : IsAlgebraic ℚ I := (isIntegral_I ℚ).isAlgebraic
  -- `i` is a root of unity, so it has height zero.
  have hI₀ : absLogHeight₁ I = 0 := by
    have h := absLogHeight₁_pow I 4
    rw [I_pow_four, absLogHeight₁_one] at h
    push_cast at h
    linarith
  have h₁ := absLogHeight₁_sub_le hx hc
  have h₂ := absLogHeight₁_mul_le (hx.sub hc) (h2.mul hI).inv
  have h₃ := absLogHeight₁_mul_le h2 hI
  rw [← absLogHeight₁_map ofRealHom, ofRealHom_eq_coe, im_eq_sub_conj, div_eq_mul_inv]
  rw [absLogHeight₁_inv] at h₂
  rw [absLogHeight₁_map] at h₁
  rw [absLogHeight₁_ofNat, hI₀] at h₃
  linarith

/-- A real number lying, as a complex number, in a finite extension `L` of `ℚ` inside `ℂ` that
contains `i` has degree at most `[L : ℚ] / 2`: the subfield of `L` it generates lies in `ℝ`, so
it misses `i` and is a proper subfield. -/
theorem two_mul_natDegree_minpoly_le_finrank {L : IntermediateField ℚ ℂ} [FiniteDimensional ℚ L]
    (hI : I ∈ L) {r : ℝ} (hr : (r : ℂ) ∈ L) :
    2 * (minpoly ℚ r).natDegree ≤ finrank ℚ L := by
  have hint : IsIntegral ℚ (r : ℂ) :=
    (IntermediateField.isIntegral_iff (x := (⟨r, hr⟩ : L))).mp (Algebra.IsIntegral.isIntegral _)
  have hdeg : (minpoly ℚ r).natDegree = finrank ℚ ℚ⟮(r : ℂ)⟯ := by
    rw [adjoin.finrank hint, ← minpoly.algHom_eq ofRealHom.toRatAlgHom ofReal_injective r]
    rfl
  -- `ℚ(r)` lies in the real subfield of `ℂ`, so it does not contain `i`.
  have hIr : I ∉ ℚ⟮(r : ℂ)⟯ := by
    have hle : ℚ⟮(r : ℂ)⟯ ≤ (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange :=
      adjoin_simple_le_iff.mpr ⟨r, rfl⟩
    rintro h
    obtain ⟨t, ht⟩ := hle h
    simpa using congrArg im ht
  have hle : ℚ⟮(r : ℂ)⟯ ≤ L := adjoin_simple_le_iff.mpr hr
  have hmul := finrank_bot_mul_relfinrank hle
  have hne : relfinrank ℚ⟮(r : ℂ)⟯ L ≠ 1 := fun h ↦ hIr (relfinrank_eq_one_iff.mp h hI)
  have hpos : 0 < relfinrank ℚ⟮(r : ℂ)⟯ L := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    rw [h, mul_zero] at hmul
    exact finrank_pos.ne' hmul.symm
  rw [hdeg, ← hmul, mul_comm 2]
  exact Nat.mul_le_mul_left _ (show 2 ≤ relfinrank ℚ⟮(r : ℂ)⟯ L by omega)

/-- The field `ℚ(x, conj x, i)` generated by an algebraic number `x`, its complex conjugate and
`i` has degree at most `2 [ℚ(x) : ℚ] ^ 2` and contains the real and imaginary parts of `x`. -/
private theorem exists_intermediateField (x : ℂ) (hx : IsAlgebraic ℚ x) :
    ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧
      finrank ℚ L ≤ 2 * (minpoly ℚ x).natDegree ^ 2 ∧ I ∈ L ∧ (x.re : ℂ) ∈ L ∧ (x.im : ℂ) ∈ L := by
  have hc : IsIntegral ℚ (conj x) := (hx.algHom (starRingEnd ℂ).toRatAlgHom).isIntegral
  have hI : IsIntegral ℚ I := isIntegral_I ℚ
  have := adjoin.finiteDimensional hx.isIntegral
  have := adjoin.finiteDimensional hc
  have := adjoin.finiteDimensional hI
  have hxL : x ∈ ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯ :=
    (le_sup_left.trans le_sup_left : ℚ⟮x⟯ ≤ ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯)
      (mem_adjoin_simple_self ℚ x)
  have hcL : conj x ∈ ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯ :=
    (le_sup_right.trans le_sup_left : ℚ⟮conj x⟯ ≤ ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯)
      (mem_adjoin_simple_self ℚ (conj x))
  have hIL : I ∈ ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯ :=
    (le_sup_right : ℚ⟮I⟯ ≤ ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯) (mem_adjoin_simple_self ℚ I)
  have h2L : (2 : ℂ) ∈ ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯ := ofNat_mem _ 2
  refine ⟨ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯, inferInstance, ?_, hIL, ?_, ?_⟩
  · have hdx : finrank ℚ ℚ⟮x⟯ = (minpoly ℚ x).natDegree := adjoin.finrank hx.isIntegral
    have hdc : finrank ℚ ℚ⟮conj x⟯ = (minpoly ℚ x).natDegree := by
      rw [adjoin.finrank hc, ← minpoly.algHom_eq (starRingEnd ℂ).toRatAlgHom
        (starRingEnd ℂ).injective x]
      rfl
    have hdI : finrank ℚ ℚ⟮I⟯ = 2 := by
      rw [adjoin.finrank hI, minpoly_I (irreducible_X_sq_add_one ℚ)]
      compute_degree!
    calc finrank ℚ ↥(ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯ ⊔ ℚ⟮I⟯)
        ≤ finrank ℚ ↥(ℚ⟮x⟯ ⊔ ℚ⟮conj x⟯) * finrank ℚ ℚ⟮I⟯ := finrank_sup_le _ _
      _ ≤ finrank ℚ ℚ⟮x⟯ * finrank ℚ ℚ⟮conj x⟯ * finrank ℚ ℚ⟮I⟯ :=
        Nat.mul_le_mul_right _ (finrank_sup_le _ _)
      _ = 2 * (minpoly ℚ x).natDegree ^ 2 := by rw [hdx, hdc, hdI]; ring
  · rw [re_eq_add_conj]
    exact div_mem (add_mem hxL hcL) h2L
  · rw [im_eq_sub_conj]
    exact div_mem (sub_mem hxL hcL) (mul_mem h2L hIL)

/-- **Degree of the real part.** The degree over `ℚ` of the real part of an algebraic complex
number `x` is at most the square of the degree of `x`. -/
theorem natDegree_minpoly_re_le (x : ℂ) (hx : IsAlgebraic ℚ x) :
    (minpoly ℚ x.re).natDegree ≤ (minpoly ℚ x).natDegree ^ 2 := by
  obtain ⟨L, _, hL, hI, hre, -⟩ := exists_intermediateField x hx
  have := two_mul_natDegree_minpoly_le_finrank hI hre
  omega

/-- **Degree of the imaginary part.** The degree over `ℚ` of the imaginary part of an algebraic
complex number `x` is at most the square of the degree of `x`. -/
theorem natDegree_minpoly_im_le (x : ℂ) (hx : IsAlgebraic ℚ x) :
    (minpoly ℚ x.im).natDegree ≤ (minpoly ℚ x).natDegree ^ 2 := by
  obtain ⟨L, _, hL, hI, -, him⟩ := exists_intermediateField x hx
  have := two_mul_natDegree_minpoly_le_finrank hI him
  omega

end Complex
