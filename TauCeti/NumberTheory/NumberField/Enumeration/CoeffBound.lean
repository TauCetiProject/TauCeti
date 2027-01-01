/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Enumeration.T2
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Algebra.Order.Chebyshev
import TauCeti.Analysis.Normed.Ring.Multiset
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonMaclaurin

/-!
# Coefficient bounds from the `T₂` norm

Let `P = Xⁿ + a₁ Xⁿ⁻¹ + ⋯ + aₙ` be a monic complex polynomial of degree `n`. For `0 ≤ k ≤ n` its
coefficient `a_k = P.coeff (n - k)` satisfies

`‖a_k‖ ≤ binom(n, k) * (T₂(P) / n) ^ (k / 2)`,

where `T₂(P) = ∑ ‖α‖ ^ 2` over the complex roots `α` of `P`, counted with multiplicity
(`Polynomial.complexT2`). For `n = 0` both sides are `1`. The same bound holds for monic integer
polynomials and their `T₂` norm `Polynomial.t2`.

For a fixed degree `n` and an upper bound on `T₂(P)`, the bound puts each integer coefficient of a
monic integer polynomial `P` in a finite interval. Thus only finitely many such polynomials
satisfy the bound, and an enumeration can list them coefficient by coefficient.

## Main statements

* `Polynomial.Monic.norm_coeff_le_choose_mul_complexT2_rpow`: the bound for a monic complex
  polynomial.
* `Polynomial.Monic.abs_coeff_le_choose_mul_t2_rpow`: the bound for a monic integer
  polynomial.

* `Polynomial.Monic.norm_coeff_le_choose_mul_relT2_rpow` bounds each conjugate of each
  coefficient of a monic polynomial of fixed degree over the integers of a number field.

## References

* G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, 2nd ed., Cambridge 1952, Ch. II
  (symmetric-mean inequalities).
-/

public section

namespace Polynomial

/-- **Coefficient bound from `T₂`.** If `P` is a monic complex polynomial of degree `n` and
`k ≤ n`, then `‖P.coeff (n - k)‖ ≤ binom(n, k) * (complexT2 P / n) ^ (k / 2)`. -/
theorem Monic.norm_coeff_le_choose_mul_complexT2_rpow {P : ℂ[X]} (hP : P.Monic) {n k : ℕ}
    (hn : P.natDegree = n) (hk : k ≤ n) :
    ‖P.coeff (n - k)‖ ≤ (n.choose k : ℝ) * (complexT2 P / n) ^ ((k : ℝ) / 2) := by
  have hroots : Multiset.card P.roots = P.natDegree :=
    splits_iff_card_roots.mp (IsAlgClosed.splits P)
  set a := P.roots.map norm with ha
  have ha0 : ∀ x ∈ a, 0 ≤ x := by
    rw [ha]
    exact Multiset.forall_mem_map_iff.mpr fun z _ ↦ norm_nonneg z
  have hacard : Multiset.card a = n := by rw [ha, Multiset.card_map, hroots, hn]
  -- Vieta's formula and the triangle inequality
  have h1 : ‖P.coeff (n - k)‖ ≤ a.esymm k := by
    rw [coeff_eq_esymm_roots_of_card hroots (by omega), hP.leadingCoeff, hn, Nat.sub_sub_self hk]
    simpa [ha] using P.roots.norm_esymm_le_esymm_map_norm norm_one.le k
  -- Maclaurin's bound
  have h2 := a.esymm_div_choose_le_sum_div_card_pow_of_nonneg ha0 k
  rw [hacard, div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hk))] at h2
  -- the Cauchy–Schwarz inequality
  have hT : (a.map (· ^ 2)).sum = complexT2 P := by
    rw [ha, Multiset.map_map, complexT2_def, Function.comp_def]
  have h3 : (a.sum / n) ^ 2 ≤ complexT2 P / n := by
    simpa only [hacard, hT] using a.sum_div_card_sq_le_sum_sq_div_card
  have hs0 : 0 ≤ a.sum / n := div_nonneg (Multiset.sum_nonneg ha0) (Nat.cast_nonneg _)
  have hT0 : 0 ≤ complexT2 P / n := div_nonneg (complexT2_nonneg P) (Nat.cast_nonneg _)
  calc ‖P.coeff (n - k)‖ ≤ a.esymm k := h1
    _ ≤ (n.choose k : ℝ) * (a.sum / n) ^ k := h2.trans_eq (mul_comm _ _)
    _ ≤ (n.choose k : ℝ) * √(complexT2 P / n) ^ k := by
      gcongr
      exact Real.le_sqrt_of_sq_le h3
    _ = (n.choose k : ℝ) * (complexT2 P / n) ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_natCast, Real.rpow_div_two_eq_sqrt (k : ℝ) hT0]

/-- **Coefficient bound from `T₂` for integer polynomials.** If `P` is a monic integer
polynomial of degree `n` and `k ≤ n`, then `|P.coeff (n - k)| ≤ binom(n, k) * (t2 P / n) ^ (k / 2)`.
-/
theorem Monic.abs_coeff_le_choose_mul_t2_rpow {P : ℤ[X]} (hP : P.Monic) {n k : ℕ}
    (hn : P.natDegree = n) (hk : k ≤ n) :
    |(P.coeff (n - k) : ℝ)| ≤ (n.choose k : ℝ) * (t2 P / n) ^ ((k : ℝ) / 2) := by
  have h := (hP.map (Int.castRingHom ℂ)).norm_coeff_le_choose_mul_complexT2_rpow
    ((hP.natDegree_map _).trans hn) hk
  rwa [coeff_map, eq_intCast, Complex.norm_intCast, complexT2_map_intCast] at h

open NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- If `P` is monic of degree `n` over `𝓞 F` and `k ≤ n`, then every embedding `τ : F →+* ℂ`
satisfies `‖τ (P.coeff (n - k))‖ ≤ n.choose k * (P.relT2 / n) ^ ((k : ℝ) / 2)`. -/
theorem Monic.norm_coeff_le_choose_mul_relT2_rpow {P : (𝓞 F)[X]} (hP : P.Monic)
    (τ : F →+* ℂ) {n k : ℕ} (hn : P.natDegree = n) (hk : k ≤ n) :
    ‖τ (P.coeff (n - k))‖ ≤ (n.choose k : ℝ) * (P.relT2 / n) ^ ((k : ℝ) / 2) := by
  have h := (hP.map (τ.comp (algebraMap (𝓞 F) F))).norm_coeff_le_choose_mul_complexT2_rpow
    ((hP.natDegree_map _).trans hn) hk
  rw [coeff_map, RingHom.comp_apply] at h
  refine h.trans ?_
  have hτ := P.complexT2_map_le_relT2 τ
  have h₀ := complexT2_nonneg (P.map (τ.comp (algebraMap (𝓞 F) F)))
  gcongr

end Polynomial
