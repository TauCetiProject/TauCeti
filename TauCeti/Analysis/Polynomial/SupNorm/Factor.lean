/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.MahlerMeasure
public import TauCeti.Analysis.Polynomial.SupNorm.Basic
public import TauCeti.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.NumberTheory.MahlerMeasure
import TauCeti.Analysis.Normed.Module.Basic

/-!
# The Gelfond bound for polynomial factors

For complex polynomials with product of degree `d`, the product of the coefficient
sup norms is at most `2 ^ d` times the sup norm of the product. The same bound passes
along any norm-preserving ring homomorphism into `ℂ`, such as `ℤ →+* ℂ` or `ℝ →+* ℂ`.
Over `ℤ`, every nonzero factor has coefficient sup norm at least `1`, so any divisor of a
nonzero integer polynomial `q` has sup norm at most `2 ^ q.natDegree * q.supNorm`
(`Polynomial.supNorm_le_two_pow_mul_supNorm_of_dvd`). The Landau–Mignotte bound
(`Polynomial.abs_coeff_le_two_pow_mul_sqrt_sum_sq_of_dvd`) bounds each coefficient using
the Euclidean norm of the coefficients of `q`, and its form for the Euclidean norm
(`Polynomial.sum_coeff_sq_le_centralBinom_mul_sum_coeff_sq_of_dvd`) bounds the sum of the
squares of all coefficients of the divisor. Together with the reverse bound in
`SupNorm.Basic`, this controls coefficient heights under factorization. Zero factors and
empty products are included.

The Gelfond bound combines Mathlib's coefficient-to-Mahler and Landau estimates
with supermultiplicativity and the square-root bound for middle binomial coefficients.
Pulling back along a norm-preserving ring homomorphism into `ℂ` extends the bound to
polynomials over `ℤ`, `ℚ`, or `ℝ`.

## References

* Xiaorun Wu, *Diophantine geometry, week 08: arithmetic heights* (2023), Lemmas 3.5–3.6.
* Lukas Pottmeyer, *Diophantine Approximation* (2022), Lemma 3.2.10.
* Y. Bugeaud, *Approximation by Algebraic Numbers*, Cambridge University Press (2004), Lemma A.3.
* A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534, the proof of (2.13), for the Euclidean
  norm of a divisor.
-/

public section

namespace Polynomial

/-- The Gelfond factor bound: the product of the coefficient sup norms of complex
polynomials is at most `2^d` times the sup norm of their degree-`d` product. -/
theorem prod_supNorm_le_two_pow_mul_supNorm_prod
    {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    ∏ i ∈ s, (f i).supNorm ≤
      2 ^ (∏ i ∈ s, f i).natDegree * (∏ i ∈ s, f i).supNorm := by
  classical
  by_cases hz : ∃ i ∈ s, f i = 0
  · obtain ⟨i, hi, hzero⟩ := hz
    have hp : ∏ i ∈ s, f i = 0 := Finset.prod_eq_zero hi hzero
    have hn : ∏ i ∈ s, (f i).supNorm = 0 :=
      Finset.prod_eq_zero hi (by simp [hzero])
    simp [hp, hn]
  · have hne : ∀ i ∈ s, f i ≠ 0 := by simpa using hz
    have hdegree := Polynomial.natDegree_prod s f hne
    calc
      ∏ i ∈ s, (f i).supNorm ≤
          ∏ i ∈ s, ((f i).natDegree.choose ((f i).natDegree / 2) : ℝ) *
            (f i).mahlerMeasure := by
        exact Finset.prod_le_prod₀ (fun i _ ↦ (f i).supNorm_nonneg)
          (fun i _ ↦ (f i).supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure)
      _ = (∏ i ∈ s, ((f i).natDegree.choose ((f i).natDegree / 2) : ℝ)) *
          (∏ i ∈ s, f i).mahlerMeasure := by rw [Finset.prod_mul_distrib, mahlerMeasure_finsetProd]
      _ ≤ ((∏ i ∈ s, f i).natDegree.choose ((∏ i ∈ s, f i).natDegree / 2) : ℝ) *
          (∏ i ∈ s, f i).mahlerMeasure := by
        refine mul_le_mul_of_nonneg_right ?_ (Polynomial.mahlerMeasure_nonneg _)
        rw [hdegree]
        exact_mod_cast Nat.prod_choose_middle_le_choose_sum_middle s (fun i ↦ (f i).natDegree)
      _ ≤ ((∏ i ∈ s, f i).natDegree.choose ((∏ i ∈ s, f i).natDegree / 2) : ℝ) *
          (Real.sqrt ((∏ i ∈ s, f i).natDegree + 1) * (∏ i ∈ s, f i).supNorm) := by
        exact mul_le_mul_of_nonneg_left
          (Polynomial.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm _) (Nat.cast_nonneg _)
      _ ≤ 2 ^ (∏ i ∈ s, f i).natDegree * (∏ i ∈ s, f i).supNorm := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (Nat.choose_middle_mul_sqrt_le_two_pow _)
          (Polynomial.supNorm_nonneg _)

end Polynomial

namespace RingHom

open Polynomial

/-- The Gelfond factor bound over any seminormed commutative ring admitting a norm-preserving
ring homomorphism into `ℂ` (such as `ℂ` or `ℤ` via `RingHom.id ℂ` or `Int.castRingHom ℂ`). -/
theorem prod_supNorm_le_two_pow_mul_supNorm_prod_of_ringHomIsometric
    {R ι : Type*} [SeminormedCommRing R] (φ : R →+* ℂ) [RingHomIsometric φ]
    (s : Finset ι) (f : ι → R[X]) :
    ∏ i ∈ s, (f i).supNorm ≤
      2 ^ (∏ i ∈ s, f i).natDegree * (∏ i ∈ s, f i).supNorm := by
  calc ∏ i ∈ s, (f i).supNorm
      = ∏ i ∈ s, ((f i).map φ).supNorm := by simp
    _ ≤ 2 ^ (∏ i ∈ s, (f i).map φ).natDegree * (∏ i ∈ s, (f i).map φ).supNorm :=
        prod_supNorm_le_two_pow_mul_supNorm_prod s (fun i ↦ (f i).map φ)
    _ = 2 ^ ((∏ i ∈ s, f i).map φ).natDegree * (∏ i ∈ s, f i).supNorm := by
        rw [← Polynomial.map_prod, supNorm_map]
    _ ≤ 2 ^ (∏ i ∈ s, f i).natDegree * (∏ i ∈ s, f i).supNorm :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two natDegree_map_le)
          (supNorm_nonneg _)

/-- Binary Gelfond bound over any seminormed ring admitting a norm-preserving ring
homomorphism into `ℂ` (such as `ℂ` or `ℤ` via `RingHom.id ℂ` or `Int.castRingHom ℂ`):
`‖p‖∞ ‖q‖∞ ≤ 2 ^ deg(p q) ‖p q‖∞`. -/
theorem supNorm_mul_supNorm_le_two_pow_mul_supNorm_mul_of_ringHomIsometric
    {R : Type*} [SeminormedRing R] (φ : R →+* ℂ) [RingHomIsometric φ] (p q : R[X]) :
    p.supNorm * q.supNorm ≤ 2 ^ (p * q).natDegree * (p * q).supNorm := by
  have hmap : p.supNorm * q.supNorm ≤ 2 ^ ((p * q).map φ).natDegree * (p * q).supNorm := by
    simpa [Fin.prod_univ_two, ← Polynomial.map_mul] using
      prod_supNorm_le_two_pow_mul_supNorm_prod Finset.univ ![p.map φ, q.map φ]
  exact hmap.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_le_two natDegree_map_le) (supNorm_nonneg _))

end RingHom

namespace Polynomial

/-- Every divisor `p` of a nonzero integer polynomial `q` has coefficient sup norm at most
`2 ^ q.natDegree * q.supNorm`. -/
theorem supNorm_le_two_pow_mul_supNorm_of_dvd {p q : ℤ[X]} (hdvd : p ∣ q) (hq : q ≠ 0) :
    p.supNorm ≤ 2 ^ q.natDegree * q.supNorm := by
  obtain ⟨r, rfl⟩ := hdvd
  have hr : r ≠ 0 := right_ne_zero_of_mul hq
  calc p.supNorm = p.supNorm * 1 := (mul_one _).symm
    _ ≤ p.supNorm * r.supNorm :=
        mul_le_mul_of_nonneg_left (one_le_supNorm_of_ne_zero_int hr) p.supNorm_nonneg
    _ ≤ 2 ^ (p * r).natDegree * (p * r).supNorm :=
        (Int.castRingHom ℂ).supNorm_mul_supNorm_le_two_pow_mul_supNorm_mul_of_ringHomIsometric p r

/-- The Landau–Mignotte bound for a coefficient of a divisor of a nonzero integer polynomial. -/
theorem abs_coeff_le_two_pow_mul_sqrt_sum_sq_of_dvd {f g : ℤ[X]} (hgf : g ∣ f) (hf : f ≠ 0)
    (i : ℕ) :
    |(g.coeff i : ℝ)| ≤ 2 ^ f.natDegree * Real.sqrt (∑ j ∈ f.support, ‖f.coeff j‖ ^ 2) := by
  rw [← Int.norm_eq_abs]
  refine (g.le_supNorm i).trans ((supNorm_le_two_pow_mul_supNorm_of_dvd hgf hf).trans ?_)
  gcongr
  exact Real.le_sqrt_of_sq_le (sq_supNorm_le_sum_sq_norm_coeff f)

/-- **The Landau–Mignotte bound for the Euclidean norm of a divisor.** For a divisor `g` of degree
`d` of a nonzero integer polynomial `f`, `‖g‖² ≤ (2d choose d) ‖f‖²`, where `‖f‖² = ∑ᵢ fᵢ²`. -/
theorem sum_coeff_sq_le_centralBinom_mul_sum_coeff_sq_of_dvd {f g : ℤ[X]} (hgf : g ∣ f)
    (hf : f ≠ 0) :
    ∑ i ∈ g.support, g.coeff i ^ 2 ≤
      g.natDegree.centralBinom * ∑ i ∈ f.support, f.coeff i ^ 2 := by
  obtain ⟨q, rfl⟩ := hgf
  have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
  set F : ℤ := ∑ i ∈ (g * q).support, (g * q).coeff i ^ 2
  -- Landau's inequality bounds the Mahler measure of `f = g q` by its Euclidean norm.
  have hM : ((g * q).map (Int.castRingHom ℂ)).mahlerMeasure ^ 2 ≤ F := by
    refine (Real.le_sqrt (mahlerMeasure_nonneg _) (by positivity)).1
      ((mahlerMeasure_le_sqrt_sum_sq_norm_coeff _).trans_eq ?_)
    simp [F, -Polynomial.map_mul, support_map_of_injective _ hinj]
  have hcoeff (i : ℕ) : ((g.coeff i : ℝ)) ^ 2 ≤ (g.natDegree.choose i : ℝ) ^ 2 * F := by
    have h := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
      (g.map (Int.castRingHom ℂ)) _ (one_le_mahlerMeasure_of_ne_zero (right_ne_zero_of_mul hf))
    rw [← Polynomial.map_mul, natDegree_map_eq_of_injective hinj, coeff_map, eq_intCast,
      Complex.norm_intCast] at h
    calc ((g.coeff i : ℝ)) ^ 2 = |(g.coeff i : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ ≤ (g.natDegree.choose i : ℝ) ^ 2 * F := by rw [mul_pow]; gcongr
  have hsum : ((∑ i ∈ g.support, g.coeff i ^ 2 : ℤ) : ℝ) ≤ g.natDegree.centralBinom * F := by
    push_cast
    calc ∑ i ∈ g.support, (g.coeff i : ℝ) ^ 2
        ≤ ∑ i ∈ Finset.range (g.natDegree + 1), (g.coeff i : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg supp_subset_range_natDegree_succ
            fun _ _ _ ↦ sq_nonneg _
      _ ≤ ∑ i ∈ Finset.range (g.natDegree + 1), (g.natDegree.choose i : ℝ) ^ 2 * F :=
          Finset.sum_le_sum fun i _ ↦ hcoeff i
      _ = g.natDegree.centralBinom * F := by
          rw [← Finset.sum_mul, Nat.centralBinom_eq_two_mul_choose, ← Nat.sum_range_choose_sq]
          push_cast
          rfl
  exact_mod_cast hsum

/- The exponential factor `2 ^ d` in Gelfond's bound cannot be replaced by `1`: the product
`(2 X + 1) (X - 2) = 2 X ^ 2 - 3 X - 2` has sup norm `3`, while its factors both have sup norm `2`
and `2 * 2 > 3`. -/
example : ((2 * X + 1) * (X - 2) : ℤ[X]).supNorm = 3 ∧ (2 * X + 1 : ℤ[X]).supNorm = 2 ∧
    (X - 2 : ℤ[X]).supNorm = 2 := by
  have hquad (a b c : ℤ) : (C a * X ^ 2 + C b * X + C c).supNorm =
      max (max |(a : ℝ)| |(b : ℝ)|) |(c : ℝ)| := by
    set p : ℤ[X] := C a * X ^ 2 + C b * X + C c
    have hcoeff (i : ℕ) :
        p.coeff i = if i = 2 then a else if i = 1 then b else if i = 0 then c else 0 := by
      simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, mul_ite, mul_one,
        mul_zero]
      split_ifs <;> omega
    have hle (i : ℕ) : ‖p.coeff i‖ ≤ max (max |(a : ℝ)| |(b : ℝ)|) |(c : ℝ)| := by
      rw [hcoeff, Int.norm_eq_abs]
      split_ifs <;> simp [le_max_iff]
    obtain ⟨i, hi⟩ := p.exists_eq_supNorm
    have hub (j : ℕ) : |(p.coeff j : ℝ)| ≤ p.supNorm := by
      simpa only [Int.norm_eq_abs] using p.le_supNorm j
    refine le_antisymm (hi ▸ hle i) (max_le (max_le ?_ ?_) ?_)
    · simpa [hcoeff] using hub 2
    · simpa [hcoeff] using hub 1
    · simpa [hcoeff] using hub 0
  have h₁ : ((2 * X + 1) * (X - 2) : ℤ[X]) = C 2 * X ^ 2 + C (-3) * X + C (-2) := by
    simp only [map_ofNat, map_neg]; ring
  have h₂ : (2 * X + 1 : ℤ[X]) = C 0 * X ^ 2 + C 2 * X + C 1 := by
    simp only [map_zero, map_ofNat, map_one]; ring
  have h₃ : (X - 2 : ℤ[X]) = C 0 * X ^ 2 + C 1 * X + C (-2) := by
    simp only [map_zero, map_one, map_neg, map_ofNat]; ring
  rw [h₁, h₂, h₃, hquad, hquad, hquad]
  norm_num

end Polynomial
