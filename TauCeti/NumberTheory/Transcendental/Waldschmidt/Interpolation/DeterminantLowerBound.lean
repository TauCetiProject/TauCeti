/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.Affine
public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.EntryPolynomial
public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Matrix
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.NumberTheory.Height.Liouville
import TauCeti.RingTheory.MvPolynomial.Abv.Eval

/-!
# The arithmetic lower bound for Waldschmidt's interpolation determinant

Let `K` be a number field of degree `D`, let `φ : K →+* ℂ`, and let `Δ` be the determinant of a
square interpolation matrix `TauCeti.waldschmidtInterpolationMatrix` with rows given by rational
polynomials `F_r` of total degree at most `T` and exponents `|t_r| ≤ T₁`, and columns given by
rational operators `P_c` at grid points `s_c` with `|s_{c,j}| ≤ S_j`. Its entry is
`E_{r,c}(β) α₁^(t_r s_{c,1}) ⋯ αₘ^(t_r s_{c,m})`, where `E_{r,c}` is the entry polynomial
`TauCeti.waldschmidtEntryPolynomial`, of total degree at most `T`
(`TauCeti.waldschmidtOperatorEntry_map_algebraMap`,
`TauCeti.totalDegree_waldschmidtEntryPolynomial_le`). Suppose that `a_c E_{r,c}` has integral
coefficients for nonzero integers `a_c`, and that `E_{r,c}` has length at most `H_c`, as supplied
by `Subring.coeff_smul_waldschmidtEntryPolynomial_mem` and
`TauCeti.l1Norm_waldschmidtEntryPolynomial_le`.

Multiplying column `c` by `a_c` turns every entry into the value at `(β, α, α⁻¹)` of an integer
Laurent polynomial. This file bounds a nonzero `Δ` from below by Liouville's inequality in the
form `NumberField.one_le_pow_mul_prod_mulHeightAff_pow_mul_norm`: with `L` the size of the matrix,

`log |φ Δ| ≥ -(∑_c log |a_c| + (D - 1) (log L! + ∑_c log (|a_c| H_c))`
`  + L (T h(1 : β₀ : ⋯ : β_{m-1}) + 2 T₁ ∑_j S_j h(α_j)))`

(`TauCeti.neg_le_log_norm_det_waldschmidtInterpolationMatrix`), where `h` is the logarithmic
height relative to `K` (`D` times the absolute height) and `h(1 : β₀ : ⋯)` is the affine height
`Height.logHeightAff β`. The denominators `a_c` enter once: the same factor `∏_c a_c` multiplies
the determinant and its conjugates, and the product formula is applied to the integral multiple.
The lengths `|a_c| H_c` and the factorial of the Leibniz expansion are archimedean, so they are
paid at the `D - 1` archimedean places other than that of `φ` (counted with multiplicity). The
factor `2` in front of the heights of the `α_j` comes from the exponents `t_r s_{c,j}` of either
sign: `α_j` and `α_j⁻¹` each contribute their height.

This is the arithmetic half of Waldschmidt's determinant estimate (Waldschmidt, §§9.2.2 and
9.3.2). In the general case of §9.3.2, with rows of integral coefficients and the operators
`δ_k(∂/∂z₀; σ)` as columns, the denominators and lengths are supplied by
`TauCeti.coeff_pow_smul_waldschmidtEntryPolynomial_waldschmidtDeltaOperator_mem_range_intCast` and
`TauCeti.l1Norm_waldschmidtEntryPolynomial_waldschmidtDeltaOperator_le`.

## Main results

* `TauCeti.one_le_mul_norm_det_waldschmidtInterpolationMatrix`: the multiplicative form.
* `TauCeti.neg_le_log_norm_det_waldschmidtInterpolationMatrix`: the logarithmic form.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  Proposition 3.14, §9.2.2 and §9.3.2.
-/

public section

open Finset MvPolynomial Height AdmissibleAbsValues

namespace TauCeti

variable {K : Type*} [Field K] {n : ℕ}

/-- **The integral representation of an entry.** If `a` clears the denominators of the entry
polynomial `E` of `F` for the operator `P`, then `a` times the entry of the interpolation matrix is
`Q(β) α₁^(t s₁) ⋯ αₘ^(t sₘ)` for an integral polynomial `Q = a E` of total degree at most that of
`F` and length at most `|a| ℓ(E)`. -/
private theorem exists_intCast_mul_waldschmidtOperatorEntry_eq [CharZero K]
    (α b : Fin (n + 1) → K) (t : ℤ) (s : Fin (n + 1) → ℤ) (F : MvPolynomial (Fin (n + 1)) ℚ)
    (P : Polynomial ℚ) {a : ℤ}
    (ha : ∀ μ, ((a : ℚ) • waldschmidtEntryPolynomial t s P F).coeff μ ∈
      Set.range (Int.cast : ℤ → ℚ)) :
    ∃ Q : MvPolynomial (Fin (n + 1)) ℤ,
      (a : K) * waldschmidtOperatorEntry α b t s (F.map (algebraMap ℚ K))
          (P.map (algebraMap ℚ K)) = aeval b Q * ∏ j, α j ^ (t * s j) ∧
        Q.totalDegree ≤ F.totalDegree ∧
        ∑ μ ∈ Q.support, |(Q.coeff μ : ℝ)| ≤
          |(a : ℝ)| * (waldschmidtEntryPolynomial t s P F).l1Norm := by
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (Fin (n + 1)) ℤ,
      Q.map (Int.castRingHom ℚ) = (a : ℚ) • waldschmidtEntryPolynomial t s P F := by
    refine mem_range_map_iff_coeffs_subset.mpr fun q hq ↦ ?_
    obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.mp hq
    exact ha μ
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [waldschmidtOperatorEntry_map_algebraMap, ← mul_assoc]
    congr 1
    rw [← aeval_map_algebraMap ℚ b Q, algebraMap_int_eq, hQ, map_smul, Rat.smul_def,
      Rat.cast_intCast]
  · rw [← totalDegree_map_of_injective Q (f := Int.castRingHom ℚ) Int.cast_injective, hQ]
    exact (totalDegree_smul_le _ _).trans (totalDegree_waldschmidtEntryPolynomial_le _ _ _ _)
  · rw [← l1Norm_eq_sum_abs_coeff, ← l1Norm_map Q (Int.castRingHom ℚ) Int.norm_cast_rat, hQ]
    refine (l1Norm_smul_le _ _).trans ?_
    rw [Int.norm_cast_rat, Int.norm_eq_abs]

/-- **The local bound on an integral entry.** At an absolute value `v`, a value
`Q(β) α₁^(e₁) ⋯ αₘ^(eₘ)` with `Q` integral of total degree at most `T` and `|e_j| ≤ N_j` is at most
`ℓ(Q) max(v(β), 1) ^ T ∏_j (max(v(α_j), 1) max(v(α_j⁻¹), 1)) ^ N_j`, where `ℓ(Q)` is the length
of `Q`. -/
private theorem apply_aeval_mul_prod_zpow_le (v : AbsoluteValue K ℝ) (α b : Fin (n + 1) → K)
    {Q : MvPolynomial (Fin (n + 1)) ℤ} {T : ℕ} (hQ : Q.totalDegree ≤ T) {e : Fin (n + 1) → ℤ}
    {N : Fin (n + 1) → ℕ} (he : ∀ j, (e j).natAbs ≤ N j) :
    v (aeval b Q * ∏ j, α j ^ e j) ≤ (∑ μ ∈ Q.support, |(Q.coeff μ : ℝ)|) *
      (max (⨆ i, v (b i)) 1 ^ T * ∏ j, (max (v (α j)) 1 * max (v (α j)⁻¹) 1) ^ N j) := by
  rw [v.map_mul, ← mul_assoc]
  exact mul_le_mul (v.apply_aeval_le_of_totalDegree_le hQ (le_max_right _ _)
    fun i ↦ le_max_of_le_left (Finite.le_ciSup_of_le i le_rfl)) (v.apply_prod_zpow_le he α)
    (v.nonneg _) (by positivity)

/-- **The local bound on an integral entry at a nonarchimedean place.** At a nonarchimedean
absolute value `v`, a value `Q(β) α₁^(e₁) ⋯ αₘ^(eₘ)` with `Q` integral of total degree at most `T`
and `|e_j| ≤ N_j` is at most `max(v(β), 1) ^ T ∏_j (max(v(α_j), 1) max(v(α_j⁻¹), 1)) ^ N_j`. -/
private theorem apply_aeval_mul_prod_zpow_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (α b : Fin (n + 1) → K) {Q : MvPolynomial (Fin (n + 1)) ℤ} {T : ℕ}
    (hQ : Q.totalDegree ≤ T) {e : Fin (n + 1) → ℤ} {N : Fin (n + 1) → ℕ}
    (he : ∀ j, (e j).natAbs ≤ N j) :
    v (aeval b Q * ∏ j, α j ^ e j) ≤
      max (⨆ i, v (b i)) 1 ^ T * ∏ j, (max (v (α j)) 1 * max (v (α j)⁻¹) 1) ^ N j := by
  rw [v.map_mul]
  exact mul_le_mul (hv.apply_aeval_le_of_totalDegree_le hQ (le_max_right _ _)
    fun i ↦ le_max_of_le_left (Finite.le_ciSup_of_le i le_rfl)) (v.apply_prod_zpow_le he α)
    (v.nonneg _) (by positivity)

/-- The local factors at `v` of the tuples `β`, `(α_j, …, α_j)` and `(α_j⁻¹, …, α_j⁻¹)`, raised to
the powers `T L`, `T₁ S_j L` and `T₁ S_j L`, multiply to the `L`-th power of the bound
`max(v(β), 1) ^ T ∏_j (max(v(α_j), 1) max(v(α_j⁻¹), 1)) ^ (T₁ S_j)` on one column. -/
private theorem prod_max_iSup_pow_eq_pow (v : AbsoluteValue K ℝ) (α b : Fin (n + 1) → K)
    (T T₁ L : ℕ) (S : Fin (n + 1) → ℕ) :
    ∏ k : Option (Fin (n + 1) ⊕ Fin (n + 1)),
        max (⨆ i, v (k.elim b (Sum.elim (fun j _ ↦ α j) fun j _ ↦ (α j)⁻¹) i)) 1 ^
          k.elim (T * L) (Sum.elim (fun j ↦ T₁ * S j * L) fun j ↦ T₁ * S j * L) =
      (max (⨆ i, v (b i)) 1 ^ T *
        ∏ j, (max (v (α j)) 1 * max (v (α j)⁻¹) 1) ^ (T₁ * S j)) ^ L := by
  simp only [Fintype.prod_option, Fintype.prod_sum_type, Option.elim, Sum.elim_inl, Sum.elim_inr,
    ciSup_const, mul_pow, ← prod_pow, prod_mul_distrib, pow_mul]

/-- The heights of the tuples `β`, `(α_j, …, α_j)` and `(α_j⁻¹, …, α_j⁻¹)`, raised to the powers
`T L`, `T₁ S_j L` and `T₁ S_j L`, multiply to `(H(1 : β) ^ T ∏_j H(α_j) ^ (2 T₁ S_j)) ^ L`. -/
private theorem prod_mulHeightAff_pow_eq_pow [AdmissibleAbsValues K] (α b : Fin (n + 1) → K)
    (T T₁ L : ℕ) (S : Fin (n + 1) → ℕ) :
    ∏ k : Option (Fin (n + 1) ⊕ Fin (n + 1)),
        mulHeightAff (k.elim b (Sum.elim (fun j _ ↦ α j) fun j _ ↦ (α j)⁻¹)) ^
          k.elim (T * L) (Sum.elim (fun j ↦ T₁ * S j * L) fun j ↦ T₁ * S j * L) =
      (mulHeightAff b ^ T * ∏ j, mulHeight₁ (α j) ^ (2 * (T₁ * S j))) ^ L := by
  simp only [Fintype.prod_option, Fintype.prod_sum_type, Option.elim, Sum.elim_inl, Sum.elim_inr,
    mulHeightAff_const, mulHeight₁_inv, ← prod_mul_distrib, ← pow_add, mul_pow, ← prod_pow,
    ← pow_mul]
  congr 1
  refine prod_congr rfl fun j _ ↦ ?_
  ring_nf

variable [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Liouville's inequality for a determinant with bounded columns.** Let `A` be a square matrix
of size `L` over a number field `K` of degree `D` with `A.det ≠ 0`. Suppose that at every
absolute value `v` of `K` the entries of column `c` are at most `C_c G(v)`, and at most `G(v)` when
`v` is nonarchimedean, where
`G(v) = max(v(β), 1) ^ T ∏_j (max(v(α_j), 1) max(v(α_j⁻¹), 1)) ^ (T₁ S_j)`. Then
`1 ≤ (L! ∏_c C_c) ^ (D - 1) (H(1 : β) ^ T ∏_j H(α_j) ^ (2 T₁ S_j)) ^ L |φ (A.det)|`. -/
private theorem one_le_mul_norm_det_of_apply_le (φ : K →+* ℂ) {A : Matrix ι ι K}
    (hA : A.det ≠ 0) (α b : Fin (n + 1) → K) {T T₁ : ℕ} {S : Fin (n + 1) → ℕ} {C : ι → ℝ}
    (harch : ∀ (v : AbsoluteValue K ℝ) r c, v (A r c) ≤ C c * (max (⨆ i, v (b i)) 1 ^ T *
      ∏ j, (max (v (α j)) 1 * max (v (α j)⁻¹) 1) ^ (T₁ * S j)))
    (hnon : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∀ r c, v (A r c) ≤
      max (⨆ i, v (b i)) 1 ^ T * ∏ j, (max (v (α j)) 1 * max (v (α j)⁻¹) 1) ^ (T₁ * S j)) :
    1 ≤ ((Fintype.card ι).factorial * ∏ c, C c) ^ (Module.finrank ℚ K - 1) *
      (mulHeightAff b ^ T * ∏ j, mulHeight₁ (α j) ^ (2 * (T₁ * S j))) ^ Fintype.card ι *
      ‖φ A.det‖ := by
  -- Liouville's inequality for the tuples `β`, `(α_j, …, α_j)` and `(α_j⁻¹, …, α_j⁻¹)`, with the
  -- exponents `T L`, `T₁ S_j L` and `T₁ S_j L`, bounds `A.det` by Leibniz's formula.
  have key := NumberField.one_le_pow_mul_prod_mulHeightAff_pow_mul_norm φ hA
    (fun k : Option (Fin (n + 1) ⊕ Fin (n + 1)) ↦
      k.elim b (Sum.elim (fun j _ ↦ α j) fun j _ ↦ (α j)⁻¹))
    (fun k : Option (Fin (n + 1) ⊕ Fin (n + 1)) ↦ k.elim (T * Fintype.card ι)
      (Sum.elim (fun j ↦ T₁ * S j * Fintype.card ι) fun j ↦ T₁ * S j * Fintype.card ι))
    (C := (Fintype.card ι).factorial * ∏ c, C c)
    (fun v _ ↦ by
      rw [prod_max_iSup_pow_eq_pow, mul_assoc]
      refine (Matrix.abv_det_le_factorial_prod' A v (harch v)).trans_eq ?_
      rw [prod_mul_distrib, prod_const, card_univ])
    (fun v hv ↦ by
      rw [prod_max_iSup_pow_eq_pow]
      refine (Matrix.abv_det_le_prod_of_le' A (isNonarchimedean v hv)
        (hnon v (isNonarchimedean v hv))).trans_eq ?_
      rw [prod_const, card_univ])
  rwa [prod_mulHeightAff_pow_eq_pow] at key


/-- **The arithmetic lower bound for the interpolation determinant, multiplicative form.** Let
`K` be a number field of degree `D` and `φ : K →+* ℂ`. Consider the square interpolation matrix
with rows given by rational polynomials `F_r` of total degree at most `T` and exponents
`|t_r| ≤ T₁`, and columns given by rational operators `P_c` at grid points `s_c` with
`|s_{c,j}| ≤ S_j`. Suppose that the entry polynomials `E_{r,c}` have length at most `H_c` and that
`a_c E_{r,c}` has integral coefficients, for nonzero integers `a_c`. If the determinant `Δ` is
nonzero, then, with `L` the size of the matrix,

`1 ≤ (∏_c |a_c|) (L! ∏_c |a_c| H_c) ^ (D - 1) (H(1 : β) ^ T ∏_j H(α_j) ^ (2 T₁ S_j)) ^ L |φ Δ|`,

where `H(1 : β)` is the affine height of `β` and `H(α_j)` the height of `α_j`, relative to `K`. -/
theorem one_le_mul_norm_det_waldschmidtInterpolationMatrix (φ : K →+* ℂ)
    (α b : Fin (n + 1) → K) {F : ι → MvPolynomial (Fin (n + 1)) ℚ} {t : ι → ℤ}
    {P : ι → Polynomial ℚ} {s : ι → Fin (n + 1) → ℤ} {T T₁ : ℕ} {S : Fin (n + 1) → ℕ}
    (hF : ∀ r, (F r).totalDegree ≤ T) (ht : ∀ r, (t r).natAbs ≤ T₁)
    (hs : ∀ c j, (s c j).natAbs ≤ S j) {a : ι → ℤ} (ha₀ : ∀ c, a c ≠ 0)
    (ha : ∀ r c μ, ((a c : ℚ) • waldschmidtEntryPolynomial (t r) (s c) (P c) (F r)).coeff μ ∈
      Set.range (Int.cast : ℤ → ℚ))
    {H : ι → ℝ} (hH : ∀ r c, (waldschmidtEntryPolynomial (t r) (s c) (P c) (F r)).l1Norm ≤ H c)
    (h0 : (waldschmidtInterpolationMatrix α b (fun r ↦ (F r).map (algebraMap ℚ K)) t
      (fun c ↦ (P c).map (algebraMap ℚ K)) s).det ≠ 0) :
    1 ≤ (∏ c, |(a c : ℝ)|) *
      ((Fintype.card ι).factorial * ∏ c, (|(a c : ℝ)| * H c)) ^ (Module.finrank ℚ K - 1) *
      (mulHeightAff b ^ T * ∏ j, mulHeight₁ (α j) ^ (2 * (T₁ * S j))) ^ Fintype.card ι *
      ‖φ (waldschmidtInterpolationMatrix α b (fun r ↦ (F r).map (algebraMap ℚ K)) t
        (fun c ↦ (P c).map (algebraMap ℚ K)) s).det‖ := by
  classical
  set L := Fintype.card ι
  set M := waldschmidtInterpolationMatrix α b (fun r ↦ (F r).map (algebraMap ℚ K)) t
    (fun c ↦ (P c).map (algebraMap ℚ K)) s with hM
  -- Multiply column `c` by `a_c`; every entry becomes an integral polynomial in `β` times a
  -- Laurent monomial in `α`. Bound the new entries at every place, then apply Liouville's
  -- inequality to the determinant, expanded by Leibniz's formula.
  choose Q hMQ hQdeg hQlen using fun r c ↦
    exists_intCast_mul_waldschmidtOperatorEntry_eq α b (t r) (s c) (F r) (P c) (ha r c)
  -- The determinant of the matrix with column `c` multiplied by `a_c`.
  set M' : Matrix ι ι K := Matrix.of fun r c ↦ (a c : K) * M r c with hM'
  have hM'Q (r c : ι) : M' r c = aeval b (Q r c) * ∏ j, α j ^ (t r * s c j) := by
    rw [hM', Matrix.of_apply, hM, waldschmidtInterpolationMatrix_apply, hMQ]
  have hdet : M'.det = (∏ c, (a c : K)) * M.det := Matrix.det_mul_row _ _
  have hz : M'.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun c _ ↦ Int.cast_ne_zero.mpr (ha₀ c)) h0
  -- The local bounds on the entries.
  set G : AbsoluteValue K ℝ → ℝ := fun v ↦ max (⨆ i, v (b i)) 1 ^ T *
    ∏ j, (max (v (α j)) 1 * max (v (α j)⁻¹) 1) ^ (T₁ * S j)
  have he (r c : ι) (j : Fin (n + 1)) : (t r * s c j).natAbs ≤ T₁ * S j := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (ht r) (hs c j)
  have harchE (v : AbsoluteValue K ℝ) (r c : ι) : v (M' r c) ≤ (|(a c : ℝ)| * H c) * G v := by
    rw [hM'Q]
    exact (apply_aeval_mul_prod_zpow_le v α b ((hQdeg r c).trans (hF r)) (he r c)).trans
      (mul_le_mul_of_nonneg_right ((hQlen r c).trans
        (mul_le_mul_of_nonneg_left (hH r c) (abs_nonneg _))) (by positivity))
  have hnonE (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (r c : ι) : v (M' r c) ≤ G v := by
    rw [hM'Q]
    exact apply_aeval_mul_prod_zpow_le_of_isNonarchimedean hv α b ((hQdeg r c).trans (hF r))
      (he r c)
  have key := one_le_mul_norm_det_of_apply_le φ hz α b harchE hnonE
  have hnorm : ‖φ M'.det‖ = (∏ c, |(a c : ℝ)|) * ‖φ M.det‖ := by
    rw [hdet, map_mul, norm_mul, map_prod, norm_prod]
    simp [Complex.norm_intCast]
  rw [hnorm] at key
  linarith

/-- **The arithmetic lower bound for the interpolation determinant.** Let `K` be a number field of
degree `D` and `φ : K →+* ℂ`. Consider the square interpolation matrix with rows given by rational
polynomials `F_r` of total degree at most `T` and exponents `|t_r| ≤ T₁`, and columns given by
rational operators `P_c` at grid points `s_c` with `|s_{c,j}| ≤ S_j`. Suppose that the entry
polynomials `E_{r,c}` have length at most `H_c` and that `a_c E_{r,c}` has integral coefficients,
for nonzero integers `a_c`. If the determinant `Δ` is nonzero, then, with `L` the size of the
matrix,

`log |φ Δ| ≥ -(∑_c log |a_c| + (D - 1) (log L! + ∑_c log (|a_c| H_c))`
`  + L (T h(1 : β) + 2 T₁ ∑_j S_j h(α_j)))`,

where `h(1 : β)` is the affine logarithmic height of `β` and `h(α_j)` the logarithmic height of
`α_j`, relative to `K`. This is the logarithmic form of
`TauCeti.one_le_mul_norm_det_waldschmidtInterpolationMatrix`. -/
theorem neg_le_log_norm_det_waldschmidtInterpolationMatrix (φ : K →+* ℂ)
    (α b : Fin (n + 1) → K) {F : ι → MvPolynomial (Fin (n + 1)) ℚ} {t : ι → ℤ}
    {P : ι → Polynomial ℚ} {s : ι → Fin (n + 1) → ℤ} {T T₁ : ℕ} {S : Fin (n + 1) → ℕ}
    (hF : ∀ r, (F r).totalDegree ≤ T) (ht : ∀ r, (t r).natAbs ≤ T₁)
    (hs : ∀ c j, (s c j).natAbs ≤ S j) {a : ι → ℤ} (ha₀ : ∀ c, a c ≠ 0)
    (ha : ∀ r c μ, ((a c : ℚ) • waldschmidtEntryPolynomial (t r) (s c) (P c) (F r)).coeff μ ∈
      Set.range (Int.cast : ℤ → ℚ))
    {H : ι → ℝ} (hH : ∀ r c, (waldschmidtEntryPolynomial (t r) (s c) (P c) (F r)).l1Norm ≤ H c)
    (h0 : (waldschmidtInterpolationMatrix α b (fun r ↦ (F r).map (algebraMap ℚ K)) t
      (fun c ↦ (P c).map (algebraMap ℚ K)) s).det ≠ 0) :
    -(∑ c, Real.log |(a c : ℝ)| + (Module.finrank ℚ K - 1 : ℕ) *
        (Real.log (Fintype.card ι).factorial + ∑ c, Real.log (|(a c : ℝ)| * H c)) +
      Fintype.card ι * (T * logHeightAff b + 2 * T₁ * ∑ j, S j * logHeight₁ (α j))) ≤
    Real.log ‖φ (waldschmidtInterpolationMatrix α b (fun r ↦ (F r).map (algebraMap ℚ K)) t
        (fun c ↦ (P c).map (algebraMap ℚ K)) s).det‖ := by
  have h := one_le_mul_norm_det_waldschmidtInterpolationMatrix φ α b hF ht hs ha₀ ha hH h0
  set Δ := (waldschmidtInterpolationMatrix α b (fun r ↦ (F r).map (algebraMap ℚ K)) t
    (fun c ↦ (P c).map (algebraMap ℚ K)) s).det
  set X₂ : ℝ := (Fintype.card ι).factorial * ∏ c, (|(a c : ℝ)| * H c) with hX₂
  set X₃ : ℝ := mulHeightAff b ^ T * ∏ j, mulHeight₁ (α j) ^ (2 * (T₁ * S j)) with hX₃
  have ha0 (c : ι) : |(a c : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr (ha₀ c))
  have hX₁ : ∏ c, |(a c : ℝ)| ≠ 0 := prod_ne_zero_iff.mpr fun c _ ↦ ha0 c
  have hX₃0 : X₃ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mulHeightAff_ne_zero b))
      (prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (mulHeight₁_pos _).ne')
  have hΔ : ‖φ Δ‖ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero φ).mpr h0)
  have hX₂0 : X₂ ^ (Module.finrank ℚ K - 1) ≠ 0 := by
    intro h'
    rw [h', mul_zero, zero_mul, zero_mul] at h
    exact absurd h (by norm_num)
  -- The logarithm of each factor.
  have hlog₂ : ((Module.finrank ℚ K - 1 : ℕ) : ℝ) * Real.log X₂ =
      (Module.finrank ℚ K - 1 : ℕ) *
        (Real.log (Fintype.card ι).factorial + ∑ c, Real.log (|(a c : ℝ)| * H c)) := by
    rcases eq_or_ne (Module.finrank ℚ K - 1) 0 with hD | hD
    · simp [hD]
    have hX : X₂ ≠ 0 := (pow_ne_zero_iff hD).mp hX₂0
    have hprod := right_ne_zero_of_mul hX
    rw [hX₂, Real.log_mul (left_ne_zero_of_mul hX) hprod,
      Real.log_prod fun c _ ↦ (prod_ne_zero_iff.mp hprod) c (mem_univ c)]
  have hlog₃ : Real.log X₃ = T * logHeightAff b + 2 * T₁ * ∑ j, S j * logHeight₁ (α j) := by
    rw [hX₃, Real.log_mul (pow_ne_zero _ (mulHeightAff_ne_zero b))
      (prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (mulHeight₁_pos _).ne'), Real.log_pow,
      Real.log_prod fun j _ ↦ pow_ne_zero _ (mulHeight₁_pos _).ne', mul_sum,
      logHeightAff_eq_log_mulHeightAff]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_pow, logHeight₁_eq_log_mulHeight₁]
    push_cast
    ring
  have hlog := Real.log_nonneg h
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero hX₁ hX₂0) (pow_ne_zero _ hX₃0)) hΔ,
    Real.log_mul (mul_ne_zero hX₁ hX₂0) (pow_ne_zero _ hX₃0), Real.log_mul hX₁ hX₂0,
    Real.log_pow, Real.log_pow, hlog₂, hlog₃, Real.log_prod fun c _ ↦ ha0 c] at hlog
  linarith

end TauCeti
