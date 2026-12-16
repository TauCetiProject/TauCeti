/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Lame.Polynomial
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Analysis.SpecialFunctions.Heun.Polynomial

/-!
# The eigenvalues of the Lamé polynomials

Let `k ≠ 0` with `k² < 1` and let `n ∈ ℕ`. For a type `(s, c, d)` with `t = s + c + d ≤ n` and
`n - t` even, exactly `(n - t)/2 + 1` real numbers `h` have a Lamé polynomial
`sn^s cn^c dn^d P(sn²)` of order `n` and eigenvalue `h`; over the eight types these are `2n + 1`
distinct real numbers. For each of them the polynomial part `P` is unique up to a constant factor.

## Main results

* `TauCeti.coeff_zero_lamePolynomialOperator`, `TauCeti.coeff_succ_lamePolynomialOperator`: the
  operator `L = lamePolynomialOperator ν k s c d` acts on coefficients by a three-term recurrence.
* `TauCeti.coeff_zero_ne_zero_of_hasEigenvector_lamePolynomialOperator`: an eigenvector of `L` does
  not vanish at `0`.
* `TauCeti.IsLamePolynomial.exists_eq_C_mul`: for `k² < 1`, two Lamé polynomials of the same
  order, eigenvalue and type have proportional polynomial parts.
* `TauCeti.ncard_setOf_isLamePolynomial`: the number of eigenvalues of each type.
* `TauCeti.ncard_setOf_exists_isLamePolynomial`: the `2n + 1` eigenvalues of order `n`.

## Implementation notes

In the variable `ξ = sn² z` the operator is `L = h₀ - 4k² D`, where `h₀` is the eigenvalue of the
type factor itself and `D` is Heun's operator with singular points `0, 1, a = k⁻²` and parameters
`α = -m`, `β = m + t + 1/2`, `γ = s + 1/2`, `δ = c + 1/2`, for `m = (n - t)/2`. By
`TauCeti.heunPolyMatrix_eigenvalues_real_of_one_lt` this problem has `m + 1` distinct real
accessory parameters `q`, and for each of them the local Heun function is a real polynomial of
degree exactly `m`. It is the polynomial part of a Lamé polynomial with eigenvalue `h₀ - 4k² q`.
The upper bound for the number of eigenvalues and the disjointness of the eight types are
`TauCeti.ncard_setOf_isLamePolynomial_le` and `TauCeti.disjoint_setOf_isLamePolynomial`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., §§23.2, 23.21–23.24,
  23.41 and 23.47.
* G. Dassios, *Ellipsoidal Harmonics*, Cambridge University Press, 2012, §3.5, Lemmas 3.1–3.4 and
  Table 3.1, pp. 60–63.
* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A, §1.5.
* NIST *Digital Library of Mathematical Functions*, §29.12(i), <https://dlmf.nist.gov/29.12>.
-/

public section

noncomputable section

open Polynomial Set

namespace TauCeti

/-! ### The operator on coefficients -/

/-- The operator `lamePolynomialOperator ν k s c d` expanded in powers of `X`, the form in which
its coefficients are read off. -/
private theorem lamePolynomialOperator_eq (ν k : ℝ) (s c d : Bool) (P : ℝ[X]) :
    lamePolynomialOperator ν k s c d P =
      -C (4 * k ^ 2) * (X ^ 3 * derivative (derivative P)) +
        C (4 * (1 + k ^ 2)) * (X ^ 2 * derivative (derivative P)) -
        C 4 * (X ^ 1 * derivative (derivative P)) -
        C (2 * k ^ 2 * (3 + 2 * lameTypeDegree s c d)) * (X ^ 2 * derivative P) +
        C (2 * ((1 + 2 * (s.toNat : ℝ)) * (1 + k ^ 2) + (1 + 2 * (c.toNat : ℝ)) +
            (1 + 2 * (d.toNat : ℝ)) * k ^ 2)) *
          (X ^ 1 * derivative P) -
        C (2 * (1 + 2 * (s.toNat : ℝ))) * derivative P +
        C ((s.toNat : ℝ) * (1 + k ^ 2) + c.toNat + d.toNat * k ^ 2 + 2 * s.toNat * c.toNat +
          2 * s.toNat * d.toNat * k ^ 2) * P +
        C ((ν * (ν + 1) - lameTypeDegree s c d * (lameTypeDegree s c d + 1)) * k ^ 2) *
          (X ^ 1 * P) := by
  rw [lamePolynomialOperator_apply, lameTypeDegree_def]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, Nat.cast_add]
  ring

/-- The constant coefficient of `L P`, for `L = lamePolynomialOperator ν k s c d`, is
`h₀ p₀ - 2(1 + 2s) p₁`, where `h₀ = s(1 + k²) + c + d k² + 2sc + 2sd k²`. -/
theorem coeff_zero_lamePolynomialOperator (ν k : ℝ) (s c d : Bool) (P : ℝ[X]) :
    (lamePolynomialOperator ν k s c d P).coeff 0 =
      (s.toNat * (1 + k ^ 2) + c.toNat + d.toNat * k ^ 2 + 2 * s.toNat * c.toNat +
        2 * s.toNat * d.toNat * k ^ 2) * P.coeff 0 - 2 * (1 + 2 * s.toNat) * P.coeff 1 := by
  simp only [lamePolynomialOperator_eq, ← C_neg, coeff_add, coeff_sub, coeff_C_mul,
    coeff_X_pow_mul', coeff_derivative]
  simp
  ring

/-- The coefficient of `Xⁱ⁺¹` in `L P`, for `L = lamePolynomialOperator ν k s c d`, is
`(ν(ν + 1) - (2i + t)(2i + t + 1)) k² pᵢ + Bᵢ₊₁ pᵢ₊₁ - 2(i + 2)(2i + 3 + 2s) pᵢ₊₂` with
`t = s + c + d`, `Bⱼ = h₀ + 2j((2j - 1 + 2s)(1 + k²) + (1 + 2c) + (1 + 2d) k²)` and
`h₀ = s(1 + k²) + c + d k² + 2sc + 2sd k²`. -/
theorem coeff_succ_lamePolynomialOperator (ν k : ℝ) (s c d : Bool) (P : ℝ[X]) (i : ℕ) :
    (lamePolynomialOperator ν k s c d P).coeff (i + 1) =
      (ν * (ν + 1) - (2 * i + lameTypeDegree s c d) * (2 * i + lameTypeDegree s c d + 1)) * k ^ 2 *
          P.coeff i +
        (s.toNat * (1 + k ^ 2) + c.toNat + d.toNat * k ^ 2 + 2 * s.toNat * c.toNat +
            2 * s.toNat * d.toNat * k ^ 2 +
          2 * (i + 1) * ((2 * i + 1 + 2 * s.toNat) * (1 + k ^ 2) + (1 + 2 * c.toNat) +
            (1 + 2 * d.toNat) * k ^ 2)) * P.coeff (i + 1) -
        2 * (i + 2) * (2 * i + 3 + 2 * s.toNat) * P.coeff (i + 2) := by
  simp only [lamePolynomialOperator_eq, ← C_neg, coeff_add, coeff_sub, coeff_C_mul,
    coeff_X_pow_mul', coeff_derivative]
  rcases i with _ | _ | i
  · simp
    ring
  · simp
    ring
  · simp [show 3 ≤ i + 1 + 1 + 1 by omega, show i + 1 + 1 + 1 - 3 = i by omega,
      show i + 1 + 1 + 1 - 2 = i + 1 by omega]
    ring

/-- An eigenvector of `lamePolynomialOperator ν k s c d` has a nonzero constant coefficient: the
three-term recurrence expresses every other coefficient by it. -/
theorem coeff_zero_ne_zero_of_hasEigenvector_lamePolynomialOperator {ν k h : ℝ} {s c d : Bool}
    {P : ℝ[X]} (hP : Module.End.HasEigenvector (lamePolynomialOperator ν k s c d) h P) :
    P.coeff 0 ≠ 0 := by
  intro h₀
  refine hP.2 (AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_))
  have hL (j : ℕ) : (lamePolynomialOperator ν k s c d P).coeff j = h * P.coeff j := by
    rw [hP.apply_eq_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  induction j using Nat.twoStepInduction with
  | zero => simpa using h₀
  | one =>
    have h₁ := hL 0
    rw [coeff_zero_lamePolynomialOperator, h₀, mul_zero, mul_zero, zero_sub, neg_eq_zero] at h₁
    exact (mul_eq_zero.1 h₁).resolve_left (by positivity)
  | more i hi hi' =>
    have h₂ := hL (i + 1)
    rw [coeff_zero] at hi hi' ⊢
    rw [coeff_succ_lamePolynomialOperator, hi, hi', mul_zero, mul_zero, mul_zero, add_zero,
      zero_sub, neg_eq_zero] at h₂
    exact (mul_eq_zero.1 h₂).resolve_left (by positivity)

/-- **The polynomial part of a Lamé polynomial is unique up to a factor.** For `k² < 1`, if
`sn^s cn^c dn^d P(sn²)` and `sn^s cn^c dn^d P'(sn²)` are Lamé polynomials of the same order, type
and eigenvalue, then `P'` is a constant multiple of `P`. -/
theorem IsLamePolynomial.exists_eq_C_mul {k : ℝ} (hk : k ^ 2 < 1) {n : ℕ} {h : ℝ}
    {s c d : Bool} {P P' : ℝ[X]} (hP : IsLamePolynomial n k h s c d P)
    (hP' : IsLamePolynomial n k h s c d P') : ∃ r : ℝ, P' = C r * P := by
  have hv := ((isLamePolynomial_iff hk).1 hP).2
  have hv' := ((isLamePolynomial_iff hk).1 hP').2
  have h₀ := coeff_zero_ne_zero_of_hasEigenvector_lamePolynomialOperator hv
  refine ⟨P'.coeff 0 / P.coeff 0, sub_eq_zero.1 (by_contra fun hne ↦ ?_)⟩
  refine coeff_zero_ne_zero_of_hasEigenvector_lamePolynomialOperator (ν := n) (k := k) (h := h)
    (s := s) (c := c) (d := d) (Module.End.hasEigenvector_iff.2 ⟨?_, hne⟩) ?_
  · rw [← smul_eq_C_mul]
    exact Submodule.sub_mem _ hv'.1 (Submodule.smul_mem _ _ hv.1)
  · simp [h₀]

/-! ### The number of eigenvalues -/

/-- A sequence with last nonzero term `r m` is the coefficient sequence of a polynomial of
degree `m`. -/
private theorem exists_natDegree_eq_and_coeff_eq {r : ℕ → ℝ} {m : ℕ}
    (hr : ∀ {j : ℕ}, m < j → r j = 0) (hm : r m ≠ 0) :
    ∃ P : ℝ[X], P.natDegree = m ∧ P ≠ 0 ∧ ∀ j, P.coeff j = r j := by
  set P : ℝ[X] := ∑ j ∈ Finset.range (m + 1), C (r j) * X ^ j with hP_def
  have hcoeff (j : ℕ) : P.coeff j = r j := by
    simp only [hP_def, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    exact ite_eq_left_iff.2 fun hj ↦ (hr (by rwa [not_lt, Nat.succ_le_iff] at hj)).symm
  refine ⟨P, natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦
    (hcoeff j).trans (hr hj)) (by rwa [hcoeff]), fun h ↦ hm ?_, hcoeff⟩
  rw [← hcoeff, h, coeff_zero]

/-- If the Heun polynomial problem with `a = k⁻²`, `α = -m`, `β = m + t + 1/2`, `γ = s + 1/2` and
`δ = c + 1/2`, where `t = s + c + d`, has the real eigenvalue `q`, then there is a Lamé polynomial
of order `2m + t` and type `(s, c, d)` with eigenvalue `h₀ - 4k² q`. Its polynomial part is the
Heun polynomial. -/
private theorem exists_isLamePolynomial_of_eval_charpoly_eq_zero {k : ℝ} (hk₀ : k ≠ 0)
    (hk : k ^ 2 < 1) (s c d : Bool) (m : ℕ) {q : ℝ}
    (hq : (heunPolyMatrix (((k ^ 2)⁻¹ : ℝ) : ℂ) (-m) ((m + lameTypeDegree s c d + 1 / 2 : ℝ) : ℂ)
      ((s.toNat + 1 / 2 : ℝ) : ℂ) ((c.toNat + 1 / 2 : ℝ) : ℂ) m).charpoly.eval (q : ℂ) = 0) :
    ∃ P, IsLamePolynomial (2 * m + lameTypeDegree s c d) k
      (s.toNat * (1 + k ^ 2) + c.toNat + d.toNat * k ^ 2 + 2 * s.toNat * c.toNat +
        2 * s.toNat * d.toNat * k ^ 2 - 4 * k ^ 2 * q) s c d P := by
  set a : ℂ := (((k ^ 2)⁻¹ : ℝ) : ℂ) with ha_def
  set β : ℂ := ((m + lameTypeDegree s c d + 1 / 2 : ℝ) : ℂ) with hβ_def
  set γ : ℂ := ((s.toNat + 1 / 2 : ℝ) : ℂ) with hγ_def
  set δ : ℂ := ((c.toNat + 1 / 2 : ℝ) : ℂ) with hδ_def
  have hk₀' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk₀
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hpos {x : ℝ} (hx : 0 < x) (j : ℕ) : (x : ℂ) ≠ -(j : ℂ) := fun h ↦ by
    have h' : x = -(j : ℝ) := by exact_mod_cast h
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hγ (j : ℕ) : γ ≠ -(j : ℂ) := hpos (by positivity) j
  have hβ (j : ℕ) : β ≠ -(j : ℂ) := hpos (by positivity) j
  -- The coefficients `cⱼ` of the Heun polynomial are real, and `cⱼ = 0` exactly beyond `m`.
  set u : ℕ → ℂ := heunLocalCoeff a q (-m) β γ δ with hu_def
  set r : ℕ → ℝ := fun j ↦ (u j).re
  have hr (j : ℕ) : (r j : ℂ) = u j := by
    refine Complex.conj_eq_iff_re.1 ?_
    simp only [hu_def, conj_heunLocalCoeff, ha_def, hβ_def, hγ_def, hδ_def, Complex.conj_ofReal,
      map_neg, Complex.conj_natCast]
  have hr_zero {j : ℕ} (hj : m < j) : r j = 0 := Complex.ofReal_injective <| by
    rw [hr, Complex.ofReal_zero]
    exact heunLocalCoeff_eq_zero_of_lt (fun j _ ↦ hγ j) (Or.inl rfl) hq hj
  have hrm : r m ≠ 0 := fun h ↦
    heunLocalCoeff_ne_zero_of_eval_charpoly_eq_zero ha (fun j _ ↦ hγ j)
      (fun j hj h ↦ hj.ne' (by exact_mod_cast neg_injective h)) (fun j _ ↦ hβ j) hq
      (by rw [← hu_def, ← hr, h, Complex.ofReal_zero])
  obtain ⟨P, hdeg, hP₀, hcoeff⟩ := exists_natDegree_eq_and_coeff_eq hr_zero hrm
  refine ⟨P, (isLamePolynomial_iff hk).2 ⟨by rw [hdeg], Module.End.hasEigenvector_iff.2
    ⟨Module.End.mem_eigenspace_iff.2 (AddMonoidAlgebra.ext (Finsupp.ext fun i ↦
      Complex.ofReal_injective ?_)), hP₀⟩⟩⟩
  -- The three-term recurrence of `L` is that of the Heun polynomial.
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rcases i with _ | i
  · have h₁ := mul_heunLocalCoeff_one (q := q) (α := -m) (β := β) (δ := δ) ha
      (by simpa using hγ 0)
    rw [← hu_def, ← hr, ← hr, ha_def, hγ_def] at h₁
    rw [coeff_zero_lamePolynomialOperator, hcoeff, hcoeff]
    push_cast at h₁ ⊢
    field_simp at h₁
    linear_combination (-2 : ℂ) * h₁
  · have h₂ := heunR_mul_heunLocalCoeff_add_two (q := q) (α := -m) (β := β) (δ := δ) (j := i)
      (heunR_ne_zero ha (hγ (i + 1)))
    rw [← hu_def, ← hr, ← hr, ← hr, heunR_def, heunQ_def, heunP_add_one, heunEps, ha_def,
      hβ_def, hγ_def, hδ_def] at h₂
    rw [coeff_succ_lamePolynomialOperator, hcoeff, hcoeff, hcoeff]
    rw [lameTypeDegree_def] at h₂ ⊢
    push_cast at h₂ ⊢
    field_simp at h₂
    linear_combination (-2 : ℂ) * h₂

/-- **The eigenvalues of each type.** For `k ≠ 0` with `k² < 1` and a type `(s, c, d)` with
`s + c + d ≤ n` and `n - s - c - d` even, exactly `(n - s - c - d)/2 + 1` real numbers `h` are
eigenvalues of Lamé polynomials of order `n` and that type (Whittaker–Watson §23.41). -/
theorem ncard_setOf_isLamePolynomial {k : ℝ} (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) {n : ℕ}
    {s c d : Bool} (hle : lameTypeDegree s c d ≤ n) (heven : Even (n - lameTypeDegree s c d)) :
    {h : ℝ | ∃ P, IsLamePolynomial n k h s c d P}.ncard = (n - lameTypeDegree s c d) / 2 + 1 := by
  refine (ncard_setOf_isLamePolynomial_le hk n s c d).antisymm ?_
  obtain ⟨m, hm⟩ := heven
  obtain rfl : n = 2 * m + lameTypeDegree s c d := by omega
  have hk₂ : 0 < k ^ 2 := by positivity
  obtain ⟨e, he, hchar⟩ := heunPolyMatrix_eigenvalues_real_of_one_lt (s.toNat + 1 / 2 : ℝ)
    (one_lt_inv₀ hk₂ |>.2 hk) (by positivity : (0 : ℝ) < c.toNat + 1 / 2)
    (by positivity : (0 : ℝ) < m + lameTypeDegree s c d + 1 / 2) m
  set h₀ : ℝ := s.toNat * (1 + k ^ 2) + c.toNat + d.toNat * k ^ 2 + 2 * s.toNat * c.toNat +
    2 * s.toNat * d.toNat * k ^ 2
  have hinj : Function.Injective fun i ↦ h₀ - 4 * k ^ 2 * e i := fun i j hij ↦
    he.injective (mul_left_cancel₀ (by positivity : 4 * k ^ 2 ≠ 0) (sub_right_injective hij))
  have hsub : range (fun i ↦ h₀ - 4 * k ^ 2 * e i) ⊆
      {h : ℝ | ∃ P, IsLamePolynomial (2 * m + lameTypeDegree s c d) k h s c d P} := by
    rintro _ ⟨i, rfl⟩
    refine exists_isLamePolynomial_of_eval_charpoly_eq_zero hk₀ hk s c d m (q := e i) ?_
    rw [hchar, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  calc (2 * m + lameTypeDegree s c d - lameTypeDegree s c d) / 2 + 1 = m + 1 := by omega
    _ = (range fun i ↦ h₀ - 4 * k ^ 2 * e i).ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_fin]
    _ ≤ _ := ncard_le_ncard hsub (finite_setOf_isLamePolynomial hk _ s c d)

/-- There are Lamé polynomials of order `n` and type `(s, c, d)` only if `s + c + d ≤ n` and
`n - s - c - d` is even. -/
theorem IsLamePolynomial.lameTypeDegree_le_and_even {n : ℕ} {k h : ℝ} {s c d : Bool} {P : ℝ[X]}
    (hP : IsLamePolynomial n k h s c d P) :
    lameTypeDegree s c d ≤ n ∧ Even (n - lameTypeDegree s c d) := by
  have hn := hP.two_mul_natDegree_add_lameTypeDegree
  exact ⟨by omega, P.natDegree, by omega⟩

/-- The eigenvalues of order `n` are the union over the eight types of the eigenvalues of that
type. -/
private theorem setOf_exists_isLamePolynomial_eq_iUnion (n : ℕ) (k : ℝ) :
    {h : ℝ | ∃ (s c d : Bool) (P : ℝ[X]), IsLamePolynomial n k h s c d P} =
      ⋃ τ : Bool × Bool × Bool, {h : ℝ | ∃ P, IsLamePolynomial n k h τ.1 τ.2.1 τ.2.2 P} := by
  ext h
  simp only [mem_ofPred_eq, mem_iUnion, Prod.exists]

/-- **The `2n + 1` eigenvalues of the Lamé polynomials.** For `k ≠ 0` with `k² < 1`, exactly
`2n + 1` real numbers are eigenvalues of Lamé polynomials of order `n`, of any of the eight types
(Whittaker–Watson §§23.41, 23.47; Dassios, §3.5). At `k = 0` there are fewer: for `n = 1` the
eigenvalues of `cn = cos` and `sn = sin` coincide. -/
theorem ncard_setOf_exists_isLamePolynomial {k : ℝ} (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) (n : ℕ) :
    {h : ℝ | ∃ (s c d : Bool) (P : ℝ[X]), IsLamePolynomial n k h s c d P}.ncard = 2 * n + 1 := by
  have hcount (s c d : Bool) : {h : ℝ | ∃ P, IsLamePolynomial n k h s c d P}.ncard =
      if lameTypeDegree s c d ≤ n ∧ Even (n - lameTypeDegree s c d) then
        (n - lameTypeDegree s c d) / 2 + 1 else 0 := by
    split_ifs with h
    · exact ncard_setOf_isLamePolynomial hk₀ hk h.1 h.2
    · rw [ncard_eq_zero (finite_setOf_isLamePolynomial hk n s c d), eq_empty_iff_forall_notMem]
      rintro _ ⟨P, hP⟩
      exact h hP.lameTypeDegree_le_and_even
  rw [setOf_exists_isLamePolynomial_eq_iUnion,
    ncard_iUnion_of_finite (s := fun τ : Bool × Bool × Bool ↦
      {h : ℝ | ∃ P, IsLamePolynomial n k h τ.1 τ.2.1 τ.2.2 P})
    (fun τ ↦ finite_setOf_isLamePolynomial hk n τ.1 τ.2.1 τ.2.2)
    fun _ _ hne ↦ disjoint_setOf_isLamePolynomial hk₀ hk n hne, finsum_eq_sum_of_fintype]
  simp only [hcount, Fintype.sum_prod_type, Fintype.sum_bool, lameTypeDegree_def, Bool.toNat_true,
    Bool.toNat_false, Nat.even_iff]
  split_ifs <;> omega

end TauCeti
