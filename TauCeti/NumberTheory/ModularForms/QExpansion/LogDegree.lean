/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.BernoulliPolynomials
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Polynomial expansions with quasi-periodic coefficients

When the translation `τ ↦ τ + x` of the upper half-plane acts on a space of functions through a
non-semisimple matrix, the component functions are not quasi-periodic themselves, but polynomials
in `τ` whose coefficients are quasi-periodic: `F (τ) = ∑_{m < k} τ ^ m c_m (τ)` with
`c_m (x + τ) = μ c_m (τ)`. Since `τ = log q / 2πi` at width one, these are the logarithmic
`q`-expansions of vector-valued modular forms whose translation matrix has Jordan blocks.

This file proves that such an expansion determines its coefficients, so that the degree in `τ`,
the logarithmic degree, is well defined, and that the twisted difference
`F (x + τ) - μ F (τ)` lowers it by one. Conversely, a function annihilated by `k` twisted
differences has an expansion of degree less than `k`; the particular solutions are built from
Bernoulli polynomials. So the logarithmic degree is bounded by the nilpotency index of `T - μ`:
if `F (x + τ) = μ U F (τ)` with `(U - 1) ^ k = 0`, for instance `U = exp N` with `N ^ k = 0` or a
Jordan block of size `k`, every component of `F` has an expansion of degree less than `k`.

## Main results

* `TauCeti.UpperHalfPlane.apply_eq_zero_of_forall_sum_pow_mul_eq_zero`: the pointwise form, using
  only the translates `τ + n x`, which stay at the height of `τ`.
* `TauCeti.UpperHalfPlane.eq_zero_of_sum_pow_mul_eq_zero`: an identically vanishing polynomial
  expansion with `μ`-quasi-periodic coefficients has all coefficients zero.
* `TauCeti.UpperHalfPlane.eq_of_sum_pow_mul_eq_sum_pow_mul`: hence the coefficients of such an
  expansion are unique.
* `TauCeti.UpperHalfPlane.exists_vadd_sub_mul_sum_pow_mul_eq`: the twisted difference of an
  expansion of degree at most `k` is an expansion of degree less than `k`.
* `TauCeti.UpperHalfPlane.iterate_vadd_sub_mul_sum_pow_mul_eq_zero`: `k` twisted differences
  annihilate an expansion of degree less than `k`.
* `TauCeti.UpperHalfPlane.exists_eq_sum_pow_mul_of_iterate_vadd_sub_mul_eq_zero`: conversely, a
  function annihilated by `k` twisted differences has an expansion of degree less than `k`.
* `TauCeti.UpperHalfPlane.exists_apply_eq_sum_pow_mul_of_vadd_eq_smul_mulVec` and
  `TauCeti.UpperHalfPlane.exists_apply_eq_sum_pow_mul_of_vadd_eq_smul_exp_mulVec`: the components
  of a vector-valued function with unipotent, or exponential-of-nilpotent, translation monodromy
  have expansions of degree less than the nilpotency index.

## References

* M. Knopp, G. Mason, *Logarithmic vector-valued modular forms*, arXiv:0910.3976, §2.2,
  Theorem 2.2 and equation (logform), for polynomial and logarithmic `q`-expansions.
-/

public section

open UpperHalfPlane Matrix

namespace TauCeti.UpperHalfPlane

variable {x : ℝ} {μ : ℂ} {k : ℕ}

/-- A `μ`-quasi-periodic function is multiplied by `μ ^ n` under translation by `n x`. -/
theorem apply_natCast_mul_vadd_of_vadd_eq_mul {f : ℍ → ℂ} (hf : ∀ τ, f (x +ᵥ τ) = μ * f τ)
    (n : ℕ) (τ : ℍ) : f (((n : ℝ) * x) +ᵥ τ) = μ ^ n * f τ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ((n + 1 : ℕ) : ℝ) * x = x + n * x := by
      push_cast
      ring
    rw [hn, ← vadd_vadd, hf, ih, pow_succ]
    ring

/-- **Pointwise uniqueness of polynomial expansions.** Let `x ≠ 0` and let each `c m` satisfy
`c m (x + τ) = μ c m (τ)`. If `∑_{m < k} τ' ^ m c m (τ')` vanishes at every translate
`τ' = n x + τ`, `n : ℕ`, then `c m (τ) = 0` for every `m < k`. -/
theorem apply_eq_zero_of_forall_sum_pow_mul_eq_zero (hx : x ≠ 0) {c : ℕ → ℍ → ℂ}
    (hc : ∀ m τ, c m (x +ᵥ τ) = μ * c m τ) {τ : ℍ}
    (h0 : ∀ n : ℕ, ∑ m ∈ Finset.range k,
      ((((n : ℝ) * x) +ᵥ τ : ℍ) : ℂ) ^ m * c m (((n : ℝ) * x) +ᵥ τ) = 0)
    {m : ℕ} (hm : m < k) : c m τ = 0 := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simpa [vadd_vadd] using hc m ((-x) +ᵥ τ)
  -- The values at `τ` are the coefficients of a polynomial vanishing at every `τ + n x`.
  set P : Polynomial ℂ := ∑ j ∈ Finset.range k, Polynomial.C (c j τ) * Polynomial.X ^ j
  have hroot : ∀ n : ℕ, P.IsRoot ((τ : ℂ) + n * x) := by
    intro n
    have hsum : μ ^ n * ∑ j ∈ Finset.range k, ((τ : ℂ) + n * x) ^ j * c j τ = 0 := by
      rw [Finset.mul_sum, ← h0 n]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [apply_natCast_mul_vadd_of_vadd_eq_mul (hc j) n τ, coe_vadd]
      push_cast
      ring
    rw [Polynomial.IsRoot.def, Polynomial.eval_finsetSum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      ((mul_eq_zero.mp hsum).resolve_left (pow_ne_zero n hμ))
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have hinj : Function.Injective fun n : ℕ ↦ (τ : ℂ) + n * x := by
    intro a b hab
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    exact_mod_cast mul_right_cancel₀ hx' (add_left_cancel hab)
  have hP : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.mpr hroot))
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hm] using
    congrArg (fun p : Polynomial ℂ ↦ p.coeff m) hP

/-- **Uniqueness of polynomial expansions with quasi-periodic coefficients.** Let `x ≠ 0` and let
each `c m` satisfy `c m (x + τ) = μ c m (τ)`. If `∑_{m < k} τ ^ m c m (τ)` vanishes on the whole
upper half-plane, then `c m = 0` for every `m < k`. -/
theorem eq_zero_of_sum_pow_mul_eq_zero (hx : x ≠ 0) {c : ℕ → ℍ → ℂ}
    (hc : ∀ m τ, c m (x +ᵥ τ) = μ * c m τ)
    (h0 : ∀ τ : ℍ, ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * c m τ = 0) {m : ℕ} (hm : m < k) :
    c m = 0 :=
  funext fun _ ↦ apply_eq_zero_of_forall_sum_pow_mul_eq_zero hx hc (fun _ ↦ h0 _) hm

/-- **The coefficients of a polynomial expansion are unique.** For `x ≠ 0`, two polynomial
expansions in `τ` of the same function with `μ`-quasi-periodic coefficients have the same
coefficients. -/
theorem eq_of_sum_pow_mul_eq_sum_pow_mul (hx : x ≠ 0) {c d : ℕ → ℍ → ℂ}
    (hc : ∀ m τ, c m (x +ᵥ τ) = μ * c m τ) (hd : ∀ m τ, d m (x +ᵥ τ) = μ * d m τ)
    (h : ∀ τ : ℍ, ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * c m τ =
      ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * d m τ) {m : ℕ} (hm : m < k) :
    c m = d m := by
  have hcd := eq_zero_of_sum_pow_mul_eq_zero (μ := μ) (c := fun j ↦ c j - d j) hx
    (fun j τ ↦ by simp only [Pi.sub_apply, hc, hd, mul_sub])
    (fun τ ↦ by simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h τ, sub_self]) hm
  exact sub_eq_zero.mp hcd

/-- **The twisted difference lowers the degree.** If each `c m` is `μ`-quasi-periodic, the
twisted difference `F (x + τ) - μ F (τ)` of `F (τ) = ∑_{m ≤ k} τ ^ m c m (τ)` is a polynomial
expansion of degree less than `k` with `μ`-quasi-periodic coefficients. -/
theorem exists_vadd_sub_mul_sum_pow_mul_eq {c : ℕ → ℍ → ℂ}
    (hc : ∀ m τ, c m (x +ᵥ τ) = μ * c m τ) :
    ∃ d : ℕ → ℍ → ℂ, (∀ m τ, d m (x +ᵥ τ) = μ * d m τ) ∧ ∀ τ : ℍ,
      ∑ m ∈ Finset.range (k + 1), ((x +ᵥ τ : ℍ) : ℂ) ^ m * c m (x +ᵥ τ) -
          μ * ∑ m ∈ Finset.range (k + 1), (τ : ℂ) ^ m * c m τ =
        ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * d m τ := by
  refine ⟨fun m τ ↦ μ * ∑ j ∈ Finset.range (k + 1),
    (if m < j then (j.choose m : ℂ) * (x : ℂ) ^ (j - m) else 0) * c j τ, ?_, fun τ ↦ ?_⟩
  · intro m τ
    simp only [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  -- Expand `(τ + x) ^ j` binomially and drop its top term `τ ^ j`.
  have hexp : ∀ j : ℕ, ((x +ᵥ τ : ℍ) : ℂ) ^ j - (τ : ℂ) ^ j =
      ∑ m ∈ Finset.range j, (τ : ℂ) ^ m * ((j.choose m : ℂ) * (x : ℂ) ^ (j - m)) := by
    intro j
    rw [coe_vadd, add_comm, add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
      pow_zero, Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hrange : ∀ j ∈ Finset.range (k + 1), ∀ g : ℕ → ℂ,
      ∑ m ∈ Finset.range j, g m = ∑ m ∈ Finset.range k, if m < j then g m else 0 := by
    intro j hj g
    rw [← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
    omega
  calc ∑ m ∈ Finset.range (k + 1), ((x +ᵥ τ : ℍ) : ℂ) ^ m * c m (x +ᵥ τ) -
          μ * ∑ m ∈ Finset.range (k + 1), (τ : ℂ) ^ m * c m τ
      = μ * ∑ j ∈ Finset.range (k + 1), (((x +ᵥ τ : ℍ) : ℂ) ^ j - (τ : ℂ) ^ j) * c j τ := by
        simp only [hc, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = μ * ∑ j ∈ Finset.range (k + 1), ∑ m ∈ Finset.range k,
          (τ : ℂ) ^ m * ((if m < j then (j.choose m : ℂ) * (x : ℂ) ^ (j - m) else 0) * c j τ) := by
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hexp, Finset.sum_mul, hrange j hj]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> ring
    _ = ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * (μ * ∑ j ∈ Finset.range (k + 1),
          (if m < j then (j.choose m : ℂ) * (x : ℂ) ^ (j - m) else 0) * c j τ) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring

/-- For `w ≠ 0`, the monomial `z ^ m` is the difference `P (z + w) - P z` of a polynomial `P` of
degree at most `m + 1`, a rescaled Bernoulli polynomial; its coefficients are listed in any range
of length `n ≥ m + 2`. -/
private theorem exists_sum_mul_add_pow_sub_sum_mul_pow {w : ℂ} (hw : w ≠ 0) {m n : ℕ}
    (hmn : m + 2 ≤ n) :
    ∃ a : ℕ → ℂ, ∀ z : ℂ,
      ∑ j ∈ Finset.range n, a j * (z + w) ^ j - ∑ j ∈ Finset.range n, a j * z ^ j = z ^ m := by
  set B : Polynomial ℂ := (Polynomial.bernoulli (m + 1)).map (algebraMap ℚ ℂ)
  set P : Polynomial ℂ :=
    Polynomial.C (w ^ m / (m + 1)) * B.comp (Polynomial.C w⁻¹ * Polynomial.X)
  have hB : B.natDegree ≤ m + 1 :=
    Polynomial.natDegree_map_le.trans (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      fun i hi ↦ by
        simp only [Polynomial.coeff_bernoulli, ite_eq_right_iff]
        intro h
        omega)
  have hP : P.natDegree < n := by
    calc P.natDegree ≤ (B.comp (Polynomial.C w⁻¹ * Polynomial.X)).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
      _ ≤ B.natDegree * (Polynomial.C w⁻¹ * Polynomial.X).natDegree :=
          Polynomial.natDegree_comp_le
      _ = B.natDegree := by rw [Polynomial.natDegree_C_mul_X _ (inv_ne_zero hw), mul_one]
      _ < n := by omega
  have hBt : ∀ t : ℂ, B.eval (1 + t) = B.eval t + (m + 1) * t ^ m := by
    intro t
    have h := congrArg (fun p : Polynomial ℚ ↦ (p.map (algebraMap ℚ ℂ)).eval t)
      (Polynomial.bernoulli_comp_one_add_X (m + 1))
    simpa [B, Polynomial.map_comp, Polynomial.eval_comp] using h
  refine ⟨P.coeff, fun z ↦ ?_⟩
  rw [← Polynomial.eval_eq_sum_range' hP, ← Polynomial.eval_eq_sum_range' hP]
  have hz : w⁻¹ * (z + w) = 1 + w⁻¹ * z := by field_simp; ring
  simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
    hz, hBt, mul_pow, inv_pow]
  field_simp
  ring

/-- The case `x ≠ 0`, `μ ≠ 0` of `exists_eq_sum_pow_mul_of_iterate_vadd_sub_mul_eq_zero`: a
particular solution of each twisted difference equation is built from Bernoulli antidifferences. -/
private theorem exists_eq_sum_pow_mul_of_iterate_vadd_sub_mul_eq_zero_of_ne (hx : x ≠ 0)
    (hμ : μ ≠ 0)
    {F : ℍ → ℂ} (hF : (fun G : ℍ → ℂ ↦ fun τ ↦ G (x +ᵥ τ) - μ * G τ)^[k] F = 0) :
    ∃ c : ℕ → ℍ → ℂ, (∀ m τ, c m (x +ᵥ τ) = μ * c m τ) ∧
      ∀ τ : ℍ, F τ = ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * c m τ := by
  induction k generalizing F with
  | zero => exact ⟨0, fun _ _ ↦ by simp, fun τ ↦ by simpa using congrFun hF τ⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hF
    obtain ⟨d, hd, hdF⟩ := ih hF
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    -- Antidifferences of the monomials `τ ^ m`, `m < k`, with coefficients in degrees `≤ k`.
    choose a ha using fun m : Fin k ↦
      exists_sum_mul_add_pow_sub_sum_mul_pow hx' (m := m) (n := k + 1) (by omega)
    -- A particular solution `F₀` of the twisted difference equation `ΔF₀ = ΔF`.
    let e : ℕ → ℍ → ℂ := fun j τ ↦ μ⁻¹ * ∑ m : Fin k, a m j * d m τ
    have he : ∀ j τ, e j (x +ᵥ τ) = μ * e j τ := by
      intro j τ
      simp only [e, hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    have hF₀ : ∀ τ : ℍ, ∑ j ∈ Finset.range (k + 1), ((x +ᵥ τ : ℍ) : ℂ) ^ j * e j (x +ᵥ τ) -
        μ * ∑ j ∈ Finset.range (k + 1), (τ : ℂ) ^ j * e j τ = F (x +ᵥ τ) - μ * F τ := by
      intro τ
      rw [hdF τ, ← Fin.sum_univ_eq_sum_range (fun m ↦ (τ : ℂ) ^ m * d m τ)]
      simp only [e, coe_vadd, Finset.mul_sum]
      simp only [← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ha i (τ : ℂ), sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hd]
      field_simp
      ring
    -- The remainder `F - F₀` is `μ`-quasi-periodic and becomes the constant coefficient.
    let h : ℍ → ℂ := fun τ ↦ F τ - ∑ j ∈ Finset.range (k + 1), (τ : ℂ) ^ j * e j τ
    have hh : ∀ τ, h (x +ᵥ τ) = μ * h τ := by
      intro τ
      have := hF₀ τ
      simp only [h]
      linear_combination -this
    refine ⟨fun j ↦ e j + if j = 0 then h else 0, fun j τ ↦ ?_, fun τ ↦ ?_⟩
    · by_cases hj : j = 0 <;> simp [hj, he, hh, mul_add]
    · have hj : ∀ j ∈ Finset.range (k + 1), (τ : ℂ) ^ j * (e j + if j = 0 then h else 0) τ =
          (τ : ℂ) ^ j * e j τ + if j = 0 then h τ else 0 := by
        intro j _
        by_cases hj : j = 0 <;> simp [hj]
      rw [Finset.sum_congr rfl hj, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [h]

/-- With `μ = 0`, `n` twisted differences are translation by `n x`. -/
private theorem iterate_vadd_sub_zero_mul (F : ℍ → ℂ) (n : ℕ) :
    (fun G : ℍ → ℂ ↦ fun τ ↦ G (x +ᵥ τ) - 0 * G τ)^[n] F = fun τ ↦ F (((n : ℝ) * x) +ᵥ τ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext τ
    simp only [zero_mul, sub_zero, vadd_vadd]
    congr 2
    push_cast
    ring

/-- With `x = 0`, `n` twisted differences are multiplication by `(1 - μ) ^ n`. -/
private theorem iterate_zero_vadd_sub_mul (μ : ℂ) (F : ℍ → ℂ) (n : ℕ) :
    (fun G : ℍ → ℂ ↦ fun τ ↦ G ((0 : ℝ) +ᵥ τ) - μ * G τ)^[n] F = fun τ ↦ (1 - μ) ^ n * F τ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext τ
    rw [zero_vadd, pow_succ]
    ring

/-- **Logarithmic expansions from twisted differences.** If `k` applications of the twisted
difference `G ↦ G (x + ·) - μ G` annihilate `F`, then `F` is a polynomial expansion
`∑_{m < k} τ ^ m c m (τ)` with `μ`-quasi-periodic coefficients. -/
theorem exists_eq_sum_pow_mul_of_iterate_vadd_sub_mul_eq_zero {F : ℍ → ℂ}
    (hF : (fun G : ℍ → ℂ ↦ fun τ ↦ G (x +ᵥ τ) - μ * G τ)^[k] F = 0) :
    ∃ c : ℕ → ℍ → ℂ, (∀ m τ, c m (x +ᵥ τ) = μ * c m τ) ∧
      ∀ τ : ℍ, F τ = ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * c m τ := by
  rcases eq_or_ne x 0 with rfl | hx
  · -- Translation by `0`: either `k = 0` and `F = 0`, or `F = μ F` is its own coefficient.
    rw [iterate_zero_vadd_sub_mul] at hF
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, fun _ _ ↦ by simp, fun τ ↦ by simpa using congrFun hF τ⟩
    have hμF : ∀ τ, F τ = μ * F τ := by
      intro τ
      have h := congrFun hF τ
      rcases mul_eq_zero.mp h with h | h
      · rw [← sub_eq_zero.mp ((pow_eq_zero_iff hk.ne').mp h), one_mul]
      · rw [h, mul_zero]
    refine ⟨fun m ↦ if m = 0 then F else 0, fun m τ ↦ ?_, fun τ ↦ ?_⟩
    · by_cases hm : m = 0 <;> simp [hm, ← hμF]
    · rw [Finset.sum_eq_single_of_mem 0 (by simpa using hk) fun m _ hm ↦ by simp [hm]]
      simp
  rcases eq_or_ne μ 0 with rfl | hμ
  · -- Multiplier `0`: `k` differences translate by `k x`, so `F` vanishes.
    rw [iterate_vadd_sub_zero_mul] at hF
    refine ⟨0, fun _ _ ↦ by simp, fun τ ↦ ?_⟩
    simpa [vadd_vadd] using congrFun hF ((-((k : ℝ) * x)) +ᵥ τ)
  exact exists_eq_sum_pow_mul_of_iterate_vadd_sub_mul_eq_zero_of_ne hx hμ hF

/-- **Twisted differences annihilate expansions of bounded degree.** If each `c m` is
`μ`-quasi-periodic, then `k` applications of the twisted difference `G ↦ G (x + ·) - μ G`
annihilate `∑_{m < k} τ ^ m c m (τ)`. -/
theorem iterate_vadd_sub_mul_sum_pow_mul_eq_zero {c : ℕ → ℍ → ℂ}
    (hc : ∀ m τ, c m (x +ᵥ τ) = μ * c m τ) :
    (fun G : ℍ → ℂ ↦ fun τ ↦ G (x +ᵥ τ) - μ * G τ)^[k]
      (fun τ ↦ ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * c m τ) = 0 := by
  induction k generalizing c with
  | zero =>
    funext _
    simp
  | succ k ih =>
    obtain ⟨d, hd, hdiff⟩ := exists_vadd_sub_mul_sum_pow_mul_eq (k := k) hc
    rw [Function.iterate_succ_apply]
    convert ih hd using 2
    funext τ
    exact hdiff τ

/-- The twisted differences of a component of `F` with `F (x + τ) = μ U F (τ)` are the
components of `μ ^ n (U - 1) ^ n F`. -/
theorem iterate_vadd_sub_mul_apply_eq_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} {F : ℍ → ι → ℂ} (hF : ∀ τ, F (x +ᵥ τ) = μ • U *ᵥ F τ) (n : ℕ) (i : ι) :
    (fun G : ℍ → ℂ ↦ fun τ ↦ G (x +ᵥ τ) - μ * G τ)^[n] (fun τ ↦ F τ i) =
      fun τ ↦ μ ^ n * ((U - 1) ^ n *ᵥ F τ) i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext τ
    simp only [hF, Matrix.mulVec_smul, pow_succ, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- **Logarithmic expansions under unipotent monodromy.** Let `F (x + τ) = μ U F (τ)` for a
matrix `U` with `(U - 1) ^ k = 0`, for instance a Jordan block of size `k` with eigenvalue `1`.
Then each component of `F` is a polynomial expansion in `τ` of degree less than `k` with
`μ`-quasi-periodic coefficients. -/
theorem exists_apply_eq_sum_pow_mul_of_vadd_eq_smul_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : (U - 1) ^ k = 0)
    {F : ℍ → ι → ℂ} (hF : ∀ τ, F (x +ᵥ τ) = μ • U *ᵥ F τ) (i : ι) :
    ∃ c : ℕ → ℍ → ℂ, (∀ m τ, c m (x +ᵥ τ) = μ * c m τ) ∧
      ∀ τ : ℍ, F τ i = ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * c m τ :=
  exists_eq_sum_pow_mul_of_iterate_vadd_sub_mul_eq_zero <| by
    rw [iterate_vadd_sub_mul_apply_eq_mulVec hF k i]
    funext τ
    simp [hU]

/-- **Logarithmic expansions under the exponential of a nilpotent matrix.** If
`F (x + τ) = μ exp (N) F (τ)` with `N ^ k = 0`, then each component of `F` is
a polynomial expansion in `τ` of degree less than `k` with `μ`-quasi-periodic coefficients. -/
theorem exists_apply_eq_sum_pow_mul_of_vadd_eq_smul_exp_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℂ} (hN : N ^ k = 0)
    {F : ℍ → ι → ℂ} (hF : ∀ τ, F (x +ᵥ τ) = μ • IsNilpotent.exp N *ᵥ F τ) (i : ι) :
    ∃ c : ℕ → ℍ → ℂ, (∀ m τ, c m (x +ᵥ τ) = μ * c m τ) ∧
      ∀ τ : ℍ, F τ i = ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * c m τ :=
  exists_apply_eq_sum_pow_mul_of_vadd_eq_smul_mulVec
    (IsNilpotent.pow_exp_sub_one_eq_zero hN) hF i

end TauCeti.UpperHalfPlane
