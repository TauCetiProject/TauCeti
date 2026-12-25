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
import TauCeti.Algebra.Ring.Periodic
import TauCeti.NumberTheory.Bernoulli.Polynomials
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Polynomial expansions with quasi-periodic coefficients

If translation by a real step `x` acts on a vector of functions with matrix `T` and
`(T - μ • 1) ^ k = 0`, each component admits a polynomial expansion in `τ` of degree less than
`k`. Its coefficients satisfy `c m (x +ᵥ τ) = μ * c m τ`. This is the polynomial shape underlying
logarithmic `q`-expansions. The coefficients here are arbitrary quasi-periodic functions.
Expanding them in `q` requires separate holomorphy input, and cusp growth conditions control
the principal parts.

For `x ≠ 0`, the coefficients in the expansion are unique. The twisted difference
`F (x + τ) - μ F (τ)` lowers the degree by one, and its `k`th iterate annihilates exactly the
functions admitting an expansion of degree less than `k`. Bernoulli polynomial antidifferences
supply particular solutions in the converse direction.

## Main results

* `TauCeti.UpperHalfPlane.apply_eq_zero_of_forall_sum_pow_mul_eq_zero`: for `x ≠ 0`, an expansion
  vanishing on the orbit `τ + n x` has zero coefficients at `τ`. Quasi-periodicity is only needed
  at the height of `τ`.
* `TauCeti.UpperHalfPlane.eq_zero_of_sum_pow_mul_eq_zero` and
  `TauCeti.UpperHalfPlane.eq_of_sum_pow_mul_eq_sum_pow_mul`: for `x ≠ 0`, globally vanishing
  expansions have zero coefficients and two expansions of the same function agree.
* `TauCeti.UpperHalfPlane.exists_vadd_sub_mul_sum_pow_mul_eq`: a twisted difference lowers the
  degree bound.
* `TauCeti.UpperHalfPlane.iterate_vadd_sub_mul_eq_zero_iff`: characterizes the functions with
  polynomial expansions of degree less than a given bound.
* `TauCeti.UpperHalfPlane.exists_apply_eq_sum_pow_mul_of_vadd_eq_mulVec`: gives the degree bound
  from a generalized eigenvalue of the translation matrix. The scalar multiple of a unipotent
  matrix and the exponential of a nilpotent matrix are specializations.

## References

* M. Knopp and G. Mason, *Logarithmic vector-valued modular forms*, arXiv:0910.3976v1, §2.2,
  Theorem 2.2 and (7), p. 5, and (13), p. 6.
-/

public section

open UpperHalfPlane Matrix

namespace TauCeti.UpperHalfPlane

variable {x : ℝ} {μ : ℂ} {k : ℕ}

/-- **Pointwise uniqueness of polynomial expansions.** Let `x ≠ 0` and let each `c m` satisfy
`c m (x + τ) = μ c m (τ)` at the height of `τ` for `m < k`. If `∑_{m < k} τ' ^ m c m (τ')`
vanishes at every translate `τ' = n x + τ`, `n : ℕ`, then `c m (τ) = 0` for every `m < k`. -/
theorem apply_eq_zero_of_forall_sum_pow_mul_eq_zero (hx : x ≠ 0) {c : ℕ → ℍ → ℂ}
    {τ : ℍ}
    (hc : ∀ m < k, ∀ τ' : ℍ, τ'.im = τ.im → c m (x +ᵥ τ') = μ * c m τ')
    (h0 : ∀ n : ℕ, ∑ m ∈ Finset.range k,
      ((((n : ℝ) * x) +ᵥ τ : ℍ) : ℂ) ^ m * c m (((n : ℝ) * x) +ᵥ τ) = 0)
    {m : ℕ} (hm : m < k) : c m τ = 0 := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simpa [vadd_vadd] using hc m hm ((-x) +ᵥ τ) (vadd_im _ _)
  -- The values at `τ` are the coefficients of a polynomial vanishing at every `τ + n x`.
  set P : Polynomial ℂ := ∑ j ∈ Finset.range k, Polynomial.C (c j τ) * Polynomial.X ^ j
  have hroot : ∀ n : ℕ, P.IsRoot ((τ : ℂ) + n * x) := by
    intro n
    have hsum : μ ^ n * ∑ j ∈ Finset.range k, ((τ : ℂ) + n * x) ^ j * c j τ = 0 := by
      rw [Finset.mul_sum, ← h0 n]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hstep (t : ℝ) : c j ((t + x) +ᵥ τ) = μ * c j (t +ᵥ τ) := by
        rw [add_comm t x, ← vadd_vadd]
        exact hc j (Finset.mem_range.mp hj) _ (vadd_im _ _)
      have hiter : c j (((n : ℝ) * x) +ᵥ τ) = μ ^ n * c j τ := by
        simpa [nsmul_eq_mul] using
          Function.apply_add_nsmul_eq_pow_mul (u := fun t : ℝ ↦ c j (t +ᵥ τ)) hstep n 0
      rw [hiter, coe_vadd]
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
    (hc : ∀ m < k, ∀ τ, c m (x +ᵥ τ) = μ * c m τ)
    (h0 : ∀ τ : ℍ, ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * c m τ = 0) {m : ℕ} (hm : m < k) :
    c m = 0 :=
  funext fun _ ↦
    apply_eq_zero_of_forall_sum_pow_mul_eq_zero hx (fun j hj τ _ ↦ hc j hj τ) (fun _ ↦ h0 _) hm

/-- **The coefficients of a polynomial expansion are unique.** For `x ≠ 0`, two polynomial
expansions in `τ` of the same function with `μ`-quasi-periodic coefficients have the same
coefficients. -/
theorem eq_of_sum_pow_mul_eq_sum_pow_mul (hx : x ≠ 0) {c d : ℕ → ℍ → ℂ}
    (hc : ∀ m < k, ∀ τ, c m (x +ᵥ τ) = μ * c m τ)
    (hd : ∀ m < k, ∀ τ, d m (x +ᵥ τ) = μ * d m τ)
    (h : ∀ τ : ℍ, ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * c m τ =
      ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * d m τ) {m : ℕ} (hm : m < k) :
    c m = d m := by
  have hcd := eq_zero_of_sum_pow_mul_eq_zero (μ := μ) (c := fun j ↦ c j - d j) hx
    (fun j hj τ ↦ by simp only [Pi.sub_apply, hc j hj, hd j hj, mul_sub])
    (fun τ ↦ by simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h τ, sub_self]) hm
  exact sub_eq_zero.mp hcd

/-- **The twisted difference lowers the degree.** If each `c m` is `μ`-quasi-periodic, the
twisted difference `F (x + τ) - μ F (τ)` of `F (τ) = ∑_{m ≤ k} τ ^ m c m (τ)` is a polynomial
expansion of degree less than `k` with `μ`-quasi-periodic coefficients. -/
theorem exists_vadd_sub_mul_sum_pow_mul_eq {c : ℕ → ℍ → ℂ}
    (hc : ∀ m < k + 1, ∀ τ, c m (x +ᵥ τ) = μ * c m τ) :
    ∃ d : ℕ → ℍ → ℂ, (∀ m τ, d m (x +ᵥ τ) = μ * d m τ) ∧ ∀ τ : ℍ,
      ∑ m ∈ Finset.range (k + 1), ((x +ᵥ τ : ℍ) : ℂ) ^ m * c m (x +ᵥ τ) -
          μ * ∑ m ∈ Finset.range (k + 1), (τ : ℂ) ^ m * c m τ =
        ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * d m τ := by
  refine ⟨fun m τ ↦ μ * ∑ j ∈ Finset.range (k + 1),
    (if m < j then (j.choose m : ℂ) * (x : ℂ) ^ (j - m) else 0) * c j τ, ?_, fun τ ↦ ?_⟩
  · intro m τ
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hc j (Finset.mem_range.mp hj)]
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
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hc j (Finset.mem_range.mp hj)]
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
    choose P hP hstep using fun m : Fin k ↦ Polynomial.exists_comp_X_add_C_sub_eq_X_pow hx' m
    have ha (m : Fin k) (z : ℂ) :
        ∑ j ∈ Finset.range (k + 1), (P m).coeff j * (z + x) ^ j -
          ∑ j ∈ Finset.range (k + 1), (P m).coeff j * z ^ j = z ^ (m : ℕ) := by
      have hlt : (P m).natDegree < k + 1 := (hP m).trans_lt (Nat.succ_lt_succ m.isLt)
      rw [← Polynomial.eval_eq_sum_range' hlt, ← Polynomial.eval_eq_sum_range' hlt]
      simpa [Polynomial.eval_comp] using congrArg (Polynomial.eval z) (hstep m)
    -- A particular solution `F₀` of the twisted difference equation `ΔF₀ = ΔF`.
    let e : ℕ → ℍ → ℂ := fun j τ ↦ μ⁻¹ * ∑ m : Fin k, (P m).coeff j * d m τ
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

/-- **Logarithmic expansions from twisted differences.** If `k` applications of the twisted
difference `G ↦ G (x + ·) - μ G` annihilate `F`, then `F` is a polynomial expansion
`∑_{m < k} τ ^ m c m (τ)` with `μ`-quasi-periodic coefficients. -/
theorem exists_eq_sum_pow_mul_of_iterate_vadd_sub_mul_eq_zero {F : ℍ → ℂ}
    (hF : (fun G : ℍ → ℂ ↦ fun τ ↦ G (x +ᵥ τ) - μ * G τ)^[k] F = 0) :
    ∃ c : ℕ → ℍ → ℂ, (∀ m τ, c m (x +ᵥ τ) = μ * c m τ) ∧
      ∀ τ : ℍ, F τ = ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * c m τ := by
  rcases eq_or_ne x 0 with rfl | hx
  · -- Translation by `0`: either `k = 0` and `F = 0`, or `F = μ F` is its own coefficient.
    have hop : (fun (G : ℍ → ℂ) τ ↦ G ((0 : ℝ) +ᵥ τ) - μ * G τ) =
        ((1 - μ) • · : (ℍ → ℂ) → ℍ → ℂ) := by
      funext G τ
      simp [sub_mul]
    rw [hop, smul_iterate] at hF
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
  · -- Translation acts injectively on functions, so its iterate kills only zero.
    let Δ (G : ℍ → ℂ) (τ : ℍ) := G (x +ᵥ τ) - 0 * G τ
    have hinj : Function.Injective Δ := by
      intro G H h
      funext τ
      simpa [Δ, vadd_vadd] using congrFun h ((-x) +ᵥ τ)
    have hzero : Δ 0 = 0 := by
      funext τ
      simp [Δ]
    have hiter := Function.iterate_fixed hzero k
    have hF' : F = 0 := (hinj.iterate k) (hF.trans hiter.symm)
    exact ⟨0, fun _ _ ↦ by simp, fun τ ↦ by simp [hF']⟩
  exact exists_eq_sum_pow_mul_of_iterate_vadd_sub_mul_eq_zero_of_ne hx hμ hF

/-- **Twisted differences annihilate expansions of bounded degree.** If each `c m` is
`μ`-quasi-periodic, then `k` applications of the twisted difference `G ↦ G (x + ·) - μ G`
annihilate `∑_{m < k} τ ^ m c m (τ)`. -/
theorem iterate_vadd_sub_mul_sum_pow_mul_eq_zero {c : ℕ → ℍ → ℂ}
    (hc : ∀ m < k, ∀ τ, c m (x +ᵥ τ) = μ * c m τ) :
    (fun G : ℍ → ℂ ↦ fun τ ↦ G (x +ᵥ τ) - μ * G τ)^[k]
      (fun τ ↦ ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * c m τ) = 0 := by
  induction k generalizing c with
  | zero =>
    funext _
    simp
  | succ k ih =>
    obtain ⟨d, hd, hdiff⟩ := exists_vadd_sub_mul_sum_pow_mul_eq (k := k) hc
    rw [Function.iterate_succ_apply]
    convert ih (fun j _ ↦ hd j) using 2
    funext τ
    exact hdiff τ

/-- An iterate of the twisted difference annihilates `F` exactly when `F` has a polynomial
expansion of degree less than `k` with `μ`-quasi-periodic coefficients. -/
theorem iterate_vadd_sub_mul_eq_zero_iff {F : ℍ → ℂ} :
    (fun G : ℍ → ℂ ↦ fun τ ↦ G (x +ᵥ τ) - μ * G τ)^[k] F = 0 ↔
      ∃ c : ℕ → ℍ → ℂ, (∀ m < k, ∀ τ, c m (x +ᵥ τ) = μ * c m τ) ∧
        ∀ τ : ℍ, F τ = ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * c m τ := by
  constructor
  · intro hF
    obtain ⟨c, hc, h⟩ := exists_eq_sum_pow_mul_of_iterate_vadd_sub_mul_eq_zero hF
    exact ⟨c, fun m _ ↦ hc m, h⟩
  · rintro ⟨c, hc, h⟩
    rw [funext h]
    exact iterate_vadd_sub_mul_sum_pow_mul_eq_zero hc

/-- If translation by `x` acts on `F` through `T`, the `n`th twisted difference on each
component is the corresponding component of `(T - μ • 1) ^ n *ᵥ F τ`. -/
theorem iterate_vadd_sub_mul_apply_eq_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℂ} {F : ℍ → ι → ℂ} (hF : ∀ τ, F (x +ᵥ τ) = T *ᵥ F τ) (n : ℕ) (i : ι) :
    (fun G : ℍ → ℂ ↦ fun τ ↦ G (x +ᵥ τ) - μ * G τ)^[n] (fun τ ↦ F τ i) =
      fun τ ↦ ((T - μ • 1) ^ n *ᵥ F τ) i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext τ
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    simp only [hF, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- If translation acts on `F` through `T` with `(T - μ • 1) ^ k = 0`, every component has a
polynomial expansion of degree less than `k` with `μ`-quasi-periodic coefficients. -/
theorem exists_apply_eq_sum_pow_mul_of_vadd_eq_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ} (hT : (T - μ • 1) ^ k = 0)
    {F : ℍ → ι → ℂ} (hF : ∀ τ, F (x +ᵥ τ) = T *ᵥ F τ) (i : ι) :
    ∃ c : ℕ → ℍ → ℂ, (∀ m τ, c m (x +ᵥ τ) = μ * c m τ) ∧
      ∀ τ : ℍ, F τ i = ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * c m τ :=
  exists_eq_sum_pow_mul_of_iterate_vadd_sub_mul_eq_zero <| by
    rw [iterate_vadd_sub_mul_apply_eq_mulVec hF k i]
    funext τ
    simp [hT]

/-- If translation acts on `F` through a scalar multiple `μ • U` of a unipotent matrix
with `(U - 1) ^ k = 0`, every component has a polynomial expansion of degree less than `k`
with `μ`-quasi-periodic coefficients. -/
theorem exists_apply_eq_sum_pow_mul_of_vadd_eq_smul_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : (U - 1) ^ k = 0)
    {F : ℍ → ι → ℂ} (hF : ∀ τ, F (x +ᵥ τ) = (μ • U) *ᵥ F τ) (i : ι) :
    ∃ c : ℕ → ℍ → ℂ, (∀ m τ, c m (x +ᵥ τ) = μ * c m τ) ∧
      ∀ τ : ℍ, F τ i = ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * c m τ :=
  exists_apply_eq_sum_pow_mul_of_vadd_eq_mulVec
    (by rw [← smul_sub, smul_pow, hU, smul_zero]) hF i

/-- **Logarithmic expansions under the exponential of a nilpotent matrix.** If
`F (x + τ) = μ exp (N) F (τ)` with `N ^ k = 0`, then each component of `F` is
a polynomial expansion in `τ` of degree less than `k` with `μ`-quasi-periodic coefficients. -/
theorem exists_apply_eq_sum_pow_mul_of_vadd_eq_smul_exp_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι ℂ} (hN : N ^ k = 0)
    {F : ℍ → ι → ℂ} (hF : ∀ τ, F (x +ᵥ τ) = (μ • IsNilpotent.exp N) *ᵥ F τ) (i : ι) :
    ∃ c : ℕ → ℍ → ℂ, (∀ m τ, c m (x +ᵥ τ) = μ * c m τ) ∧
      ∀ τ : ℍ, F τ i = ∑ m ∈ Finset.range k, (τ : ℂ) ^ m * c m τ :=
  exists_apply_eq_sum_pow_mul_of_vadd_eq_smul_mulVec
    (IsNilpotent.pow_exp_sub_one_eq_zero hN) hF i

end TauCeti.UpperHalfPlane
