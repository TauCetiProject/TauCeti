/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.GaussMap.Cylinder
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations

/-!
# Convergents along orbits of the Gauss map

This file compares the orbit of `y = Int.fract v` under the Gauss map `T = TauCeti.gaussMap` with
Mathlib's continued fraction `GenContFract.of v` of a real number `v`, whose convergents are
`pₙ / qₙ` with `pₙ = (GenContFract.of v).nums n` and `qₙ = (GenContFract.of v).dens n`; in
particular `q₀ = 1`. For `v ∈ [0, 1)` the orbit is that of `v` itself.

If the continued fraction of `v` has not terminated at `n`, the orbit satisfies the exact identity
`(y · T y ⋯ Tⁿ y)⁻¹ = qₙ₊₁ + qₙ Tⁿ⁺¹ y`, and for `v ∈ [0, 1)` the matrix of the word of the first
`n + 1` digits is `!![pₙ, pₙ₊₁; qₙ, qₙ₊₁]`.

To include the empty word, there are versions with Mathlib's auxiliary continuants
`(GenContFract.of v).contsAux`. These start at the index `-1` with the pair `(p₋₁, q₋₁) = (1, 0)`,
so that `contsAux (n + 1)` is the pair `(pₙ, qₙ)`.

Since `qₙ ≤ qₙ₊₁`, the identity shows that `log qₙ` differs from `-∑_{j < n} log (T^j y)` by at most
`log 2`. This holds for every real `v`: after termination both sides are constant, because
`Real.log 0 = 0`. Hence `log qₙ / n` has the same limit as the Birkhoff averages of `-log`, which
reduces the growth rate of the denominators of almost every number (Lévy's theorem) to the
pointwise ergodic theorem for the Gauss map.

## Main statements

* `TauCeti.gaussWordMatrix_map_range_gaussDigit`: the columns of the word matrix of the first `n`
  digits of `x ∈ [0, 1)` are the auxiliary continuants of `x` at `n` and `n + 1`.
* `TauCeti.gaussWordMatrix_map_range_succ_gaussDigit`,
  `TauCeti.gaussWordMatrix_eq_of_mem_gaussCylinder`: for a nonempty word of digits of `x`, the rows
  of the word matrix are the numerators and the denominators of two successive convergents.
* `Real.inv_prod_iterate_gaussMap_fract`, `Real.inv_prod_iterate_gaussMap_fract_succ`,
  `Real.inv_prod_iterate_gaussMap_succ`: the orbit product identity.
* `Real.log_dens_add_sum_log_iterate_gaussMap_fract_mem_Icc`,
  `Real.abs_log_dens_add_sum_log_iterate_gaussMap_fract_le`: the sum of `log qₙ` and
  `∑_{j < n} log (T^j y)` lies in `[-log 2, 0]`.
* `Real.tendsto_log_dens_div_iff_tendsto_birkhoffAverage_fract`: `log qₙ / n` tends to `c` if and
  only if the Birkhoff averages of `-log` along the orbit do.

## References

* O. Sarig, *Introduction to the transfer operator method*, HMI/Bonn lecture notes (2020 file),
  Appendix A.2.
* D. Glasscock, C. Merriman, D. Robertson and C. Smyth, *Ergodic Theory with Applications to
  Continued Fractions*, UNCG summer school lecture notes (2020), Lessons 7 and 9.
-/

public section

open Filter Finset GenContFract TauCeti
open GenContFract (of)
open scoped Topology

namespace Real

variable {v : ℝ} {n : ℕ}

/-- The recurrence of the auxiliary continuants of `v` in terms of the digits of `Int.fract v`. -/
private theorem contsAux_add_two (h : ¬(of v).TerminatedAt n) :
    (of v).contsAux (n + 2) =
      ⟨gaussDigit (Int.fract v) n * ((of v).contsAux (n + 1)).a + ((of v).contsAux n).a,
        gaussDigit (Int.fract v) n * ((of v).contsAux (n + 1)).b + ((of v).contsAux n).b⟩ := by
  obtain ⟨gp, hs, hb⟩ :=
    exists_s_b_of_partDen (partDens_get?_eq_some_gaussDigit_fract_of_not_terminatedAt h)
  rw [contsAux_recurrence hs rfl rfl, of_partNum_eq_one (partNum_eq_s_a hs), hb, one_mul, one_mul]

end Real

/-! ### Word matrices and convergents -/

namespace TauCeti

open Real

variable {x : ℝ} {n : ℕ}

/-- **Word matrices and continuants.** If the continued fraction of `x ∈ [0, 1)` has not terminated
before the index `n`, the columns of the matrix of the word of the first `n` digits of `x` are the
auxiliary continuants of `x` at `n` and `n + 1`. For `n = 0` these are the pairs `(1, 0)` and
`(0, 1)`. -/
theorem gaussWordMatrix_map_range_gaussDigit (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (h : ∀ i < n, ¬(of x).TerminatedAt i) :
    gaussWordMatrix ((List.range n).map (gaussDigit x)) =
      !![((of x).contsAux n).a, ((of x).contsAux (n + 1)).a;
        ((of x).contsAux n).b, ((of x).contsAux (n + 1)).b] := by
  induction n with
  | zero => simp [of_h_eq_floor, Int.floor_eq_zero_iff.2 hx, Matrix.one_fin_two]
  | succ n ih =>
    rw [List.range_succ, List.map_append, gaussWordMatrix_append, ih fun i hi => h i (hi.trans
      n.lt_succ_self), contsAux_add_two (h n n.lt_succ_self), Int.fract_eq_self.2 hx]
    simp [mul_comm, add_comm]

/-- **Word matrices and convergents.** If the continued fraction of `x ∈ [0, 1)` has not terminated
at `n`, the rows of the matrix of the word of the first `n + 1` digits of `x` are the numerators
and the denominators of the convergents `n` and `n + 1` of `x`. -/
theorem gaussWordMatrix_map_range_succ_gaussDigit (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (h : ¬(of x).TerminatedAt n) :
    gaussWordMatrix ((List.range (n + 1)).map (gaussDigit x)) =
      !![(of x).nums n, (of x).nums (n + 1); (of x).dens n, (of x).dens (n + 1)] := by
  simpa only [num_eq_conts_a, den_eq_conts_b, nth_cont_eq_succ_nth_contAux] using
    gaussWordMatrix_map_range_gaussDigit hx
      fun i hi => mt (terminated_stable (Nat.lt_succ_iff.1 hi)) h

/-- **Word matrices and convergents on cylinders.** On the cylinder of a nonempty word `w` of
length `n`, the rows of the word matrix of `w` are the numerators and the denominators of the
convergents `n - 1` and `n` of `x`. For the empty word the matrix is the identity, see
`TauCeti.gaussWordMatrix_nil`. -/
theorem gaussWordMatrix_eq_of_mem_gaussCylinder {w : List ℕ} (hw : w ≠ [])
    (hx : x ∈ gaussCylinder w) :
    gaussWordMatrix w =
      !![(of x).nums (w.length - 1), (of x).nums w.length;
        (of x).dens (w.length - 1), (of x).dens w.length] := by
  have hdigits := (mem_gaussCylinder_iff_map_range_gaussDigit.1 hx).2
  obtain ⟨hx01, hirr, -⟩ := mem_gaussCylinder.1 hx
  have hW := gaussWordMatrix_map_range_succ_gaussDigit (Set.Ioo_subset_Ico_self hx01)
    (hirr.not_of_terminatedAt (w.length - 1))
  rwa [Nat.sub_add_cancel (List.length_pos_iff.2 hw), hdigits] at hW

end TauCeti

/-! ### The orbit product identity -/

namespace Real

variable {v x : ℝ} {n : ℕ}

/-- **Orbit product identity**, including the empty product. If the continued fraction of `v` has
not terminated before the index `n`, then `(∏_{j < n} T^j y)⁻¹ = qₙ + qₙ₋₁ T^n y` for
`y = Int.fract v`, where `T` is the Gauss map, `qₙ` is the denominator `n` of the continued
fraction of `v`, and `qₙ₋₁` is the denominator of its auxiliary continuant `n`, which is `0` for
`n = 0`. -/
theorem inv_prod_iterate_gaussMap_fract (h : ∀ i < n, ¬(of v).TerminatedAt i) :
    (∏ j ∈ range n, (gaussMap^[j]) (Int.fract v))⁻¹ =
      (of v).dens n + ((of v).contsAux n).b * (gaussMap^[n]) (Int.fract v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := h n n.lt_succ_self
    have h0 : (gaussMap^[n]) (Int.fract v) ≠ 0 :=
      mt (terminatedAt_iff_iterate_gaussMap_fract_eq_zero v n).2 hn
    have hnext : (gaussMap^[n + 1]) (Int.fract v) =
        ((gaussMap^[n]) (Int.fract v))⁻¹ - gaussDigit (Int.fract v) n :=
      eq_sub_of_add_eq' (inv_iterate_gaussMap_eq_gaussDigit_add (Int.fract_nonneg v) n).symm
    rw [prod_range_succ, mul_inv, ih fun i hi => h i (hi.trans n.lt_succ_self), hnext]
    simp only [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, contsAux_add_two hn]
    field_simp
    ring

/-- **Orbit product identity**, for a nonempty product: if the continued fraction of `v` has not
terminated at `n`, then `(∏_{j ≤ n} T^j y)⁻¹ = qₙ₊₁ + qₙ T^{n+1} y` for `y = Int.fract v`, where `T`
is the Gauss map and `qₙ` is the denominator `n` of the continued fraction of `v`. -/
theorem inv_prod_iterate_gaussMap_fract_succ (h : ¬(of v).TerminatedAt n) :
    (∏ j ∈ range (n + 1), (gaussMap^[j]) (Int.fract v))⁻¹ =
      (of v).dens (n + 1) + (of v).dens n * (gaussMap^[n + 1]) (Int.fract v) := by
  rw [inv_prod_iterate_gaussMap_fract fun i hi => mt (terminated_stable (Nat.lt_succ_iff.1 hi)) h,
    den_eq_conts_b (n := n), nth_cont_eq_succ_nth_contAux]

/-- **Orbit product identity** for `x ∈ [0, 1)`: if the continued fraction of `x` has not
terminated at `n`, then `(∏_{j ≤ n} T^j x)⁻¹ = qₙ₊₁ + qₙ T^{n+1} x`, where `T` is the Gauss map and
`qₙ` is the denominator `n` of the continued fraction of `x`. -/
theorem inv_prod_iterate_gaussMap_succ (hx : x ∈ Set.Ico (0 : ℝ) 1) (h : ¬(of x).TerminatedAt n) :
    (∏ j ∈ range (n + 1), (gaussMap^[j]) x)⁻¹ =
      (of x).dens (n + 1) + (of x).dens n * (gaussMap^[n + 1]) x := by
  simpa only [Int.fract_eq_self.2 hx] using inv_prod_iterate_gaussMap_fract_succ h

/-! ### Logarithms of the denominators -/

/-- **Denominators and orbit logarithms.** For every real `v`, the sum of `log qₙ` and
`∑_{j < n} log (T^j (Int.fract v))` lies in `[-log 2, 0]`, where `T` is the Gauss map and `qₙ` is
the denominator `n` of the continued fraction of `v`. This includes rational `v`: once the orbit has
reached `0`, both terms are constant in `n`. -/
theorem log_dens_add_sum_log_iterate_gaussMap_fract_mem_Icc (v : ℝ) (n : ℕ) :
    log ((of v).dens n) + ∑ j ∈ range n, log ((gaussMap^[j]) (Int.fract v)) ∈
      Set.Icc (-log 2) 0 := by
  induction n with
  | zero => simp [log_nonneg one_le_two]
  | succ n ih =>
    by_cases h : (of v).TerminatedAt n
    · rwa [sum_range_succ, (terminatedAt_iff_iterate_gaussMap_fract_eq_zero v n).1 h, log_zero,
        add_zero, dens_stable_of_terminated n.le_succ h]
    · have hq : 0 < (of v).dens (n + 1) := by
        rw [← den_convergent]
        exact Nat.cast_pos.2 (v.convergent (n + 1)).pos
      have hr0 : 0 ≤ (of v).dens n := zero_le_of_den
      have hrq : (of v).dens n ≤ (of v).dens (n + 1) := of_den_mono
      obtain ⟨ht0, ht1⟩ :=
        iterate_gaussMap_mem_Ico ⟨Int.fract_nonneg v, Int.fract_lt_one v⟩ (n + 1)
      have hne (j : ℕ) (hj : j ∈ range (n + 1)) : (gaussMap^[j]) (Int.fract v) ≠ 0 :=
        mt (terminatedAt_iff_iterate_gaussMap_fract_eq_zero v j).2
          (mt (terminated_stable (Nat.lt_succ_iff.1 (mem_range.1 hj))) h)
      -- The product identity traps the inverse of the orbit product between `qₙ₊₁` and `2 qₙ₊₁`.
      have hP := inv_prod_iterate_gaussMap_fract_succ h
      have hle : (of v).dens (n + 1) ≤
          (∏ j ∈ range (n + 1), (gaussMap^[j]) (Int.fract v))⁻¹ := by
        rw [hP]
        exact le_add_of_nonneg_right (mul_nonneg hr0 ht0)
      have hge : (∏ j ∈ range (n + 1), (gaussMap^[j]) (Int.fract v))⁻¹ ≤
          2 * (of v).dens (n + 1) := by
        rw [hP]
        nlinarith
      have h1 := log_le_log hq hle
      have h2 := log_le_log (hq.trans_le hle) hge
      rw [log_mul two_ne_zero hq.ne'] at h2
      rw [log_inv, log_prod hne] at h1 h2
      exact ⟨by linarith, by linarith⟩

/-- **Denominators and orbit logarithms**, absolute value form: for every real `v`, `log qₙ`
differs from `-∑_{j < n} log (T^j (Int.fract v))` by at most `log 2`, where `T` is the Gauss map and
`qₙ` is the denominator `n` of the continued fraction of `v`. -/
theorem abs_log_dens_add_sum_log_iterate_gaussMap_fract_le (v : ℝ) (n : ℕ) :
    |log ((of v).dens n) + ∑ j ∈ range n, log ((gaussMap^[j]) (Int.fract v))| ≤ log 2 := by
  obtain ⟨h1, h2⟩ := log_dens_add_sum_log_iterate_gaussMap_fract_mem_Icc v n
  exact abs_le.2 ⟨h1, h2.trans (log_nonneg one_le_two)⟩

/-- For every real `v`, the averages `log qₙ / n` of the denominators of the continued fraction of
`v` tend to `c` if and only if the Birkhoff averages of `-log` along the orbit of `Int.fract v`
under the Gauss map tend to `c`. -/
theorem tendsto_log_dens_div_iff_tendsto_birkhoffAverage_fract (v c : ℝ) :
    Tendsto (fun n : ℕ => log ((of v).dens n) / n) atTop (𝓝 c) ↔
      Tendsto (fun n : ℕ => birkhoffAverage ℝ gaussMap (fun y => -log y) n (Int.fract v)) atTop
        (𝓝 c) := by
  refine tendsto_iff_of_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (log 2)))
  have heq : log ((of v).dens n) / n -
        birkhoffAverage ℝ gaussMap (fun y => -log y) n (Int.fract v) =
      (log ((of v).dens n) + ∑ j ∈ range n, log ((gaussMap^[j]) (Int.fract v))) / n := by
    rw [birkhoffAverage, birkhoffSum, sum_neg_distrib, smul_eq_mul]
    ring
  rw [dist_eq, heq, abs_div, Nat.abs_cast]
  gcongr
  exact abs_log_dens_add_sum_log_iterate_gaussMap_fract_le v n

end Real

/-! ### Examples -/

namespace TauCeti

/-- On the cylinder of `[1, 2]`, the convergent `2` is `2 / 3`. -/
example {x : ℝ} (hx : x ∈ gaussCylinder [1, 2]) : (of x).nums 2 = 2 ∧ (of x).dens 2 = 3 := by
  have h := gaussWordMatrix_eq_of_mem_gaussCylinder (by simp) hx
  rw [gaussWordMatrix_cons_eq, gaussWordMatrix_cons_eq] at h
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  norm_num at h01 h11
  exact ⟨h01.symm, h11.symm⟩

/-- The denominators are indexed from `q₀ = 1`: if the first digit of `x` is `2`, then `q₁ = 2`. -/
example {x : ℝ} (hx : x ∈ gaussCylinder [2]) : (of x).dens 0 = 1 ∧ (of x).dens 1 = 2 := by
  have h := gaussWordMatrix_eq_of_mem_gaussCylinder (by simp) hx
  rw [gaussWordMatrix_cons_eq] at h
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  norm_num at h10 h11
  exact ⟨by simp, h11.symm⟩

end TauCeti
