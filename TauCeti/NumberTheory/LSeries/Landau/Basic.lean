/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.Positivity
public import Mathlib.NumberTheory.LSeries.Deriv
public import TauCeti.NumberTheory.LSeries.Convergence
public import TauCeti.NumberTheory.LSeries.EntireExtension
import TauCeti.Analysis.Complex.Basic
import TauCeti.NumberTheory.LSeries.Deriv
import TauCeti.NumberTheory.LSeries.Positivity

/-!
# Landau's theorem on Dirichlet series with nonnegative coefficients

A Dirichlet series whose coefficients are nonnegative real numbers is singular at the real point
of its abscissa of absolute convergence. Writing `σ` for that abscissa, no function analytic on a
disc around `σ` can agree with `LSeries a` immediately to the right of `σ`: the series would then
already converge to the left of `σ`.

The obstruction is recorded by `TauCeti.LSeries.HasAnalyticExtensionAt a σ`, the existence of such
a disc and such a function; `TauCeti.LSeries.hasAnalyticExtensionAt_of_abscissaOfAbsConv_lt` shows
the predicate is not vacuous, since strictly inside the half-plane of convergence the L-series is
its own analytic continuation.

## Main results

* `TauCeti.LSeries.landau`: **Landau's theorem**. If `0 ≤ a` and
  `LSeries.abscissaOfAbsConv a = (σ : EReal)`, then `¬ HasAnalyticExtensionAt a σ`. The equality
  hypothesis is what makes `σ` the *actual* boundary and records its finiteness; convergence
  throughout `Re s > σ` alone would not suffice.
* `TauCeti.LSeries.landau_of_abscissaOfConv`: the same conclusion from the equality
  `LSeries.abscissaOfConv a = (σ : EReal)`, which for nonnegative coefficients is the same
  hypothesis.
* `TauCeti.LSeries.meromorphicOrderAt_lt_zero_of_eq_LSeries`: a meromorphic continuation at the
  actual abscissa has negative order there, so the singularity is a pole rather than removable.
* `TauCeti.LSeries.abscissaOfAbsConv_le_of_differentiableOn`: the half-plane form. A nonnegative
  Dirichlet series with finite abscissa converges as far to the left as it continues analytically.
* `TauCeti.LSeries.abscissaOfAbsConv_le_of_differentiableOn_exp`: the half-plane form when it is
  the exponential of the Dirichlet series that continues, as for Euler products.
* `TauCeti.LSeries.abscissaOfAbsConv_eq_bot_of_hasEntireExtension`: the same conclusion phrased
  through the repository's `LSeries.HasEntireExtension` predicate, which is what a nonvanishing
  argument applies once a positive combination of L-series has been shown entire.

## Implementation notes

Mathlib formalizes only the abscissa of absolute convergence: `LSeriesSummable` is equivalent to
absolute summability of the Dirichlet terms because `summable_norm_iff` holds in `ℂ`. The
classical abscissa of ordinary convergence is `TauCeti.LSeries.abscissaOfConv`, and for the
nonnegative coefficients considered here the two are equal
(`TauCeti.LSeries.abscissaOfConv_eq_abscissaOfAbsConv_of_nonneg`), so it does not matter which of
them the hypothesis names.

The proof follows the classical argument. Suppose `F` is analytic on a disc around `σ` and agrees
with `LSeries a` to its right. Patching `F` with `LSeries a` produces a function `G` analytic on a
disc of radius slightly larger than `1` around `σ + 1`, and the Taylor coefficients of `G` at
`σ + 1` are, up to sign, the numbers `∑ a n (log n) ^ k / n ^ (σ + 1) ≥ 0`
(`LSeries.iteratedDeriv_alternating`). Evaluating the Taylor series at a real point `x < σ` of
that disc and exchanging the two nonnegative summations exhibits `∑ a n / n ^ x` as a convergent
series, contradicting `abscissaOfAbsConv a = σ`.

## References

* [G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*][tenenbaum1995],
  Chapter II.1, Theorem 10.
-/

public section

namespace TauCeti.LSeries

open Complex Filter Metric Set
open scoped ComplexOrder Topology

variable {a : ℕ → ℂ}

private lemma logPowMul_eq_alternating {s : ℂ}
    (hs : LSeries.abscissaOfAbsConv a < s.re) (k : ℕ) :
    LSeries (LSeries.logMul^[k] a) s = (-1 : ℂ) ^ k * iteratedDeriv k (LSeries a) s := by
  rw [LSeries_iteratedDeriv k hs, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_mul]

private lemma logPowMul_nonneg (ha : 0 ≤ a) {x : ℝ}
    (hx : LSeries.abscissaOfAbsConv a < x) (k : ℕ) :
    0 ≤ LSeries (LSeries.logMul^[k] a) (x : ℂ) :=
  (logPowMul_eq_alternating (s := (x : ℂ)) (by simpa using hx) k).symm ▸
    LSeries.iteratedDeriv_alternating ha hx k

/-- At a real point `x` in the half-plane of absolute convergence, the real series obtained by
taking real parts of the terms of `logPowMul` converges to the real part of its L-series. -/
lemma hasSum_logPowMul_re_term {x : ℝ}
    (hx : LSeries.abscissaOfAbsConv a < x) (k : ℕ) :
    HasSum (fun n : ℕ ↦ Real.log n ^ k * (LSeries.term a (x : ℂ) n).re)
      (LSeries (LSeries.logMul^[k] a) (x : ℂ)).re := by
  have hsum : LSeriesSummable (LSeries.logMul^[k] a) (x : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by
      simpa [LSeries.abscissaOfAbsConv_logPowMul] using hx)
  have h : HasSum (LSeries.term (LSeries.logMul^[k] a) (x : ℂ))
      (LSeries (LSeries.logMul^[k] a) (x : ℂ)) := hsum.hasSum
  refine (Complex.hasSum_re h).congr_fun fun n ↦ ?_
  rw [LSeries.term_logMul_iterate, ← Complex.natCast_log, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]

private lemma re_term_nonneg (ha : 0 ≤ a) (x : ℝ) (n : ℕ) :
    0 ≤ (LSeries.term a (x : ℂ) n).re := by
  simpa using (Complex.le_def.mp (LSeries.term_nonneg (ha n) x)).1

private lemma term_eq_ofReal_re (ha : 0 ≤ a) (x : ℝ) (n : ℕ) :
    LSeries.term a (x : ℂ) n = ((LSeries.term a (x : ℂ) n).re : ℂ) :=
  Complex.eq_re_of_ofReal_le (by
    rw [Complex.ofReal_zero]
    exact LSeries.term_nonneg (ha n) x)

/-- `HasAnalyticExtensionAt a σ` says that the L-series of `a` continues analytically across the
real point `σ`: some function differentiable on a disc around `σ` agrees with `LSeries a` on the
part of that disc lying in the half-plane `Re s > σ`. -/
def HasAnalyticExtensionAt (a : ℕ → ℂ) (σ : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball (σ : ℂ) r) ∧
    ∀ s ∈ ball (σ : ℂ) r, σ < s.re → F s = LSeries a s

/-- Above the abscissa of absolute convergence the L-series continues across every real point:
it is already analytic there. -/
lemma hasAnalyticExtensionAt_of_abscissaOfAbsConv_lt {σ : ℝ}
    (h : LSeries.abscissaOfAbsConv a < σ) : HasAnalyticExtensionAt a σ := by
  obtain ⟨σ', h₁, h₂⟩ := EReal.exists_between_coe_real h
  have h₂' : σ' < σ := mod_cast h₂
  refine ⟨σ - σ', by linarith, LSeries a, ?_, fun _ _ _ ↦ rfl⟩
  refine (LSeries_differentiableOn a).mono fun s hs ↦ ?_
  have hσ' : σ' < s.re := Complex.ball_subset_setOfPred_lt_re (by simp) hs
  exact Set.mem_ofPred.mpr (h₁.trans_le (by exact_mod_cast hσ'.le))

private lemma exists_differentiableOn_patch {σ : ℝ}
    (habs : LSeries.abscissaOfAbsConv a = (σ : EReal)) (h : HasAnalyticExtensionAt a σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball (((σ + 1 : ℝ) : ℂ)) (1 + δ)) ∧
        Set.EqOn G (LSeries a) {s : ℂ | σ < s.re} := by
  obtain ⟨r, hr, F, hF, hFeq⟩ := h
  set δ : ℝ := min (r ^ 2 / 4) 1
  have hδpos : 0 < δ := lt_min (by positivity) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδr : 3 * δ < r ^ 2 := by
    have h4 : δ ≤ r ^ 2 / 4 := min_le_left _ _
    nlinarith
  have hUopen : IsOpen {s : ℂ | σ < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have habs_lt : ∀ {s : ℂ}, σ < s.re → LSeries.abscissaOfAbsConv a < s.re := by
    intro s hs
    rw [habs]
    exact_mod_cast hs
  set G : ℂ → ℂ := fun s ↦ if σ < s.re then LSeries a s else F s with hGdef
  have hGU : Set.EqOn G (LSeries a) {s : ℂ | σ < s.re} := fun s hs ↦
    ite_eq_left (Set.mem_ofPred.mp hs)
  have hGF : Set.EqOn G F (ball ((σ : ℝ) : ℂ) r) := by
    intro s hs
    by_cases hsσ : σ < s.re
    · simpa [hGdef, hsσ] using (hFeq s hs hsσ).symm
    · simp [hGdef, hsσ]
  have hsub : ∀ s ∈ ball (((σ + 1 : ℝ) : ℂ)) (1 + δ),
      σ < s.re ∨ s ∈ ball ((σ : ℝ) : ℂ) r := by
    intro s hs
    by_cases hsσ : σ < s.re
    · exact Or.inl hsσ
    replace hsσ := not_lt.mp hsσ
    refine Or.inr ?_
    rw [mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' hr]
    rw [mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' (by linarith)] at hs
    simp only [Complex.ofReal_re, Complex.ofReal_im] at hs ⊢
    nlinarith [sq_nonneg (s.im - 0), sq_nonneg (s.re - σ)]
  refine ⟨δ, hδpos, G, fun s hs ↦ ?_, hGU⟩
  rcases hsub s hs with hsU | hsF
  · have hev : G =ᶠ[nhds s] LSeries a := Filter.eventuallyEq_of_mem
      (hUopen.mem_nhds (Set.mem_ofPred.mpr hsU)) hGU
    exact (hev.differentiableAt_iff.mpr
      (LSeries_hasDerivAt (habs_lt hsU)).differentiableAt).differentiableWithinAt
  · have hev : G =ᶠ[nhds s] F :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hsF) hGF
    exact (hev.differentiableAt_iff.mpr
      (hF.differentiableAt (isOpen_ball.mem_nhds hsF))).differentiableWithinAt

private lemma taylorSeries_term_eq (ha : 0 ≤ a) {σ c x y : ℝ} {G : ℂ → ℂ}
    (hGU : Set.EqOn G (LSeries a) {s : ℂ | σ < s.re}) (hc : σ < c)
    (hxc : x - c = -y) (habsc : LSeries.abscissaOfAbsConv a < c) (k : ℕ) :
    (Nat.factorial k : ℂ)⁻¹ • (((x : ℝ) : ℂ) - ((c : ℝ) : ℂ)) ^ k •
        iteratedDeriv k G ((c : ℝ) : ℂ) =
      ((y ^ k / Nat.factorial k *
        (LSeries (LSeries.logMul^[k] a) ((c : ℝ) : ℂ)).re : ℝ) : ℂ) := by
  have hUopen : IsOpen {s : ℂ | σ < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hcU : ((c : ℝ) : ℂ) ∈ {s : ℂ | σ < s.re} :=
    Set.mem_ofPred.mpr (by simpa using hc)
  have hd : iteratedDeriv k G ((c : ℝ) : ℂ) =
      iteratedDeriv k (LSeries a) ((c : ℝ) : ℂ) :=
    hGU.iteratedDeriv_of_isOpen hUopen k hcU
  have hTk : LSeries (LSeries.logMul^[k] a) ((c : ℝ) : ℂ) =
      (((LSeries (LSeries.logMul^[k] a) ((c : ℝ) : ℂ)).re : ℝ) : ℂ) :=
    Complex.eq_re_of_ofReal_le (by
      rw [Complex.ofReal_zero]
      exact logPowMul_nonneg ha habsc k)
  have hzc : ((x : ℝ) : ℂ) - ((c : ℝ) : ℂ) = -((y : ℝ) : ℂ) := by
    exact_mod_cast hxc
  have e1 : (-((y : ℝ) : ℂ)) ^ k * iteratedDeriv k (LSeries a) ((c : ℝ) : ℂ) =
      ((y : ℝ) : ℂ) ^ k * ((-1 : ℂ) ^ k *
        iteratedDeriv k (LSeries a) ((c : ℝ) : ℂ)) := by
    rw [neg_pow]
    ring
  rw [hd, hzc, smul_eq_mul, smul_eq_mul, e1,
    ← logPowMul_eq_alternating (by simpa using habsc) k]
  nth_rewrite 1 [hTk]
  push_cast
  ring

private lemma hasSum_pow_mul_re_term (a : ℕ → ℂ) (c y : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ y ^ k / Nat.factorial k *
      (Real.log n ^ k * (LSeries.term a ((c : ℝ) : ℂ) n).re))
      ((LSeries.term a (((c - y : ℝ) : ℂ)) n).re) := by
  have h1 : HasSum (fun k : ℕ ↦ (y * Real.log n) ^ k / Nat.factorial k)
      (Real.exp (y * Real.log n)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h2 := h1.mul_right ((LSeries.term a ((c : ℝ) : ℂ) n).re)
  have heq : Real.exp (y * Real.log n) * (LSeries.term a ((c : ℝ) : ℂ) n).re =
      (LSeries.term a (((c - y : ℝ) : ℂ)) n).re := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn0 : (0 : ℝ) < n := by positivity
      have hyexp : Real.exp (y * Real.log n) = (n : ℝ) ^ y := by
        rw [Real.rpow_def_of_pos hn0, mul_comm]
      have hc : (n : ℝ) ^ c = (n : ℝ) ^ (c - y) * (n : ℝ) ^ y := by
        rw [← Real.rpow_add hn0]
        ring_nf
      rw [re_term_of_ne_zero a c hn, re_term_of_ne_zero a (c - y) hn, hyexp, hc]
      field_simp
  rw [← heq]
  refine h2.congr_fun fun k ↦ ?_
  rw [mul_pow]
  ring

private lemma summable_re_term_of_summable_logPow (ha : 0 ≤ a) {c x y : ℝ}
    (hx : x = c - y) (hy : 0 ≤ y) (habsc : LSeries.abscissaOfAbsConv a < c)
    (hsummable : Summable (fun k : ℕ ↦ y ^ k / Nat.factorial k *
      (LSeries (LSeries.logMul^[k] a) ((c : ℝ) : ℂ)).re)) :
    Summable (fun n : ℕ ↦ (LSeries.term a ((x : ℝ) : ℂ) n).re) := by
  have hexp : ∀ n : ℕ, HasSum (fun k : ℕ ↦ y ^ k / Nat.factorial k *
      (Real.log n ^ k * (LSeries.term a ((c : ℝ) : ℂ) n).re))
      ((LSeries.term a ((x : ℝ) : ℂ) n).re) := by
    intro n
    simpa only [hx] using hasSum_pow_mul_re_term a c y n
  refine summable_of_sum_le (c := ∑' k : ℕ, y ^ k / Nat.factorial k *
    (LSeries (LSeries.logMul^[k] a) ((c : ℝ) : ℂ)).re)
    (fun n ↦ re_term_nonneg ha x n) fun s ↦ ?_
  refine hasSum_le (fun k ↦ ?_) (hasSum_sum fun n _ ↦ hexp n) hsummable.hasSum
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg (pow_nonneg hy k) (Nat.cast_nonneg _))
  exact sum_le_hasSum s
    (fun n _ ↦ mul_nonneg (pow_nonneg (Real.log_natCast_nonneg n) k)
      (re_term_nonneg ha c n))
    (hasSum_logPowMul_re_term habsc k)

/-- **Landau's theorem.** If `a` has nonnegative values and its abscissa of absolute convergence
is the real number `σ`, then `LSeries a` has no analytic continuation across `σ`. -/
theorem landau (ha : 0 ≤ a) {σ : ℝ} (habs : LSeries.abscissaOfAbsConv a = (σ : EReal)) :
    ¬ HasAnalyticExtensionAt a σ := by
  intro h
  obtain ⟨δ, hδpos, G, hGdiffOn', hGU⟩ := exists_differentiableOn_patch habs h
  set c : ℝ := σ + 1 with hcdef
  set y : ℝ := 1 + δ / 2 with hydef
  set x : ℝ := c - y with hxdef
  have hy0 : 0 < y := by rw [hydef]; linarith
  have hxσ : x < σ := by rw [hxdef, hydef, hcdef]; linarith
  have habsc : LSeries.abscissaOfAbsConv a < c := by
    rw [habs]
    exact_mod_cast (by rw [hcdef]; linarith : σ < c)
  have hxc : x - c = -y := by rw [hxdef]; ring
  have hxball : ((x : ℝ) : ℂ) ∈ ball ((c : ℝ) : ℂ) (1 + δ) := by
    rw [mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq, hxc, abs_neg,
      abs_of_pos hy0, hydef]
    linarith
  have hGdiffOn : DifferentiableOn ℂ G (ball ((c : ℝ) : ℂ) (1 + δ)) := by
    simpa only [hcdef] using hGdiffOn'
  have htaylor := Complex.hasSum_taylorSeries_on_ball hGdiffOn hxball
  have hterm : ∀ k : ℕ, (Nat.factorial k : ℂ)⁻¹ • (((x : ℝ) : ℂ) - ((c : ℝ) : ℂ)) ^ k •
      iteratedDeriv k G ((c : ℝ) : ℂ)
      = ((y ^ k / Nat.factorial k *
          (LSeries (LSeries.logMul^[k] a) ((c : ℝ) : ℂ)).re : ℝ) : ℂ) := by
    exact fun k ↦ taylorSeries_term_eq ha hGU (by rw [hcdef]; linarith) hxc habsc k
  have hsummable_k : Summable (fun k : ℕ ↦ y ^ k / Nat.factorial k *
      (LSeries (LSeries.logMul^[k] a) ((c : ℝ) : ℂ)).re) :=
    Complex.summable_ofReal.mp (htaylor.congr_fun fun k ↦ (hterm k).symm).summable
  have hsum_x : Summable (fun n : ℕ ↦ (LSeries.term a ((x : ℝ) : ℂ) n).re) := by
    exact summable_re_term_of_summable_logPow ha hxdef hy0.le habsc hsummable_k
  have hLS : LSeriesSummable a ((x : ℝ) : ℂ) :=
    (Complex.summable_ofReal.mpr hsum_x).congr fun n ↦
      (term_eq_ofReal_re ha x n).symm
  have hle := hLS.abscissaOfAbsConv_le
  rw [habs, Complex.ofReal_re] at hle
  have hσx : σ ≤ x := mod_cast hle
  linarith

/-- **Landau's theorem at the abscissa of ordinary convergence.**  A Dirichlet series whose
coefficients away from the ignored index zero are nonnegative has a single abscissa of convergence,
so the singularity may equally be located by the ordinary one. -/
theorem landau_of_abscissaOfConv (ha : ∀ n, n ≠ 0 → 0 ≤ a n) {σ : ℝ}
    (hconv : abscissaOfConv a = (σ : EReal)) : ¬ HasAnalyticExtensionAt a σ := by
  let a' : ℕ → ℂ := fun n ↦ if n = 0 then 0 else a n
  have ha' : 0 ≤ a' := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [a']
    · simpa [a', hn] using ha n hn
  have haa' : ∀ {n}, n ≠ 0 → a n = a' n := fun {n} hn ↦ by simp [a', hn]
  have habs : _root_.LSeries.abscissaOfAbsConv a = (σ : EReal) :=
    (abscissaOfConv_eq_abscissaOfAbsConv_of_nonneg ha).symm.trans hconv
  have habs' : _root_.LSeries.abscissaOfAbsConv a' = (σ : EReal) :=
    (_root_.LSeries.abscissaOfAbsConv_congr fun hn ↦ (haa' hn).symm).trans habs
  intro h
  apply landau ha' habs'
  obtain ⟨r, hr, F, hF, hFeq⟩ := h
  exact ⟨r, hr, F, hF, fun s hs hσ ↦ (hFeq s hs hσ).trans (LSeries_congr haa' s)⟩

/-- **Meromorphic form of Landau's theorem.** Let `F` be a meromorphic continuation of a
Dirichlet series with nonnegative coefficients to a neighborhood of its finite, actual abscissa
of absolute convergence. Then the meromorphic order of `F` at that abscissa is negative. In
particular, the singularity forced by `landau` is a pole, not a removable singularity.

Meromorphicity and meromorphic order depend only on the punctured germ, so no convention is
imposed on the value of `F` at the centre. -/
theorem meromorphicOrderAt_lt_zero_of_eq_LSeries (ha : 0 ≤ a) {σ r : ℝ}
    (habs : LSeries.abscissaOfAbsConv a = (σ : EReal)) (hr : 0 < r) {F : ℂ → ℂ}
    (hF : MeromorphicAt F (σ : ℂ))
    (hFeq : ∀ s ∈ ball (σ : ℂ) r, σ < s.re → F s = LSeries a s) :
    meromorphicOrderAt F (σ : ℂ) < 0 := by
  by_contra hnot
  let F' := toMeromorphicNFAt F (σ : ℂ)
  have hF'analytic : AnalyticAt ℂ F' (σ : ℂ) :=
    hF.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.1 (not_lt.mp hnot)
  obtain ⟨r', hr', hF'analyticOn⟩ := hF'analytic.exists_ball_analyticOnNhd
  apply landau ha habs
  refine ⟨min r r', lt_min hr hr', F', ?_, ?_⟩
  · intro s hs
    exact (hF'analyticOn s (ball_subset_ball (min_le_right r r') hs)).differentiableAt
      |>.differentiableWithinAt
  · intro s hs hσs
    have hsne : s ≠ (σ : ℂ) := fun h ↦ by simp [h] at hσs
    exact (hF.eqOn_compl_singleton_toMeromorphicNFAt (by simpa using hsne)).symm.trans
      (hFeq s (ball_subset_ball (min_le_left r r') hs) hσs)

/-- A finite abscissa of absolute convergence above a real number `σ₁` is a real number `σ > σ₁`. -/
private lemma exists_lt_abscissaOfAbsConv_eq_coe (hfin : LSeries.abscissaOfAbsConv a ≠ ⊤) {σ₁ : ℝ}
    (hlt : (σ₁ : EReal) < LSeries.abscissaOfAbsConv a) :
    ∃ σ : ℝ, σ₁ < σ ∧ LSeries.abscissaOfAbsConv a = σ := by
  have habs := (EReal.coe_toReal hfin (ne_bot_of_gt hlt)).symm
  exact ⟨_, by rw [habs] at hlt; exact_mod_cast hlt, habs⟩

/-- **Landau's theorem, half-plane form.** A Dirichlet series with nonnegative coefficients and
finite abscissa of absolute convergence converges as far to the left as it continues
analytically: if some function differentiable on `Re s > σ₁` agrees with `LSeries a` on the
part of the absolute-convergence half-plane where it is differentiable, then that abscissa is at
most `σ₁`.

This is the form consumed by nonvanishing arguments, where `F` is a quotient of L-functions known
to be analytic on a half-plane, or on the complement of a pole that a positive combination has
already cancelled. -/
theorem abscissaOfAbsConv_le_of_differentiableOn (ha : 0 ≤ a)
    (hfin : LSeries.abscissaOfAbsConv a ≠ ⊤) {σ₁ : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {s : ℂ | σ₁ < s.re})
    (hFeq : ∀ s : ℂ, σ₁ < s.re → LSeries.abscissaOfAbsConv a < s.re → F s = LSeries a s) :
    LSeries.abscissaOfAbsConv a ≤ σ₁ := by
  by_contra hcon
  obtain ⟨σ, hσ₁σ, habs⟩ := exists_lt_abscissaOfAbsConv_eq_coe hfin (not_le.mp hcon)
  refine landau ha habs ⟨σ - σ₁, by linarith, F, ?_, ?_⟩
  · exact hF.mono fun s hs ↦ Complex.ball_subset_setOfPred_lt_re (by simp) hs
  · intro s _ hs
    refine hFeq s (hσ₁σ.trans hs) ?_
    rw [habs]
    exact_mod_cast hs

/-- If a function holomorphic on `Re s > σ` is `exp (LSeries a s)` for large `Re s`, and
`LSeries a` converges absolutely on `Re s > σ`, then it is `exp (LSeries a s)` on `Re s > σ`. -/
theorem eqOn_exp_LSeries {σ x : ℝ} (habs : LSeries.abscissaOfAbsConv a ≤ σ) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {s : ℂ | σ < s.re})
    (hFeq : ∀ s : ℂ, x < s.re → F s = exp (LSeries a s)) :
    EqOn F (fun s ↦ exp (LSeries a s)) {s : ℂ | σ < s.re} := by
  have hopen (c : ℝ) : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const continuous_re
  have hL : DifferentiableOn ℂ (fun s ↦ exp (LSeries a s)) {s : ℂ | σ < s.re} :=
    ((LSeries_differentiableOn a).mono fun s hs ↦
      habs.trans_lt (EReal.coe_lt_coe_iff.2 hs)).cexp
  have hmem : ((max σ x + 1 : ℝ) : ℂ) ∈ {s : ℂ | σ < s.re} ∩ {s : ℂ | x < s.re} := by
    constructor <;> simp only [mem_ofPred_eq, ofReal_re] <;>
      linarith [le_max_left σ x, le_max_right σ x]
  exact (hF.analyticOnNhd (hopen σ)).eqOn_of_preconnected_of_eventuallyEq
    (hL.analyticOnNhd (hopen σ)) (convex_halfSpace_re_gt σ).isPreconnected hmem.1
    (Filter.eventually_of_mem ((hopen x).mem_nhds hmem.2) hFeq)

/-- **Landau's theorem for the exponential of a Dirichlet series.** Let `LSeries a` have
nonnegative coefficients and finite abscissa of absolute convergence. If `exp (LSeries a)`
continues holomorphically from some half-plane to `Re s > σ₁`, then `LSeries a` converges
absolutely on `Re s > σ₁`.

The continuation is not assumed to be free of zeros, so a holomorphic continuation of `LSeries a`
itself is part of the conclusion. This is the form for Euler products: `exp (LSeries a)` is the
product and `LSeries a` its logarithm. -/
theorem abscissaOfAbsConv_le_of_differentiableOn_exp (ha : 0 ≤ a)
    (hfin : LSeries.abscissaOfAbsConv a ≠ ⊤) {σ₁ x : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {s : ℂ | σ₁ < s.re})
    (hFeq : ∀ s : ℂ, x < s.re → F s = exp (LSeries a s)) :
    LSeries.abscissaOfAbsConv a ≤ σ₁ := by
  by_contra hcon
  obtain ⟨σ, hσ₁σ, habs⟩ := exists_lt_abscissaOfAbsConv_eq_coe hfin (not_le.mp hcon)
  have hσF : DifferentiableOn ℂ F {s : ℂ | σ < s.re} := hF.mono fun s hs ↦ hσ₁σ.trans hs
  have hexp : EqOn F (fun s ↦ exp (LSeries a s)) {s : ℂ | σ < s.re} :=
    eqOn_exp_LSeries habs.le hσF hFeq
  have hopen (c : ℝ) : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const continuous_re
  have hmem : {s : ℂ | σ₁ < s.re} ∈ 𝓝 (σ : ℂ) := (hopen σ₁).mem_nhds (by simpa using hσ₁σ)
  have hFσ : DifferentiableAt ℂ F σ := hF.differentiableAt hmem
  -- `‖F‖ ≥ 1` on the real points to the right of `σ`, so `F` does not vanish at `σ`
  have hne : F σ ≠ 0 := by
    have hlim : Tendsto (fun y : ℝ ↦ ‖F y‖) (𝓝[>] σ) (𝓝 ‖F σ‖) :=
      ((hFσ.continuousAt.comp continuous_ofReal.continuousAt).norm).tendsto.mono_left
        nhdsWithin_le_nhds
    refine norm_pos_iff.1 (one_pos.trans_le (ge_of_tendsto hlim ?_))
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hexp (show σ < (y : ℂ).re by simpa using hy), norm_exp]
    exact Real.one_le_exp
      (nonneg_iff.1 (tsum_nonneg fun n ↦ _root_.LSeries.term_nonneg (ha n) y)).1
  -- so `-F' / F` continues the series `∑ a n log n n ^ (-s)` across `σ`
  have hnhds : ∀ᶠ s in 𝓝 (σ : ℂ), σ₁ < s.re ∧ F s ≠ 0 :=
    Filter.Eventually.and hmem (hFσ.continuousAt.eventually_ne hne)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnhds
  refine landau (a := LSeries.logMul a) (σ := σ) (fun n ↦ ?_)
    (by rw [LSeries.abscissaOfAbsConv_logMul, habs]) ⟨r, hr, fun s ↦ -deriv F s / F s, ?_, ?_⟩
  · refine mul_nonneg ?_ (ha n)
    rw [← natCast_log]
    exact zero_le_real.2 (Real.log_natCast_nonneg n)
  · refine DifferentiableOn.div ?_ (hF.mono fun s hs ↦ (hball s hs).1) fun s hs ↦ (hball s hs).2
    exact ((hF.deriv (hopen σ₁)).mono fun s hs ↦ (hball s hs).1).neg
  · intro s _ hσs
    have hd : HasDerivAt F (exp (LSeries a s) * -LSeries (LSeries.logMul a) s) s :=
      ((LSeries_hasDerivAt (by rw [habs]; exact_mod_cast hσs)).cexp).congr_of_eventuallyEq
        (hexp.eventuallyEq_of_mem ((hopen σ).mem_nhds hσs))
    simp only [hd.deriv, hexp hσs]
    field_simp [exp_ne_zero]

/-- A Dirichlet series with nonnegative coefficients that has an entire extension in the sense of
`LSeries.HasEntireExtension` converges absolutely at every point of the plane. -/
theorem abscissaOfAbsConv_eq_bot_of_hasEntireExtension (ha : 0 ≤ a)
    (h : LSeries.HasEntireExtension a) : LSeries.abscissaOfAbsConv a = ⊥ := by
  obtain ⟨F, hF, hFa⟩ := h.exists_extension
  have key : ∀ σ₁ : ℝ, LSeries.abscissaOfAbsConv a ≤ (σ₁ : EReal) := fun σ₁ ↦
    abscissaOfAbsConv_le_of_differentiableOn ha h.abscissa_lt_top.ne
      hF.differentiableOn fun s _ hs ↦ hFa hs
  refine le_antisymm ?_ bot_le
  by_contra hne
  obtain ⟨r, -, hr⟩ := EReal.exists_between_coe_real (not_le.mp hne)
  exact absurd (key r) (not_le.mpr hr)

end TauCeti.LSeries
