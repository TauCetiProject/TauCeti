/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.NumberTheory.Discrepancy.Star
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Fourier.Fejer

/-!
# The one-dimensional Erdős–Turán inequality

The change in the average fractional part under a translation by minus the cut
equals the strict-cut error. We bound all differences between translates at once.

On the central interval of radius 2/(3n), the normalized Fejér kernel has mass at
least 2 / 3 by a quadratic bound. Translate the two averages in opposite directions
before smoothing. On the central interval each loses at most its translation distance
in the relevant direction. Elsewhere the full oscillation controls the loss. This
gives an oscillation bound in terms of the smoothed differences.

Each nonzero Fourier frequency contributes the first moment of a complex exponential,
times the empirical Fourier coefficient and a phase of norm one. The constant mode
cancels between translates. We use n = H + 1 and keep the factor 3 in both terms.

## References

* O. Strauch and Š. Porubský, *Distribution of Sequences*, Theorem 1.11.2.1.
* Tau Ceti roadmap, *Probabilistic and Metric Number Theory*, §2.7.
-/

public section

namespace TauCeti.ErdosTuran

section

open Set Filter MeasureTheory
open scoped BigOperators

variable {N : ℕ} (x : Fin N → ℝ)

private noncomputable def saw (t : ℝ) := (∑ i, Int.fract (x i + t)) / (N : ℝ)

private theorem saw_mem (t : ℝ) : saw x t ∈ Icc (0 : ℝ) 1 := by
  unfold saw
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _) (by positivity), ?_⟩
  apply div_le_one_of_le₀ _ (by positivity)
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ (Int.fract_lt_one (x i + t)).le)

private theorem saw_le {s t : ℝ} (hst : s ≤ t) : saw x t ≤ saw x s + (t - s) := by
  by_cases hn : N = 0
  · simp [saw, hn, hst]
  have hp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold saw
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  have hh (i : Fin N) : Int.fract (x i + t) ≤ Int.fract (x i + s) + (t - s) := by
    have he : (⌊x i + s⌋ : ℝ) ≤ ⌊x i + t⌋ := by
      exact_mod_cast Int.floor_mono (add_le_add_right hst (x i))
    unfold Int.fract
    linarith
  simpa [Finset.sum_add_distrib, mul_comm, sub_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hh i)

private theorem saw_local {a u : ℝ} (hu : u ∈ Icc (-a) a) (t s : ℝ) :
    saw x t - saw x s - 2 * a ≤ saw x (t - a + u) - saw x (s + a + u) := by
  linarith [saw_le x (s := t - a + u) (t := t) (by linarith [hu.2]),
    saw_le x (s := s) (t := s + a + u) (by linarith [hu.1])]

private theorem saw_cut (hx : ∀ i, x i ∈ Ico (0 : ℝ) 1) (hn : N ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    saw x (-t) - saw x 0 = ((Finset.univ.filter fun i ↦ x i < t).card : ℝ) / N - t := by
  have he (i : Fin N) : Int.fract (x i + -t) =
      x i + (if x i < t then 1 else 0) - t := by
    split_ifs with h
    · have hfl : ⌊x i + -t⌋ = -1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith [(hx i).1, ht.2]
      rw [Int.fract, hfl]
      push_cast
      ring
    · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith [(hx i).2, ht.1]⟩]
      ring
  have hh (i) := Int.fract_eq_self.mpr (hx i)
  simp only [saw, he, add_zero, hh, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end

section

open MeasureTheory Set Filter

/-- Integrating the quadratic lower bound on the central interval gives mass at least 2 / 3. -/
private theorem local_mass {K : ℝ → ℝ} (hc : Continuous K) {n : ℕ} (hn : 0 < n)
    (hl : ∀ u : ℝ, (n : ℝ) - (10 / 3 : ℝ) * n ^ 3 * u ^ 2 ≤ K u) :
    (2 / 3 : ℝ) ≤ ∫ u in (-(2 / (3 * (n : ℝ))))..(2 / (3 * (n : ℝ))), K u := by
  let a := 2 / (3 * (n : ℝ))
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha : 0 ≤ a := (div_pos (by norm_num) (mul_pos (by norm_num) hp)).le
  have h₂ : Continuous (fun u : ℝ ↦ (10 / 3 : ℝ) * n ^ 3 * u ^ 2) := by fun_prop
  have hpoly : Continuous (fun u : ℝ ↦ (n : ℝ) - (10 / 3 : ℝ) * n ^ 3 * u ^ 2) :=
    continuous_const.sub h₂
  calc
    (2 / 3 : ℝ) ≤ 164 / 243 := by norm_num
    _ = ∫ u in (-a)..a, (n : ℝ) - (10 / 3 : ℝ) * n ^ 3 * u ^ 2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (h₂.intervalIntegrable ..),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
      dsimp [a]
      field_simp
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on (neg_le_self ha) (hpoly.intervalIntegrable ..)
      (hc.intervalIntegrable ..) fun u _ ↦ hl u

/-- A stronger lower bound on an inner interval improves the weighted average by the
mass on that interval times the improvement. -/
private theorem weighted_lower {K E : ℝ → ℝ} {a D z : ℝ} (hc : Continuous K) (hK : ∀ u, 0 ≤ K u)
    (hnorm : (∫ u in (-(1 / 2 : ℝ))..(1 / 2), K u) = 1)
    (hE : IntervalIntegrable E volume (-(1 / 2 : ℝ)) (1 / 2))
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hbase : ∀ u, -D ≤ E u)
    (hinner : ∀ u ∈ Icc (-a) a, z - 2 * a ≤ E u) :
    let p := ∫ u in (-a)..a, K u
    p * (z - 2 * a) - (1 - p) * D ≤ ∫ u in (-(1 / 2 : ℝ))..(1 / 2), K u * E u := by
  dsimp only
  let c : ℝ := -(1 / 2 : ℝ)
  let d : ℝ := 1 / 2
  have hac : c ≤ -a := neg_le_neg ha'
  have had : -a ≤ a := neg_le_self ha
  have hie := hE.continuousOn_mul hc.continuousOn
  have hik : IntervalIntegrable (fun u ↦ K u * D) volume c d :=
    (hc.mul continuous_const).intervalIntegrable ..
  have H := hie.add hik
  have H' := H.mono_set (show uIcc (-a) a ⊆ uIcc c d by
    rw [uIcc_of_le had, uIcc_of_le (hac.trans (had.trans ha'))]
    exact Icc_subset_Icc hac ha')
  have hsmall : (∫ u in (-a)..a, K u * (z - 2 * a + D)) ≤
      ∫ u in (-a)..a, K u * E u + K u * D := by
    refine intervalIntegral.integral_mono_on had
      ((hc.mul continuous_const).intervalIntegrable ..) H' ?_
    intro u hu
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (hinner u hu) D) (hK u)
  have hlarge := intervalIntegral.integral_mono_interval hac had ha'
    (f := fun u ↦ K u * E u + K u * D)
    (Eventually.of_forall fun u ↦ by
      change 0 ≤ K u * E u + K u * D
      rw [← mul_add]
      exact mul_nonneg (hK u) (by linarith [hbase u])) H
  have hh := hsmall.trans hlarge
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add hie hik,
    intervalIntegral.integral_mul_const, hnorm] at hh
  linarith only [hh]

end

section

open Set MeasureTheory

private theorem oscillation_bound {p D B a : ℝ} (hp : 2 / 3 ≤ p) (hB : 0 ≤ B)
    (ha : 0 ≤ a) (hsup : D ≤ (B + (1 - p) * D) / p + 2 * a) :
    D ≤ 4 * a + 3 * B := by
  have hp' : 0 < p := by linarith
  have hlin : (2 * p - 1) * D ≤ 2 * p * a + B := by
    have h := (le_div_iff₀ hp').mp (sub_le_iff_le_add.mpr hsup)
    linarith only [h]
  have hden : 0 < 2 * p - 1 := by linarith
  apply (le_of_mul_le_mul_left _ hden)
  have ha₂ := mul_le_mul_of_nonneg_right (show 2 * p ≤ 4 * (2 * p - 1) by linarith) ha
  have hB₂ := mul_le_mul_of_nonneg_right (show 1 ≤ 3 * (2 * p - 1) by linarith) hB
  linarith only [hlin, ha₂, hB₂]

/-- A uniform upper bound on smoothed translated differences controls strict-cut
discrepancy on the half-open unit interval. -/
private theorem discrepancy_of_smoothing {N : ℕ} (x : Fin N → ℝ)
    (hx : ∀ i, x i ∈ Ico (0 : ℝ) 1) (hN : N ≠ 0) {K : ℝ → ℝ}
    (hc : Continuous K) (hK : ∀ u, 0 ≤ K u)
    (hnorm : (∫ u in (-(1 / 2 : ℝ))..(1 / 2), K u) = 1) {n : ℕ} (hn : 2 ≤ n)
    (hl : ∀ u : ℝ, (n : ℝ) - (10 / 3 : ℝ) * n ^ 3 * u ^ 2 ≤ K u)
    (hi : ∀ t : ℝ, IntervalIntegrable (fun u ↦ saw x (t + u)) volume (-(1 / 2 : ℝ)) (1 / 2))
    {B : ℝ} (hsmooth : ∀ t s : ℝ, (∫ u in (-(1 / 2 : ℝ))..(1 / 2),
      K u * (saw x (t + u) - saw x (s + u))) ≤ B) :
    TauCeti.starDiscrepancy x ≤ 3 / (n : ℝ) + 3 * B := by
  let S := Set.range fun ts : ℝ × ℝ ↦ saw x ts.1 - saw x ts.2
  let D := sSup S
  have hbdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨t, s⟩, rfl⟩
    exact sub_le_iff_le_add.mpr (by linarith [(saw_mem x t).2, (saw_mem x s).1])
  have hD (t s : ℝ) : saw x t - saw x s ≤ D :=
    le_csSup hbdd (show saw x t - saw x s ∈ S from ⟨(t, s), rfl⟩)
  let a := 2 / (3 * (n : ℝ))
  have hn' : 0 < n := by omega
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 3 * (n : ℝ))).mpr
    linarith
  let p := ∫ u in (-a)..a, K u
  have hp : (2 / 3 : ℝ) ≤ p := local_mass hc hn' hl
  have hp' : 0 < p := by linarith
  have hB : 0 ≤ B := by simpa using hsmooth 0 0
  have hsup : D ≤ (B + (1 - p) * D) / p + 2 * a := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨⟨t, s⟩, rfl⟩
    have hh := weighted_lower hc hK hnorm ((hi (t - a)).sub (hi (s + a))) ha ha'
      (z := saw x t - saw x s) (D := D)
      (fun u ↦ by linarith only [hD (s + a + u) (t - a + u)])
      (fun u hu ↦ saw_local x hu t s)
    have H := hh.trans (hsmooth (t - a) (s + a))
    change p * (saw x t - saw x s - 2 * a) - (1 - p) * D ≤ B at H
    change saw x t - saw x s ≤ _
    rw [← sub_le_iff_le_add, le_div_iff₀ hp']
    linarith only [H]
  have hbound := oscillation_bound hp hB ha hsup
  have harr : 4 * a ≤ 3 / (n : ℝ) := by
    dsimp [a]
    field_simp
    linarith
  apply TauCeti.starDiscrepancy_le_of_forall
  intro t ht
  rw [← saw_cut x hx hN ht, abs_le]
  constructor <;> linarith only [hD (-t) 0, hD 0 (-t), hbound, harr]

end

section

open Finset Real

private noncomputable def kernel (n : ℕ) (u : ℝ) : ℝ :=
  1 + 2 * ∑ h ∈ range n, (1 - (h : ℝ) / n) * cos (2 * π * h * u) - 2

private theorem kernel_scaled {n : ℕ} (hn : 0 < n) (u : ℝ) :
    (n : ℝ) * kernel n u =
      2 * (∑ i ∈ range n, ((n : ℝ) - i) * cos (i * (2 * π * u))) - n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  rw [kernel, mul_sub, mul_add, mul_one, ← mul_assoc, mul_comm (n : ℝ) 2,
    mul_assoc, mul_sum]
  have he (i : ℕ) : (n : ℝ) * ((1 - (i : ℝ) / n) * cos (2 * π * i * u)) =
      ((n : ℝ) - i) * cos (i * (2 * π * u)) := by
    rw [show 2 * π * i * u = i * (2 * π * u) by ring]
    field_simp [h.ne']
  simp_rw [he]
  ring

private theorem moments (n : ℕ) :
    (∑ i ∈ range n, (i : ℝ)) = n * (n - 1 : ℝ) / 2 ∧
    (∑ i ∈ range n, (i : ℝ) ^ 2) = n * (n - 1 : ℝ) * (2 * n - 1) / 6 ∧
    (∑ i ∈ range n, (i : ℝ) ^ 3) = (n * (n - 1 : ℝ) / 2) ^ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    simp only [sum_range_succ, Nat.cast_succ, h₁, h₂, h₃]
    exact ⟨by ring, by ring, by ring⟩

private theorem weighted_quadratic (n : ℕ) (w : ℝ) :
    2 * (∑ i ∈ range n, ((n : ℝ) - i) * (1 - (i * w) ^ 2 / 2)) - n =
      (n : ℝ) ^ 2 - w ^ 2 * ((n : ℝ) ^ 4 - n ^ 2) / 12 := by
  have he (i : ℕ) : ((n : ℝ) - i) * (1 - (i * w) ^ 2 / 2) =
      (n - i : ℝ) - (w ^ 2 / 2) * ((n : ℝ) * i ^ 2 - i ^ 3) := by ring
  simp_rw [he]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum]
  obtain ⟨h₁, h₂, h₃⟩ := moments n
  rw [h₁, h₂, h₃]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

private theorem kernel_quadratic {n : ℕ} (hn : 0 < n) (u : ℝ) :
    (n : ℝ) - (10 / 3 : ℝ) * n ^ 3 * u ^ 2 ≤ kernel n u := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hn'
  rw [kernel_scaled hn]
  have bound := Finset.sum_le_sum (s := range n) (fun i hi ↦
    mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := (i : ℝ) * (2 * π * u)))
      (sub_nonneg.mpr (show (i : ℝ) ≤ n by exact_mod_cast (mem_range.mp hi).le)))
  apply le_trans _
    (sub_le_sub_right (mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 2)) _)
  rw [weighted_quadratic]
  have hπ : π ^ 2 ≤ 10 := by
    calc
      π ^ 2 ≤ (3.15 : ℝ) ^ 2 := pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2
      _ ≤ 10 := by norm_num
  have hcoef := mul_le_mul_of_nonneg_right hπ
    (show 0 ≤ (n : ℝ) ^ 4 * u ^ 2 by positivity)
  nlinarith only [hcoef, show 0 ≤ π ^ 2 * u ^ 2 * (n : ℝ) ^ 2 by positivity]

end

section

open Finset Real

/-- The real cosine polynomial is the normalized circle Fejér kernel at period one. -/
private theorem kernel_eq_fejer {n : ℕ} (hn : 0 < n) (u : ℝ) :
    kernel n u = TauCeti.fejerKernel n (u : AddCircle (1 : ℝ)) := by
  let F (k : ℤ) := max (0 : ℝ) ((n : ℝ) - |(k : ℝ)|) * cos (2 * π * k * u)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have even : Function.Even F := by
    intro k
    simp [F, mul_neg, neg_mul]
  have hc (k : ℤ) : (AddCircle.fourier k (u : AddCircle (1 : ℝ))).re = cos (2 * π * k * u) := by
    rw [AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one, Complex.exp_re]
    simp [Complex.mul_re, Complex.mul_im]
  have tri := congrArg Complex.reAddGroupHom
    (TauCeti.sum_Icc_max_sub_abs_mul_fourier (M := n) (K := n) le_rfl (u : AddCircle (1 : ℝ)))
  have hsum : ∑ k ∈ Icc (-(n : ℤ)) n, F k = n * TauCeti.fejerKernel n (u : AddCircle (1 : ℝ)) := by
    simpa only [map_sum, Complex.coe_reAddGroupHom, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, hc, F]
      using tri
  rw [sum_Icc_of_even_eq_range even, sum_range_succ, two_nsmul] at hsum
  have hnF : F n = 0 := by simp [F]
  have h₀ : F 0 = n := by simp [F]
  have hrewrite (i : ℕ) (hi : i ∈ range n) :
      F i = (n : ℝ) * ((1 - (i : ℝ) / n) * cos (2 * π * i * u)) := by
    simp only [F, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i),
      max_eq_right (sub_nonneg.mpr (show (i : ℝ) ≤ n by exact_mod_cast (mem_range.mp hi).le))]
    field_simp
  rw [hnF, add_zero, h₀, sum_congr rfl hrewrite, ← mul_sum] at hsum
  apply (mul_left_cancel₀ hn'.ne')
  unfold kernel
  linarith

private theorem kernel_nonneg {n : ℕ} (hn : 0 < n) (u : ℝ) : 0 ≤ kernel n u := by
  rw [kernel_eq_fejer hn]
  exact TauCeti.fejerKernel_nonneg _ _

end

section

private noncomputable def freq (h : ℕ) : ℂ := 2 * Real.pi * (h : ℂ) * Complex.I

private noncomputable def wave (h : ℕ) (u : ℝ) : ℂ := Complex.exp (freq h * u)

private theorem wave_one (h : ℕ) : wave h 1 = 1 := by
  simpa [wave, freq, mul_assoc, mul_comm, mul_left_comm] using Complex.exp_nat_mul_two_pi_mul_I h

private theorem freq_ne_zero {h : ℕ} (hh : 0 < h) : freq h ≠ 0 := by
  unfold freq
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    (by exact_mod_cast hh.ne')) Complex.I_ne_zero

private theorem integral_wave {h : ℕ} (hh : 0 < h) : (∫ u in (0 : ℝ)..1, wave h u) = 0 := by
  unfold wave
  rw [integral_exp_mul_complex (freq_ne_zero hh)]
  change (wave h 1 - wave h 0) / freq h = 0
  rw [wave_one]; simp [wave]

private theorem integral_mul_wave {h : ℕ} (hh : 0 < h) :
    (∫ u in (0 : ℝ)..1, (u : ℂ) * wave h u) = (freq h)⁻¹ := by
  have hc := freq_ne_zero hh
  have hw : Continuous (wave h) := by unfold wave; fun_prop
  have hd (x : ℝ) : HasDerivAt (fun y ↦ wave h y / freq h) (wave h x) x := by
    unfold wave
    conv => congr
    rw [← mul_div_cancel_right₀ (Complex.exp (freq h * x)) hc]
    apply ((Complex.hasDerivAt_exp _).comp x _).div_const
    simpa only [mul_one] using! ((hasDerivAt_id (x : ℂ)).const_mul (freq h)).comp_ofReal
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x : ℝ ↦ (x : ℂ)) (u' := fun _ ↦ (1 : ℂ)) (v := fun x ↦ wave h x / freq h)
    Complex.continuous_ofReal.continuousOn (hw.div_const _).continuousOn
    (fun x _ ↦ by simpa using (hasDerivAt_id x).ofReal_comp) (fun x _ ↦ hd x)
    (continuous_const.intervalIntegrable _ _) (hw.intervalIntegrable _ _)]
  simp [wave_one, div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_wave hh]

end

section

open Finset Real intervalIntegral

private theorem kernel_continuous (n : ℕ) : Continuous (kernel n) := by
  unfold kernel
  fun_prop

private theorem wave_re (h : ℕ) (u : ℝ) : (wave h u).re = Real.cos (2 * Real.pi * h * u) := by
  simp [wave, freq, Complex.exp_re, Complex.mul_re, Complex.mul_im]

private theorem kernel_succ (H : ℕ) (u : ℝ) : kernel (H + 1) u =
    1 + 2 * ∑ h ∈ Finset.Icc 1 H, (1 - (h : ℝ) / (H + 1)) * Real.cos (2 * Real.pi * h * u) := by
  have he : Icc 1 H = Ico 1 (H + 1) := by ext h; simp
  rw [kernel, he, sum_Ico_eq_sub _ (by omega : 1 ≤ H + 1)]
  simp [Nat.cast_add]; ring

private theorem integral_cos_freq {h : ℕ} (hh : 0 < h) :
    (∫ u in (-(1 / 2 : ℝ))..(1 / 2), cos (2 * π * h * u)) = 0 := by
  rw [integral_comp_mul_left cos (by positivity : 2 * π * (h : ℝ) ≠ 0), integral_cos]
  rw [show 2 * π * h * (1 / 2 : ℝ) = h * π by ring,
      show 2 * π * h * (-(1 / 2 : ℝ)) = -(h * π) by ring]
  simp [sin_nat_mul_pi]

private theorem kernel_integral {n : ℕ} (hn : 0 < n) :
    (∫ u in (-(1 / 2 : ℝ))..(1 / 2), kernel n u) = 1 := by
  obtain ⟨H, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp_rw [kernel_succ]
  rw [integral_add, integral_const_mul, integral_finsetSum]
  · have hz (h : ℕ) (hh : h ∈ Icc 1 H) :
        (∫ u in (-(1 / 2 : ℝ))..(1 / 2), (1 - (h : ℝ) / (H + 1)) * cos (2 * π * h * u)) = 0 := by
      rw [integral_const_mul, integral_cos_freq (mem_Icc.mp hh).1, mul_zero]
    rw [sum_eq_zero hz, integral_const]
    norm_num
  all_goals
    first
    | exact continuous_const.intervalIntegrable _ _
    | apply Continuous.intervalIntegrable; fun_prop
    | intro i _; apply Continuous.intervalIntegrable; fun_prop

end

section

open Set Filter MeasureTheory
open scoped BigOperators

variable {N : ℕ} (x : Fin N → ℝ)

open intervalIntegral

private theorem wave_add (h : ℕ) (u v : ℝ) : wave h (u + v) = wave h u * wave h v := by
  simp [wave, mul_add, Complex.exp_add]

private theorem wave_norm (h : ℕ) (t : ℝ) : ‖wave h t‖ = 1 := by
  simp [wave, Complex.norm_exp, freq]

private theorem frac_int (t : ℝ) :
    IntervalIntegrable (fun u ↦ Int.fract (t + u)) volume (-(1 / 2 : ℝ)) (1 / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top ?_ 1 ?_
  · have hm : Monotone (fun u : ℝ ↦ (⌊t + u⌋ : ℝ)) := fun i j h ↦
      Int.cast_le.mpr (Int.floor_mono (add_le_add_right h t))
    exact ((continuous_const.add continuous_id).measurable.sub hm.measurable).aestronglyMeasurable
  · filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le

private theorem wave_int (h : ℕ) (t : ℝ) :
    IntervalIntegrable (fun u ↦ Complex.ofReal (Int.fract (t + u)) * wave h u) volume
      (-(1 / 2 : ℝ)) (1 / 2) := by
  have hi := frac_int t
  have hh : IntervalIntegrable (fun u ↦ Complex.ofReal (Int.fract (t + u))) volume
      (-(1 / 2 : ℝ)) (1 / 2) := ⟨hi.1.ofReal, hi.2.ofReal⟩
  apply hh.mul_continuousOn
  unfold wave
  fun_prop

private theorem shifted_frac (t : ℝ) :
    (∫ u in (-(1 / 2 : ℝ))..(1 / 2), Int.fract (t + u)) = ∫ u in (0 : ℝ)..1, Int.fract u := by
  have hp : Function.Periodic (Int.fract : ℝ → ℝ) 1 := Int.fract_add_one
  rw [integral_comp_add_left,
    show t + 1 / 2 = t + -(1 / 2) + 1 by ring,
    hp.intervalIntegral_add_eq _ 0, zero_add]

private theorem shifted_wave {h : ℕ} (hh : 0 < h) (t : ℝ) :
    (∫ u in (-(1 / 2 : ℝ))..(1 / 2), Complex.ofReal (Int.fract (t + u)) * wave h u) =
      wave h (-t) * (freq h)⁻¹ := by
  let G (u : ℝ) := Complex.ofReal (Int.fract u) * wave h u
  have hp : Function.Periodic G 1 := fun u ↦ by
    simp [G, Int.fract_add_one, wave_add, wave_one]
  have hi : (∫ u in (0 : ℝ)..1, G u) = (freq h)⁻¹ := by
    rw [← integral_mul_wave hh]
    apply intervalIntegral.integral_congr_ae
    have hn : ∀ᵐ u : ℝ, u ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hn] with u hu
    rw [uIoc_of_le zero_le_one]
    intro hx
    dsimp [G]
    rw [Int.fract_eq_self.mpr ⟨hx.1.le, lt_of_le_of_ne hx.2 hu⟩]
  have he (u : ℝ) : Complex.ofReal (Int.fract (t + u)) * wave h u = wave h (-t) * G (t + u) := by
    unfold G
    rw [mul_left_comm, ← wave_add, neg_add_cancel_left]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_comp_add_left,
    show t + 1 / 2 = t + -(1 / 2) + 1 by ring,
    hp.intervalIntegral_add_eq _ 0, zero_add, hi]

end

section

open Set Filter MeasureTheory
open scoped BigOperators

variable {N : ℕ} (x : Fin N → ℝ)

open scoped ComplexConjugate

private theorem wave_neg (h : ℕ) (u : ℝ) : wave h (-u) = conj (wave h u) := by
  simp [wave, freq, ← Complex.exp_conj, map_ofNat]

private theorem frac_cos {h : ℕ} (hh : 0 < h) (t : ℝ) :
    (∫ u in (-(1 / 2 : ℝ))..(1 / 2), Real.cos (2 * Real.pi * h * u) * Int.fract (t + u)) =
      (wave h (-t) * (freq h)⁻¹).re := by
  rw [← shifted_wave hh]
  have hi := Complex.reCLM.intervalIntegral_comp_comm (wave_int h t)
  simpa [wave_re, mul_comm] using hi

private theorem int_saw (t : ℝ) :
    IntervalIntegrable (fun u ↦ saw x (t + u)) volume (-(1 / 2 : ℝ)) (1 / 2) := by
  have hh := IntervalIntegrable.sum Finset.univ
    (f := fun i u ↦ Int.fract (x i + t + u)) (fun i _ ↦ frac_int (x i + t))
  simpa [saw, Finset.sum_apply, add_assoc] using hh.div_const (N : ℝ)

private theorem saw_average (t : ℝ) :
    (∫ u in (-(1 / 2 : ℝ))..(1 / 2), saw x (t + u)) =
      (∑ _i : Fin N, ∫ u in (0 : ℝ)..1, Int.fract u) / (N : ℝ) := by
  simp only [saw, ← add_assoc]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum
    (fun i _ ↦ frac_int (x i + t))]
  simp_rw [shifted_frac]

private noncomputable def coeff (h : ℕ) : ℂ := (∑ i, wave h (x i)) / (N : ℂ)

private theorem saw_cos {h : ℕ} (hh : 0 < h) (t : ℝ) :
    (∫ u in (-(1 / 2 : ℝ))..(1 / 2), Real.cos (2 * Real.pi * h * u) * saw x (t + u)) =
      (conj (coeff x h) * wave h (-t) * (freq h)⁻¹).re := by
  simp only [saw, ← add_assoc, ← mul_div_assoc, Finset.mul_sum]
  have hi (i : Fin N) : IntervalIntegrable (fun u ↦ Real.cos (2 * Real.pi * h * u) *
      Int.fract (x i + t + u)) volume (-(1 / 2 : ℝ)) (1 / 2) :=
    (frac_int _).continuousOn_mul (by fun_prop)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun i _ ↦ hi i)]
  simp_rw [frac_cos hh, neg_add, wave_add, wave_neg]
  simp only [coeff, map_div₀, map_sum, Complex.conj_ofReal, div_mul_eq_mul_div, Finset.sum_mul,
    Complex.div_ofReal_re, Complex.re_sum, ← Complex.ofReal_natCast]

end

section

open Set Filter MeasureTheory
open scoped BigOperators

variable {N : ℕ} (x : Fin N → ℝ)

open scoped ComplexConjugate

private theorem saw_cos_bound {h : ℕ} (hh : 0 < h) (t : ℝ) :
    |(∫ u in (-(1 / 2 : ℝ))..(1 / 2), Real.cos (2 * Real.pi * h * u) * saw x (t + u))| ≤
      ‖coeff x h‖ / h / 4 := by
  rw [saw_cos x hh]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, wave_norm, mul_one, norm_inv, freq,
    norm_mul, Complex.norm_I, mul_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_natCast, show ‖(2 : ℂ)‖ = 2 by norm_num,
    ← div_eq_mul_inv, ← div_mul_eq_div_div]
  have hp := Real.pi_gt_three
  apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) h]

private theorem cos_difference {h : ℕ} (hh : 0 < h) (t s : ℝ) :
    (∫ u in (-(1 / 2 : ℝ))..(1 / 2), Real.cos (2 * Real.pi * h * u) *
      (saw x (t + u) - saw x (s + u))) ≤ ‖coeff x h‖ / h / 2 := by
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub ((int_saw x t).continuousOn_mul (by fun_prop))
    ((int_saw x s).continuousOn_mul (by fun_prop))]
  linarith only [(abs_le.mp (saw_cos_bound x hh t)).2, (abs_le.mp (saw_cos_bound x hh s)).1]

end

section

open Set Filter MeasureTheory
open scoped BigOperators

variable {N : ℕ} (x : Fin N → ℝ)


private theorem smooth_bound (H : ℕ) (t s : ℝ) :
    (∫ u in (-(1 / 2 : ℝ))..(1 / 2), kernel (H + 1) u * (saw x (t + u) - saw x (s + u))) ≤
      ∑ h ∈ Finset.Icc 1 H, ‖coeff x h‖ / h := by
  let E (u : ℝ) := saw x (t + u) - saw x (s + u)
  have he : IntervalIntegrable E volume (-(1 / 2 : ℝ)) (1 / 2) := (int_saw x t).sub (int_saw x s)
  have hz : (∫ u in (-(1 / 2 : ℝ))..(1 / 2), E u) = 0 := by
    unfold E
    rw [intervalIntegral.integral_sub (int_saw x t) (int_saw x s), saw_average,
      saw_average, sub_self]
  let w (h : ℕ) := 1 - (h : ℝ) / (H + 1)
  let A (h : ℕ) (u : ℝ) := w h * (Real.cos (2 * Real.pi * h * u) * E u)
  have hi (h : ℕ) : IntervalIntegrable (A h) volume (-(1 / 2 : ℝ)) (1 / 2) :=
    (he.continuousOn_mul (g := fun u ↦ Real.cos (2 * Real.pi * h * u)) (by fun_prop)).const_mul _
  have hs : IntervalIntegrable (fun u ↦ ∑ h ∈ Finset.Icc 1 H, A h u) volume
      (-(1 / 2 : ℝ)) (1 / 2) := by
    have q := IntervalIntegrable.sum (Finset.Icc 1 H) (f := A) (fun h _ ↦ hi h)
    convert q using 1
    ext u
    exact (Finset.sum_apply _ _ _).symm
  have hh (u) : kernel (H + 1) u * E u = E u + 2 * ∑ h ∈ Finset.Icc 1 H, A h u := by
    simp [kernel_succ, add_mul, mul_assoc, Finset.sum_mul, A, w]
  change (∫ u in (-(1 / 2 : ℝ))..(1 / 2), kernel (H + 1) u * E u) ≤ _
  simp_rw [hh]
  rw [intervalIntegral.integral_add he (hs.const_mul _), hz, zero_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun h _ ↦ hi h),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun h hm ↦ ?_
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
  have hw : w h ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast Nat.le_succ_of_le hu) (by positivity)),
      sub_le_self _ (by positivity)⟩
  unfold A
  rw [intervalIntegral.integral_const_mul]
  have hb := mul_le_mul_of_nonneg_left (cos_difference x hl t s) hw.1
  have hd := mul_le_of_le_one_left (show 0 ≤ ‖coeff x h‖ / h / 2 by positivity) hw.2
  unfold E
  linarith only [hb.trans hd]

/-- The Erdős–Turán inequality for strict-cut star discrepancy in dimension one. -/
theorem _root_.TauCeti.erdos_turan (hx : ∀ i, x i ∈ Ico (0 : ℝ) 1)
    (hN : N ≠ 0) {H : ℕ} (hH : 1 ≤ H) :
    TauCeti.starDiscrepancy x ≤ 3 / ((H : ℝ) + 1) +
      3 * ∑ h ∈ Finset.Icc 1 H, ‖(∑ i, Complex.exp
        (2 * Real.pi * (h : ℂ) * Complex.I * x i)) / (N : ℂ)‖ / h := by
  simpa only [Nat.cast_succ, coeff, wave, freq] using
    discrepancy_of_smoothing x hx hN (kernel_continuous (H + 1))
      (kernel_nonneg (Nat.succ_pos H)) (kernel_integral (Nat.succ_pos H))
      (Nat.succ_le_succ hH) (kernel_quadratic (Nat.succ_pos H)) (int_saw x) (smooth_bound x H)

end

end TauCeti.ErdosTuran
