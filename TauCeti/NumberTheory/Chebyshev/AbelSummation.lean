/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Abel
public import TauCeti.NumberTheory.Chebyshev.ResidueClass

/-!
# From weighted to unweighted prime counts in progressions

Partial summation against `1 / log t` relates the ordinary prime count in a residue class to
its Chebyshev sum. In Gallagher's prime number theorem in Linnik's range, the main term for
the Chebyshev sum can be depleted by an exceptional real zero. Transferring both parts of that
main term together preserves the relative error, up to terms from the lower cutoff and from
higher prime powers.

The partial summation follows Mathlib's `Chebyshev.primeCounting_eq_theta_div_log_add_integral`.
For the exceptional main term, see P. X. Gallagher, *A large sieve density estimate near σ = 1*,
Invent. Math. 11 (1970), 329–339.
-/

public section

open ArithmeticFunction (vonMangoldt_apply_prime vonMangoldt_nonneg)
open Finset MeasureTheory Set
open scoped Chebyshev

namespace Chebyshev

open Real (log sqrt)
open TauCeti.Real (logIntegral intervalIntegrable_div_mul_log_sq)

-- Apply Abel summation where the inverse-log weight is smooth.
private theorem primeCountAP_sub_eq_thetaAP_div_log_add_integral_of_one_lt
    (q : ℕ) (a : ZMod q) {u x : ℝ} (hu : 1 < u) (hux : u ≤ x) :
    (primeCountAP q a x : ℝ) - primeCountAP q a u =
      thetaAP q a x / log x - thetaAP q a u / log u +
        ∫ t in u..x, thetaAP q a t / (t * log t ^ 2) := by
  classical
  let P : ℕ → Prop := fun n ↦ n.Prime ∧ (n : ZMod q) = a
  let c : ℕ → ℝ := fun n ↦ if P n then log n else 0
  have hθ (t : ℝ) : ∑ n ∈ Icc 0 ⌊t⌋₊, c n = thetaAP q a t := by
    simp [c, P, thetaAP_def, Nat.primesLE_eq_filter_Icc_zero, filter_filter, sum_filter]
  have hπ (t : ℝ) : ∑ n ∈ Icc 0 ⌊t⌋₊, (log n)⁻¹ * c n = (primeCountAP q a t : ℝ) := by
    rw [primeCountAP_def, card_eq_sum_ones, Nat.cast_sum, Nat.primesLE_eq_filter_Icc_zero,
      filter_filter, sum_filter]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases h : P n
    · have hn : 1 < (n : ℝ) := by exact_mod_cast h.1.one_lt
      simp [c, h, P, (Real.log_pos hn).ne']
    · simp [c, h, P]
  have hd (t : ℝ) (ht : t ∈ Set.Icc u x) :=
    Real.hasDerivAt_inv_log (by linarith [ht.1] : t ≠ 0) (hu.trans_le ht.1).ne'
      (by linarith [ht.1] : t ≠ -1)
  have hi : IntegrableOn (deriv fun t : ℝ ↦ (log t)⁻¹) (Set.Icc u x) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hux]
    have hk := intervalIntegrable_div_mul_log_sq hu (hu.trans_le hux)
      (f := fun _ ↦ (1 : ℝ)) intervalIntegrable_const
    refine hk.neg.congr fun t ht ↦ ?_
    rw [uIoc_of_le hux] at ht
    simp only [Pi.neg_apply, (hd t ⟨ht.1.le, ht.2⟩).deriv, div_eq_mul_inv, mul_inv, one_mul,
      neg_mul]
  have h := sum_mul_eq_sub_sub_integral_mul c (by linarith : 0 ≤ u) hux
    (fun t ht ↦ (hd t ht).differentiableAt) hi
  have hsub := Finset.Icc_subset_Icc_right (a := 0) (Nat.floor_mono hux)
  have hsum := Finset.sum_sdiff hsub (f := fun n : ℕ ↦ (log n)⁻¹ * c n)
  have hs : Finset.Icc 0 ⌊x⌋₊ \ Finset.Icc 0 ⌊u⌋₊ = Finset.Ioc ⌊u⌋₊ ⌊x⌋₊ := by
    ext n
    simp [and_comm, not_le]
  rw [hs, h, hπ, hπ] at hsum
  simp_rw [hθ] at hsum
  rw [← intervalIntegral.integral_of_le hux] at hsum
  have hker : (∫ t in u..x, deriv (fun t : ℝ ↦ (log t)⁻¹) t * thetaAP q a t) =
      -(∫ t in u..x, thetaAP q a t / (t * log t ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [Real.deriv_inv_log_apply, div_eq_mul_inv, mul_inv, neg_mul]
    ring
  rw [hker, ← div_eq_inv_mul, ← div_eq_inv_mul] at hsum
  linarith

/-- Abel summation between two real cutoffs for primes in a residue class. The count and the
integrand vanish below `2`, so the endpoints need not lie above the logarithmic singularity. -/
theorem primeCountAP_sub_eq_thetaAP_div_log_add_integral (q : ℕ) (a : ZMod q) (u x : ℝ) :
    (primeCountAP q a x : ℝ) - primeCountAP q a u =
      thetaAP q a x / log x - thetaAP q a u / log u +
        ∫ t in u..x, thetaAP q a t / (t * log t ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ thetaAP q a t / (t * log t ^ 2)
  have h (t : ℝ) : IntervalIntegrable f volume (3 / 2) t ∧
      (primeCountAP q a t : ℝ) = thetaAP q a t / log t + ∫ s in (3 / 2 : ℝ)..t, f s := by
    rcases le_or_gt (3 / 2 : ℝ) t with ht | ht
    · refine ⟨intervalIntegrable_div_mul_log_sq (by norm_num) (by linarith)
        (thetaAP_mono q a).intervalIntegrable, ?_⟩
      simpa only [primeCountAP_eq_zero_of_lt_two (by norm_num : (3 / 2 : ℝ) < 2), Nat.cast_zero,
        thetaAP_eq_zero_of_lt_two (by norm_num : (3 / 2 : ℝ) < 2), zero_div, sub_zero] using
        primeCountAP_sub_eq_thetaAP_div_log_add_integral_of_one_lt q a (by norm_num) ht
    · have hz : ∀ s ∈ uIcc (3 / 2 : ℝ) t, f s = 0 := by
        intro s hs
        rw [uIcc_of_ge ht.le] at hs
        simp [f, thetaAP_eq_zero_of_lt_two (hs.2.trans_lt (by norm_num))]
      have hint : (∫ s in (3 / 2 : ℝ)..t, f s) = 0 := by
        rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
      exact ⟨intervalIntegrable_const.congr (fun s hs ↦ (hz s (uIoc_subset_uIcc hs)).symm),
        by simp [hint, primeCountAP_eq_zero_of_lt_two (by linarith : t < 2),
          thetaAP_eq_zero_of_lt_two (by linarith : t < 2)]⟩
  have hsub := intervalIntegral.integral_interval_sub_left (h x).1 (h u).1
  rw [(h x).2, (h u).2]
  dsimp only [f] at hsub
  linarith

/-- Transfer a Chebyshev error majorized by `ε A + δ` to an error for the prime count.
If `A` and `B` are primitives of the same density before and after division by `log`, the
weighted error on the interval contributes `ε (B(x) - B(u))` plus a lower-endpoint term. -/
theorem abs_primeCountAP_sub_le_of_thetaAP (q : ℕ) (a : ZMod q) {A B D : ℝ → ℝ}
    {u x ε δ : ℝ} (hu : 1 < u) (hux : u ≤ x)
    (hA : ∀ t ∈ Set.Icc u x, HasDerivAt A (D t) t)
    (hB : ∀ t ∈ Set.Icc u x, HasDerivAt B (D t / log t) t)
    (h : ∀ t ∈ Set.Icc u x, |thetaAP q a t - A t| ≤ ε * A t + δ) :
    |(primeCountAP q a x : ℝ) - B x| ≤ |(primeCountAP q a u : ℝ) - B u| +
      ε * (B x - B u) + 2 * (ε * A u + δ) / log u := by
  have hAi : IntervalIntegrable A volume u x := ContinuousOn.intervalIntegrable
    fun t ht ↦ (hA t (uIcc_of_le hux ▸ ht)).continuousAt.continuousWithinAt
  let E : ℝ → ℝ := fun t ↦ thetaAP q a t - A t
  let G : ℝ → ℝ := fun t ↦ ε * A t + δ
  have hE := (thetaAP_mono q a).intervalIntegrable.sub hAi
  have hG : IntervalIntegrable G volume u x := (hAi.const_mul ε).add intervalIntegrable_const
  have hsub := TauCeti.Real.sub_eq_div_log_sub_add_integral hu (hu.trans_le hux)
    (fun t ht ↦ hA t (uIcc_of_le hux ▸ ht)) (fun t ht ↦ hB t (uIcc_of_le hux ▸ ht))
  -- The error majorant is itself a smooth main term, so its integral has the same Abel formula.
  have hg := TauCeti.Real.sub_eq_div_log_sub_add_integral (A := G) (B := fun t ↦ ε * B t)
    hu (hu.trans_le hux) (D := fun t ↦ ε * D t)
    (fun t ht ↦ ((hA t (uIcc_of_le hux ▸ ht)).const_mul ε).add_const δ)
    (fun t ht ↦ by simpa only [mul_div_assoc] using (hB t (uIcc_of_le hux ▸ ht)).const_mul ε)
  have hdiff : (primeCountAP q a x : ℝ) - B x = (primeCountAP q a u - B u) +
      E x / log x - E u / log u + ∫ t in u..x, E t / (t * log t ^ 2) := by
    have hθ := primeCountAP_sub_eq_thetaAP_div_log_add_integral q a u x
    dsimp only [E]
    simp_rw [sub_div]
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_div_mul_log_sq hu (hu.trans_le hux) (thetaAP_mono q a).intervalIntegrable)
      (intervalIntegrable_div_mul_log_sq hu (hu.trans_le hux) hAi)]
    linarith
  have hi : |∫ t in u..x, E t / (t * log t ^ 2)| ≤ ∫ t in u..x, G t / (t * log t ^ 2) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hux).trans ?_
    refine intervalIntegral.integral_mono_on hux
      (intervalIntegrable_div_mul_log_sq (f := E) hu (hu.trans_le hux) hE).abs
      (intervalIntegrable_div_mul_log_sq hu (hu.trans_le hux) hG) fun t ht ↦ ?_
    have hw : 0 ≤ t * log t ^ 2 := mul_nonneg (by linarith [ht.1]) (sq_nonneg _)
    rw [abs_div, abs_of_nonneg hw]
    exact div_le_div_of_nonneg_right (h t ht) hw
  have hb (t : ℝ) (ht : t ∈ Set.Icc u x) : |E t / log t| ≤ G t / log t := by
    have hl := Real.log_pos (hu.trans_le ht.1)
    rw [abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (h t ht) hl.le
  let p : ℝ := (primeCountAP q a u : ℝ) - B u
  let I : ℝ := ∫ t in u..x, E t / (t * log t ^ 2)
  rw [hdiff]
  calc
    |p + E x / log x - E u / log u + I| ≤
        |p| + G x / log x + G u / log u + ∫ t in u..x, G t / (t * log t ^ 2) := by
      linarith [abs_add_le (p + E x / log x - E u / log u) I,
        abs_sub (p + E x / log x) (E u / log u), abs_add_le p (E x / log x),
        hb u ⟨le_rfl, hux⟩, hb x ⟨hux, le_rfl⟩]
    _ = _ := by
      dsimp only [G, p] at hg ⊢
      rw [mul_div_assoc]
      linear_combination -hg

/-- The contribution of higher prime powers in one residue class is at most their total
contribution over all classes. -/
theorem psiAP_sub_thetaAP_le (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiAP q a x - thetaAP q a x ≤ ψ x - θ x := by
  rw [psiAP_def, thetaAP_def, psi_sub_theta_eq_sum_not_prime, Nat.primesLE_eq_filter_Ioc_zero,
    filter_filter]
  simp only [sum_filter, ← sum_sub_distrib]
  refine sum_le_sum fun n _ ↦ ?_
  by_cases hp : n.Prime <;> by_cases ha : (n : ZMod q) = a <;>
    simp [hp, ha, vonMangoldt_apply_prime, vonMangoldt_nonneg]

/-- Transfer a relative `ψ(x; q, a)` estimate to an estimate for `π(x; q, a)`.

The models are `A(t) = α t - c t^β / β` and `B(t) = α Li(t) - c Li(t^β)`. For a depleted
progression one takes `α = c = 1 / φ(q)`; `c = 0` gives the case with no exceptional term.
A uniform relative error `ε` on `[u, x]` costs `ε (B(x) - B(u))`, plus the lower-cutoff
boundary errors and the displayed contribution of higher prime powers. -/
theorem abs_primeCountAP_sub_logIntegral_le_of_psiAP (q : ℕ) (a : ZMod q)
    {u x α c β ε : ℝ} (hu : 1 < u) (hux : u ≤ x) (hβ : 0 < β)
    (h : ∀ t ∈ Set.Icc u x, |psiAP q a t - (α * t - c * (t ^ β / β))| ≤
      ε * (α * t - c * (t ^ β / β))) :
    |(primeCountAP q a x : ℝ) - (α * logIntegral x - c * logIntegral (x ^ β))| ≤
      |(primeCountAP q a u : ℝ) - (α * logIntegral u - c * logIntegral (u ^ β))| +
        ε * ((α * logIntegral x - c * logIntegral (x ^ β)) -
          (α * logIntegral u - c * logIntegral (u ^ β))) +
        2 * (ε * (α * u - c * (u ^ β / β)) + 2 * sqrt x * log x) / log u := by
  let A : ℝ → ℝ := fun t ↦ α * t - c * (t ^ β / β)
  let B : ℝ → ℝ := fun t ↦ α * logIntegral t - c * logIntegral (t ^ β)
  let D : ℝ → ℝ := fun t ↦ α - c * t ^ (β - 1)
  have hA (t : ℝ) (ht : t ∈ Set.Icc u x) : HasDerivAt A (D t) t := by
    have hp := Real.hasDerivAt_rpow_const (p := β) (Or.inl (by linarith [ht.1] : t ≠ 0))
    convert ((hasDerivAt_id' t).const_mul α).sub ((hp.div_const β).const_mul c) using 1
    simp [D, hβ.ne', mul_comm β]
  have hB (t : ℝ) (ht : t ∈ Set.Icc u x) : HasDerivAt B (D t / log t) t := by
    have ht₁ := hu.trans_le ht.1
    have ht₀ : 0 < t := by linarith
    have hp := Real.hasDerivAt_rpow_const (p := β) (Or.inl ht₀.ne')
    have hlog := TauCeti.Real.hasDerivAt_logIntegral (Real.one_lt_rpow ht₁ hβ)
    convert ((TauCeti.Real.hasDerivAt_logIntegral ht₁).const_mul α).sub
      ((hlog.comp t hp).const_mul c) using 1
    · rfl
    · rw [Real.log_rpow ht₀]
      dsimp only [D]
      field_simp [hβ.ne', (Real.log_pos ht₁).ne']
  refine abs_primeCountAP_sub_le_of_thetaAP q a hu hux hA hB fun t ht ↦ ?_
  have ht₁ := hu.trans_le ht.1
  have hgap := (psiAP_sub_thetaAP_le q a t).trans (psi_sub_theta_le ht₁.le)
  have hmono : 2 * sqrt t * log t ≤ 2 * sqrt x * log x := by
    gcongr <;> first | exact (Real.log_pos ht₁).le | exact ht.2
  calc
    |thetaAP q a t - A t| ≤ |psiAP q a t - A t| + (psiAP q a t - thetaAP q a t) := by
      have habs : |thetaAP q a t - psiAP q a t| = psiAP q a t - thetaAP q a t := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (thetaAP_le_psiAP q a t))]
      simpa only [habs, add_comm] using abs_sub_le (thetaAP q a t) (psiAP q a t) (A t)
    _ ≤ ε * A t + 2 * sqrt x * log x := add_le_add (h t ht) (hgap.trans hmono)

end Chebyshev
