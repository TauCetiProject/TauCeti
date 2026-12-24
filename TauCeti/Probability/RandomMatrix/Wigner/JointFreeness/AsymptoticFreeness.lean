/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.FreeProbability.Distribution.Convergence
public import TauCeti.Probability.FreeProbability.Law.Basic
public import TauCeti.Probability.FreeProbability.Semicircular.System
public import TauCeti.Probability.RandomMatrix.Wigner.Basic
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.Analysis.Normed.Ring.WordDifference
import TauCeti.Probability.FreeProbability.Distribution.Limit
import TauCeti.Probability.FreeProbability.Semicircular.SchwingerDyson
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.RandomMatrix.SpectralMeasure.Moments
import TauCeti.Probability.RandomMatrix.Wigner.AsymptoticFreeness
import TauCeti.Probability.RandomMatrix.Wigner.JointFreeness.SchwingerDyson
import TauCeti.Probability.RandomMatrix.Wigner.Trace.Integrability

/-!
# Asymptotic freeness of Wigner matrices and deterministic matrices

Let `W a`, `a : κ`, be independent Wigner matrices of size `n` with centred entries of variances
`s a` above the diagonal and uniformly bounded moments, and let `D n j`, `j : ι`, be deterministic
matrices of size `n` with operator norms bounded in `n`. Suppose that the matrices `D n j` have a
joint limit `d` in moments, under the normalized traces. Then almost surely the matrices of both
families have a joint limit in moments: the family `σ`, `d`, where `σ` is a free family of
semicircular elements of variances `s a`, free from `d`. In other words, the Wigner matrices are
asymptotically free from the deterministic matrices, almost surely.

If the deterministic matrices converge in star moments, then the two families converge jointly in
star moments. By the method of moments, the empirical spectral measure of every self-adjoint star
polynomial in the matrices of both families then converges weakly, almost surely. Examples are the
deformed Wigner matrix `W + D` and the matrix `W * D * W` for a self-adjoint `D`.

The proof identifies the limits by the Schwinger–Dyson equation. By
`TauCeti.norm_integral_normalized_trace_wignerMatrix_mul_list_prod_sub_le` the expected normalized
traces satisfy it up to an error that vanishes with the dimension, the limiting moments satisfy it
exactly (`TauCeti.IsSemicircularSystem.apply_mul_list_prod`), and it determines the moments of the
words by induction on their length. The variances of the normalized traces are summable in `n`,
which gives the almost sure convergence.

## Main results

* `TauCeti.tendsto_inv_mul_integral_trace_list_prod_sumElim_wignerMatrix`: convergence of the
  expected normalized trace of every word.
* `TauCeti.ae_tendstoInMoments_sumElim_wignerMatrix`: almost sure asymptotic freeness.
* `TauCeti.ae_tendstoInStarMoments_sumElim_wignerMatrix`: the same statement in star moments.
* `TauCeti.ae_tendsto_spectralMeasure_lift_sumElim_wignerMatrix`: almost sure weak convergence of
  the empirical spectral measures of self-adjoint star polynomials.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Theorems 5.4.2 and 5.4.5.
* K. Dykema, *On certain free product factors via an extended matrix model*, J. Funct. Anal. 112
  (1993), 31–60.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset Filter
open scoped Topology ComplexOrder Matrix.Norms.L2Operator

namespace TauCeti

section Limit

variable {Ω κ ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The covariance of two square integrable complex random variables is at most the average of their
variances. -/
private theorem norm_integral_mul_sub_integral_mul_integral_le [IsProbabilityMeasure P]
    {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ‖∫ ω, f ω * g ω ∂P - (∫ ω, f ω ∂P) * ∫ ω, g ω ∂P‖ ≤
      (∫ ω, ‖f ω - ∫ ω', f ω' ∂P‖ ^ 2 ∂P + ∫ ω, ‖g ω - ∫ ω', g ω' ∂P‖ ^ 2 ∂P) / 2 := by
  have hf₁ := hf.integrable one_le_two
  have hg₁ := hg.integrable one_le_two
  have hfg : Integrable (fun ω ↦ f ω * g ω) P := hf.integrable_mul hg
  set a := ∫ ω, f ω ∂P
  set b := ∫ ω, g ω ∂P
  have hf₀ : Integrable (fun ω ↦ ‖f ω - a‖ ^ 2) P :=
    (hf.sub (memLp_const a)).integrable_norm_pow two_ne_zero
  have hg₀ : Integrable (fun ω ↦ ‖g ω - b‖ ^ 2) P :=
    (hg.sub (memLp_const b)).integrable_norm_pow two_ne_zero
  have hcov : ∫ ω, f ω * g ω ∂P - a * b = ∫ ω, (f ω - a) * (g ω - b) ∂P := by
    have h := integral_sub (hfg.sub (hg₁.const_mul a)) ((hf₁.mul_const b).sub
      (integrable_const (a * b)))
    simp only [Pi.sub_apply] at h
    simp only [sub_mul, mul_sub]
    rw [h, integral_sub hfg (hg₁.const_mul a), integral_sub (hf₁.mul_const b)
      (integrable_const _), integral_const_mul, integral_mul_const, integral_const]
    simp [a, b]
  rw [hcov, ← integral_add hf₀ hg₀, ← integral_div]
  refine norm_integral_le_of_norm_le ((hf₀.fun_add hg₀).div_const 2) (.of_forall fun ω ↦ ?_)
  rw [norm_mul]
  linarith [two_mul_le_add_sq ‖f ω - a‖ ‖g ω - b‖]

/-- **The Schwinger–Dyson equations determine the limits.** Let `T n w` be square integrable random
variables indexed by the words `w` in two families of letters, invariant under cyclic rotation of
the word, whose variances tend to zero. Suppose that their expectations satisfy asymptotically the
Schwinger–Dyson equations with coefficients `C` in the letters of the first family, that `m` is
invariant under rotation and satisfies these equations exactly, and that the expectations of the
words in the second family converge to `m`. Then the expectation of every word converges to `m`. -/
private theorem tendsto_integral_of_schwingerDyson [IsProbabilityMeasure P]
    {T : ℕ → List (κ ⊕ ι) → Ω → ℂ} {C : κ → κ → ℂ} {m : List (κ ⊕ ι) → ℂ}
    (hT : ∀ n w, MemLp (T n w) 2 P) (hTc : ∀ n u v, T n (u ++ v) = T n (v ++ u))
    (hmc : ∀ u v, m (u ++ v) = m (v ++ u))
    (hTs : ∀ a w, Tendsto (fun n ↦ ∫ ω, T n (.inl a :: w) ω ∂P -
      ∑ i : Fin w.length, Sum.elim (fun b ↦ C a b) 0 (w.get i) *
        ∫ ω, T n (w.take i) ω * T n (w.drop (i + 1)) ω ∂P) atTop (𝓝 0))
    (hms : ∀ a w, m (.inl a :: w) = ∑ i : Fin w.length, Sum.elim (fun b ↦ C a b) 0 (w.get i) *
      (m (w.take i) * m (w.drop (i + 1))))
    (hvar : ∀ w, Tendsto (fun n ↦ ∫ ω, ‖T n w ω - ∫ ω', T n w ω' ∂P‖ ^ 2 ∂P) atTop (𝓝 0))
    (hd : ∀ u : List ι, Tendsto (fun n ↦ ∫ ω, T n (u.map .inr) ω ∂P) atTop
      (𝓝 (m (u.map .inr)))) (w : List (κ ⊕ ι)) :
    Tendsto (fun n ↦ ∫ ω, T n w ω ∂P) atTop (𝓝 (m w)) := by
  induction hL : w.length using Nat.strong_induction_on generalizing w with
  | _ L ih =>
  by_cases h : ∃ a, .inl a ∈ w
  · -- Rotate the word so that it begins with a letter of the first family.
    obtain ⟨a, ha⟩ := h
    obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
    simp only [hTc _ u, hmc u, List.cons_append]
    set w' := v ++ u with hw'
    have hlen : w'.length < L := by
      simp only [hw', List.length_append, List.length_cons] at hL ⊢
      omega
    rw [hms]
    have hprod (i : Fin w'.length) : Tendsto (fun n ↦
        ∫ ω, T n (w'.take i) ω * T n (w'.drop (i + 1)) ω ∂P) atTop
          (𝓝 (m (w'.take i) * m (w'.drop (i + 1)))) := by
      have hcov : Tendsto (fun n ↦ ∫ ω, T n (w'.take i) ω * T n (w'.drop (i + 1)) ω ∂P -
          (∫ ω, T n (w'.take i) ω ∂P) * ∫ ω, T n (w'.drop (i + 1)) ω ∂P) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n ↦ norm_integral_mul_sub_integral_mul_integral_le (hT n _) (hT n _))
          (by simpa using ((hvar (w'.take i)).add (hvar (w'.drop (i + 1)))).div_const 2)
      have h₁ := ih _ (lt_of_le_of_lt (by simp [i.isLt.le]) hlen) (w'.take i) rfl
      have h₂ := ih _ (lt_of_le_of_lt (by simp) hlen) (w'.drop (i + 1)) rfl
      simpa only [sub_add_cancel, zero_add] using hcov.add (h₁.mul h₂)
    simpa only [sub_add_cancel, zero_add] using
      (hTs a w').add (tendsto_finsetSum univ fun i _ ↦
        (hprod i).const_mul (Sum.elim (fun b ↦ C a b) 0 (w'.get i)))
  · -- A word in the second family alone.
    obtain ⟨u, rfl⟩ : w ∈ Set.range (List.map (Sum.inr : ι → κ ⊕ ι)) := by
      rw [Set.range_list_map]
      intro l hl
      rcases l with a | j
      · exact absurd ⟨a, hl⟩ h
      · exact ⟨j, rfl⟩
    exact hd u

end Limit

section Growth

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : ℕ → Ω → ℝ}

/-- A sequence of nonnegative random variables whose moments of every order are `O(n²)`. -/
private structure HasSquareGrowth (P : Measure Ω) (f : ℕ → Ω → ℝ) : Prop where
  nonneg (n : ℕ) (ω : Ω) : 0 ≤ f n ω
  integrable (q n : ℕ) : Integrable (fun ω ↦ f n ω ^ q) P
  integral_le (q : ℕ) : ∃ C, 0 ≤ C ∧ ∀ n, 0 < n → ∫ ω, f n ω ^ q ∂P ≤ C * (n : ℝ) ^ 2

private theorem one_le_sq_cast {n : ℕ} (hn : 0 < n) : 1 ≤ (n : ℝ) ^ 2 :=
  one_le_pow₀ (by exact_mod_cast hn)

/-- It suffices to dominate the moments of even positive order. -/
private theorem HasSquareGrowth.of_pow_two_mul_le [IsProbabilityMeasure P]
    (h0 : ∀ n ω, 0 ≤ f n ω) (hm : ∀ n, AEMeasurable (f n) P)
    (h : ∀ q ≠ 0, ∃ G : ℕ → Ω → ℝ, (∀ n ω, f n ω ^ (2 * q) ≤ G n ω) ∧
      (∀ n, Integrable (G n) P) ∧ ∃ C, 0 ≤ C ∧ ∀ n, 0 < n → ∫ ω, G n ω ∂P ≤ C * (n : ℝ) ^ 2) :
    HasSquareGrowth P f := by
  have key (q : ℕ) : ∃ G : ℕ → Ω → ℝ, (∀ n ω, f n ω ^ q ≤ G n ω) ∧
      (∀ n, Integrable (G n) P) ∧ ∃ C, 0 ≤ C ∧ ∀ n, 0 < n → ∫ ω, G n ω ∂P ≤ C * (n : ℝ) ^ 2 := by
    obtain ⟨G, hG, hGi, C, hC, hGC⟩ := h (q + 1) q.succ_ne_zero
    refine ⟨fun n ω ↦ 1 + G n ω, fun n ω ↦ ?_, fun n ↦ (integrable_const 1).add (hGi n), 1 + C,
      by positivity, fun n hn ↦ ?_⟩
    · have hG0 : 0 ≤ G n ω := (pow_nonneg (h0 n ω) _).trans (hG n ω)
      rcases le_total (f n ω) 1 with h1 | h1
      · linarith [pow_le_one₀ (h0 n ω) h1 (n := q)]
      · linarith [pow_le_pow_right₀ h1 (by omega : q ≤ 2 * (q + 1)), hG n ω]
    · rw [integral_add (integrable_const _) (hGi n)]
      have h1 : ∫ _ω, (1 : ℝ) ∂P = 1 := by simp
      rw [h1, add_mul, one_mul]
      exact add_le_add (one_le_sq_cast hn) (hGC n hn)
  have hi (q n : ℕ) : Integrable (fun ω ↦ f n ω ^ q) P := by
    obtain ⟨G, hG, hGi, -⟩ := key q
    exact (hGi n).mono' ((hm n).pow_const q).aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (h0 n ω) _)]
      exact hG n ω)
  refine ⟨h0, hi, fun q ↦ ?_⟩
  obtain ⟨G, hG, hGi, C, hC, hGC⟩ := key q
  exact ⟨C, hC, fun n hn ↦ (integral_mono (hi q n) (hGi n) (hG n)).trans (hGC n hn)⟩

private theorem HasSquareGrowth.const [IsProbabilityMeasure P] {c : ℝ} (hc : 0 ≤ c) :
    HasSquareGrowth P fun _ _ ↦ c :=
  ⟨fun _ _ ↦ hc, fun _ _ ↦ integrable_const _, fun q ↦ ⟨c ^ q, by positivity, fun n hn ↦ by
    simpa using le_mul_of_one_le_right (pow_nonneg hc q) (one_le_sq_cast hn)⟩⟩

private theorem HasSquareGrowth.add [IsProbabilityMeasure P] (hf : HasSquareGrowth P f)
    (hg : HasSquareGrowth P g) : HasSquareGrowth P fun n ω ↦ f n ω + g n ω := by
  refine .of_pow_two_mul_le (fun n ω ↦ add_nonneg (hf.nonneg n ω) (hg.nonneg n ω))
    (fun n ↦ ?_) fun q _ ↦ ⟨fun n ω ↦ 2 ^ (2 * q - 1) * (f n ω ^ (2 * q) + g n ω ^ (2 * q)),
      fun n ω ↦ add_pow_le (hf.nonneg n ω) (hg.nonneg n ω) _,
      fun n ↦ ((hf.integrable _ n).add (hg.integrable _ n)).const_mul _, ?_⟩
  · simpa only [pow_one] using
      ((hf.integrable 1 n).fun_add (hg.integrable 1 n)).aestronglyMeasurable.aemeasurable
  · obtain ⟨C, hC, hfC⟩ := hf.integral_le (2 * q)
    obtain ⟨C', hC', hgC⟩ := hg.integral_le (2 * q)
    refine ⟨2 ^ (2 * q - 1) * (C + C'), by positivity, fun n hn ↦ ?_⟩
    rw [integral_const_mul, integral_add (hf.integrable _ n) (hg.integrable _ n), mul_assoc,
      add_mul]
    gcongr
    exacts [hfC n hn, hgC n hn]

private theorem HasSquareGrowth.sum [IsProbabilityMeasure P] {κ : Type*} (s : Finset κ)
    {F : κ → ℕ → Ω → ℝ} (hF : ∀ a, HasSquareGrowth P (F a)) :
    HasSquareGrowth P fun n ω ↦ ∑ a ∈ s, F a n ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasSquareGrowth.const (P := P) le_rfl
  | insert a s ha ih => simpa only [sum_insert ha] using (hF a).add ih

/-- The supremum norms of vectors of at most `n²` random variables with uniformly bounded
moments. -/
private theorem hasSquareGrowth_norm_pi [IsProbabilityMeasure P] {I : ℕ → Type}
    [∀ n, Fintype (I n)] (hI : ∀ n, Fintype.card (I n) ≤ n ^ 2) {X : ∀ n, I n → Ω → ℂ}
    (hX : ∀ (q : ℕ) n i, MemLp (X n i) q P)
    (hB : ∀ q : ℕ, ∃ B, ∀ n i, ∫ ω, ‖X n i ω‖ ^ q ∂P ≤ B) :
    HasSquareGrowth P fun n ω ↦ ‖fun i ↦ X n i ω‖ := by
  refine .of_pow_two_mul_le (fun n ω ↦ norm_nonneg _) (fun n ↦ ?_) fun q hq ↦
    ⟨fun n ω ↦ ∑ i, ‖X n i ω‖ ^ (2 * q),
      fun n ω ↦ Pi.norm_pow_le_sum_norm_pow _ (by omega), fun n ↦ ?_, ?_⟩
  · exact (aemeasurable_pi_iff.2 fun i ↦ (hX 1 n i).aestronglyMeasurable.aemeasurable).norm
  · exact integrable_finsetSum _ fun i _ ↦ (hX (2 * q) n i).integrable_norm_pow (by omega)
  · obtain ⟨B, hB⟩ := hB (2 * q)
    refine ⟨|B|, abs_nonneg B, fun n _ ↦ ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ (hX (2 * q) n i).integrable_norm_pow (by omega)]
    refine (sum_le_card_nsmul _ _ |B| fun i _ ↦ (hB n i).trans (le_abs_self B)).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    gcongr
    exact_mod_cast hI n

/-- Square growth of all moments gives growth of order `n^(1/4)` of all moments. -/
private theorem HasSquareGrowth.exists_integral_pow_le [IsProbabilityMeasure P]
    (hf : HasSquareGrowth P f) (q : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ n, 0 < n → ∫ ω, f n ω ^ q ∂P ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, hfC⟩ := hf.integral_le (q * 8)
  refine ⟨1 + C, by positivity, fun n hn ↦ ?_⟩
  set L := (n : ℝ) ^ (1 / 4 : ℝ)
  have hL : 0 < L := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hL8 : L ^ 8 = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg, ← Real.rpow_natCast]
    norm_num
  have hpt (ω : Ω) : f n ω ^ q ≤ L + (L ^ 7)⁻¹ * f n ω ^ (q * 8) := by
    have ht : 0 ≤ f n ω ^ q := pow_nonneg (hf.nonneg n ω) q
    rw [pow_mul]
    rcases le_total (f n ω ^ q) L with h | h
    · linarith [mul_nonneg (inv_nonneg.2 (pow_nonneg hL.le 7)) (pow_nonneg ht 8)]
    · have : f n ω ^ q ≤ (L ^ 7)⁻¹ * (f n ω ^ q) ^ 8 := by
        rw [inv_mul_eq_div, le_div_iff₀ (by positivity), pow_succ' _ 7]
        gcongr
      linarith
  calc _ ≤ ∫ ω, L + (L ^ 7)⁻¹ * f n ω ^ (q * 8) ∂P :=
        integral_mono (hf.integrable q n)
          ((integrable_const L).add ((hf.integrable _ n).const_mul _)) hpt
    _ = L + (L ^ 7)⁻¹ * ∫ ω, f n ω ^ (q * 8) ∂P := by
        rw [integral_add (integrable_const L) ((hf.integrable _ n).const_mul _), integral_const_mul]
        simp
    _ ≤ L + (L ^ 7)⁻¹ * (C * L ^ 8) := by
        rw [hL8]
        gcongr
        exact hfC n hn
    _ = (1 + C) * L := by field_simp

private theorem HasSquareGrowth.tendsto_inv_sqrt_mul_integral_pow [IsProbabilityMeasure P]
    (hf : HasSquareGrowth P f) (q : ℕ) :
    Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹ * ∫ ω, f n ω ^ q ∂P) atTop (𝓝 0) := by
  obtain ⟨C, -, hfC⟩ := hf.exists_integral_pow_le q
  have hlim : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul C
  refine squeeze_zero' (.of_forall fun n ↦ mul_nonneg (by positivity)
    (integral_nonneg fun ω ↦ pow_nonneg (hf.nonneg n ω) q)) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc _ ≤ (Real.sqrt n)⁻¹ * (C * (n : ℝ) ^ (1 / 4 : ℝ)) := by gcongr; exact hfC n hn
    _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn'.le, mul_left_comm, ← Real.rpow_add hn']
        norm_num

private theorem HasSquareGrowth.summable_inv_sq_mul_integral_pow [IsProbabilityMeasure P]
    (hf : HasSquareGrowth P f) (q : ℕ) :
    Summable fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 2 * ∫ ω, f n ω ^ q ∂P := by
  obtain ⟨C, -, hfC⟩ := hf.exists_integral_pow_le q
  refine .of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity)
    (integral_nonneg fun ω ↦ pow_nonneg (hf.nonneg n ω) q)) (fun n ↦ ?_)
    ((Real.summable_nat_rpow.2 (by norm_num : (-(7 / 4) : ℝ) < -1)).mul_left C)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (by norm_num : (-(7 / 4) : ℝ) ≠ 0)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc _ ≤ (n : ℝ)⁻¹ ^ 2 * (C * (n : ℝ) ^ (1 / 4 : ℝ)) := by gcongr; exact hfC n hn
    _ = _ := by
        rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hn'.le, mul_left_comm,
          ← Real.rpow_add hn']
        norm_num

end Growth

section Wigner

variable {Ω κ ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : κ → StrictUpper → Ω → ℂ} {η : κ → ℕ → Ω → ℝ} {s : κ → ℝ}

/-- The hypotheses on the entries of a family of Wigner arrays: joint independence, centred strictly
upper entries of second absolute moments `s a`, and uniformly bounded moments. -/
private structure IsWignerFamily (P : Measure Ω) (ξ : κ → StrictUpper → Ω → ℂ)
    (η : κ → ℕ → Ω → ℝ) (s : κ → ℝ) : Prop where
  indep : iIndepFun
    (fun r : κ × (StrictUpper ⊕ ℕ) ↦ Sum.elim (ξ r.1) (fun i ω ↦ (η r.1 i ω : ℂ)) r.2) P
  integral_eq_zero (a : κ) (ij : StrictUpper) : ∫ ω, ξ a ij ω ∂P = 0
  integral_sq (a : κ) (ij : StrictUpper) : ∫ ω, ‖ξ a ij ω‖ ^ 2 ∂P = s a
  memLp_upper (k : ℕ) (a : κ) (ij : StrictUpper) : MemLp (ξ a ij) k P
  memLp_diag (k : ℕ) (a : κ) (i : ℕ) : MemLp (η a i) k P
  bound (k : ℕ) : ∃ B, (∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ k ∂P ≤ B) ∧ ∀ a i, ∫ ω, ‖η a i ω‖ ^ k ∂P ≤ B

namespace IsWignerFamily

private theorem comp {κ' : Type*} (h : IsWignerFamily P ξ η s) {r : κ' → κ}
    (hr : Function.Injective r) : IsWignerFamily P (ξ ∘ r) (η ∘ r) (s ∘ r) where
  indep := h.indep.precomp (g := Prod.map r id) (hr.prodMap Function.injective_id)
  integral_eq_zero a := h.integral_eq_zero (r a)
  integral_sq a := h.integral_sq (r a)
  memLp_upper k a := h.memLp_upper k (r a)
  memLp_diag k a := h.memLp_diag k (r a)
  bound k := (h.bound k).imp fun _ hB ↦ ⟨fun a ↦ hB.1 (r a), fun a ↦ hB.2 (r a)⟩

/-- The operator norms of the Wigner matrices of a family have moments `O(n²)`. -/
private theorem hasSquareGrowth_norm (h : IsWignerFamily P ξ η s) (a : κ) :
    HasSquareGrowth P fun n ω ↦ ‖wignerMatrix (ξ a) (η a) n ω‖ := by
  classical
  have : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  have hint (q n : ℕ) : Integrable (fun ω ↦ (wignerMatrix (ξ a) (η a) n ω ^ (2 * q)).trace) P :=
    integrable_trace_pow_wignerMatrix (fun _ ↦ inferInstance) (fun ij _ ↦ h.memLp_upper _ a ij)
      fun i _ ↦ h.memLp_diag _ a i
  refine .of_pow_two_mul_le (fun n ω ↦ norm_nonneg _) (fun n ↦ (aemeasurable_wignerMatrix
    (fun ij _ ↦ (h.memLp_upper 1 a ij).aestronglyMeasurable.aemeasurable)
      fun i _ ↦ (h.memLp_diag 1 a i).aestronglyMeasurable.aemeasurable).norm) fun q hq ↦
    ⟨fun n ω ↦ (wignerMatrix (ξ a) (η a) n ω ^ (2 * q)).trace.re,
      fun n ω ↦ (wignerMatrix_isHermitian (ξ a) (η a) ω
        n).l2_opNorm_pow_two_mul_le_re_trace_pow_two_mul q fun h ↦ absurd h hq,
      fun n ↦ (hint q n).re, ?_⟩
  -- The expected normalized traces of the powers converge, so they are bounded.
  obtain ⟨B, hBξ, hBη⟩ := h.bound (2 * q)
  have hlim := tendsto_inv_mul_integral_trace_list_ofFn_wignerMatrix h.indep h.integral_eq_zero
    h.integral_sq (h.memLp_upper (2 * q)) (h.memLp_diag (2 * q)) hBξ hBη fun _ ↦ a
  simp only [List.ofFn_const, List.prod_replicate] at hlim
  obtain ⟨C, hC⟩ := hlim.norm.bddAbove_range
  have hC' (n : ℕ) := hC (Set.mem_range_self n)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC' 0)
  refine ⟨C, hC0, fun n hn ↦ ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle := hC' n
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity)] at hle
  calc _ = (∫ ω, (wignerMatrix (ξ a) (η a) n ω ^ (2 * q)).trace ∂P).re := integral_re (hint q n)
    _ ≤ n * C := (Complex.re_le_norm _).trans hle
    _ ≤ n * n * C := by gcongr; exact le_mul_of_one_le_left (by positivity) hn'
    _ = _ := by ring

end IsWignerFamily

/-- A common bound for the coordinates of size `n` and the operator norms of the Wigner matrices of
a finite family, and for a constant `K`. -/
private noncomputable def envelope [Fintype κ] (ξ : κ → StrictUpper → Ω → ℂ) (η : κ → ℕ → Ω → ℝ)
    (K : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  1 + |K| + ∑ a, (‖wignerMatrix (ξ a) (η a) n ω‖ + (‖fun u : FinStrictUpper n ↦
    ξ a u.toStrictUpper ω‖ + ‖fun i : Fin n ↦ (η a i ω : ℂ)‖))

private theorem hasSquareGrowth_envelope [Fintype κ] (h : IsWignerFamily P ξ η s) (K : ℝ) :
    HasSquareGrowth P (envelope ξ η K) := by
  have : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  refine (HasSquareGrowth.const (by positivity)).add (.sum univ fun a ↦
    (h.hasSquareGrowth_norm a).add (.add ?_ ?_))
  · refine hasSquareGrowth_norm_pi (I := FinStrictUpper) (X := fun n u ↦ ξ a u.toStrictUpper)
      (fun n ↦ ?_) (fun q n u ↦ h.memLp_upper q a _)
      fun q ↦ (h.bound q).imp fun B hB n u ↦ hB.1 a _
    rw [card_finStrictUpper, Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  · refine hasSquareGrowth_norm_pi (I := Fin) (X := fun n i ω ↦ (η a i ω : ℂ))
      (fun n ↦ by simpa using Nat.le_self_pow two_ne_zero n)
      (fun q n i ↦ (h.memLp_diag q a _).ofReal)
      fun q ↦ (h.bound q).imp fun B hB n i ↦ by simpa using hB.2 a i

omit [MeasurableSpace Ω] in
private theorem one_add_abs_le_envelope [Fintype κ] (K : ℝ) (n : ℕ) (ω : Ω) :
    1 + |K| ≤ envelope ξ η K n ω :=
  le_add_of_nonneg_right (sum_nonneg fun a _ ↦ by positivity)

omit [MeasurableSpace Ω] in
private theorem add_le_envelope [Fintype κ] (K : ℝ) (n : ℕ) (ω : Ω) (a : κ) :
    ‖wignerMatrix (ξ a) (η a) n ω‖ + (‖fun u : FinStrictUpper n ↦ ξ a u.toStrictUpper ω‖ +
      ‖fun i : Fin n ↦ (η a i ω : ℂ)‖) ≤ envelope ξ η K n ω :=
  (single_le_sum (f := fun a ↦ ‖wignerMatrix (ξ a) (η a) n ω‖ + (‖fun u : FinStrictUpper n ↦
    ξ a u.toStrictUpper ω‖ + ‖fun i : Fin n ↦ (η a i ω : ℂ)‖)) (fun a _ ↦ by positivity)
      (mem_univ a)).trans (le_add_of_nonneg_left (by positivity))

/-- The normalized trace of a word in the Wigner matrices and the deterministic matrices. -/
private noncomputable def wordTrace (ξ : κ → StrictUpper → Ω → ℂ) (η : κ → ℕ → Ω → ℝ)
    (D : ∀ n : ℕ, ι → Matrix (Fin n) (Fin n) ℂ) (n : ℕ) (w : List (κ ⊕ ι)) (ω : Ω) : ℂ :=
  (n : ℂ)⁻¹ * (w.map (Sum.elim (fun a ↦ wignerMatrix (ξ a) (η a) n ω) (D n))).prod.trace

variable {D : ∀ n : ℕ, ι → Matrix (Fin n) (Fin n) ℂ} {K : ℝ}

omit [MeasurableSpace Ω] in
private theorem norm_wordTrace_le [Fintype κ] (hD : ∀ n j, ‖D n j‖ ≤ K) (n : ℕ)
    (w : List (κ ⊕ ι)) (ω : Ω) : ‖wordTrace ξ η D n w ω‖ ≤ envelope ξ η K n ω ^ w.length := by
  have h := norm_normalized_trace_le_l2_opNorm
    (w.map (Sum.elim (fun a ↦ wignerMatrix (ξ a) (η a) n ω) (D n))).prod
  rw [Fintype.card_fin] at h
  refine h.trans (List.norm_prod_map_le_pow_length l2_opNorm_one_le fun l _ ↦ ?_)
  rcases l with a | j
  · exact (le_add_of_nonneg_right (by positivity)).trans (add_le_envelope K n ω a)
  · exact ((hD n j).trans (by linarith [le_abs_self K])).trans (one_add_abs_le_envelope K n ω)

private theorem memLp_wordTrace [Finite κ] (h : IsWignerFamily P ξ η s)
    (hD : ∀ n j, ‖D n j‖ ≤ K) (n : ℕ) (w : List (κ ⊕ ι)) : MemLp (wordTrace ξ η D n w) 2 P := by
  cases nonempty_fintype κ
  have hm : AEStronglyMeasurable (fun ω ↦
      (w.map (Sum.elim (fun a ↦ wignerMatrix (ξ a) (η a) n ω) (D n))).prod) P := by
    induction w with
    | nil => simpa using aestronglyMeasurable_const
    | cons l w ih =>
      simp only [List.map_cons, List.prod_cons]
      refine .mul ?_ ih
      rcases l with a | j
      · exact (aemeasurable_wignerMatrix
          (fun ij _ ↦ (h.memLp_upper 1 a ij).aestronglyMeasurable.aemeasurable)
          fun i _ ↦ (h.memLp_diag 1 a i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      · exact aestronglyMeasurable_const
  have hm' : AEStronglyMeasurable (wordTrace ξ η D n w) P :=
    ((continuous_id.matrix_trace).comp_aestronglyMeasurable hm).const_mul _
  refine (memLp_two_iff_integrable_sq_norm hm').2 <|
    ((hasSquareGrowth_envelope h K).integrable (w.length * 2) n).mono' (hm'.norm.pow 2)
      (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_wordTrace_le hD n w ω) 2

omit [MeasurableSpace Ω] in
private theorem envelope_bounds [Fintype κ] (hD : ∀ n j, ‖D n j‖ ≤ K) (n : ℕ) :
    (∀ ω, 1 ≤ envelope ξ η K n ω) ∧
    (∀ a (u : FinStrictUpper n) ω, ‖ξ a u.toStrictUpper ω‖ ≤ envelope ξ η K n ω) ∧
    (∀ a (i : Fin n) ω, ‖η a i ω‖ ≤ envelope ξ η K n ω) ∧
    (∀ a ω, ‖wignerMatrix (ξ a) (η a) n ω‖ ≤ envelope ξ η K n ω) ∧
    ∀ j ω, ‖D n j‖ ≤ envelope ξ η K n ω := by
  refine ⟨fun ω ↦ ?_, fun a u ω ↦ ?_, fun a i ω ↦ ?_, fun a ω ↦ ?_, fun j ω ↦ ?_⟩
  · exact (le_add_of_nonneg_right (abs_nonneg K)).trans (one_add_abs_le_envelope K n ω)
  · have h₁ := norm_le_pi_norm (fun u : FinStrictUpper n ↦ ξ a u.toStrictUpper ω) u
    have h₂ := add_le_envelope (ξ := ξ) (η := η) K n ω a
    linarith [norm_nonneg (wignerMatrix (ξ a) (η a) n ω), norm_nonneg fun i : Fin n ↦ (η a i ω : ℂ)]
  · have h₁ := norm_le_pi_norm (fun i : Fin n ↦ (η a i ω : ℂ)) i
    have h₂ := add_le_envelope (ξ := ξ) (η := η) K n ω a
    rw [Complex.norm_real] at h₁
    linarith [norm_nonneg (wignerMatrix (ξ a) (η a) n ω),
      norm_nonneg fun u : FinStrictUpper n ↦ ξ a u.toStrictUpper ω]
  · exact (le_add_of_nonneg_right (by positivity)).trans (add_le_envelope K n ω a)
  · exact ((hD n j).trans (by linarith [le_abs_self K])).trans (one_add_abs_le_envelope K n ω)

/-- The variances of the normalized trace of a word are summable in the size of the matrices. -/
private theorem summable_integral_norm_wordTrace_sub_sq [Finite κ] (h : IsWignerFamily P ξ η s)
    (hD : ∀ n j, ‖D n j‖ ≤ K) (w : List (κ ⊕ ι)) :
    Summable fun n ↦ ∫ ω, ‖wordTrace ξ η D n w ω - ∫ ω', wordTrace ξ η D n w ω' ∂P‖ ^ 2 ∂P := by
  cases nonempty_fintype κ
  have : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  have hE := hasSquareGrowth_envelope h K
  refine .of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ by positivity) (fun n ↦ ?_)
    ((hE.summable_inv_sq_mul_integral_pow (4 * w.length + 2)).mul_left
      (4 * (w.length : ℝ) ^ 2 * (1 + 8 * Fintype.card κ * (w.length : ℝ) ^ 2) *
        3 ^ (4 * w.length + 2)))
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := envelope_bounds (ξ := ξ) (η := η) hD n
  refine (integral_norm_normalized_trace_list_prod_sub_integral_sq_le h.indep
    (fun a ij ↦ (h.memLp_upper 1 a ij).aestronglyMeasurable.aemeasurable)
    (fun a i ↦ (h.memLp_diag 1 a i).aestronglyMeasurable.aemeasurable) h₁ h₂ h₃ h₄ h₅
    (fun q ↦ hE.integrable q n) w).trans_eq ?_
  simp only [mul_pow, integral_const_mul]
  ring

/-- The normalized traces of words satisfy the Schwinger–Dyson equations asymptotically. -/
private theorem tendsto_integral_wordTrace_cons_sub [Finite κ] [DecidableEq κ]
    (h : IsWignerFamily P ξ η s) (hD : ∀ n j, ‖D n j‖ ≤ K) (a : κ) (w : List (κ ⊕ ι)) :
    Tendsto (fun n ↦ ∫ ω, wordTrace ξ η D n (.inl a :: w) ω ∂P -
      ∑ i : Fin w.length, Sum.elim (fun b ↦ diagonal (fun c ↦ (s c : ℂ)) a b) 0 (w.get i) *
        ∫ ω, wordTrace ξ η D n (w.take i) ω * wordTrace ξ η D n (w.drop (i + 1)) ω ∂P)
      atTop (𝓝 0) := by
  cases nonempty_fintype κ
  have : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  have hE := hasSquareGrowth_envelope h K
  have hlim := (hE.tendsto_inv_sqrt_mul_integral_pow (2 * w.length + 2)).const_mul
    ((8 * w.length ^ 2 + 16 * w.length ^ 2 * s a + 2 * w.length * s a + 2) *
      3 ^ (2 * w.length + 2))
  rw [mul_zero] at hlim
  refine squeeze_zero_norm (fun n ↦ ?_) hlim
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := envelope_bounds (ξ := ξ) (η := η) hD n
  refine (norm_integral_normalized_trace_wignerMatrix_mul_list_prod_sub_le h.indep
    (fun a ij ↦ (h.memLp_upper 1 a ij).aestronglyMeasurable.aemeasurable)
    (fun a i ↦ (h.memLp_diag 1 a i).aestronglyMeasurable.aemeasurable) h₁ h₂ h₃ h₄ h₅
    (fun q ↦ hE.integrable q n) (h.integral_eq_zero a) (h.integral_sq a) w).trans_eq ?_
  simp only [mul_pow, integral_const_mul]
  ring

/-- Convergence of the normalized trace of one word, in expectation and almost surely, for a finite
family and deterministic matrices with a common bound. -/
private theorem tendsto_wordTrace_of_finite [Finite κ] [DecidableEq κ] {A : Type*} [Ring A]
    [Algebra ℂ A] {φ : A →ₗ[ℂ] ℂ} {σ : κ → A} {d : ι → A} (h : IsWignerFamily P ξ η s)
    (hD : ∀ n j, ‖D n j‖ ≤ K) (hσ : IsSemicircularSystem φ σ (diagonal fun a ↦ (s a : ℂ)))
    (hfree : IsFreelyIndependent φ
      ![Algebra.adjoin ℂ (Set.range σ), Algebra.adjoin ℂ (Set.range d)])
    (hd : TendstoInMoments (A := fun n : ℕ ↦ Matrix (Fin n) (Fin n) ℂ)
      (fun n ↦ (n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ) D atTop φ d) (w : List (κ ⊕ ι)) :
    Tendsto (fun n ↦ ∫ ω, wordTrace ξ η D n w ω ∂P) atTop (𝓝 (φ (w.map (Sum.elim σ d)).prod)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ wordTrace ξ η D n w ω) atTop
        (𝓝 (φ (w.map (Sum.elim σ d)).prod)) := by
  have : IsProbabilityMeasure P := h.indep.isProbabilityMeasure
  have hsum := summable_integral_norm_wordTrace_sub_sq h hD
  have hmem (w : List (κ ⊕ ι)) :
      (w.map (Sum.elim σ d)).prod ∈ Algebra.adjoin ℂ (Set.range (Sum.elim σ d)) :=
    Subalgebra.list_prod_mem _ fun x hx ↦ by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
      exact Algebra.subset_adjoin (Set.mem_range_self l)
  have hmean : Tendsto (fun n ↦ ∫ ω, wordTrace ξ η D n w ω ∂P) atTop
      (𝓝 (φ (w.map (Sum.elim σ d)).prod)) := by
    refine tendsto_integral_of_schwingerDyson (C := fun a b ↦ diagonal (fun c ↦ (s c : ℂ)) a b)
      (m := fun w ↦ φ (w.map (Sum.elim σ d)).prod) (memLp_wordTrace h hD) (fun n u v ↦ ?_)
      (fun u v ↦ ?_) (tendsto_integral_wordTrace_cons_sub h hD) (fun a w ↦ ?_)
      (fun w ↦ (hsum w).tendsto_atTop_zero) (fun u ↦ ?_) w
    · funext ω
      simp only [wordTrace, List.map_append, List.prod_append]
      rw [trace_mul_comm]
    · simp only [List.map_append, List.prod_append]
      exact hσ.apply_mul_comm_of_mem_adjoin hfree
        (fun x hx y hy ↦ hd.apply_mul_comm_of_mem_adjoin (.of_forall fun n x y ↦ by
          simp only [LinearMap.smul_apply, traceLinearMap_apply, trace_mul_comm x y]) hx hy)
        (hmem u) (hmem v)
    · simp only [List.map_cons, List.prod_cons, Sum.elim_inl, hσ.apply_mul_list_prod hfree a w,
        mul_assoc]
    · simpa only [wordTrace, List.map_map, Function.comp_def, Sum.elim_inr, integral_const,
        probReal_univ, one_smul, LinearMap.smul_apply, traceLinearMap_apply, smul_eq_mul]
        using tendstoInMoments_iff.1 hd u
  -- Chebyshev's inequality and the Borel–Cantelli lemma.
  refine ⟨hmean, ?_⟩
  filter_upwards [ae_tendsto_div_of_summable_integral_sq_div (b := 1)
    (fun n ↦ ((memLp_wordTrace h hD n w).sub (memLp_const _)).integrable_norm_pow two_ne_zero)
    (by simpa only [Pi.one_apply, one_pow, div_one, Pi.sub_apply] using hsum w)] with ω hω
  have h₀ := tendsto_zero_iff_norm_tendsto_zero.2
    (by simpa only [Pi.one_apply, div_one] using hω)
  simpa only [Pi.sub_apply, sub_add_cancel, zero_add] using h₀.add hmean

/-- Convergence of the normalized trace of one word whose letters come from finite subfamilies. -/
private theorem tendsto_wordTrace_map {κ' ι' : Type*} [Finite κ'] [Finite ι'] [DecidableEq κ]
    {e₁ : κ' → κ} (he₁ : Function.Injective e₁) (e₂ : ι' → ι)
    {A : Type*} [Ring A] [Algebra ℂ A]
    {φ : A →ₗ[ℂ] ℂ} {σ : κ → A} {d : ι → A} (h : IsWignerFamily P ξ η s)
    (hD : ∀ j, ∃ K, ∀ n, ‖D n j‖ ≤ K)
    (hσ : IsSemicircularSystem φ σ (diagonal fun a ↦ (s a : ℂ)))
    (hfree : IsFreelyIndependent φ
      ![Algebra.adjoin ℂ (Set.range σ), Algebra.adjoin ℂ (Set.range d)])
    (hd : TendstoInMoments (A := fun n : ℕ ↦ Matrix (Fin n) (Fin n) ℂ)
      (fun n ↦ (n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ) D atTop φ d) (w : List (κ' ⊕ ι')) :
    Tendsto (fun n ↦ ∫ ω, wordTrace ξ η D n (w.map (Sum.map e₁ e₂)) ω ∂P) atTop
        (𝓝 (φ ((w.map (Sum.map e₁ e₂)).map (Sum.elim σ d)).prod)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ wordTrace ξ η D n (w.map (Sum.map e₁ e₂)) ω) atTop
        (𝓝 (φ ((w.map (Sum.map e₁ e₂)).map (Sum.elim σ d)).prod)) := by
  classical
  choose K hK using hD
  obtain ⟨K₀, hK₀⟩ := (Set.finite_range (K ∘ e₂)).bddAbove
  have hσ' : IsSemicircularSystem φ (σ ∘ e₁) (diagonal fun a ↦ ((s ∘ e₁) a : ℂ)) := by
    have := hσ.comp e₁
    rwa [submatrix_diagonal _ _ he₁] at this
  have hfree' : IsFreelyIndependent φ
      ![Algebra.adjoin ℂ (Set.range (σ ∘ e₁)), Algebra.adjoin ℂ (Set.range (d ∘ e₂))] :=
    hfree.mono fun i ↦ by
      fin_cases i
      exacts [Algebra.adjoin_mono (Set.range_comp_subset_range _ _),
        Algebra.adjoin_mono (Set.range_comp_subset_range _ _)]
  have hword (n : ℕ) (ω : Ω) :
      wordTrace ξ η D n (w.map (Sum.map e₁ e₂)) ω =
        wordTrace (ξ ∘ e₁) (η ∘ e₁) (fun n j ↦ D n (e₂ j)) n w ω := by
    rw [wordTrace, wordTrace, List.map_map, Sum.elim_comp_map]
    rfl
  simpa only [hword, List.map_map, Sum.elim_comp_map] using
    tendsto_wordTrace_of_finite (h.comp he₁)
      (fun n j ↦ (hK _ n).trans (hK₀ (Set.mem_range_self j))) hσ' hfree' (hd.comp e₂) w

/-- Convergence of the normalized trace of one word, in expectation and almost surely. A word uses
finitely many letters, so the families may be infinite. -/
private theorem tendsto_wordTrace [DecidableEq κ] {A : Type*} [Ring A] [Algebra ℂ A]
    {φ : A →ₗ[ℂ] ℂ} {σ : κ → A} {d : ι → A} (h : IsWignerFamily P ξ η s)
    (hD : ∀ j, ∃ K, ∀ n, ‖D n j‖ ≤ K)
    (hσ : IsSemicircularSystem φ σ (diagonal fun a ↦ (s a : ℂ)))
    (hfree : IsFreelyIndependent φ
      ![Algebra.adjoin ℂ (Set.range σ), Algebra.adjoin ℂ (Set.range d)])
    (hd : TendstoInMoments (A := fun n : ℕ ↦ Matrix (Fin n) (Fin n) ℂ)
      (fun n ↦ (n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ) D atTop φ d) (w : List (κ ⊕ ι)) :
    Tendsto (fun n ↦ ∫ ω, wordTrace ξ η D n w ω ∂P) atTop (𝓝 (φ (w.map (Sum.elim σ d)).prod)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ wordTrace ξ η D n w ω) atTop
        (𝓝 (φ (w.map (Sum.elim σ d)).prod)) := by
  -- Restrict both families to the labels occurring in the word.
  have hfin₁ : Finite {a : κ // Sum.inl a ∈ w} :=
    (w.finite_toSet.preimage Sum.inl_injective.injOn).to_subtype
  have hfin₂ : Finite {j : ι // Sum.inr j ∈ w} :=
    (w.finite_toSet.preimage Sum.inr_injective.injOn).to_subtype
  obtain ⟨w', hw'⟩ : w ∈ Set.range (List.map (Sum.map (Subtype.val : {a // Sum.inl a ∈ w} → κ)
      (Subtype.val : {j // Sum.inr j ∈ w} → ι))) := by
    rw [Set.range_list_map]
    rintro (a | j) hl
    · exact ⟨.inl ⟨a, hl⟩, rfl⟩
    · exact ⟨.inr ⟨j, hl⟩, rfl⟩
  have := tendsto_wordTrace_map Subtype.val_injective Subtype.val h hD hσ hfree hd w'
  rwa [hw'] at this

variable {A : Type*}

/-- **Expected normalized traces of words in independent Wigner matrices and deterministic
matrices.** Under the hypotheses of `TauCeti.ae_tendstoInMoments_sumElim_wignerMatrix`, with index
sets of any size, the expected normalized trace of every word in the Wigner matrices and the
deterministic matrices converges to the corresponding joint moment of `σ` and `d`. -/
theorem tendsto_inv_mul_integral_trace_list_prod_sumElim_wignerMatrix [DecidableEq κ]
    [Ring A] [Algebra ℂ A] {φ : A →ₗ[ℂ] ℂ} {σ : κ → A} {d : ι → A}
    (hσ : IsSemicircularSystem φ σ (diagonal fun a ↦ (s a : ℂ)))
    (hfree : IsFreelyIndependent φ
      ![Algebra.adjoin ℂ (Set.range σ), Algebra.adjoin ℂ (Set.range d)])
    (hindep : iIndepFun
      (fun r : κ × (StrictUpper ⊕ ℕ) ↦ Sum.elim (ξ r.1) (fun i ω ↦ (η r.1 i ω : ℂ)) r.2) P)
    (hξzero : ∀ a ij, ∫ ω, ξ a ij ω ∂P = 0)
    (hξsq : ∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ 2 ∂P = s a)
    (hξp : ∀ (k : ℕ) a ij, MemLp (ξ a ij) k P) (hηp : ∀ (k : ℕ) a i, MemLp (η a i) k P)
    (hbound : ∀ k : ℕ, ∃ B, (∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ k ∂P ≤ B) ∧
      ∀ a i, ∫ ω, ‖η a i ω‖ ^ k ∂P ≤ B)
    (hD : ∀ j, ∃ K, ∀ n, ‖D n j‖ ≤ K)
    (hDd : TendstoInMoments (A := fun n : ℕ ↦ Matrix (Fin n) (Fin n) ℂ)
      (fun n ↦ (n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ) D atTop φ d) (w : List (κ ⊕ ι)) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ * ∫ ω,
        (w.map (Sum.elim (fun a ↦ wignerMatrix (ξ a) (η a) n ω) (D n))).prod.trace ∂P) atTop
      (𝓝 (φ (w.map (Sum.elim σ d)).prod)) := by
  simpa only [wordTrace, integral_const_mul] using
    (tendsto_wordTrace ⟨hindep, hξzero, hξsq, hξp, hηp, hbound⟩ hD hσ hfree hDd w).1

/-- **Independent Wigner matrices are asymptotically free from deterministic matrices, almost
surely** (Anderson–Guionnet–Zeitouni, Theorem 5.4.5). Let the entries of a countable family of
infinite Wigner arrays `ξ a`, `η a`, `a : κ`, be jointly independent, with centred strictly upper
entries of second absolute moments `s a`, all entries having finite absolute moments of every order,
bounded uniformly in the index and the position. Let `D n j`, `j : ι`, be a countable family of
deterministic `n × n` matrices, each of operator norm bounded in `n`, converging in moments under
the normalized traces to a family `d`. Let `σ` be a semicircular system with covariance
`diagonal s`, free from `d`. Then almost surely the Wigner matrices `wignerMatrix (ξ a) (η a) n ω`
and the matrices `D n j` converge jointly in moments, under the normalized traces, to `σ` and `d`.

The entries need not be identically distributed, the matrices `D n j` need not be Hermitian or
commute, and real symmetric Wigner matrices are allowed. -/
theorem ae_tendstoInMoments_sumElim_wignerMatrix [Countable κ] [Countable ι] [DecidableEq κ]
    [Ring A] [Algebra ℂ A] {φ : A →ₗ[ℂ] ℂ} {σ : κ → A} {d : ι → A}
    (hσ : IsSemicircularSystem φ σ (diagonal fun a ↦ (s a : ℂ)))
    (hfree : IsFreelyIndependent φ
      ![Algebra.adjoin ℂ (Set.range σ), Algebra.adjoin ℂ (Set.range d)])
    (hindep : iIndepFun
      (fun r : κ × (StrictUpper ⊕ ℕ) ↦ Sum.elim (ξ r.1) (fun i ω ↦ (η r.1 i ω : ℂ)) r.2) P)
    (hξzero : ∀ a ij, ∫ ω, ξ a ij ω ∂P = 0)
    (hξsq : ∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ 2 ∂P = s a)
    (hξp : ∀ (k : ℕ) a ij, MemLp (ξ a ij) k P) (hηp : ∀ (k : ℕ) a i, MemLp (η a i) k P)
    (hbound : ∀ k : ℕ, ∃ B, (∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ k ∂P ≤ B) ∧
      ∀ a i, ∫ ω, ‖η a i ω‖ ^ k ∂P ≤ B)
    (hD : ∀ j, ∃ K, ∀ n, ‖D n j‖ ≤ K)
    (hDd : TendstoInMoments (A := fun n : ℕ ↦ Matrix (Fin n) (Fin n) ℂ)
      (fun n ↦ (n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ) D atTop φ d) :
    ∀ᵐ ω ∂P, TendstoInMoments (A := fun n : ℕ ↦ Matrix (Fin n) (Fin n) ℂ)
      (fun n ↦ (n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ)
      (fun n ↦ Sum.elim (fun a ↦ wignerMatrix (ξ a) (η a) n ω) (D n)) atTop φ (Sum.elim σ d) := by
  filter_upwards [ae_all_iff.2 fun w ↦
    (tendsto_wordTrace ⟨hindep, hξzero, hξsq, hξp, hηp, hbound⟩ hD hσ hfree hDd w).2] with ω hω
  refine tendstoInMoments_iff.2 fun w ↦ ?_
  simpa only [LinearMap.smul_apply, traceLinearMap_apply, smul_eq_mul, wordTrace] using hω w

/-- Adjoining the adjoint letters to a family whose first part is self-adjoint amounts, up to
relabelling, to adjoining the adjoints of the second part. -/
private theorem withStar_sumElim_of_isSelfAdjoint [Star A] {f : κ → A}
    (hf : ∀ a, IsSelfAdjoint (f a)) (g : ι → A) :
    StarPolynomial.withStar (Sum.elim f g) = Sum.elim f (StarPolynomial.withStar g) ∘
      Sum.map Prod.fst id ∘ Equiv.sumProdDistrib κ ι Bool := by
  rw [StarPolynomial.withStar_sumElim, StarPolynomial.withStar_eq_comp_fst hf,
    ← Function.comp_assoc, Sum.elim_comp_map, Function.comp_id]

/-- **Almost sure asymptotic freeness in star moments.** Under the hypotheses of
`TauCeti.ae_tendstoInMoments_sumElim_wignerMatrix`, suppose that the semicircular system `σ` is
self-adjoint, that the deterministic matrices converge to `d` in star moments, and that `σ` is free
from the star algebra generated by `d`. Then almost surely the Wigner matrices and the
deterministic matrices converge jointly in star moments to `σ` and `d`. -/
theorem ae_tendstoInStarMoments_sumElim_wignerMatrix [Countable κ] [Countable ι] [DecidableEq κ]
    [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] {φ : A →ₗ[ℂ] ℂ} {σ : κ → A} {d : ι → A}
    (hσsa : ∀ a, IsSelfAdjoint (σ a))
    (hσ : IsSemicircularSystem φ σ (diagonal fun a ↦ (s a : ℂ)))
    (hfree : IsFreelyIndependent φ ![Algebra.adjoin ℂ (Set.range σ),
      (StarAlgebra.adjoin ℂ (Set.range d)).toSubalgebra])
    (hindep : iIndepFun
      (fun r : κ × (StrictUpper ⊕ ℕ) ↦ Sum.elim (ξ r.1) (fun i ω ↦ (η r.1 i ω : ℂ)) r.2) P)
    (hξzero : ∀ a ij, ∫ ω, ξ a ij ω ∂P = 0)
    (hξsq : ∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ 2 ∂P = s a)
    (hξp : ∀ (k : ℕ) a ij, MemLp (ξ a ij) k P) (hηp : ∀ (k : ℕ) a i, MemLp (η a i) k P)
    (hbound : ∀ k : ℕ, ∃ B, (∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ k ∂P ≤ B) ∧
      ∀ a i, ∫ ω, ‖η a i ω‖ ^ k ∂P ≤ B)
    (hD : ∀ j, ∃ K, ∀ n, ‖D n j‖ ≤ K)
    (hDd : TendstoInStarMoments (A := fun n : ℕ ↦ Matrix (Fin n) (Fin n) ℂ)
      (fun n ↦ (n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ) D atTop φ d) :
    ∀ᵐ ω ∂P, TendstoInStarMoments (A := fun n : ℕ ↦ Matrix (Fin n) (Fin n) ℂ)
      (fun n ↦ (n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ)
      (fun n ↦ Sum.elim (fun a ↦ wignerMatrix (ξ a) (η a) n ω) (D n)) atTop φ (Sum.elim σ d) := by
  have hfree' : IsFreelyIndependent φ ![Algebra.adjoin ℂ (Set.range σ),
      Algebra.adjoin ℂ (Set.range (StarPolynomial.withStar d))] :=
    hfree.mono fun i ↦ by
      fin_cases i
      · exact le_rfl
      · refine Algebra.adjoin_le ?_
        rintro _ ⟨⟨j, b⟩, rfl⟩
        have hj := StarAlgebra.subset_adjoin ℂ (Set.range d) (Set.mem_range_self j)
        cases b
        · simpa using hj
        · simpa using star_mem hj
  have hD' (x : ι × Bool) : ∃ K, ∀ n, ‖StarPolynomial.withStar (D n) x‖ ≤ K := by
    obtain ⟨K, hK⟩ := hD x.1
    refine ⟨K, fun n ↦ ?_⟩
    obtain ⟨j, _ | _⟩ := x
    · simpa using hK n
    · simpa using hK n
  filter_upwards [ae_tendstoInMoments_sumElim_wignerMatrix hσ hfree' hindep hξzero hξsq hξp hηp
    hbound hD' (tendstoInStarMoments_iff.1 hDd)] with ω hω
  have hW (n : ℕ) (a : κ) : IsSelfAdjoint (wignerMatrix (ξ a) (η a) n ω) :=
    (wignerMatrix_isHermitian (ξ a) (η a) ω n).isSelfAdjoint
  rw [tendstoInStarMoments_iff, withStar_sumElim_of_isSelfAdjoint hσsa]
  simpa only [withStar_sumElim_of_isSelfAdjoint (hW _)] using
    hω.comp (Sum.map Prod.fst id ∘ Equiv.sumProdDistrib κ ι Bool)

/-- **Spectral limits of self-adjoint polynomials in independent Wigner matrices and deterministic
matrices.** Under the hypotheses of `TauCeti.ae_tendstoInStarMoments_sumElim_wignerMatrix`, let `φ`
be a positive linear functional on a C⋆-algebra. For every self-adjoint star polynomial `p`, almost
surely the empirical spectral measure of `p` evaluated at the Wigner matrices and the deterministic
matrices of size `n + 1` converges weakly to the law of `p(σ, d)` under `φ`. -/
theorem ae_tendsto_spectralMeasure_lift_sumElim_wignerMatrix [Countable κ] [Countable ι]
    [DecidableEq κ] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {φ : A →ₚ[ℂ] ℂ}
    {σ : κ → A} {d : ι → A} (hσsa : ∀ a, IsSelfAdjoint (σ a))
    (hσ : IsSemicircularSystem φ.toLinearMap σ (diagonal fun a ↦ (s a : ℂ)))
    (hfree : IsFreelyIndependent φ.toLinearMap ![Algebra.adjoin ℂ (Set.range σ),
      (StarAlgebra.adjoin ℂ (Set.range d)).toSubalgebra])
    (hindep : iIndepFun
      (fun r : κ × (StrictUpper ⊕ ℕ) ↦ Sum.elim (ξ r.1) (fun i ω ↦ (η r.1 i ω : ℂ)) r.2) P)
    (hξzero : ∀ a ij, ∫ ω, ξ a ij ω ∂P = 0)
    (hξsq : ∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ 2 ∂P = s a)
    (hξp : ∀ (k : ℕ) a ij, MemLp (ξ a ij) k P) (hηp : ∀ (k : ℕ) a i, MemLp (η a i) k P)
    (hbound : ∀ k : ℕ, ∃ B, (∀ a ij, ∫ ω, ‖ξ a ij ω‖ ^ k ∂P ≤ B) ∧
      ∀ a i, ∫ ω, ‖η a i ω‖ ^ k ∂P ≤ B)
    (hD : ∀ j, ∃ K, ∀ n, ‖D n j‖ ≤ K)
    (hDd : TendstoInStarMoments (A := fun n : ℕ ↦ Matrix (Fin n) (Fin n) ℂ)
      (fun n ↦ (n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ) D atTop φ.toLinearMap d)
    {p : StarPolynomial ℂ (κ ⊕ ι)} (hp : IsSelfAdjoint p) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (StarPolynomial.lift
        (Sum.elim (fun a ↦ wignerMatrix (ξ a) (η a) (n + 1) ω) (D (n + 1))) p).spectralMeasure
        (hp.map (StarPolynomial.lift
          (Sum.elim (fun a ↦ wignerMatrix (ξ a) (η a) (n + 1) ω) (D (n + 1))))).isHermitian)
      atTop (𝓝 ⟨φ.law (StarPolynomial.lift (Sum.elim σ d) p), φ.isProbabilityMeasure_law
        hσ.apply_one (hp.map (StarPolynomial.lift (Sum.elim σ d)))⟩) := by
  filter_upwards [ae_tendstoInStarMoments_sumElim_wignerMatrix hσsa hσ hfree hindep hξzero hξsq
    hξp hηp hbound hD hDd] with ω hω
  refine (hp.map (StarPolynomial.lift (Sum.elim σ d))).tendsto_spectralMeasure_of_law_eq
    (φ := φ) rfl fun k ↦ ?_
  simpa only [Nat.cast_add, Nat.cast_one, starDistribution_apply, map_pow, LinearMap.smul_apply,
    traceLinearMap_apply, smul_eq_mul, Fintype.card_fin, PositiveLinearMap.coe_toLinearMap] using
    (hω.comp_tendsto (tendsto_add_atTop_nat 1)).tendsto_starDistribution (p ^ k)

end Wigner

end TauCeti
