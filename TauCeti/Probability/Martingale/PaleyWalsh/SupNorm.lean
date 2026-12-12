/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Binary witnesses for growth of supremum-norm transform bounds

In the supremum-norm space of real functions on the leaves of a depth `n` binary tree,
there is a zero-start Paley–Walsh path whose terminal norm is at most two, while its
alternating deterministic sign transform has terminal norm at least `n` at every sample.
Consequently every uniform transform bound on this space is at least `n / 2`, at every
positive exponent, including infinity.

Each leaf coordinate is active until the first disagreement with the sampled path.
Before that disagreement its increments alternate between one and minus one. At the
first disagreement the next increment is reversed, and all later increments vanish.
The alternating transform instead adds one at every step in the sampled leaf coordinate.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, proof of Theorem 4.2.19, pp. 294–296.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

/-- Read the bits of a finite word, extending it by false bits. -/
def paleyWalshSupBits (n k : ℕ) (w : Fin n → Bool) : Bool :=
  if h : k < n then w ⟨k, h⟩ else false

/-- A finite word's bit within its length. -/
@[simp]
theorem paleyWalshSupBits_apply {n k : ℕ} (h : k < n) (w : Fin n → Bool) :
    paleyWalshSupBits n k w = w ⟨k, h⟩ := by
  simp [paleyWalshSupBits, h]

/-- Bits after the end of the word are false. -/
@[simp]
theorem paleyWalshSupBits_of_le {n k : ℕ} (h : n ≤ k) (w : Fin n → Bool) :
    paleyWalshSupBits n k w = false := by
  simp [paleyWalshSupBits, Nat.not_lt.mpr h]

/-- The first `n` bits recover the sampled word. -/
@[simp]
theorem bitPrefix_paleyWalshSupBits (n : ℕ) (w : Fin n → Bool) :
    bitPrefix (paleyWalshSupBits n) n w = w := by
  ext i
  simp [bitPrefix_apply, i.isLt]

/-- Alternating predictable amplitudes in the real supremum-norm space on binary leaves.
A coordinate is active exactly while its leaf agrees with the observed prefix. -/
def paleyWalshSupAmplitudes (n k : ℕ) (e : Fin k → Bool) (t : Fin n → Bool) : ℝ :=
  if e = bitPrefix (paleyWalshSupBits n) k t then
    (-1) ^ k * (if paleyWalshSupBits n k t then 1 else -1) else 0

/-- The active leaf coordinates of the supremum-norm witness. -/
@[simp]
theorem paleyWalshSupAmplitudes_apply (n k : ℕ) (e : Fin k → Bool) (t : Fin n → Bool) :
    paleyWalshSupAmplitudes n k e t =
      if e = bitPrefix (paleyWalshSupBits n) k t then
        (-1) ^ k * (if paleyWalshSupBits n k t then 1 else -1) else 0 := (rfl)

private theorem sup_increment (n k : ℕ) (w t : Fin n → Bool) :
    paleyWalshIncrement (paleyWalshSupBits n) (paleyWalshSupAmplitudes n) k w t =
      if bitPrefix (paleyWalshSupBits n) k w = bitPrefix (paleyWalshSupBits n) k t then
        if paleyWalshSupBits n k w = paleyWalshSupBits n k t then (-1 : ℝ) ^ k
        else -((-1 : ℝ) ^ k) else 0 := by
  simp only [paleyWalshIncrement_apply, ite_apply, Pi.neg_apply,
    paleyWalshSupAmplitudes_apply]
  by_cases h : bitPrefix (paleyWalshSupBits n) k w = bitPrefix (paleyWalshSupBits n) k t
  · cases paleyWalshSupBits n k w <;> cases paleyWalshSupBits n k t <;> simp [h]
  · simp [h]

private theorem sup_process_state (n k : ℕ) (w t : Fin n → Bool) :
    (bitPrefix (paleyWalshSupBits n) k w = bitPrefix (paleyWalshSupBits n) k t →
      paleyWalshProcess (paleyWalshSupBits n) 0 (paleyWalshSupAmplitudes n) k w t =
        ∑ j ∈ range k, (-1 : ℝ) ^ j) ∧
      ‖paleyWalshProcess (paleyWalshSupBits n) 0 (paleyWalshSupAmplitudes n) k w t‖ ≤ 2 := by
  induction k with
  | zero => simp [paleyWalshProcess_of_nonpos]
  | succ k ih =>
    have hstep :
        paleyWalshProcess (paleyWalshSupBits n) 0 (paleyWalshSupAmplitudes n) (k + 1) w t =
          paleyWalshProcess (paleyWalshSupBits n) 0 (paleyWalshSupAmplitudes n) k w t +
            paleyWalshIncrement (paleyWalshSupBits n) (paleyWalshSupAmplitudes n) k w t := by
      simpa only [paleyWalshIncrement_apply, Pi.add_apply] using
        congrFun (paleyWalshProcess_natCast_add_one (r := paleyWalshSupBits n)
          (x := (0 : (Fin n → Bool) → ℝ)) (v := paleyWalshSupAmplitudes n) k w) t
    rw [Nat.cast_succ, hstep, sup_increment]
    by_cases h : bitPrefix (paleyWalshSupBits n) k w = bitPrefix (paleyWalshSupBits n) k t
    · have hnorm := norm_sum_neg_one_pow_le k
      simp only [h, ite_true, ih.1 h]
      constructor
      · intro hs
        simp only [bitPrefix_succ, Fin.snoc_inj] at hs
        simp [hs.2, sum_range_succ]
      · have htwo : ‖∑ j ∈ range k, (-1 : ℝ) ^ j‖ + 1 ≤ 2 := by linarith
        split <;> exact (norm_add_le _ _).trans (by
          simpa only [norm_neg, norm_pow, norm_neg, norm_one, one_pow] using htwo)
    · simp only [h, ite_false, add_zero]
      refine ⟨fun hs ↦ ?_, ih.2⟩
      simp only [bitPrefix_succ, Fin.snoc_inj] at hs
      exact (h hs.1).elim

/-- The untransformed binary witness has terminal supremum norm at most two. -/
theorem norm_paleyWalshProcess_sup_le (n : ℕ) (w : Fin n → Bool) :
    ‖paleyWalshProcess (paleyWalshSupBits n) 0 (paleyWalshSupAmplitudes n) n w‖ ≤ 2 := by
  exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun t ↦ (sup_process_state n n w t).2

/-- The alternating transform equals the depth in its sampled leaf coordinate. -/
theorem paleyWalshProcess_sup_alternating_diagonal (n : ℕ) (w : Fin n → Bool) :
    paleyWalshProcess (paleyWalshSupBits n) 0
      (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e) n w w = n := by
  rw [paleyWalshProcess_apply]
  simp only [Int.toNat_natCast, Pi.add_apply, Pi.zero_apply, zero_add]
  have hterm (k : ℕ) :
      paleyWalshIncrement (paleyWalshSupBits n)
        (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e) k w w = 1 := by
    simp only [paleyWalshIncrement_apply, ite_apply, Pi.neg_apply, Pi.smul_apply,
      paleyWalshSupAmplitudes_apply, ite_true, smul_eq_mul]
    cases paleyWalshSupBits n k w <;> simp [← pow_add]
  rw [Finset.sum_apply]
  simp only [hterm, sum_const, card_range, nsmul_eq_mul, mul_one]

/-- At every sample the alternating transform has supremum norm at least the depth. -/
theorem le_norm_paleyWalshProcess_sup_alternating (n : ℕ) (w : Fin n → Bool) :
    (n : ℝ) ≤ ‖paleyWalshProcess (paleyWalshSupBits n) 0
      (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e) n w‖ := by
  have h := norm_le_pi_norm
    (paleyWalshProcess (paleyWalshSupBits n) 0
      (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e) n w) w
  simpa [paleyWalshProcess_sup_alternating_diagonal] using h

/-- The untransformed witness has Lᵖ seminorm at most two under any probability law
on the finite words, including the uniform law. -/
theorem eLpNorm_paleyWalshProcess_sup_le (n : ℕ)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] (p : ℝ≥0∞) :
    eLpNorm (paleyWalshProcess (paleyWalshSupBits n) 0 (paleyWalshSupAmplitudes n) n) p μ ≤ 2 := by
  simpa using eLpNorm_le_of_ae_bound (p := p) (μ := μ)
    (f := paleyWalshProcess (paleyWalshSupBits n) 0 (paleyWalshSupAmplitudes n) n)
    StronglyMeasurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_paleyWalshProcess_sup_le n))

/-- The alternating witness has Lᵖ seminorm at least the depth at every positive exponent,
including infinity, under any probability law on the finite words. -/
theorem le_eLpNorm_paleyWalshProcess_sup_alternating (n : ℕ)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : p ≠ 0) :
    (n : ℝ≥0∞) ≤ eLpNorm (paleyWalshProcess (paleyWalshSupBits n) 0
      (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e) n) p μ := by
  have h := eLpNorm_mono (p := p) (μ := μ)
    (f := fun _ : Fin n → Bool ↦ (n : ℝ)) aestronglyMeasurable_const
    (fun w ↦ by simpa using le_norm_paleyWalshProcess_sup_alternating n w)
  simpa [eLpNorm_const _ hp (NeZero.ne μ), Real.eNorm_eq_ofReal] using h

/-- A uniform real-sign Paley–Walsh transform bound on the real supremum-norm space
with `2 ^ n` coordinates is at least `n / 2`. The tests use the uniform probability on
`Fin n → Bool` and any positive exponent, including infinity. -/
theorem div_two_le_of_paleyWalsh_sup_bound (n : ℕ) {p : ℝ≥0∞} (hp : p ≠ 0)
    {C : ℝ≥0}
    (hC : ∀ (v : (k : ℕ) → (Fin k → Bool) → ((Fin n → Bool) → ℝ)) (c : ℕ → ℝ),
      (∀ k, ‖c k‖ = 1) →
      eLpNorm (paleyWalshProcess (paleyWalshSupBits n) 0 (fun k e ↦ c k • v k e) n)
        p (uniformOn Set.univ) ≤
      C * eLpNorm (paleyWalshProcess (paleyWalshSupBits n) 0 v n)
        p (uniformOn Set.univ)) :
    (n : ℝ) / 2 ≤ C := by
  have hbound := hC (paleyWalshSupAmplitudes n) (fun k ↦ (-1 : ℝ) ^ k)
    (fun k ↦ by simp)
  have h : (n : ℝ≥0∞) ≤ (C : ℝ≥0∞) * 2 := by
    refine (le_eLpNorm_paleyWalshProcess_sup_alternating n (uniformOn Set.univ) hp).trans
      (hbound.trans ?_)
    gcongr
    exact eLpNorm_paleyWalshProcess_sup_le n (uniformOn Set.univ) p
  have hreal : (n : ℝ) ≤ (C : ℝ) * 2 := by exact_mod_cast h
  linarith

end TauCeti
