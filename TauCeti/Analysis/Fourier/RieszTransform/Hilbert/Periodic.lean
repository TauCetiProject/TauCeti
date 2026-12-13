/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle

/-!
# Periodic Hilbert transforms and symmetric Fourier sums

The periodic Hilbert transform of a vector-valued trigonometric polynomial multiplies its
coefficient at frequency `n` by `-i sign(n)`, and kills the constant coefficient. This file
compares its bounds with uniform bounds for symmetric Fourier partial sums, on the full
space of trigonometric polynomials with values in any complex Banach space.

A Hilbert bound `h` gives a partial-sum bound `h + 1`; a partial-sum bound `K` gives a
Hilbert bound `2 * (K + 1)`. These finite tests are the inputs to bounded extension by density.
No boundedness or UMD assumption on the Banach space is imposed in the definitions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.4.
-/

public section

noncomputable section

open MeasureTheory
open AddCircle (haarAddCircle)
open scoped ENNReal NNReal

namespace TauCeti

/-- The symbol of the period-one Hilbert transform, with zero constant mode. -/
def periodicHilbertSymbol (n : ℤ) : ℂ :=
  if n < 0 then Complex.I else if n = 0 then 0 else -Complex.I

/-- The periodic Hilbert symbol vanishes at zero. -/
@[simp]
theorem periodicHilbertSymbol_zero : periodicHilbertSymbol 0 = 0 := by
  simp [periodicHilbertSymbol]

/-- The periodic Hilbert symbol at positive frequencies is `-i`. -/
@[simp]
theorem periodicHilbertSymbol_of_pos {n : ℤ} (hn : 0 < n) :
    periodicHilbertSymbol n = -Complex.I := by
  simp [periodicHilbertSymbol, hn.not_gt, hn.ne']

/-- The periodic Hilbert symbol at negative frequencies is `i`. -/
@[simp]
theorem periodicHilbertSymbol_of_neg {n : ℤ} (hn : n < 0) :
    periodicHilbertSymbol n = Complex.I := by
  simp [periodicHilbertSymbol, hn]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The periodic Hilbert transform of the polynomial with coefficients `c` on `s`. -/
def periodicHilbertSum (s : Finset ℤ) (c : ℤ → E) (x : AddCircle (1 : ℝ)) : E :=
  ∑ n ∈ s, AddCircle.fourier n x • periodicHilbertSymbol n • c n

/-- The defining finite Fourier sum of the periodic Hilbert transform. -/
theorem periodicHilbertSum_def (s : Finset ℤ) (c : ℤ → E) :
    periodicHilbertSum s c = fun x ↦
      ∑ n ∈ s, AddCircle.fourier n x • periodicHilbertSymbol n • c n := (rfl)

/-- The periodic Hilbert transform of a polynomial is continuous. -/
@[fun_prop]
theorem continuous_periodicHilbertSum (s : Finset ℤ) (c : ℤ → E) :
    Continuous (periodicHilbertSum s c) :=
  continuous_sum_fourier_smul s _

/-- The Hilbert transform of the empty polynomial vanishes. -/
@[simp]
theorem periodicHilbertSum_empty (c : ℤ → E) : periodicHilbertSum ∅ c = 0 := by
  ext x
  simp [periodicHilbertSum_def]

/-- The Hilbert transform multiplies a single Fourier mode by its symbol. In particular,
its constant mode vanishes. -/
@[simp]
theorem periodicHilbertSum_singleton (n : ℤ) (c : ℤ → E) :
    periodicHilbertSum {n} c = fun x ↦ AddCircle.fourier n x • periodicHilbertSymbol n • c n := by
  simp [periodicHilbertSum_def]

/-- The Fourier coefficients of the periodic Hilbert sum are the original coefficients
multiplied by the Hilbert symbol. -/
theorem fourierCoeff_periodicHilbertSum [CompleteSpace E] (s : Finset ℤ) (c : ℤ → E) :
    AddCircle.fourierCoeff (periodicHilbertSum s c) =
      (s : Set ℤ).indicator (fun n ↦ periodicHilbertSymbol n • c n) :=
  fourierCoeff_sum_fourier_smul s _

private theorem shifted_hilbert_bound {p : ℝ≥0∞} {C : ℝ≥0}
    (h : ∀ (s : Finset ℤ) (c : ℤ → E),
      eLpNorm (periodicHilbertSum s c) p haarAddCircle ≤
        C * eLpNorm (fun x : AddCircle (1 : ℝ) ↦ ∑ n ∈ s, AddCircle.fourier n x • c n)
          p haarAddCircle)
    (s : Finset ℤ) (c : ℤ → E) (k : ℤ) :
    eLpNorm (fun x : AddCircle (1 : ℝ) ↦
      ∑ n ∈ s, AddCircle.fourier n x • periodicHilbertSymbol (n + k) • c n) p haarAddCircle ≤
      C * eLpNorm (fun x : AddCircle (1 : ℝ) ↦ ∑ n ∈ s, AddCircle.fourier n x • c n)
        p haarAddCircle := by
  have hb := h (s.image (fun n ↦ n + k)) (fun n ↦ c (n - k))
  simp only [periodicHilbertSum_def, Finset.sum_image
    (fun _ _ _ _ hab ↦ add_right_cancel hab), add_sub_cancel_right] at hb
  rwa [eLpNorm_sum_fourier_add_smul, eLpNorm_sum_fourier_add_smul] at hb

private theorem symmetric_interval_symbol (N : ℕ) (n : ℤ) :
    (if -(N : ℤ) ≤ n ∧ n ≤ N then (1 : ℂ) else 0) =
      (Complex.I / 2) * (periodicHilbertSymbol (n + N) - periodicHilbertSymbol (n - N)) +
        (1 / 2 : ℂ) * ((if n = -(N : ℤ) then 1 else 0) + (if n = N then 1 else 0)) := by
  simp only [periodicHilbertSymbol]
  split_ifs <;> (try omega) <;> norm_num <;> ring_nf <;> norm_num [Complex.I_sq]

private theorem symmetric_sum_eq_hilbert (N : ℕ) (s : Finset ℤ) (c : ℤ → E)
    (x : AddCircle (1 : ℝ)) :
    (∑ n ∈ s.filter (fun n ↦ -(N : ℤ) ≤ n ∧ n ≤ N), AddCircle.fourier n x • c n) =
      (Complex.I / 2) •
        ((∑ n ∈ s, AddCircle.fourier n x • periodicHilbertSymbol (n + N) • c n) -
          ∑ n ∈ s, AddCircle.fourier n x • periodicHilbertSymbol (n - N) • c n) +
      (1 / 2 : ℂ) •
        (AddCircle.fourier (-N) x • (if -(N : ℤ) ∈ s then c (-N) else 0) +
          AddCircle.fourier N x • (if (N : ℤ) ∈ s then c N else 0)) := by
  rw [Finset.sum_filter]
  have he (a : ℤ) :
      (∑ n ∈ s, AddCircle.fourier n x • (if n = a then (1 : ℂ) else 0) • c n) =
        AddCircle.fourier a x • (if a ∈ s then c a else 0) := by
    simp [ite_smul, smul_ite]
  rw [← he (-N), ← he N, ← Finset.sum_sub_distrib, Finset.smul_sum,
    ← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hi := congrArg (fun z : ℂ ↦ (AddCircle.fourier n x * z) • c n)
    (symmetric_interval_symbol N n)
  simp only [smul_smul, ← add_smul, ← sub_smul] at hi ⊢
  split_ifs at hi ⊢ <;>
    simpa [mul_add, add_mul, mul_sub, mul_comm, mul_left_comm, mul_assoc] using hi

/-- A periodic Hilbert bound `C` on all vector-valued trigonometric polynomials gives the
uniform bound `C + 1` for their symmetric Fourier partial sums. -/
theorem eLpNorm_symmetricFourierSum_le_of_periodicHilbertSum_bound [CompleteSpace E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ≥0}
    (h : ∀ (s : Finset ℤ) (c : ℤ → E),
      eLpNorm (periodicHilbertSum s c) p haarAddCircle ≤
        C * eLpNorm (fun x : AddCircle (1 : ℝ) ↦ ∑ n ∈ s, AddCircle.fourier n x • c n)
          p haarAddCircle)
    (N : ℕ) (s : Finset ℤ) (c : ℤ → E) :
    eLpNorm (fun x : AddCircle (1 : ℝ) ↦
      ∑ n ∈ s.filter (fun n ↦ -(N : ℤ) ≤ n ∧ n ≤ N), AddCircle.fourier n x • c n)
        p haarAddCircle ≤
      (C + 1) * eLpNorm (fun x : AddCircle (1 : ℝ) ↦
        ∑ n ∈ s, AddCircle.fourier n x • c n) p haarAddCircle := by
  let f : AddCircle (1 : ℝ) → E := fun x ↦ ∑ n ∈ s, AddCircle.fourier n x • c n
  have hm (a : ℤ) :
      eLpNorm (fun x : AddCircle (1 : ℝ) ↦
        AddCircle.fourier a x • (if a ∈ s then c a else 0)) p haarAddCircle ≤
          eLpNorm f p haarAddCircle := by
    have hc := congrFun (fourierCoeff_sum_fourier_smul (T := (1 : ℝ)) s c) a
    simp only [Set.indicator_apply, Finset.mem_coe] at hc
    have hcoef : ‖(if a ∈ s then c a else 0)‖ₑ ≤ eLpNorm f p haarAddCircle := by
      rw [← hc]
      exact (eNorm_fourierCoeff_le_eLpNorm_one f a).trans
        (eLpNorm_le_eLpNorm_of_exponent_le hp)
    simpa only [Pi.smul_def, measure_univ, ENNReal.one_rpow,
      ENNReal.smul_def, smul_eq_mul, mul_one] using
      eLpNorm_le_of_ae_eNorm_bound (p := p) (μ := (haarAddCircle : Measure (AddCircle (1 : ℝ))))
        (f := fun x : AddCircle (1 : ℝ) ↦
          AddCircle.fourier a x • (if a ∈ s then c a else 0))
      ((AddCircle.fourier a).continuous.smul continuous_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (eNorm_fourier_smul a x _).le.trans hcoef)
  have h₁ := shifted_hilbert_bound h s c (N : ℤ)
  have h₂ := shifted_hilbert_bound h s c (-(N : ℤ))
  simp only [← sub_eq_add_neg] at h₂
  rw [funext (symmetric_sum_eq_hilbert N s c)]
  refine (eLpNorm_add_le hp).trans ?_
  have hscl (a : ℂ) (g : AddCircle (1 : ℝ) → E) :
      eLpNorm (fun x ↦ a • g x) p haarAddCircle = ‖a‖ₑ * eLpNorm g p haarAddCircle :=
    eLpNorm_const_smul a g p haarAddCircle
  rw [hscl, hscl]
  have hhalf : ‖(1 / 2 : ℂ)‖ₑ = (2 : ℝ≥0∞)⁻¹ := by norm_num [eNorm_eq_nnNorm]
  have hihalf : ‖Complex.I / 2‖ₑ = (2 : ℝ≥0∞)⁻¹ := by norm_num [eNorm_eq_nnNorm]
  rw [hhalf, hihalf]
  calc
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (C * eLpNorm f p haarAddCircle + C * eLpNorm f p haarAddCircle) +
        (2 : ℝ≥0∞)⁻¹ * (eLpNorm f p haarAddCircle + eLpNorm f p haarAddCircle) :=
      by
        have hd := (eLpNorm_sub_le hp).trans (add_le_add h₁ h₂)
        have ha := (eLpNorm_add_le hp).trans (add_le_add (hm (-N)) (hm N))
        gcongr
        · simpa only [Pi.sub_def, f] using hd
        · simpa only [Pi.add_def] using ha
    _ = _ := by
      have ht : (2 : ℝ≥0∞)⁻¹ * 2 = 1 :=
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
      simp only [← two_mul, ← mul_assoc, ht, one_mul]
      simp only [add_mul, one_mul, f]

private theorem periodicHilbertSum_eq_nonpositive (s : Finset ℤ) (c : ℤ → E)
    (x : AddCircle (1 : ℝ)) :
    periodicHilbertSum s c x = Complex.I •
      ((2 : ℂ) • (∑ n ∈ s, AddCircle.fourier n x • (if n ≤ 0 then c n else 0)) -
        (∑ n ∈ s, AddCircle.fourier n x • c n) - (if (0 : ℤ) ∈ s then c 0 else 0)) := by
  have hzero : (∑ n ∈ s, AddCircle.fourier n x • (if n = 0 then (1 : ℂ) else 0) • c n) =
      (if (0 : ℤ) ∈ s then c 0 else 0) := by simp [ite_smul, smul_ite]
  rw [periodicHilbertSum_def, ← hzero, Finset.smul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [periodicHilbertSymbol]
  split_ifs <;> (try omega) <;> simp_all <;> module

/-- A uniform symmetric Fourier partial-sum bound `C` on all vector-valued trigonometric
polynomials gives the periodic Hilbert bound `2 * (C + 1)`. -/
theorem eLpNorm_periodicHilbertSum_le_of_symmetricFourierSum_bound [CompleteSpace E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ≥0}
    (h : ∀ (N : ℕ) (s : Finset ℤ) (c : ℤ → E),
      eLpNorm (fun x : AddCircle (1 : ℝ) ↦
        ∑ n ∈ s.filter (fun n ↦ -(N : ℤ) ≤ n ∧ n ≤ N), AddCircle.fourier n x • c n)
          p haarAddCircle ≤
        C * eLpNorm (fun x : AddCircle (1 : ℝ) ↦ ∑ n ∈ s, AddCircle.fourier n x • c n)
          p haarAddCircle)
    (s : Finset ℤ) (c : ℤ → E) :
    eLpNorm (periodicHilbertSum s c) p haarAddCircle ≤
      (2 * (C + 1)) * eLpNorm (fun x : AddCircle (1 : ℝ) ↦
        ∑ n ∈ s, AddCircle.fourier n x • c n) p haarAddCircle := by
  let f : AddCircle (1 : ℝ) → E := fun x ↦ ∑ n ∈ s, AddCircle.fourier n x • c n
  have hzero : eLpNorm (fun _ : AddCircle (1 : ℝ) ↦
      if (0 : ℤ) ∈ s then c 0 else 0) p haarAddCircle ≤ eLpNorm f p haarAddCircle := by
    have hc := congrFun (fourierCoeff_sum_fourier_smul (T := (1 : ℝ)) s c) 0
    simp only [Set.indicator_apply, Finset.mem_coe] at hc
    rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (IsProbabilityMeasure.ne_zero _),
      measure_univ, ENNReal.one_rpow, mul_one, ← hc]
    exact (eNorm_fourierCoeff_le_eLpNorm_one f 0).trans
      (eLpNorm_le_eLpNorm_of_exponent_le hp)
  have hb := eLpNorm_sum_fourier_nonpos_smul_le_of_symmetric_bound h s c
  have hscl (a : ℂ) (g : AddCircle (1 : ℝ) → E) :
      eLpNorm (fun x ↦ a • g x) p haarAddCircle = ‖a‖ₑ * eLpNorm g p haarAddCircle :=
    eLpNorm_const_smul a g p haarAddCircle
  rw [funext (periodicHilbertSum_eq_nonpositive s c), hscl]
  have hI : ‖Complex.I‖ₑ = 1 := by norm_num [eNorm_eq_nnNorm]
  rw [hI, one_mul]
  calc
    _ ≤ (2 : ℝ≥0∞) * eLpNorm (fun x : AddCircle (1 : ℝ) ↦
          ∑ n ∈ s, AddCircle.fourier n x • (if n ≤ 0 then c n else 0)) p haarAddCircle +
        eLpNorm f p haarAddCircle + eLpNorm f p haarAddCircle := by
      refine (eLpNorm_sub_le hp).trans (add_le_add ?_ hzero)
      refine (eLpNorm_sub_le hp).trans (add_le_add ?_ le_rfl)
      rw [hscl]
      norm_num [eNorm_eq_nnNorm]
    _ ≤ (2 : ℝ≥0∞) * (C * eLpNorm f p haarAddCircle) +
        eLpNorm f p haarAddCircle + eLpNorm f p haarAddCircle := by gcongr
    _ = _ := by simp only [mul_add, add_mul, one_mul, two_mul, add_assoc, f]

/-- On vector-valued trigonometric polynomials, boundedness of the periodic Hilbert transform
is equivalent to uniform boundedness of symmetric Fourier partial sums. -/
theorem exists_periodicHilbertSum_bound_iff [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (∃ C : ℝ≥0, ∀ (s : Finset ℤ) (c : ℤ → E),
      eLpNorm (periodicHilbertSum s c) p haarAddCircle ≤
        C * eLpNorm (fun x : AddCircle (1 : ℝ) ↦ ∑ n ∈ s, AddCircle.fourier n x • c n)
          p haarAddCircle) ↔
    (∃ C : ℝ≥0, ∀ (N : ℕ) (s : Finset ℤ) (c : ℤ → E),
      eLpNorm (fun x : AddCircle (1 : ℝ) ↦
        ∑ n ∈ s.filter (fun n ↦ -(N : ℤ) ≤ n ∧ n ≤ N), AddCircle.fourier n x • c n)
          p haarAddCircle ≤
        C * eLpNorm (fun x : AddCircle (1 : ℝ) ↦ ∑ n ∈ s, AddCircle.fourier n x • c n)
          p haarAddCircle) := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C + 1, fun N s c ↦ by simpa only [ENNReal.coe_add, ENNReal.coe_one] using
      eLpNorm_symmetricFourierSum_le_of_periodicHilbertSum_bound hp hC N s c⟩
  · rintro ⟨C, hC⟩
    exact ⟨2 * (C + 1), fun s c ↦ by
      simpa only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_ofNat] using
        eLpNorm_periodicHilbertSum_le_of_symmetricFourierSum_bound hp hC s c⟩

end TauCeti
