/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Periodic
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Basic
public import TauCeti.Analysis.Fourier.PartialSum

/-!
# Bounded periodic Hilbert transforms on Bochner Lp

For `1 ≤ p < ∞`, a uniform periodic Hilbert bound on vector-valued trigonometric
polynomials gives a unique bounded operator on all of Bochner `Lᵖ`, with the same bound.
The operator multiplies Fourier coefficients by `-i sign(n)`, including zero at `n = 0`.

Existence of this operator is equivalent both to uniform boundedness of the symmetric
Fourier partial sums and to their norm convergence for every input. Quantitatively, a
Hilbert operator of norm `h` bounds every partial sum by `h + 1`, and a uniform partial-sum
bound `K` gives a Hilbert operator of norm at most `2 * (K + 1)`. These statements do not
assume that the Banach fibre is UMD.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.4.
-/

public noncomputable section

open MeasureTheory AddCircle Filter
open Int (periodicHilbertSymbol)
open Finset (periodicHilbertSum)
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A periodic Hilbert bound on all finite Fourier polynomials extends uniquely to
Bochner `Lᵖ`, keeping its constant and its Fourier-coefficient law. -/
theorem exists_periodicHilbertTransform_of_bound (hp : p ≠ ∞) (C : ℝ≥0)
    (hbound : ∀ (s : Finset ℤ) (c : ℤ → E),
      eLpNorm (periodicHilbertSum (T := T) s c) p haarAddCircle ≤
        C * eLpNorm (fun t : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n t • c n) p haarAddCircle) :
    ∃ H : Lp E p (haarAddCircle (T := T)) →L[ℂ] Lp E p (haarAddCircle (T := T)),
      ‖H‖ ≤ C ∧
      (∀ f n, AddCircle.fourierCoeff (H f) n =
        periodicHilbertSymbol n • AddCircle.fourierCoeff f n) ∧
      ∀ K : Lp E p (haarAddCircle (T := T)) →L[ℂ] Lp E p (haarAddCircle (T := T)),
        (∀ f n, AddCircle.fourierCoeff (K f) n =
          periodicHilbertSymbol n • AddCircle.fourierCoeff f n) → K = H := by
  apply exists_periodicMultiplier_extension hp
    (fun n ↦ periodicHilbertSymbol n • ContinuousLinearMap.id ℂ E) C
  apply (periodicMultiplier_polynomial_bound_iff _ C).mpr
  simpa only [Finset.periodicHilbertSum_def, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply] using hbound

/-- Boundedness on finite Fourier polynomials is equivalent to existence of a bounded
periodic Hilbert realization on all of Bochner `Lᵖ`. -/
theorem exists_periodicHilbertTransform_iff_bound (hp : p ≠ ∞) :
    (∃ H : Lp E p (haarAddCircle (T := T)) →L[ℂ] Lp E p (haarAddCircle (T := T)),
      ∀ f n, AddCircle.fourierCoeff (H f) n =
        periodicHilbertSymbol n • AddCircle.fourierCoeff f n) ↔
    ∃ C : ℝ≥0, ∀ (s : Finset ℤ) (c : ℤ → E),
      eLpNorm (periodicHilbertSum (T := T) s c) p haarAddCircle ≤
        C * eLpNorm (fun t : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n t • c n)
          p haarAddCircle := by
  constructor
  · rintro ⟨H, hH⟩
    refine ⟨‖H‖₊, ?_⟩
    simpa only [Finset.periodicHilbertSum_def, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply] using
        (H.norm_le_iff_periodicMultiplier hp
          (m := fun n ↦ periodicHilbertSymbol n • ContinuousLinearMap.id ℂ E) hH ‖H‖₊).mp
            le_rfl
  · rintro ⟨C, hC⟩
    obtain ⟨H, _, hH, _⟩ := exists_periodicHilbertTransform_of_bound hp C hC
    exact ⟨H, hH⟩

/-- For finite input exponent, the bound `h + 1` for symmetric Fourier partial sums holds
on all of Bochner `Lᵖ` when the periodic Hilbert transform has norm `h`. -/
theorem norm_fourierPartialSumCLM_le_of_periodicHilbert
    (hp : p ≠ ∞)
    (H : Lp E p (haarAddCircle (T := T)) →L[ℂ] Lp E p (haarAddCircle (T := T)))
    (hH : ∀ f n, AddCircle.fourierCoeff (H f) n =
      periodicHilbertSymbol n • AddCircle.fourierCoeff f n) (N : ℕ) :
    ‖fourierPartialSumCLM (T := T) (E := E) p N‖ ≤ ‖H‖ + 1 := by
  let m : ℤ → E →L[ℂ] E := fun n ↦
    (if -(N : ℤ) ≤ n ∧ n ≤ N then (1 : ℂ) else 0) • ContinuousLinearMap.id ℂ E
  have hm (n : ℤ) (x : E) : m n x = if -(N : ℤ) ≤ n ∧ n ≤ N then x else 0 := by
    by_cases hn : -(N : ℤ) ≤ n ∧ n ≤ N <;> simp [m, hn]
  have hS (f : Lp E p (haarAddCircle (T := T))) (n : ℤ) :
      AddCircle.fourierCoeff (fourierPartialSumCLM p N f) n = m n (AddCircle.fourierCoeff f n) := by
    simp only [fourierCoeff_fourierPartialSumCLM, hm]
  have hb := (fourierPartialSumCLM (T := T) (E := E) p N).norm_le_iff_periodicMultiplier
    hp hS (‖H‖₊ + 1)
  apply hb.mpr
  intro s c
  have hpoly := (H.norm_le_iff_periodicMultiplier hp
    (m := fun n ↦ periodicHilbertSymbol n • ContinuousLinearMap.id ℂ E) hH ‖H‖₊).mp
      le_rfl
  have h := eLpNorm_sum_filter_fourier_smul_le_of_periodicHilbertSum_bound
    (Fact.out : 1 ≤ p) (fun s c ↦ by
      simpa only [Finset.periodicHilbertSum_def, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply] using hpoly s c) N s c
  simpa only [hm, Finset.sum_filter, smul_ite, smul_zero,
    ENNReal.coe_add, ENNReal.coe_one] using h

/-- A common partial-sum bound `C` yields a periodic Hilbert transform of norm at most
`2 * (C + 1)`. The realization is characterized on every Fourier coefficient. -/
theorem exists_periodicHilbertTransform_of_partialSum_bound (hp : p ≠ ∞) (C : ℝ≥0)
    (hC : ∀ N, ‖fourierPartialSumCLM (T := T) (E := E) p N‖ ≤ C) :
    ∃ H : Lp E p (haarAddCircle (T := T)) →L[ℂ] Lp E p (haarAddCircle (T := T)),
      ‖H‖ ≤ 2 * (C + 1) ∧ ∀ f n, AddCircle.fourierCoeff (H f) n =
        periodicHilbertSymbol n • AddCircle.fourierCoeff f n := by
  have hpoly (N : ℕ) (s : Finset ℤ) (c : ℤ → E) :
      eLpNorm (fun t : AddCircle T ↦
        ∑ n ∈ s.filter (fun n ↦ -(N : ℤ) ≤ n ∧ n ≤ N), AddCircle.fourier n t • c n)
          p haarAddCircle ≤
        C * eLpNorm (fun t : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n t • c n)
          p haarAddCircle := by
    let m : ℤ → E →L[ℂ] E := fun n ↦
      (if -(N : ℤ) ≤ n ∧ n ≤ N then (1 : ℂ) else 0) • ContinuousLinearMap.id ℂ E
    have hm (n : ℤ) (x : E) : m n x = if -(N : ℤ) ≤ n ∧ n ≤ N then x else 0 := by
      by_cases hn : -(N : ℤ) ≤ n ∧ n ≤ N <;> simp [m, hn]
    have hS (f : Lp E p (haarAddCircle (T := T))) (n : ℤ) :
        AddCircle.fourierCoeff (fourierPartialSumCLM p N f) n =
          m n (AddCircle.fourierCoeff f n) := by
      simp only [fourierCoeff_fourierPartialSumCLM, hm]
    have hb := ((fourierPartialSumCLM (T := T) (E := E) p N).norm_le_iff_periodicMultiplier
      hp hS C).mp (hC N) s c
    simpa only [hm, Finset.sum_filter, smul_ite, smul_zero] using hb
  obtain ⟨H, hnorm, hH, _⟩ := exists_periodicHilbertTransform_of_bound hp (2 * (C + 1))
    (fun s c ↦ by
      simpa only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_ofNat] using
        eLpNorm_periodicHilbertSum_le_of_sum_filter_fourier_smul_bound
          (Fact.out : 1 ≤ p) hpoly s c)
  exact ⟨H, hnorm, hH⟩

/-- A bounded periodic Hilbert transform exists exactly when the symmetric Fourier partial
sums are uniformly bounded on Bochner `Lᵖ`, for finite input exponent. -/
theorem exists_periodicHilbertTransform_iff_partialSum_bound (hp : p ≠ ∞) :
    (∃ H : Lp E p (haarAddCircle (T := T)) →L[ℂ] Lp E p (haarAddCircle (T := T)),
      ∀ f n, AddCircle.fourierCoeff (H f) n =
        periodicHilbertSymbol n • AddCircle.fourierCoeff f n) ↔
    ∃ C : ℝ, ∀ N, ‖fourierPartialSumCLM (T := T) (E := E) p N‖ ≤ C := by
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨‖H‖ + 1, norm_fourierPartialSumCLM_le_of_periodicHilbert hp H hH⟩
  · rintro ⟨C, hC⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    obtain ⟨H, _, hH⟩ := exists_periodicHilbertTransform_of_partialSum_bound hp ⟨C, hC0⟩ hC
    exact ⟨H, hH⟩

/-- A bounded periodic Hilbert transform exists exactly when symmetric Fourier partial sums
converge in norm to every input in the Banach-valued `Lᵖ` space. -/
theorem exists_periodicHilbertTransform_iff_tendsto_fourierPartialSumCLM (hp : p ≠ ∞) :
    (∃ H : Lp E p (haarAddCircle (T := T)) →L[ℂ] Lp E p (haarAddCircle (T := T)),
      ∀ f n, AddCircle.fourierCoeff (H f) n =
        periodicHilbertSymbol n • AddCircle.fourierCoeff f n) ↔
    ∀ f : Lp E p (haarAddCircle (T := T)),
      Tendsto (fun N ↦ fourierPartialSumCLM p N f) atTop (𝓝 f) := by
  rw [exists_periodicHilbertTransform_iff_partialSum_bound hp,
    exists_bound_fourierPartialSumCLM_iff_tendsto hp]

end TauCeti
