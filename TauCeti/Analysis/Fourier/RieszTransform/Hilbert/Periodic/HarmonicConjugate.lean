/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Basic
public import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Real harmonic conjugates on the circle

For real integrable inputs, the mean-zero periodic harmonic conjugate is characterized by
vanishing of the negative Fourier coefficients of `f + i g`. Equivalently, the coefficients
of `g` are those of `f` multiplied by the periodic Hilbert symbol `-i sign(n)`, including the
zero mode. The mean-zero condition is necessary: adding a real constant to `g` does not change
the negative coefficients of `f + i g`.

The characterization applies to every periodic Hilbert realization on scalar `Lᵖ`, for
`1 ≤ p ≤ ∞`, without requiring pointwise Fourier series convergence. A realization preserves
real inputs. Here real means fixed by complex conjugation, expressed intrinsically in `Lᵖ`
by `IsSelfAdjoint`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.4.
-/

public section

open MeasureTheory
open AddCircle (haarAddCircle)
open Int (periodicHilbertSymbol)
open scoped ENNReal

namespace MeasureTheory.Integrable

variable {T : ℝ} [Fact (0 < T)] {f g : AddCircle T → ℂ}

/-- Two real integrable functions satisfy the periodic Hilbert coefficient relation exactly
when the second has mean zero and their analytic combination has no negative frequencies. -/
theorem fourierCoeff_eq_periodicHilbertSymbol_mul_iff
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle)
    (hf_real : (fun x ↦ star (f x)) =ᵐ[haarAddCircle] f)
    (hg_real : (fun x ↦ star (g x)) =ᵐ[haarAddCircle] g) :
    (∀ n, AddCircle.fourierCoeff g n = periodicHilbertSymbol n * AddCircle.fourierCoeff f n) ↔
      (∫ x, g x ∂haarAddCircle) = 0 ∧
        ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (f + Complex.I • g) n = 0 := by
  have hadd (n : ℤ) : AddCircle.fourierCoeff (f + Complex.I • g) n =
      AddCircle.fourierCoeff f n + Complex.I * AddCircle.fourierCoeff g n := by
    rw [AddCircle.fourierCoeff_add hf (hg.smul Complex.I), Pi.add_apply,
      AddCircle.fourierCoeff_const_smul, smul_eq_mul]
  have hfr (n : ℤ) : star (AddCircle.fourierCoeff f (-n)) = AddCircle.fourierCoeff f n :=
    (TauCeti.fourierCoeff_star f n).symm.trans
      (congrFun (AddCircle.fourierCoeff_congr_ae hf_real) n)
  have hgr (n : ℤ) : star (AddCircle.fourierCoeff g (-n)) = AddCircle.fourierCoeff g n :=
    (TauCeti.fourierCoeff_star g n).symm.trans
      (congrFun (AddCircle.fourierCoeff_congr_ae hg_real) n)
  constructor
  · intro h
    refine ⟨?_, fun n hn ↦ ?_⟩
    · simpa [TauCeti.fourierCoeff_zero_eq_integral] using h 0
    · rw [hadd, h n, Int.periodicHilbertSymbol_of_neg hn]
      simp [← mul_assoc]
  · rintro ⟨hzero, hneg⟩
    have hminus (n : ℤ) (hn : n < 0) :
        AddCircle.fourierCoeff g n = Complex.I * AddCircle.fourierCoeff f n := by
      have h := hneg n hn
      rw [hadd] at h
      apply mul_left_cancel₀ Complex.I_ne_zero
      simp only [← mul_assoc, Complex.I_mul_I, neg_one_mul]
      linear_combination h
    intro n
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [Int.periodicHilbertSymbol_of_neg hn]
      exact hminus n hn
    · simpa [TauCeti.fourierCoeff_zero_eq_integral] using hzero
    · rw [Int.periodicHilbertSymbol_of_pos hn, ← hgr n, hminus (-n) (by omega), star_mul]
      simp only [hfr, RCLike.star_def, Complex.conj_I, mul_comm]

end MeasureTheory.Integrable

namespace MeasureTheory.Lp

variable {T : ℝ} [Fact (0 < T)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A periodic Hilbert conjugate of a real scalar `Lᵖ` input is real. Only its Fourier
coefficient relation is required; boundedness of an operator is not an extra hypothesis. -/
theorem isSelfAdjoint_of_fourierCoeff_periodicHilbert
    (f g : Lp ℂ p (haarAddCircle (T := T))) (hf : IsSelfAdjoint f)
    (hfg : ∀ n, AddCircle.fourierCoeff g n = periodicHilbertSymbol n • AddCircle.fourierCoeff f n) :
    IsSelfAdjoint g := by
  apply Lp.ext
  refine ((Lp.memLp (star g)).integrable Fact.out).ae_eq_of_forall_fourierCoeff_eq
    ((Lp.memLp g).integrable Fact.out) fun n ↦ ?_
  have hfr : star (AddCircle.fourierCoeff f (-n)) = AddCircle.fourierCoeff f n := by
    rw [← Lp.fourierCoeff_star, hf.star_eq]
  rw [Lp.fourierCoeff_star, hfg, hfg, smul_eq_mul, star_mul, hfr]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · simp [Int.periodicHilbertSymbol_of_neg hn,
      Int.periodicHilbertSymbol_of_pos (neg_pos.mpr hn), mul_comm]
  · simp
  · simp [Int.periodicHilbertSymbol_of_pos hn,
      Int.periodicHilbertSymbol_of_neg (neg_neg_of_pos hn), mul_comm]

/-- The mean-zero harmonic conjugate of a real scalar `Lᵖ` function is characterized by
real-valuedness, mean zero, and disappearance of the negative frequencies of `f + i g`.
Here `h` can be the value of any periodic Hilbert realization at `f`. -/
theorem eq_iff_of_fourierCoeff_periodicHilbert
    (f h g : Lp ℂ p (haarAddCircle (T := T))) (hf : IsSelfAdjoint f)
    (hfh : ∀ n, AddCircle.fourierCoeff h n = periodicHilbertSymbol n • AddCircle.fourierCoeff f n) :
    g = h ↔ IsSelfAdjoint g ∧ (∫ x, g x ∂haarAddCircle) = 0 ∧
      ∀ n : ℤ, n < 0 → AddCircle.fourierCoeff (⇑f + Complex.I • ⇑g) n = 0 := by
  have hreal (u : Lp ℂ p (haarAddCircle (T := T))) (hu : IsSelfAdjoint u) :
      (fun x ↦ star (u x)) =ᵐ[haarAddCircle] u := by
    filter_upwards [(Lp.coeFn_star u).symm] with x hx
    simpa only [hu.star_eq, Pi.star_apply] using hx
  have hchar (hg : IsSelfAdjoint g) :=
    ((Lp.memLp f).integrable Fact.out).fourierCoeff_eq_periodicHilbertSymbol_mul_iff
      ((Lp.memLp g).integrable Fact.out) (hreal f hf) (hreal g hg)
  constructor
  · intro hgh
    have hg : IsSelfAdjoint g := by
      rw [hgh]
      exact Lp.isSelfAdjoint_of_fourierCoeff_periodicHilbert f h hf hfh
    refine ⟨hg, (hchar hg).mp fun n ↦ ?_⟩
    rw [hgh]
    exact hfh n
  · rintro ⟨hg, hzero, hneg⟩
    have hcoeff := (hchar hg).mpr ⟨hzero, hneg⟩
    apply Lp.ext
    exact ((Lp.memLp g).integrable Fact.out).ae_eq_of_forall_fourierCoeff_eq
      ((Lp.memLp h).integrable Fact.out) fun n ↦ (hcoeff n).trans (hfh n).symm

end MeasureTheory.Lp
