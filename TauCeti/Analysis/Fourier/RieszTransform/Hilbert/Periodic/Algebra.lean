/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Basic
public import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# The square and range of the periodic Hilbert transform

A linear realization of the periodic Hilbert symbol on Banach-valued `Lᵖ` squares to
minus the identity plus the projection onto constants. Its kernel consists of constants,
and its range consists of functions with integral zero. In particular its inverse on
the mean-zero functions is its negative.

The realization is specified by its Fourier coefficients. The algebraic identities need
no continuity, UMD or reflexivity assumption. The identities hold for every
`1 ≤ p ≤ ∞`, since these functions are integrable on the circle with Haar probability
measure. The scalar `L²` realization exists and has norm one, fixing the normalization.
It is the diagonal operator in `AddCircle.fourierBasis`, constructed using
`HilbertBasis.diagonal`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.4.
-/

public section

noncomputable section

open MeasureTheory
open AddCircle (haarAddCircle)
open Int (periodicHilbertSymbol)
open scoped ENNReal lp

namespace LinearMap

variable {T : ℝ} [Fact (0 < T)] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Squaring a periodic Hilbert realization gives the constant mean minus the input.
The constant term is essential, since the transform annihilates the zero frequency. -/
theorem apply_apply_eq_const_integral_sub_of_periodicHilbert
    (H : Lp E p (haarAddCircle (T := T)) →ₗ[ℂ] Lp E p (haarAddCircle (T := T)))
    (hH : ∀ f n, AddCircle.fourierCoeff (H f) n =
      periodicHilbertSymbol n • AddCircle.fourierCoeff f n)
    (f : Lp E p (haarAddCircle (T := T))) :
    H (H f) = Lp.const p haarAddCircle (∫ x, f x ∂haarAddCircle) - f := by
  apply Lp.ext
  refine ((Lp.memLp _).integrable Fact.out).ae_eq_of_forall_fourierCoeff_eq
    ((Lp.memLp _).integrable Fact.out) fun n ↦ ?_
  rw [hH, hH, smul_smul,
    AddCircle.fourierCoeff_congr_ae (Lp.coeFn_sub _ _)]
  simp only [Pi.sub_def]
  rw [TauCeti.fourierCoeff_sub ((Lp.memLp _).integrable Fact.out)
      ((Lp.memLp f).integrable Fact.out),
    AddCircle.fourierCoeff_congr_ae (Lp.coeFn_const _ _ _), ← Function.const_def,
    AddCircle.fourierCoeff_const]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · simp [Int.periodicHilbertSymbol_of_neg hn, hn.ne, Complex.I_mul_I]
  · simp [TauCeti.fourierCoeff_zero_eq_integral]
  · simp [Int.periodicHilbertSymbol_of_pos hn, hn.ne', Complex.I_mul_I]

omit [CompleteSpace E] [Fact (1 ≤ p)] in
/-- The output of a periodic Hilbert realization has integral zero. -/
@[simp]
theorem integral_apply_eq_zero_of_periodicHilbert
    (H : Lp E p (haarAddCircle (T := T)) →ₗ[ℂ] Lp E p (haarAddCircle (T := T)))
    (hH : ∀ f n, AddCircle.fourierCoeff (H f) n =
      periodicHilbertSymbol n • AddCircle.fourierCoeff f n)
    (f : Lp E p (haarAddCircle (T := T))) :
    ∫ x, H f x ∂haarAddCircle = 0 := by
  simpa [TauCeti.fourierCoeff_zero_eq_integral] using hH f 0

/-- A periodic Hilbert realization annihilates every constant function. -/
@[simp]
theorem apply_const_eq_zero_of_periodicHilbert
    (H : Lp E p (haarAddCircle (T := T)) →ₗ[ℂ] Lp E p (haarAddCircle (T := T)))
    (hH : ∀ f n, AddCircle.fourierCoeff (H f) n =
      periodicHilbertSymbol n • AddCircle.fourierCoeff f n)
    (v : E) : H (Lp.const p haarAddCircle v) = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  refine ((Lp.memLp _).integrable Fact.out).ae_eq_zero_of_forall_fourierCoeff_eq_zero
    fun n ↦ ?_
  rw [hH, AddCircle.fourierCoeff_congr_ae (Lp.coeFn_const _ _ _), ← Function.const_def,
    AddCircle.fourierCoeff_const]
  by_cases hn : n = 0 <;> simp [hn]

/-- The kernel of a periodic Hilbert realization consists exactly of the constants. -/
theorem apply_eq_zero_iff_of_periodicHilbert
    (H : Lp E p (haarAddCircle (T := T)) →ₗ[ℂ] Lp E p (haarAddCircle (T := T)))
    (hH : ∀ f n, AddCircle.fourierCoeff (H f) n =
      periodicHilbertSymbol n • AddCircle.fourierCoeff f n)
    (f : Lp E p (haarAddCircle (T := T))) :
    H f = 0 ↔ f = Lp.const p haarAddCircle (∫ x, f x ∂haarAddCircle) := by
  constructor
  · intro hf
    have h := H.apply_apply_eq_const_integral_sub_of_periodicHilbert hH f
    rw [hf, map_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  · intro hf
    rw [hf]
    exact H.apply_const_eq_zero_of_periodicHilbert hH _

/-- A function is in the range of a periodic Hilbert realization exactly when its mean
vanishes. On this subspace a preimage is minus its Hilbert transform. -/
theorem exists_apply_eq_iff_integral_eq_zero_of_periodicHilbert
    (H : Lp E p (haarAddCircle (T := T)) →ₗ[ℂ] Lp E p (haarAddCircle (T := T)))
    (hH : ∀ f n, AddCircle.fourierCoeff (H f) n =
      periodicHilbertSymbol n • AddCircle.fourierCoeff f n)
    (f : Lp E p (haarAddCircle (T := T))) :
    (∃ g, H g = f) ↔ ∫ x, f x ∂haarAddCircle = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact H.integral_apply_eq_zero_of_periodicHilbert hH g
  · intro hf
    refine ⟨-H f, ?_⟩
    rw [map_neg, H.apply_apply_eq_const_integral_sub_of_periodicHilbert hH f, hf]
    simp

end LinearMap

namespace Real

/-- On scalar `L²` the periodic Hilbert symbol has a bounded realization with norm one.
Together with the square identity, this supplies the normalization on the mean-zero modes. -/
theorem exists_periodicHilbertTransform_L2 (T : ℝ) [Fact (0 < T)] :
    ∃ H : Lp ℂ 2 (haarAddCircle (T := T)) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := T)),
      ‖H‖ = 1 ∧ ∀ f n, AddCircle.fourierCoeff (H f) n =
        periodicHilbertSymbol n • AddCircle.fourierCoeff f n := by
  have hb (n : ℤ) : ‖periodicHilbertSymbol n‖ ≤ 1 := by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · simp [Int.periodicHilbertSymbol_of_neg hn]
    · simp
    · simp [Int.periodicHilbertSymbol_of_pos hn]
  let m : ℓ^∞(ℤ, ℂ) := ⟨periodicHilbertSymbol, memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; exact hb n⟩⟩
  refine ⟨AddCircle.fourierBasis.diagonal m, ?_, ?_⟩
  · rw [HilbertBasis.norm_diagonal]
    apply le_antisymm (lp.norm_le_of_forall_le zero_le_one hb)
    have h := lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) m 1
    simpa [m, Int.periodicHilbertSymbol_of_pos (by decide : (0 : ℤ) < 1)] using h
  · intro f n
    have h := AddCircle.fourierBasis.repr_diagonal m f n
    rw [AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr] at h
    exact h

end Real
