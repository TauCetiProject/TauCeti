/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Hypotheses on the kernels of determinantal point processes

A kernel `K : S → S → 𝕜` on a measure space `(S, μ)` enters the theory of determinantal point
processes through the determinants `det [K (xᵢ, xⱼ)]` of its kernel matrices. This file states
the two standing hypotheses on such kernels:

* `TauCeti.IsAEPSDKernel`: the kernel matrices `[K (xᵢ, xⱼ)]` are positive semidefinite at
  almost every tuple of points;
* `TauCeti.IsLocallyIntegrableDiagonal`: the positive part of the real part of the diagonal
  `x ↦ K x x` has finite lower Lebesgue integral over every bounded window, a measurable set
  with compact closure.

Kernels that agree almost everywhere on the diagonal and `μ ⊗ μ`-almost everywhere have the same
kernel matrices at almost every tuple (`TauCeti.ae_submatrix_eq_of_ae_eq`). The two-point kernel
matrices of an almost everywhere positive semidefinite kernel are Hermitian with nonnegative
determinant at almost every pair (`TauCeti.IsAEPSDKernel.ae_re_det_two_point`).

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), §4.2.
-/

public section

noncomputable section

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

namespace TauCeti

variable {S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace S]

/-- The kernel matrices `[K (xᵢ, xⱼ)]` are positive semidefinite at almost every tuple of
points. -/
def IsAEPSDKernel (K : S → S → 𝕜) (μ : Measure S) : Prop :=
  ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), ((Matrix.of K).submatrix x x).PosSemidef

/-- The defining property of an almost everywhere positive semidefinite kernel, usable without
unfolding the predicate. -/
theorem isAEPSDKernel_iff {K : S → S → 𝕜} {μ : Measure S} :
    IsAEPSDKernel K μ ↔
      ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ), ((Matrix.of K).submatrix x x).PosSemidef :=
  (Iff.rfl)

omit [RCLike 𝕜] in
/-- Kernels that agree almost everywhere on the diagonal and `μ ⊗ μ`-almost everywhere have the
same kernel matrices at almost every tuple. -/
theorem ae_submatrix_eq_of_ae_eq {K K' : S → S → 𝕜} {μ : Measure S} [SigmaFinite μ]
    (hdiag : ∀ᵐ x ∂μ, K x x = K' x x)
    (hoff : ∀ᵐ p ∂μ.prod μ, K p.1 p.2 = K' p.1 p.2) {ι : Type*} [Fintype ι] :
    ∀ᵐ x ∂(Measure.pi fun _ : ι ↦ μ),
      (Matrix.of K).submatrix x x = (Matrix.of K').submatrix x x := by
  have hentry (i j : ι) : ∀ᵐ x ∂(Measure.pi fun _ : ι ↦ μ), K (x i) (x j) = K' (x i) (x j) := by
    rcases eq_or_ne i j with rfl | hij
    · exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : ι ↦ μ) i).ae hdiag
    · exact (Measure.quasiMeasurePreserving_eval_pair (fun _ : ι ↦ μ) hij).ae hoff
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (hentry i)] with x hx
  ext i j
  exact hx i j

/-- At `μ ⊗ μ`-almost every pair `(x, y)`, the two-point kernel matrix of an almost everywhere
positive semidefinite kernel is Hermitian with nonnegative determinant: the two-point
determinant has real part `K x x K y y - ‖K x y‖²` (through real parts on the diagonal), and
`‖K x y‖² ≤ K x x K y y`. -/
theorem IsAEPSDKernel.ae_re_det_two_point {K : S → S → 𝕜} {μ : Measure S} [SigmaFinite μ]
    (hK : IsAEPSDKernel K μ) :
    ∀ᵐ p ∂μ.prod μ,
      RCLike.re (K p.1 p.1 * K p.2 p.2 - K p.1 p.2 * K p.2 p.1) =
          RCLike.re (K p.1 p.1) * RCLike.re (K p.2 p.2) - ‖K p.1 p.2‖ ^ 2 ∧
        ‖K p.1 p.2‖ ^ 2 ≤ RCLike.re (K p.1 p.1) * RCLike.re (K p.2 p.2) := by
  filter_upwards [(measurePreserving_finTwoArrow μ).symm.quasiMeasurePreserving.ae
    (isAEPSDKernel_iff.1 hK 2)] with p hp
  obtain ⟨x, y⟩ := p
  have hle := hp.normSq_le 0 1
  have hyx := hp.isHermitian.apply 1 0
  have hxx := hp.isHermitian.coe_re_apply_self 0
  have hyy := hp.isHermitian.coe_re_apply_self 1
  simp only [MeasurableEquiv.finTwoArrow_symm_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.cons_zero, Fin.cons_one] at hle hyx hxx hyy
  dsimp only
  rw [RCLike.normSq_eq_def'] at hle
  refine ⟨?_, hle⟩
  rw [← hyx, ← hxx, ← hyy, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_mul,
    ← RCLike.ofReal_pow, ← RCLike.ofReal_sub]
  simp only [RCLike.ofReal_re]

variable [TopologicalSpace S]

/-- The positive part of the real part of the diagonal `x ↦ K x x` has finite lower Lebesgue
integral over every bounded window, a measurable set with compact closure. For spectral kernels
the diagonal is real and nonnegative almost everywhere on each window, so this bounds the
integral of the diagonal itself. -/
def IsLocallyIntegrableDiagonal (K : S → S → 𝕜) (μ : Measure S) : Prop :=
  ∀ W : Set S, MeasurableSet W → IsCompact (closure W) →
    ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ < ∞

/-- The defining property of a locally integrable diagonal, usable without unfolding the
predicate. -/
theorem isLocallyIntegrableDiagonal_iff {K : S → S → 𝕜} {μ : Measure S} :
    IsLocallyIntegrableDiagonal K μ ↔
      ∀ W : Set S, MeasurableSet W → IsCompact (closure W) →
        ∫⁻ x in W, ENNReal.ofReal (RCLike.re (K x x)) ∂μ < ∞ :=
  (Iff.rfl)

end TauCeti
