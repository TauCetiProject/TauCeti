/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.SortedRe
public import TauCeti.Analysis.Calculus.DividedDifference.Hermite
public import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Functions of a real variable on matrices with real spectrum

For a complex matrix with real eigenvalues, apply a complex-valued function of a real
variable by prescribing its real derivatives at each eigenvalue. No diagonalizability
assumption is needed.

We count roots of the characteristic polynomial with algebraic multiplicity. Sorting their
real parts is continuous even through collisions. The resulting Hermite coefficients therefore
depend continuously on the matrix, and the same polynomial works for every matrix with the
same characteristic polynomial.
-/

public section

open Matrix Polynomial Finset
open scoped Matrix.Norms.L2Operator

namespace TauCeti

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {D : Set ℝ} {A : Matrix n n ℂ}

/-- Each Jordan index is bounded by the multiplicity of the corresponding real part
in the sorted list of characteristic roots. -/
theorem _root_.Matrix.jordanIndex_le_card_sortedEigenvalueRe
    (A : Matrix n n ℂ) (z : ℂ) :
    jordanIndex A z ≤ #{i | sortedEigenvalueRe A i = z.re} := by
  classical
  rw [jordanIndex_def]
  refine (rootMultiplicity_le_rootMultiplicity_of_dvd A.charpoly_monic.ne_zero
    A.minpoly_dvd_charpoly z).trans ?_
  rw [← count_roots]
  calc
    _ ≤ (A.charpoly.roots.map Complex.re).count z.re := by
      rw [Multiset.count_eq_card_filter_eq, Multiset.count_map]
      exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun _ h =>
        congrArg Complex.re h)
    _ = _ := by rw [← map_sortedEigenvalueRe, Multiset.count_map]; simp [Finset.card, eq_comm]

/-- Apply a function of a real variable to a matrix with real spectrum, using its ordinary
real derivatives as the jet at each eigenvalue. -/
def realMatrixFunction (f : ℝ → ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  primaryFunction A fun μ j => iteratedDeriv j f μ.re

/-- The underlying jet is formed from real derivatives at the real parts of eigenvalues. -/
theorem realMatrixFunction_def (f : ℝ → ℂ) (A : Matrix n n ℂ) :
    realMatrixFunction f A = primaryFunction A (fun μ j => iteratedDeriv j f μ.re) := (rfl)

/-- The polynomial determined by the characteristic roots, in monomial coordinates. -/
def realMatrixCoeffs (f : ℝ → ℂ) (A : Matrix n n ℂ) (i : Fin (Fintype.card n)) : ℂ :=
  (hermiteCoeffs (Complex.reCLM ∘ f) (sortedEigenvalueRe A) i : ℂ) +
    Complex.I * (hermiteCoeffs (Complex.imCLM ∘ f) (sortedEigenvalueRe A) i : ℂ)

/-- Interpolate the real and imaginary parts on the same ordered list. -/
theorem realMatrixCoeffs_def (f : ℝ → ℂ) (A : Matrix n n ℂ) (i : Fin (Fintype.card n)) :
    realMatrixCoeffs f A i =
      (hermiteCoeffs (Complex.reCLM ∘ f) (sortedEigenvalueRe A) i : ℂ) +
        Complex.I * (hermiteCoeffs (Complex.imCLM ∘ f) (sortedEigenvalueRe A) i : ℂ) :=
  (rfl)

/-- The coefficients only depend on the characteristic polynomial, not the Jordan blocks. -/
theorem realMatrixCoeffs_eq_of_charpoly_eq (f : ℝ → ℂ) {B : Matrix n n ℂ}
    (h : A.charpoly = B.charpoly) : realMatrixCoeffs f A = realMatrixCoeffs f B := by
  funext i
  rw [realMatrixCoeffs, realMatrixCoeffs, sortedEigenvalueRe_eq_of_charpoly_eq h]

variable {f : ℝ → ℂ}

/-- Coefficients vary continuously when all eigenvalue real parts lie in the open set. -/
theorem continuousOn_realMatrixCoeffs (hD : IsOpen D)
    (hf : ContDiffOn ℝ (Fintype.card n - 1 : ℕ) f D) :
    ContinuousOn (realMatrixCoeffs (n := n) f) {X | spectrum ℂ X ⊆ Complex.re ⁻¹' D} := by
  have h (g : ℂ →L[ℝ] ℝ) : ContinuousOn
      (fun X : Matrix n n ℂ => hermiteCoeffs (g ∘ f) (sortedEigenvalueRe X))
      {X | spectrum ℂ X ⊆ Complex.re ⁻¹' D} :=
    (continuousOn_hermiteCoeffs hD (g.contDiff.comp_contDiffOn hf)).comp
      continuous_sortedEigenvalueRe.continuousOn
      (fun X hX => ⟨monotone_sortedEigenvalueRe X, sortedEigenvalueRe_mem hX⟩)
  refine continuousOn_pi.mpr fun i => ?_
  exact (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_pi.mp (h Complex.reCLM) i)).add (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_pi.mp (h Complex.imCLM) i)))

private theorem primaryFunction_ofReal_eq_sum (g : ℝ → ℝ)
    (hA : spectrum ℂ A ⊆ Complex.ofReal '' D) :
    primaryFunction A (fun μ j => Complex.ofReal (iteratedDeriv j g μ.re)) =
      ∑ i : Fin (Fintype.card n), (hermiteCoeffs g (sortedEigenvalueRe A) i : ℂ) • A ^ i.val := by
  let p : ℝ[X] := ∑ i : Fin (Fintype.card n),
    C (hermiteCoeffs g (sortedEigenvalueRe A) i) * X ^ i.val
  have h : IsHermiteInterpolant A (fun μ j => Complex.ofReal (iteratedDeriv j g μ.re))
      (p.map Complex.ofRealHom) := by
    rw [isHermiteInterpolant_iff]
    intro μ hμ j hj
    have hk := hj.trans_le (A.jordanIndex_le_card_sortedEigenvalueRe μ)
    obtain ⟨a, _, rfl⟩ := hA hμ
    rw [iterate_derivative_map, ← Complex.ofRealHom_eq_coe, eval_map_apply]
    exact congrArg Complex.ofReal (eval_iterate_derivative_hermiteCoeffs g
      (monotone_sortedEigenvalueRe A) a hk)
  rw [primaryFunction_eq_aeval h]
  simp [p, Polynomial.map_sum, Algebra.smul_def]

/-- **Polynomial representation at a real spectrum.** Regularity is needed only at
the eigenvalues and only for positive derivative orders below each Jordan index. -/
theorem realMatrixFunction_eq_sum (hA : spectrum ℂ A ⊆ Complex.ofReal '' D)
    (hf : ∀ μ ∈ spectrum ℂ A, ∀ j : ℕ, 0 < j → j < jordanIndex A μ →
      ContDiffAt ℝ j f μ.re) :
    realMatrixFunction f A =
      ∑ i : Fin (Fintype.card n), realMatrixCoeffs f A i • A ^ i.val := by
  let jet (g : ℂ →L[ℝ] ℝ) := fun μ : ℂ => fun j : ℕ =>
    Complex.ofReal (iteratedDeriv j (g ∘ f) μ.re)
  have h : realMatrixFunction f A =
      primaryFunction A (jet Complex.reCLM + Complex.I • jet Complex.imCLM) := by
    rw [realMatrixFunction, primaryFunction_eq_iff]
    intro μ hμ j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · simp only [jet, Pi.add_apply, Pi.smul_apply, smul_eq_mul, iteratedDeriv_zero,
        Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I]
      exact (Complex.re_add_im _).symm
    have hd := hf μ hμ j hj₀ hj
    simp only [jet, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Complex.reCLM.iteratedDeriv_comp_left hd (i := j) le_rfl,
      Complex.imCLM.iteratedDeriv_comp_left hd (i := j) le_rfl]
    simpa only [Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I] using
      (Complex.re_add_im (iteratedDeriv j f μ.re)).symm
  rw [h, primaryFunction_add, primaryFunction_smul]
  unfold jet
  rw [primaryFunction_ofReal_eq_sum _ hA, primaryFunction_ofReal_eq_sum _ hA, Finset.smul_sum,
    ← sum_add_distrib]
  simp only [realMatrixCoeffs, add_smul, mul_smul]

/-- A function of class `C^(N - 1)` on an open set acts continuously on complex matrices of
order `N` whose spectrum is contained in that set of real numbers. -/
theorem continuousOn_realMatrixFunction (hD : IsOpen D)
    (hf : ContDiffOn ℝ (Fintype.card n - 1 : ℕ) f D) :
    ContinuousOn (realMatrixFunction (n := n) f) {X | spectrum ℂ X ⊆ Complex.ofReal '' D} := by
  have hc := continuousOn_realMatrixCoeffs (n := n) hD hf
  have hsub : Complex.ofReal '' D ⊆ Complex.re ⁻¹' D := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  refine ContinuousOn.congr ?_ fun X hX => realMatrixFunction_eq_sum hX ?_
  · exact continuousOn_finsetSum _ fun i _ =>
      (continuousOn_pi.mp (hc.mono (fun _ hx => Set.Subset.trans hx hsub)) i).smul
        (continuousOn_id.pow _)
  intro μ hμ j _ hj
  have hcard := (hj.trans_le (X.jordanIndex_le_card_sortedEigenvalueRe μ)).trans_le
    (card_filter_le _ _)
  rw [card_univ, Fintype.card_fin] at hcard
  exact (hf.contDiffAt (hD.mem_nhds (hsub (hX hμ)))).of_le
    (by exact_mod_cast (show j ≤ Fintype.card n - 1 by omega))

end

end TauCeti
