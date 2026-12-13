/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Powers of matrices and the spectral radius

The growth of the powers of a square matrix is governed by its complex spectrum. If all the
complex characteristic roots of a real matrix have modulus strictly less than a positive rate, its
powers admit a uniform geometric bound at that rate.

The powers of a complex square matrix `G` tend to zero, entrywise, if and only if its spectral
radius `spectralRadius ℂ G` is less than one; for a real matrix the same holds with the spectral
radius of the matrix viewed over `ℂ`. This is the convergence criterion of the stationary
iterations `x ↦ G *ᵥ x + c` of `Matrix.forall_exists_tendsto_stationaryIterate_iff`, read through
the spectrum. A norm below one is not necessary: `!![1/2, 1; 0, 1/2]` has row-sum norm `3/2` and
spectral radius `1/2`. The real spectral radius `spectralRadius ℝ G`, a supremum over real
eigenvalues only, would not do: `!![0, -2; 2, 0]` has no real eigenvalue, so its real spectral
radius is `0`, yet its square is `-4 • 1` and its powers do not tend to zero.

## Main results

* `Matrix.exists_norm_pow_mulVec_le_of_aroots`: a geometric bound on the powers of a real matrix
  from a bound on its complex characteristic roots.
* `Matrix.isTopologicallyNilpotent_iff_spectralRadius_lt_one`: `G ^ k → 0` for a complex matrix
  `G` if and only if `spectralRadius ℂ G < 1`.
* `Matrix.isTopologicallyNilpotent_iff_spectralRadius_map_lt_one`: `G ^ k → 0` for a real matrix
  `G` if and only if the spectral radius of `G.map (↑) : Matrix ι ι ℂ` is less than one.

* `Matrix.isTopologicallyNilpotent_iff_forall_mem_spectrum_norm_lt_one` gives the
  eigenvalue criterion, and `Matrix.isTopologicallyNilpotent_map_ofReal_iff` transfers
  convergence between a real matrix and its complexification.

## References

* Yousef Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003:
  Theorem 1.10, p. 20.
-/

public section

open Polynomial
open scoped Matrix ENNReal NNReal

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Strict bounds on all complex characteristic roots give a common geometric bound for the
action of all powers on real vectors, in the maximum norm. -/
theorem exists_norm_pow_mulVec_le_of_aroots (M : Matrix ι ι ℝ) {r : ℝ} (hr : 0 < r)
    (hM : ∀ z ∈ M.charpoly.aroots ℂ, ‖z‖ < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (x : ι → ℝ), ‖(M ^ k) *ᵥ x‖ ≤ C * r ^ k * ‖x‖ := by
  let := Matrix.linftyOpNormedRing (n := ι) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (R := ℂ) (n := ι) (α := ℂ)
  let N : Matrix ι ι ℂ := M.map Complex.ofReal
  have hchar : N.charpoly = M.charpoly.map (algebraMap ℝ ℂ) :=
    Matrix.charpoly_map M Complex.ofRealHom
  let S := M.charpoly.aroots ℂ
  let s := S.toFinset.sup fun z ↦ ‖z‖₊
  have hs : (s : ℝ) < r := by
    have hr' : (⊥ : ℝ≥0) < ⟨r, hr.le⟩ := hr
    exact (Finset.sup_lt_iff hr').2
      (fun z hz ↦ hM z (Multiset.mem_toFinset.1 hz))
  have hrad : spectralRadius ℂ N ≤ (s : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    have hzS : z ∈ S := by
      dsimp only [S]
      rw [Polynomial.aroots_def, ← hchar]
      exact (Polynomial.mem_roots N.charpoly_monic.ne_zero).2
        (Matrix.mem_spectrum_iff_isRoot_charpoly.1 hz)
    rw [eNorm_eq_nnNorm]
    exact_mod_cast Finset.le_sup (f := fun z : ℂ ↦ ‖z‖₊) (Multiset.mem_toFinset.2 hzS)
  rw [spectrum.spectralRadius_eq_gelfandRadius] at hrad
  have hgr : gelfandRadius N < r := by
    apply lt_of_le_of_lt _ hs
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hrad
  obtain ⟨C, hC, hb⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt N hgr
  refine ⟨C, hC, fun k x ↦ ?_⟩
  have hpow : (M ^ k).map Complex.ofReal = N ^ k := Matrix.map_pow M Complex.ofRealHom k
  have hnorm (v : ι → ℝ) : ‖(fun i ↦ (v i : ℂ))‖ = ‖v‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        (fun i ↦ by simpa only [Complex.norm_real] using norm_le_pi_norm v i)
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        (fun i ↦ by simpa only [Complex.norm_real] using
          norm_le_pi_norm (fun j ↦ (v j : ℂ)) i)
  calc
    ‖(M ^ k) *ᵥ x‖ = ‖(N ^ k) *ᵥ (fun i ↦ (x i : ℂ))‖ := by
      rw [← hpow, map_ofReal_mulVec, hnorm]
    _ ≤ ‖N ^ k‖ * ‖(fun i ↦ (x i : ℂ))‖ := linfty_opNorm_mulVec _ _
    _ ≤ C * r ^ k * ‖x‖ := by
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)

/-- **The spectral radius criterion.** The powers of a complex square matrix tend to zero,
entrywise, if and only if its spectral radius is less than one. -/
theorem isTopologicallyNilpotent_iff_spectralRadius_lt_one (G : Matrix ι ι ℂ) :
    IsTopologicallyNilpotent G ↔ spectralRadius ℂ G < 1 := by
  -- The row-sum operator norm makes the square matrices a complex Banach algebra whose topology
  -- is the entrywise one.
  open scoped Matrix.Norms.Operator in
  exact TauCeti.isTopologicallyNilpotent_iff_spectralRadius_lt_one

/-- **The spectral radius criterion** for real matrices. The powers of a real square matrix tend to
zero if and only if the spectral radius of the same matrix over `ℂ` is less than one. -/
theorem isTopologicallyNilpotent_iff_spectralRadius_map_lt_one (G : Matrix ι ι ℝ) :
    IsTopologicallyNilpotent G ↔ spectralRadius ℂ (G.map ((↑) : ℝ → ℂ)) < 1 := by
  have hpow (k : ℕ) : (G ^ k).map ((↑) : ℝ → ℂ) = G.map (↑) ^ k :=
    Matrix.map_pow G Complex.ofRealHom k
  rw [← isTopologicallyNilpotent_iff_spectralRadius_lt_one, IsTopologicallyNilpotent,
    IsTopologicallyNilpotent,
    (Complex.isometry_ofReal.isEmbedding.matrix_map (m := ι) (n := ι)).isInducing.tendsto_nhds_iff]
  simp [Function.comp_def, hpow]

/-- A complex square matrix has powers tending to zero exactly when the open unit
disk contains its spectrum. This also holds for the empty matrix. -/
theorem isTopologicallyNilpotent_iff_forall_mem_spectrum_norm_lt_one (G : Matrix ι ι ℂ) :
    IsTopologicallyNilpotent G ↔ ∀ μ ∈ spectrum ℂ G, ‖μ‖ < 1 := by
  classical
  rw [isTopologicallyNilpotent_iff_spectralRadius_lt_one, spectralRadius_eq_of_unital]
  let s := G.finite_spectrum.toFinset
  have hs : (s : Set ℂ) = spectrum ℂ G := Set.Finite.coe_toFinset _
  rw [← hs]
  simp only [Finset.mem_coe, ← Finset.sup_eq_iSup, Finset.sup_lt_iff (by simp : (⊥ : ℝ≥0∞) < 1),
    ← ofReal_norm, ENNReal.ofReal_lt_one]

/-- Complexification preserves and reflects convergence of matrix powers to zero. -/
@[simp]
theorem isTopologicallyNilpotent_map_ofReal_iff (G : Matrix ι ι ℝ) :
    IsTopologicallyNilpotent (G.map Complex.ofReal) ↔ IsTopologicallyNilpotent G := by
  rw [isTopologicallyNilpotent_iff_spectralRadius_lt_one,
    isTopologicallyNilpotent_iff_spectralRadius_map_lt_one]

end Matrix
