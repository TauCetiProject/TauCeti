/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.SMul
public import TauCeti.Analysis.Fourier.ZMod.Matrix

/-!
# Finite difference stencils on periodic grids

A stencil is a finitely supported family of complex coefficients indexed by integer offsets.
Its symbol is the trigonometric polynomial with positive exponential phase. On a periodic grid,
the coefficient at offset `m` multiplies the input at `j + m`. Consequently the first column of
the stencil matrix collects coefficients at offsets congruent to the negative row index.
Offsets that coincide modulo the grid size are added, including on grids of size one or two.

The action formula `stencilMatrix_mulVec` fixes this orientation. The discrete Fourier
transform of the first column is the symbol sampled at the grid frequencies, and
`dftMatrix_mul_stencilMatrix` gives the resulting diagonalization. These identities allow
operator norm estimates for periodic finite difference schemes to be reduced to their symbols.

## References

* L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential
  Equations*, 1996, Chapters 3 and 4 (Fourier analysis of constant-coefficient schemes).
-/

public section

open scoped Real
open Matrix

namespace TauCeti

/-- The symbol of a stencil, with positive phase: `∑ m, a m * exp (i m θ)`. -/
noncomputable def stencilSymbol (a : ℤ →₀ ℂ) (θ : ℝ) : ℂ :=
  a.sum fun m c ↦ c * Complex.exp ((m : ℂ) * θ * Complex.I)

/-- The symbol is the finite sum over the nonzero stencil coefficients. -/
theorem stencilSymbol_eq_sum (a : ℤ →₀ ℂ) (θ : ℝ) :
    stencilSymbol a θ = ∑ m ∈ a.support, a m * Complex.exp ((m : ℂ) * θ * Complex.I) :=
  (rfl)

/-- The zero stencil has zero symbol. -/
@[simp]
theorem stencilSymbol_zero (θ : ℝ) : stencilSymbol 0 θ = 0 := by
  simp [stencilSymbol]

/-- A stencil supported at one offset has a single exponential as its symbol. -/
@[simp]
theorem stencilSymbol_single (m : ℤ) (c : ℂ) (θ : ℝ) :
    stencilSymbol (Finsupp.single m c) θ = c * Complex.exp ((m : ℂ) * θ * Complex.I) := by
  simp [stencilSymbol]

/-- Adding stencils adds their symbols. -/
@[simp]
theorem stencilSymbol_add (a b : ℤ →₀ ℂ) (θ : ℝ) :
    stencilSymbol (a + b) θ = stencilSymbol a θ + stencilSymbol b θ := by
  simp [stencilSymbol, Finsupp.sum_add_index', add_mul]

/-- Scaling the coefficients scales the symbol. -/
@[simp]
theorem stencilSymbol_smul (c : ℂ) (a : ℤ →₀ ℂ) (θ : ℝ) :
    stencilSymbol (c • a) θ = c * stencilSymbol a θ := by
  simp [stencilSymbol, Finsupp.sum_smul_index, mul_assoc, Finsupp.mul_sum]

/-- At frequency zero the symbol is the sum of the coefficients. -/
@[simp]
theorem stencilSymbol_apply_zero (a : ℤ →₀ ℂ) : stencilSymbol a 0 = a.sum (fun _ c ↦ c) := by
  simp [stencilSymbol]

/-- A stencil symbol is continuous in the frequency. -/
@[fun_prop]
theorem continuous_stencilSymbol (a : ℤ →₀ ℂ) : Continuous (stencilSymbol a) := by
  unfold stencilSymbol Finsupp.sum
  fun_prop

/-- Integer offsets make every stencil symbol `2π`-periodic. -/
theorem periodic_stencilSymbol (a : ℤ →₀ ℂ) :
    Function.Periodic (stencilSymbol a) (2 * π) := by
  intro θ
  apply Finsupp.sum_congr
  intro m _
  have hphase : (m : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * Complex.I =
      (m : ℂ) * θ * Complex.I + m * (2 * π * Complex.I) := by push_cast; ring
  rw [hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The stencil matrix is the circulant whose first column collects the coefficients at
negative offsets modulo `N`. The `mapDomain` construction sums coefficients with the same
residue rather than choosing representatives. -/
noncomputable def stencilMatrix (a : ℤ →₀ ℂ) (N : ℕ) : Matrix (ZMod N) (ZMod N) ℂ :=
  circulant (a.mapDomain (fun m : ℤ ↦ -(m : ZMod N)))

/-- The first column is the pushforward of the stencil along reduction of negative offsets. -/
theorem stencilMatrix_eq_circulant (a : ℤ →₀ ℂ) (N : ℕ) :
    stencilMatrix a N = circulant (a.mapDomain (fun m : ℤ ↦ -(m : ZMod N))) :=
  (rfl)

/-- An entry is the sum of coefficients whose offsets carry its row to its column. -/
theorem stencilMatrix_apply (a : ℤ →₀ ℂ) (N : ℕ) (j k : ZMod N) :
    stencilMatrix a N j k = ∑ m ∈ a.support, if -(m : ZMod N) = j - k then a m else 0 := by
  simp [stencilMatrix, Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply]

/-- The zero stencil has zero matrix. -/
@[simp]
theorem stencilMatrix_zero (N : ℕ) : stencilMatrix 0 N = 0 := by
  ext j k
  simp [stencilMatrix]

/-- A single offset gives the corresponding weighted cyclic translation. -/
@[simp]
theorem stencilMatrix_single (m : ℤ) (c : ℂ) (N : ℕ) :
    stencilMatrix (Finsupp.single m c) N = circulant (Pi.single (-(m : ZMod N)) c) := by
  ext j k
  simp [stencilMatrix, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- Adding stencils adds their periodic-grid matrices. -/
@[simp]
theorem stencilMatrix_add (a b : ℤ →₀ ℂ) (N : ℕ) :
    stencilMatrix (a + b) N = stencilMatrix a N + stencilMatrix b N := by
  simp [stencilMatrix, Finsupp.mapDomain_add, Finsupp.coe_add, circulant_add]

/-- Scaling the coefficients scales the periodic-grid matrix. -/
@[simp]
theorem stencilMatrix_smul (c : ℂ) (a : ℤ →₀ ℂ) (N : ℕ) :
    stencilMatrix (c • a) N = c • stencilMatrix a N := by
  simp [stencilMatrix, Finsupp.mapDomain_smul, Finsupp.coe_smul, circulant_smul]

/-- Applying a stencil matrix evaluates the input at positive offsets from each row.
This formula includes aliasing when distinct integer offsets coincide modulo `N`. -/
theorem stencilMatrix_mulVec (a : ℤ →₀ ℂ) {N : ℕ} [NeZero N]
    (u : ZMod N → ℂ) (j : ZMod N) :
    (stencilMatrix a N *ᵥ u) j = a.sum (fun m c ↦ c * u (j + m)) := by
  classical
  rw [stencilMatrix, mulVec, dotProduct]
  have hreindex : (∑ k : ZMod N,
      (a.mapDomain (fun m : ℤ ↦ -(m : ZMod N))) (j - k) * u k) =
      ∑ r : ZMod N, (a.mapDomain (fun m : ℤ ↦ -(m : ZMod N))) r * u (j - r) := by
    exact Fintype.sum_equiv (Equiv.subLeft j) _ _ (fun k ↦ by simp)
  simp only [circulant_apply]
  rw [hreindex, ← Finsupp.sum_fintype _ (fun r c ↦ c * u (j - r)) (fun _ ↦ zero_mul _)]
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  simp [sub_neg_eq_add]

/-- The Fourier transform of the first column is the symbol sampled at grid frequencies. -/
theorem dft_stencilMatrix_col_zero (a : ℤ →₀ ℂ) {N : ℕ} [NeZero N] (k : ZMod N) :
    ZMod.dft (fun j ↦ stencilMatrix a N j 0) k =
      stencilSymbol a (2 * π * k.val / N) := by
  simp only [stencilMatrix, circulant_apply, sub_zero, ZMod.dft_apply, smul_eq_mul]
  rw [← Finsupp.sum_fintype _ _ (fun _ ↦ mul_zero _)]
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)]
  apply Finsupp.sum_congr
  intro m _
  have hchar : ZMod.stdAddChar (-(-(m : ZMod N) * k)) =
      Complex.exp ((m : ℂ) * (2 * π * k.val / N : ℝ) * Complex.I) := by
    calc
      ZMod.stdAddChar (-(-(m : ZMod N) * k)) =
          ZMod.stdAddChar (((m * (k.val : ℤ) : ℤ) : ZMod N)) := by
        simp
      _ = _ := by
        rw [ZMod.stdAddChar_coe]
        push_cast
        congr 1
        ring
  rw [hchar, mul_comm]

/-- The Fourier matrix diagonalizes the periodic stencil matrix with the sampled symbol
on the diagonal. -/
theorem dftMatrix_mul_stencilMatrix (a : ℤ →₀ ℂ) (N : ℕ) [NeZero N] :
    dftMatrix N * stencilMatrix a N =
      diagonal (fun k : ZMod N ↦ stencilSymbol a (2 * π * k.val / N)) * dftMatrix N := by
  have hcol : (fun j ↦ stencilMatrix a N j 0) =
      (a.mapDomain (fun m : ℤ ↦ -(m : ZMod N))) := by
    ext j
    simp [stencilMatrix]
  have hsymbol : ZMod.dft (a.mapDomain (fun m : ℤ ↦ -(m : ZMod N))) =
      fun k : ZMod N ↦ stencilSymbol a (2 * π * k.val / N) := by
    rw [← hcol]
    ext k
    exact dft_stencilMatrix_col_zero a k
  rw [stencilMatrix, dftMatrix_mul_circulant, hsymbol]

/-- Each grid character is an eigenvector, with eigenvalue given by the sampled symbol. -/
theorem hasEigenvector_stencilMatrix (a : ℤ →₀ ℂ) {N : ℕ} [NeZero N] (k : ZMod N) :
    Module.End.HasEigenvector (stencilMatrix a N).mulVecLin
      (stencilSymbol a (2 * π * k.val / N))
      (fun j ↦ ZMod.stdAddChar (j * k)) := by
  have h := hasEigenvector_circulant
    (fun j ↦ stencilMatrix a N j 0) k
  have hmatrix : circulant (fun j ↦ stencilMatrix a N j 0) = stencilMatrix a N := by
    ext i j
    simp [stencilMatrix]
  rw [hmatrix, dft_stencilMatrix_col_zero] at h
  exact h

end TauCeti
