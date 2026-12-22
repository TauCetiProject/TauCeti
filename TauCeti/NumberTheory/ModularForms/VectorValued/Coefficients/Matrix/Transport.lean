/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import TauCeti.NumberTheory.ModularForms.VectorValued.Coefficients.LiftTransport
public import TauCeti.LinearAlgebra.Matrix.MulVec.Bounds
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
/-!
# Matrix action on full vector expansions

A finite matrix combines coefficients at each degree. When its nonzero entries join equal
exponent lifts, the resulting full series sums to the matrix-transformed specified function.
Vanishing below a lower bound transports through the nonzero entries of each row.
-/
public section
open scoped BigOperators Matrix
namespace TauCeti.ModularForms.VectorValued.Coefficients

/-- Apply a matrix to the coefficient vector at each index. -/
def matrixCoefficients {ι κ X : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c : ι → X → ℂ) : κ → X → ℂ := fun j n ↦ (A *ᵥ fun i ↦ c i n) j

/-- Evaluation of matrix-transformed coefficients is the row-weighted finite sum. -/
@[simp]
theorem matrixCoefficients_apply {ι κ X : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c : ι → X → ℂ) (j : κ) (n : X) :
    matrixCoefficients A c j n = ∑ i, A j i * c i n := (rfl)

/-- Finite matrix action preserves the full expansion when every nonzero entry joins equal
exponent lifts. -/
def FixedVectorExpansion.matrixTransport {X ι κ : Type*} [Fintype ι]
    {F : X → ι → ℂ} {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave)
    (A : Matrix κ ι ℂ) (beta : κ → ℂ)
    (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j) :
    FixedVectorExpansion (fun x j ↦ (A *ᵥ F x) j) wave where
  exponent := beta
  coeff := matrixCoefficients A s.coeff
  fullSum := by
    intro x j
    have hs := hasSum_sum (s := Finset.univ) (fun i _ ↦ (s.fullSum x i).mul_left (A j i))
    have he : (fun n : ℤ ↦ matrixCoefficients A s.coeff j n * wave (beta j + (n : ℂ)) x) =
        (fun n : ℤ ↦ ∑ i, A j i * (s.coeff i n * wave (s.exponent i + (n : ℂ)) x)) := by
      funext n
      rw [matrixCoefficients_apply, Finset.sum_mul]
      simp only [mul_assoc]
      simpa only [Matrix.mulVec_apply_eq_sum] using
        Matrix.mulVec_apply_congr_of_ne_zero A
          (fun i ↦ s.coeff i n * wave (beta j + (n : ℂ)) x)
          (fun i ↦ s.coeff i n * wave (s.exponent i + (n : ℂ)) x) j
          (fun i hi ↦ by rw [hcompat j i hi])
    rw [he]
    simpa only [Matrix.mulVec_apply_eq_sum] using hs

/-- The transported expansion has the matrix-transformed coefficient dictionary. -/
@[simp]
theorem FixedVectorExpansion.matrixTransport_coeff {X ι κ : Type*} [Fintype ι]
    {F : X → ι → ℂ} {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave)
    (A : Matrix κ ι ℂ) (beta : κ → ℂ)
    (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j) (j : κ) (n : ℤ) :
    (s.matrixTransport A beta hcompat).coeff j n = matrixCoefficients A s.coeff j n := (rfl)

/-- The transported expansion uses the supplied target exponent lifts. -/
@[simp]
theorem FixedVectorExpansion.matrixTransport_exponent {X ι κ : Type*} [Fintype ι]
    {F : X → ι → ℂ} {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave)
    (A : Matrix κ ι ℂ) (beta : κ → ℂ)
    (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j) (j : κ) :
    (s.matrixTransport A beta hcompat).exponent j = beta j := (rfl)

/-- A transformed row vanishes below a lower bound when the coefficients vanish there at the
nonzero entries of that row. -/
theorem matrixCoefficients_eq_zero_of_lt {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c : ι → ℤ → ℂ) (L : κ → ℤ)
    (hl : ∀ j i n, A j i ≠ 0 → n < L j → c i n = 0) :
    ∀ j n, n < L j → matrixCoefficients A c j n = 0 := by
  intro j n hn
  rw [matrixCoefficients_apply, ← Matrix.mulVec_apply_eq_sum,
    Matrix.mulVec_apply_congr_of_ne_zero A (fun i ↦ c i n) 0 j (fun i hi ↦ hl j i n hi hn),
    Matrix.mulVec_zero, Pi.zero_apply]

end TauCeti.ModularForms.VectorValued.Coefficients
