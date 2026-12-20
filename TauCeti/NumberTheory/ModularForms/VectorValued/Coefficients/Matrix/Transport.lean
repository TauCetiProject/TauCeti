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
Matching and support conditions transport through the nonzero entries; a supplied left
inverse recovers matching in both directions.

This contribution was aided by Muse Spark and Codex.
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
      apply Matrix.sum_mul_eq_of_eq_on_nonzero
      intro i hi
      rw [hcompat j i hi]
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

/-- Matching on a specified set of integer degrees is preserved by finite matrix action. -/
theorem matrixCoefficients_match {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c d : ι → ℤ → ℂ) (S : Set ℤ) (he : ∀ i n, n ∈ S → c i n = d i n) :
    ∀ j n, n ∈ S → matrixCoefficients A c j n = matrixCoefficients A d j n := by
  intro j n hn
  simp only [matrixCoefficients_apply]
  exact Matrix.sum_mul_eq_of_eq_on_nonzero A (fun i ↦ c i n) (fun i ↦ d i n) j
    (fun i _ ↦ he i n hn)

/-- A row's lower support bound only requires vanishing at its nonzero entries. -/
theorem matrixCoefficients_below {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c : ι → ℤ → ℂ) (L : κ → ℤ)
    (hl : ∀ j i n, A j i ≠ 0 → n < L j → c i n = 0) :
    ∀ j n, n < L j → matrixCoefficients A c j n = 0 := by
  intro j n hn
  rw [matrixCoefficients_apply]
  calc
    (∑ i, A j i * c i n) = ∑ i, A j i * 0 :=
      Matrix.sum_mul_eq_of_eq_on_nonzero A (fun i ↦ c i n) 0 j (fun i hi ↦ hl j i n hi hn)
    _ = 0 := by simp

/-- A supplied left inverse makes matching on any set of degrees equivalent in both directions. -/
theorem matrixCoefficients_match_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (A : Matrix κ ι ℂ) (B : Matrix ι κ ℂ) (hBA : B * A = 1)
    (c d : ι → ℤ → ℂ) (S : Set ℤ) :
    (∀ j n, n ∈ S → matrixCoefficients A c j n = matrixCoefficients A d j n) ↔
      ∀ i n, n ∈ S → c i n = d i n := by
  constructor
  · intro he i n hn
    have hv : (A *ᵥ fun k ↦ c k n) = (A *ᵥ fun k ↦ d k n) := by
      funext j
      simpa only [matrixCoefficients_apply, Matrix.mulVec_apply_eq_sum] using he j n hn
    have h := congrArg (fun v ↦ B *ᵥ v) hv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec,
      Matrix.one_mulVec] at h
    exact congrFun h i
  · exact matrixCoefficients_match A c d S

end TauCeti.ModularForms.VectorValued.Coefficients
