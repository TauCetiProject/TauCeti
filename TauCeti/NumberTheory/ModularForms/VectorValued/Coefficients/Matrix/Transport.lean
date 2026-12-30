/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import TauCeti.NumberTheory.ModularForms.VectorValued.Coefficients.LiftTransport
public import TauCeti.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
/-!
# Matrix action on full vector expansions

A finite matrix `A` combines coefficients, and an integer shift `d j i` attached to each entry
translates the source degree read by that entry. When every nonzero entry `A j i` joins the
exponent lifts `α i = β j + d j i`, the resulting full series with exponent lifts `β` sums to the
matrix-transformed specified function. Equal exponent lifts are the case `d = 0`. Vanishing
below a lower bound transports through the nonzero entries of each row.
-/
public section
open scoped BigOperators Matrix
namespace TauCeti.ModularForms.VectorValued.Coefficients

/-- Apply a matrix to coefficient vectors, the entry `A j i` reading the source dictionary at the
degree shifted by `d j i`. -/
def mulVecCoefficients {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ) (d : κ → ι → ℤ)
    (c : ι → ℤ → ℂ) : κ → ℤ → ℂ := fun j n ↦ ∑ i, A j i * c i (n - d j i)

/-- Evaluation of matrix-transformed coefficients is the row-weighted finite sum. -/
@[simp]
theorem mulVecCoefficients_apply {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (d : κ → ι → ℤ) (c : ι → ℤ → ℂ) (j : κ) (n : ℤ) :
    mulVecCoefficients A d c j n = ∑ i, A j i * c i (n - d j i) := (rfl)

/-- Finite matrix action preserves the full expansion when every nonzero entry `A j i` joins
the exponent lifts `s.exponent i = beta j + d j i`. -/
def FixedVectorExpansion.matrixTransport {X ι κ : Type*} [Fintype ι]
    {F : X → ι → ℂ} {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave)
    (A : Matrix κ ι ℂ) (beta : κ → ℂ) (d : κ → ι → ℤ)
    (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j + (d j i : ℂ)) :
    FixedVectorExpansion (fun x j ↦ (A *ᵥ F x) j) wave where
  exponent := beta
  coeff := mulVecCoefficients A d s.coeff
  hasSum := by
    intro x j
    have hs := hasSum_sum (s := Finset.univ) fun i _ ↦
      (Equiv.subRight (d j i)).hasSum_iff.mpr ((s.hasSum x i).mul_left (A j i))
    rw [Matrix.mulVec_apply_eq_sum]
    convert hs using 1
    funext n
    simp only [mulVecCoefficients_apply, Finset.sum_mul, mul_assoc, Function.comp_apply,
      Equiv.subRight_apply]
    refine Finset.sum_smul_congr_of_ne_zero Finset.univ (A j) _ _ fun i _ hi ↦ ?_
    rw [hcompat j i hi, Int.cast_sub, add_assoc, add_sub_cancel]

/-- The transported expansion has the matrix-transformed coefficient dictionary. -/
@[simp]
theorem FixedVectorExpansion.matrixTransport_coeff {X ι κ : Type*} [Fintype ι]
    {F : X → ι → ℂ} {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave)
    (A : Matrix κ ι ℂ) (beta : κ → ℂ) (d : κ → ι → ℤ)
    (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j + (d j i : ℂ)) (j : κ) (n : ℤ) :
    (s.matrixTransport A beta d hcompat).coeff j n = mulVecCoefficients A d s.coeff j n :=
  (rfl)

/-- The transported expansion uses the supplied target exponent lifts. -/
@[simp]
theorem FixedVectorExpansion.matrixTransport_exponent {X ι κ : Type*} [Fintype ι]
    {F : X → ι → ℂ} {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave)
    (A : Matrix κ ι ℂ) (beta : κ → ℂ) (d : κ → ι → ℤ)
    (hcompat : ∀ j i, A j i ≠ 0 → s.exponent i = beta j + (d j i : ℂ)) (j : κ) :
    (s.matrixTransport A beta d hcompat).exponent j = beta j := (rfl)

/-- A transformed row vanishes below a lower bound when, at each nonzero entry of that row, the
shifted source coefficients vanish there. -/
theorem mulVecCoefficients_eq_zero_of_lt {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (d : κ → ι → ℤ) (c : ι → ℤ → ℂ) (L : κ → ℤ)
    (hl : ∀ j i n, A j i ≠ 0 → n < L j → c i (n - d j i) = 0) :
    ∀ j n, n < L j → mulVecCoefficients A d c j n = 0 := by
  intro j n hn
  rw [mulVecCoefficients_apply]
  simpa using Finset.sum_smul_congr_of_ne_zero Finset.univ (A j) (fun i ↦ c i (n - d j i)) 0
    fun i _ hi ↦ hl j i n hi hn

end TauCeti.ModularForms.VectorValued.Coefficients
