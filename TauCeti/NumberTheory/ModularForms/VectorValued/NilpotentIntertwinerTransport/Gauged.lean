/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.NilpotentIntertwinerTransport.Normal
/-!
# Gauged nilpotent-block expansions

If `P` intertwines the block monodromies, the target matrix-exponential gauge transforms the
transported Laurent sums into the source-gauged sums mapped by the blocks of `P`. On a compact
set, normal majorants for the unshifted source expansions give one for the target-gauged
transported expansion.
See `NilpotentIntertwinerTransport.Basic` for the Knopp–Mason logarithmic-expansion reference.
-/

public section

open scoped BigOperators Matrix
open Matrix
namespace TauCeti.NilpotentIntertwinerTransport

/-- If `P` intertwines the block monodromies and the source series in powers of `qParam w τ` sum
to `f j`, then the target-gauged transported Laurent series sums to the finite sum of the
source-gauged vectors after applying the block maps `P l j`. -/
theorem hasSum_blockGauge_mulVec_exponentLiftTransportBlockCoefficients
    {J L : Type*} [Fintype J]
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : BlockMonodromyIntertwines source target P)
    (a : ∀ j, LaurentSeries (ι j → ℂ))
    (w : ℝ) (τ : ℂ) (f : ∀ j, ι j → ℂ)
    (hsum : ∀ j y, HasSum (fun n : ℤ ↦ (a j).coeff n y * Function.Periodic.qParam w τ ^ n) (f j y))
    (l : L) (x : κ l) :
    HasSum
      (fun n : ℤ ↦
        (blockGauge
          (target.exponent l) (target.nilpotent l) w τ *ᵥ
            (exponentLiftTransportBlockCoefficients source target P a l).coeff n) x *
          Function.Periodic.qParam w τ ^ n)
      (∑ j, (P l j *ᵥ
        (blockGauge
          (source.exponent j) (source.nilpotent j) w τ *ᵥ f j)) x) := by
  classical
  let q := Function.Periodic.qParam w τ
  let m : L → J → ℤ := fun l j ↦ exponentLift (source.exponent j) (target.exponent l)
  let b := exponentLiftTransportBlockCoefficients source target P a l
  let G := blockGauge
    (target.exponent l) (target.nilpotent l) w τ
  let g : κ l → ℂ := fun y ↦ ∑ j, ∑ z, P l j y z * (q ^ m l j * f j z)
  have hb (y : κ l) : HasSum (fun n : ℤ ↦ b.coeff n y * q ^ n) (g y) := by
    simp only [b, exponentLiftTransportBlockCoefficients_def]
    exact hasSum_transportBlockCoefficients_zpow P m a
      (Function.Periodic.qParam_ne_zero (h := w) τ) f l hsum y
  have htarget : HasSum (fun n : ℤ ↦ (G *ᵥ b.coeff n) x * q ^ n) ((G *ᵥ g) x) := by
    have h := hasSum_blockCoefficientContribution G b 0 (fun n : ℤ ↦ q ^ n) g
      (fun y ↦ by simpa using hb y) x
    simpa [blockCoefficientContribution_def, Matrix.mulVec, dotProduct] using h
  convert htarget using 1
  symm
  have hblock (j : J) :
      P l j *ᵥ
          (blockGauge
            (source.exponent j) (source.nilpotent j) w τ *ᵥ f j) =
        G *ᵥ ((q ^ m l j) • (P l j *ᵥ f j)) := by
    let S := blockGauge
      (source.exponent j) (source.nilpotent j) w τ
    let c := q ^ m l j
    have hmatrix : P l j * S = G * (c • P l j) := by
      exact hP.mul_blockGauge source target P w τ l j
    calc
      P l j *ᵥ (S *ᵥ f j) = (P l j * S) *ᵥ f j :=
        Matrix.mulVec_mulVec _ _ _
      _ = (G * (c • P l j)) *ᵥ f j := by rw [hmatrix]
      _ = G *ᵥ ((c • P l j) *ᵥ f j) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = G *ᵥ (c • (P l j *ᵥ f j)) := by rw [Matrix.smul_mulVec]
  rw [show g = ∑ j, (q ^ m l j) • (P l j *ᵥ f j) by
    funext y
    simp only [g, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _hj
    simp only [smul_eq_mul, Finset.mul_sum, mul_left_comm]]
  rw [Matrix.mulVec_sum]
  have hblocks :
      (∑ j, G *ᵥ ((q ^ m l j) • (P l j *ᵥ f j))) =
        ∑ j, P l j *ᵥ
          (blockGauge
            (source.exponent j) (source.nilpotent j) w τ *ᵥ f j) := by
    apply Finset.sum_congr rfl
    intro j _hj
    exact (hblock j).symm
  simpa only [Finset.sum_apply] using congrFun hblocks x

/-- On a compact set `s`, normal majorants for the unshifted source expansions give one for the
target-gauged transported expansion. In particular, no shifted-majorant hypothesis is required. -/
theorem hasNormalMajorantOn_blockGauge_mulVec_exponentLiftTransportBlockCoefficients
    {J L : Type*} [Fintype J]
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (a : ∀ j, LaurentSeries (ι j → ℂ))
    (w : ℝ) (s : Set ℂ) (hs : IsCompact s) (l : L)
    (h : ∀ j y, HasNormalMajorantOn
      (fun n τ ↦ (a j).coeff n y * Function.Periodic.qParam w τ ^ n) s)
    (x : κ l) :
    HasNormalMajorantOn
      (fun n τ ↦
        (blockGauge
          (target.exponent l) (target.nilpotent l) w τ *ᵥ
            (exponentLiftTransportBlockCoefficients source target P a l).coeff n) x *
          Function.Periodic.qParam w τ ^ n) s := by
  let b := exponentLiftTransportBlockCoefficients source target P a l
  let G := fun τ ↦ blockGauge
    (target.exponent l) (target.nilpotent l) w τ
  have hb (y : κ l) : HasNormalMajorantOn
      (fun n τ ↦ b.coeff n y * Function.Periodic.qParam w τ ^ n) s := by
    apply hasNormalMajorantOn_exponentLiftTransportBlockCoefficients_zpow
      source target P a (Function.Periodic.qParam w) s hs
    · exact (Function.Periodic.continuous_qParam (h := w)).continuousOn
    · exact fun τ _ ↦ Function.Periodic.qParam_ne_zero (h := w) τ
    · exact h
  have htarget := hasNormalMajorantOn_matrix_mulVec G
    (fun n τ y ↦ b.coeff n y * Function.Periodic.qParam w τ ^ n) s hb x
    (fun y ↦ by
      obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn
        (continuous_blockGauge_apply (target.exponent l)
          (target.nilpotent l) w x y).continuousOn
      exact ⟨C, hC⟩)
  refine htarget.congr fun n τ _ ↦ ?_
  simp only [G, b, Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _hy
  ring


end TauCeti.NilpotentIntertwinerTransport
