/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.NilpotentIntertwinerTransportNormal
import Mathlib.Tactic.FunProp
/-!
# Actual gauged nilpotent-block expansions
-/

public section

open scoped BigOperators Matrix
namespace TauCeti.NilpotentIntertwinerTransport

/-- The transported Laurent series, after the target gauge, sums to the actual
coordinate of `P F`. -/
theorem classifiedTransportBlockCoefficients_actual_gauged_hasSum
    {J L : Type*} [Fintype J] [Fintype L]
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : BlockMonodromyIntertwines source target P)
    (a : ∀ j, LowerTruncatedCoefficients (ι j))
    (w : PositiveCuspWidth) (τ : ℂ) (f : ∀ j, ι j → ℂ)
    (hsum : ∀ j y, HasSum (fun n : ℤ ↦ (a j).coeff n y * Function.Periodic.qParam w τ ^ n) (f j y))
    (l : L) (x : κ l) :
    HasSum
      (fun n : ℤ ↦
        (blockGauge (pairNilpotenceBound source target)
          (target.exponent l) (target.nilpotent l) w τ *ᵥ
            (classifiedTransportBlockCoefficients source target P a l).coeff n) x *
          Function.Periodic.qParam w τ ^ n)
      (∑ j, (P l j *ᵥ
        (blockGauge (pairNilpotenceBound source target)
          (source.exponent j) (source.nilpotent j) w τ *ᵥ f j)) x) := by
  classical
  let q := Function.Periodic.qParam w τ
  let m : L → J → ℤ := fun l j ↦ exponentLift (source.exponent j) (target.exponent l)
  let b := classifiedTransportBlockCoefficients source target P a l
  let G := blockGauge (pairNilpotenceBound source target)
    (target.exponent l) (target.nilpotent l) w τ
  let g : κ l → ℂ := fun y ↦ ∑ j, ∑ z, P l j y z * (q ^ m l j * f j z)
  have hb (y : κ l) : HasSum (fun n : ℤ ↦ b.coeff n y * q ^ n) (g y) := by
    exact (classifiedTransportBlockCoefficients_hasSum_zpow source target P hP a
      (Function.Periodic.qParam_ne_zero (h := w) τ) f l hsum y).1
  have htarget : HasSum (fun n : ℤ ↦ (G *ᵥ b.coeff n) x * q ^ n) ((G *ᵥ g) x) := by
    have h := blockCoefficientContribution_hasSum G b 0 (fun n : ℤ ↦ q ^ n) g
      (fun y ↦ by simpa using hb y) x
    simpa [blockCoefficientContribution, Matrix.mulVec, dotProduct] using h
  convert htarget using 1
  symm
  have hblock (j : J) :
      P l j *ᵥ
          (blockGauge (pairNilpotenceBound source target)
            (source.exponent j) (source.nilpotent j) w τ *ᵥ f j) =
        G *ᵥ ((q ^ m l j) • (P l j *ᵥ f j)) := by
    let S := blockGauge (pairNilpotenceBound source target)
      (source.exponent j) (source.nilpotent j) w τ
    let c := q ^ m l j
    have hmatrix : P l j * S = G * (c • P l j) := by
      exact hP.canonical_gauge_transport source target P w τ l j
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
    simp only [smul_eq_mul]
    calc
      (∑ z, P l j y z * (q ^ m l j * f j z)) =
          ∑ z, q ^ m l j * (P l j y z * f j z) := by
        apply Finset.sum_congr rfl
        intro z _hz
        ring
      _ = q ^ m l j * ∑ z, P l j y z * f j z :=
        (Finset.mul_sum _ _ _).symm]
  rw [Matrix.mulVec_sum]
  have hblocks :
      (∑ j, G *ᵥ ((q ^ m l j) • (P l j *ᵥ f j))) =
        ∑ j, P l j *ᵥ
          (blockGauge (pairNilpotenceBound source target)
            (source.exponent j) (source.nilpotent j) w τ *ᵥ f j) := by
    apply Finset.sum_congr rfl
    intro j _hj
    exact (hblock j).symm
  simpa only [Finset.sum_apply] using congrFun hblocks x

/-- A finite matrix of uniformly bounded functions preserves a normal majorant. -/
theorem matrix_mulVec_hasNormalMajorantOn {X κ : Type*} [Fintype κ]
    (G : X → Matrix κ κ ℂ) (u : ℤ → X → κ → ℂ) (s : Set X)
    (hu : ∀ y, HasNormalMajorantOn (fun n z ↦ u n z y) s)
    (hG : ∀ x y, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ s, ‖G z x y‖ ≤ C)
    (x : κ) :
    HasNormalMajorantOn (fun n z ↦ (G z *ᵥ u n z) x) s := by
  classical
  have hfinite := HasNormalMajorantOn.finset_sum Finset.univ
    (fun y n z ↦ G z x y * u n z y) fun y _ ↦ by
      obtain ⟨C, hC, hbound⟩ := hG x y
      exact (hu y).mul_bounded (fun z ↦ G z x y) C hC hbound
  refine hfinite.congr fun n z ↦ ?_
  simp [Matrix.mulVec, dotProduct]

/-- On a compact parameter set every entry of the finite target gauge is uniformly bounded. -/
theorem blockGauge_entry_bounded_on_compact {κ : Type*} [Fintype κ] [DecidableEq κ]
    (d : ℕ) (r : ℂ) (N : Matrix κ κ ℂ) (w : ℝ) {s : Set ℂ}
    (hs : IsCompact s) (x y : κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ s, ‖blockGauge d r N w τ x y‖ ≤ C := by
  have hcont : ContinuousOn (fun τ ↦ ‖blockGauge d r N w τ x y‖) s :=
    (continuous_blockGauge_apply d r N w x y).norm.continuousOn
  obtain ⟨C, hC⟩ := hs.bddAbove_image hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro τ hτ
  exact (hC (Set.mem_image_of_mem _ hτ)).trans (le_max_left _ _)

/-- Normal convergence of the actual target-gauged expansion follows from the original
unshifted source expansions.  In particular, no shifted-majorant hypothesis is required. -/
theorem classifiedTransportBlockCoefficients_actual_gauged_hasNormalMajorantOn
    {J L : Type*} [Fintype J] [Fintype L]
    {ι : J → Type*} {κ : L → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    [∀ l, Fintype (κ l)] [∀ l, DecidableEq (κ l)]
    (source : NilpotentBlockDecomposition J ι)
    (target : NilpotentBlockDecomposition L κ)
    (P : ∀ l j, Matrix (κ l) (ι j) ℂ)
    (hP : BlockMonodromyIntertwines source target P)
    (a : ∀ j, LowerTruncatedCoefficients (ι j))
    (w : PositiveCuspWidth) (s : Set ℂ) (hs : IsCompact s) (l : L)
    (h : ∀ j y, HasNormalMajorantOn
      (fun n τ ↦ (a j).coeff n y * Function.Periodic.qParam w τ ^ n) s)
    (x : κ l) :
    HasNormalMajorantOn
      (fun n τ ↦
        (blockGauge (pairNilpotenceBound source target)
          (target.exponent l) (target.nilpotent l) w τ *ᵥ
            (classifiedTransportBlockCoefficients source target P a l).coeff n) x *
          Function.Periodic.qParam w τ ^ n) s := by
  let b := classifiedTransportBlockCoefficients source target P a l
  let G := fun τ ↦ blockGauge (pairNilpotenceBound source target)
    (target.exponent l) (target.nilpotent l) w τ
  have hb (y : κ l) : HasNormalMajorantOn
      (fun n τ ↦ b.coeff n y * Function.Periodic.qParam w τ ^ n) s := by
    apply classifiedTransportBlockCoefficients_hasNormalMajorantOn_zpow
      source target P hP a (Function.Periodic.qParam w) s hs
    · exact (Function.Periodic.continuous_qParam (h := w)).continuousOn
    · exact fun τ _ ↦ Function.Periodic.qParam_ne_zero (h := w) τ
    · exact h
  have htarget := matrix_mulVec_hasNormalMajorantOn G
    (fun n τ y ↦ b.coeff n y * Function.Periodic.qParam w τ ^ n) s hb
    (fun y z ↦ blockGauge_entry_bounded_on_compact
      (pairNilpotenceBound source target) (target.exponent l)
      (target.nilpotent l) w hs y z) x
  refine htarget.congr fun n τ ↦ ?_
  simp only [G, b, Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _hy
  ring


end TauCeti.NilpotentIntertwinerTransport
