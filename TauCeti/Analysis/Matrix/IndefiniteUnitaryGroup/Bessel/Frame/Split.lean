/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Coefficients
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.InverseColumn
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho

/-!
# The moved Bessel frame of the split form

For an isometry `y` of the split form `splitGram ϱ T` over a commutative star ring `𝕜`, the
moved frame consists of the vectors `y⁻¹ f_b`, `b = 0, …, ϱ`, where `f_b = besselFrame b` runs
through the frame `e₀, …, e_{ϱ-1}, z`. They are the frame columns of `y⁻¹`
(`Matrix.GeneralLinearGroup.invCol besselFrame y`), and the points `TauCeti.frameOrbitPoint b y`
viewed in Euclidean space.

They are linearly independent and depend continuously on `y`, and left multiplication of `y` by an
isometry fixing the frame does not change them. Over `𝕜 = ℝ` or `ℂ`, their Euclidean Gram–Schmidt
residuals and the coefficients of the frame in these residuals
(`InnerProductSpace.gramSchmidtCoeffs`) are therefore continuous and invariant under the
frame-fixing subgroup.

## Main definitions

* `TauCeti.besselFrameVector`: the moved frame vector `y⁻¹ f_b`.
* `TauCeti.besselFrameBox ϱ T ρ`: the isometries whose moved frame vectors have norm at most `ρ`.

## Main statements

* `TauCeti.besselFrameVector_eq_toLp_frameOrbitPoint`: it is `frameOrbitPoint b y`.
* `TauCeti.besselFrameVector_eq_toLp_col`: it is the column of `y⁻¹` at `f_b`.
* `TauCeti.linearIndependent_besselFrameVector`, `TauCeti.continuous_besselFrameVector`.
* `TauCeti.besselFrameVector_mul_of_mem_frameFixingSubgroup`: invariance under the isometries
  that fix the frame.
* `TauCeti.continuous_gramSchmidt_besselFrameVector`: the Gram–Schmidt residuals of the moved
  frame are continuous.
* `TauCeti.continuous_gramSchmidtCoeffs_besselFrameVector`: the Gram–Schmidt coefficients of the
  moved frame are continuous.
* `TauCeti.besselFrameBox_mono`, `TauCeti.mul_mem_besselFrameBox_iff`: the frame box grows with its
  size and is invariant under the isometries that fix the frame.

## References

* Adapted from `New.frameVector`, `New.continuous_frameVector` and
  `New.frameVector_mul_of_mem_besselFixer` in `grh-lean` (revision `72fead1`,
  `grh/src/New/Spanning/Bessel/Basic.lean`, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Matrix InnerProductSpace

namespace TauCeti

section Frame

variable {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝕜}

local notation "G" => unitaryGroupOf (splitGram ϱ T)

/-- The moved frame vector `y⁻¹ f_b`: the column of `y⁻¹` at the frame index `besselFrame b`,
viewed in Euclidean space. -/
def besselFrameVector (y : G) (b : Fin (ϱ + 1)) : EuclideanSpace 𝕜 (BesselIndex ϱ κ) :=
  GeneralLinearGroup.invCol besselFrame (y : GL (BesselIndex ϱ κ) 𝕜) b

/-- The coordinates of a moved frame vector are the entries of `y⁻¹` in the frame column. -/
@[simp]
theorem besselFrameVector_apply (y : G) (b : Fin (ϱ + 1)) (i : BesselIndex ϱ κ) :
    besselFrameVector y b i =
      ((y⁻¹ : GL (BesselIndex ϱ κ) 𝕜) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜) i
        (besselFrame b) :=
  GeneralLinearGroup.invCol_apply _ _ b i

/-- The moved frame vector `y⁻¹ f_b` is `frameOrbitPoint b y` in Euclidean space. -/
theorem besselFrameVector_eq_toLp_frameOrbitPoint (y : G) (b : Fin (ϱ + 1)) :
    besselFrameVector y b = WithLp.toLp 2 (frameOrbitPoint b y) := by
  rw [besselFrameVector, GeneralLinearGroup.invCol_eq_toLp_col, frameOrbitPoint_def,
    mulVec_single_one, Subgroup.coe_inv]

/-- The moved frame vector `y⁻¹ f_b` is the column of `y⁻¹` at `f_b` in Euclidean space. -/
theorem besselFrameVector_eq_toLp_col (y : G) (b : Fin (ϱ + 1)) :
    besselFrameVector y b =
      WithLp.toLp 2 ((((y⁻¹ : G) : GL (BesselIndex ϱ κ) 𝕜) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝕜).col (besselFrame b)) := by
  rw [besselFrameVector, GeneralLinearGroup.invCol_eq_toLp_col, Subgroup.coe_inv]

/-- The moved frame vectors are linearly independent: they are distinct columns of an invertible
matrix. -/
theorem linearIndependent_besselFrameVector (y : G) :
    LinearIndependent 𝕜 (besselFrameVector y) :=
  GeneralLinearGroup.linearIndependent_invCol besselFrame_injective _

/-- Each moved frame vector is continuous in the isometry. -/
theorem continuous_besselFrameVector [TopologicalSpace 𝕜] (b : Fin (ϱ + 1)) :
    Continuous fun y : G ↦ besselFrameVector y b :=
  (GeneralLinearGroup.continuous_invCol besselFrame b).comp continuous_subtypeVal

/-- Left multiplication by an isometry that fixes every frame vector does not move the frame
vectors of `y⁻¹`. -/
theorem besselFrameVector_mul_of_mem_frameFixingSubgroup {s : G}
    (hs : s ∈ frameFixingSubgroup ϱ T) (y : G) :
    besselFrameVector (s * y) = besselFrameVector y := by
  funext b
  rw [besselFrameVector_eq_toLp_frameOrbitPoint, besselFrameVector_eq_toLp_frameOrbitPoint,
    frameOrbitPoint_mul_of_mem_frameFixingSubgroup b hs]

end Frame

section GramSchmidt

variable {𝕜 : Type*} [RCLike 𝕜] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝕜}

local notation "G" => unitaryGroupOf (splitGram ϱ T)

/-- The Gram–Schmidt residuals of the moved frame depend continuously on the isometry. -/
theorem continuous_gramSchmidt_besselFrameVector (b : Fin (ϱ + 1)) :
    Continuous fun y : G ↦ gramSchmidt 𝕜 (besselFrameVector y) b :=
  Continuous.gramSchmidt (v := fun j y ↦ besselFrameVector y j) b
    (fun j _ ↦ continuous_besselFrameVector j)
    (fun y ↦ (linearIndependent_besselFrameVector y).linearIndepOn _)

/-- The Gram–Schmidt coefficients of the moved frame depend continuously on the isometry. -/
theorem continuous_gramSchmidtCoeffs_besselFrameVector :
    Continuous fun y : G ↦ gramSchmidtCoeffs (𝕜 := 𝕜) (besselFrameVector y) :=
  Continuous.gramSchmidtCoeffs (continuous_pi continuous_besselFrameVector)
    linearIndependent_besselFrameVector

end GramSchmidt

section FrameBox

variable {𝕜 : Type*} [RCLike 𝕜] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝕜}

variable (ϱ T) in
/-- The **frame box** of size `ρ`: the isometries `y` such that every vector `y⁻¹ f_b` of the moved
frame (`TauCeti.besselFrameVector`) has norm at most `ρ`. -/
def besselFrameBox (ρ : ℝ) : Set (unitaryGroupOf (splitGram ϱ T)) :=
  {y | ∀ b, ‖besselFrameVector y b‖ ≤ ρ}

/-- Membership in the frame box, unfolded. -/
@[simp]
theorem mem_besselFrameBox {ρ : ℝ} {y : unitaryGroupOf (splitGram ϱ T)} :
    y ∈ besselFrameBox ϱ T ρ ↔ ∀ b, ‖besselFrameVector y b‖ ≤ ρ :=
  Iff.rfl

variable (ϱ T) in
/-- The frame box grows with its size. -/
theorem besselFrameBox_mono : Monotone (besselFrameBox ϱ T) :=
  fun _ _ h _ hy b ↦ (hy b).trans h

/-- Membership in the frame box is invariant under left translation by the frame fixer. -/
theorem mul_mem_besselFrameBox_iff {ρ : ℝ} {t : unitaryGroupOf (splitGram ϱ T)}
    (ht : t ∈ frameFixingSubgroup ϱ T) (y : unitaryGroupOf (splitGram ϱ T)) :
    t * y ∈ besselFrameBox ϱ T ρ ↔ y ∈ besselFrameBox ϱ T ρ := by
  simp only [mem_besselFrameBox, besselFrameVector_mul_of_mem_frameFixingSubgroup ht]

end FrameBox

end TauCeti
