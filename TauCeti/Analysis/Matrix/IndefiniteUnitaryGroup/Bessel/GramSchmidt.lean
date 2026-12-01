/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Coefficients
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.BesselGroup
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular

/-!
# Gram–Schmidt on Bessel frames

Take the columns of the inverse isometry indexed by the nonnegative part of the graded
string. Left translation by the Bessel subgroup changes each of these columns by a
combination of earlier ones. Thus their Euclidean Gram–Schmidt residuals are continuous
observables independent of the representative used to measure the Bessel length. The
upper unitriangular matrix expressing the original columns in the residuals is also continuous.

The frame and its invariance are those of `New.orthoFrame_besselS_mul` in
`grh/src/New/Spanning/Bessel/Basic.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/Basic.lean
-/

public section

open Finset Matrix InnerProductSpace

namespace TauCeti

variable {X : Type*} {s : ℕ}

/-- The nonnegative part of the string in decreasing grade order, regarded as column indices.
For length `2ρ + 1` this is the ordered frame of `ρ` isotropic vectors followed by the middle
string vector. -/
def gradedBesselFrameIndex (X : Type*) (s : ℕ) : Fin ((s + 1) / 2) ↪ X ⊕ Fin s where
  toFun i := .inr (i.castLE (by omega))
  inj' i j h := Fin.castLE_injective _ (Sum.inr.inj h)

/-- The nonnegative string indices are included without changing their positions. -/
@[simp] theorem gradedBesselFrameIndex_apply (i : Fin ((s + 1) / 2)) :
    gradedBesselFrameIndex X s i = .inr (i.castLE (by omega)) := (rfl)

/-- The grade of a frame index decreases by two at each position. -/
theorem gradedGrade_gradedBesselFrameIndex (i : Fin ((s + 1) / 2)) :
    gradedGrade X s (gradedBesselFrameIndex X s i) = (s : ℤ) - 1 - 2 * (i : ℕ) := by
  simp

variable {𝕜 : Type*} [RCLike 𝕜] [Fintype X] [DecidableEq X] {N : 𝕜}

local notation "G" => unitaryGroupOf (gradedGram X s N)

/-- The Bessel frame at `y` is the family of nonnegative-grade string columns of `y⁻¹`,
viewed as vectors with the Euclidean inner product. -/
def besselFrameVector (y : G) (i : Fin ((s + 1) / 2)) : EuclideanSpace 𝕜 (X ⊕ Fin s) :=
  WithLp.toLp 2 fun a ↦ ((y⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix _ _ 𝕜) a (gradedBesselFrameIndex X s i)

/-- The coordinates of a frame vector are the corresponding entries of the inverse matrix. -/
@[simp] theorem besselFrameVector_apply (y : G) (i : Fin ((s + 1) / 2)) (a : X ⊕ Fin s) :
    besselFrameVector y i a =
      ((y⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix _ _ 𝕜) a (gradedBesselFrameIndex X s i) := (rfl)

/-- The inverse columns of the Bessel frame are linearly independent. -/
theorem linearIndependent_besselFrameVector (y : G) :
    LinearIndependent 𝕜 (besselFrameVector y) := by
  let A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜 := ↑(y⁻¹ : GL (X ⊕ Fin s) 𝕜)
  have hA : LinearIndependent 𝕜 A.col :=
    Matrix.linearIndependent_col_iff_isUnit.mpr (y⁻¹ : GL (X ⊕ Fin s) 𝕜).isUnit
  let e := (WithLp.linearEquiv 2 𝕜 ((X ⊕ Fin s) → 𝕜)).symm
  exact ((hA.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)).comp _
    (gradedBesselFrameIndex X s).injective)

/-- Each column of the inverse frame is continuous in the isometry. -/
theorem continuous_besselFrameVector (i : Fin ((s + 1) / 2)) :
    Continuous (fun y : G ↦ besselFrameVector y i) := by
  have hval := unitaryGroupOf.continuous_val (A := gradedGram X s N)
  have hc := hval.comp (continuous_inv : Continuous (fun y : G ↦ y⁻¹))
  exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun a ↦
    (continuous_apply _).comp ((continuous_apply a).comp hc)

/-- Each unnormalized Gram–Schmidt residual varies continuously with the isometry. -/
theorem continuous_gramSchmidt_besselFrameVector (i : Fin ((s + 1) / 2)) :
    Continuous (fun y : G ↦ gramSchmidt 𝕜 (besselFrameVector y) i) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [← continuousWithinAt_univ]
  exact ContinuousWithinAt.gramSchmidt (v := fun j y ↦ besselFrameVector y j) i
    (fun j _ ↦ (continuous_besselFrameVector j).continuousWithinAt)
    ((linearIndependent_besselFrameVector y).linearIndepOn _)

/-- Left Bessel translation changes the frame only by adding combinations of earlier columns;
therefore all its unnormalized Gram–Schmidt residuals are unchanged. -/
@[simp] theorem gramSchmidt_besselFrameVector_mul_left (y : G)
    (h : gradedBesselGroup X s N) :
    gramSchmidt 𝕜 (besselFrameVector (h.val * y)) = gramSchmidt 𝕜 (besselFrameVector y) := by
  classical
  apply gramSchmidt_eq_iff_sub_mem_span_Iio.mpr
  intro i
  let A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜 := ↑(y⁻¹ : GL (X ⊕ Fin s) 𝕜)
  let B : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜 := ↑(h.val⁻¹ : GL (X ⊕ Fin s) 𝕜)
  let e := gradedBesselFrameIndex X s
  -- A nonzero correction in column `e i` can only come from a strictly higher grade.
  have hzero (a : X ⊕ Fin s) (ha : a ∉ (Iio i).map e) : (B - 1) a (e i) = 0 := by
    rw [Matrix.sub_apply, sub_eq_zero]
    have hi : 0 ≤ gradedGrade X s (e i) := by
      rw [gradedGrade_gradedBesselFrameIndex]
      have := i.isLt
      omega
    have hai : gradedGrade X s a ≤ gradedGrade X s (e i) := by
      rcases a with a | b
      · simpa only [gradedGrade_inl] using hi
      · by_contra! hlt
        have hbi : b.val < i.val := by
          rw [gradedGrade_inr, gradedGrade_gradedBesselFrameIndex] at hlt
          omega
        exact ha (mem_map.mpr ⟨⟨b, hbi.trans i.isLt⟩, mem_Iio.mpr hbi, rfl⟩)
    simp only [e, gradedBesselFrameIndex_apply] at hi hai ⊢
    exact (mem_gradedBesselGroup_iff.mp (inv_mem h.property)) _ _ hi hai
  -- Left translating the isometry multiplies its inverse on the right, by `B`.
  have hdiff : besselFrameVector (h.val * y) i - besselFrameVector y i =
      ∑ j ∈ Iio i, (B - 1) (e j) (e i) • besselFrameVector y j := by
    ext a
    have hsum : (A * (B - 1)) a (e i) =
        ∑ j ∈ Iio i, A a (e j) * (B - 1) (e j) (e i) := by
      rw [Matrix.mul_apply, ← Finset.sum_map (Iio i) e (fun j ↦ A a j * (B - 1) j (e i))]
      exact (sum_subset (subset_univ _) fun j _ hj ↦ by rw [hzero j hj, mul_zero]).symm
    rw [Matrix.mul_sub, mul_one, Matrix.sub_apply] at hsum
    simpa [A, B, e, mul_comm, _root_.mul_inv_rev] using hsum
  rw [hdiff]
  exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_image_of_mem _ (mem_Iio.mp hj)))

/-- The upper unitriangular coefficients expressing the inverse frame in its residuals vary
continuously with the isometry. -/
theorem continuous_gramSchmidtCoeffs_besselFrameVector :
    Continuous (fun y : G ↦ gramSchmidtCoeffs (𝕜 := 𝕜) (besselFrameVector y)) :=
  (continuous_pi continuous_besselFrameVector).gramSchmidtCoeffs linearIndependent_besselFrameVector

end TauCeti
