/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular

/-!
# Gram–Schmidt on Bessel frames

Take the columns of the inverse isometry indexed by the nonnegative part of the graded
string. Left translation by the Bessel subgroup changes each of these columns by a
combination of earlier ones. Thus their Euclidean Gram–Schmidt residuals are continuous
observables independent of the representative used to measure the Bessel length.

The frame and its invariance are those of `New.orthoFrame_besselS_mul` in
`grh/src/New/Spanning/Bessel/Basic.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/Basic.lean
-/

public section

open Finset Matrix InnerProductSpace

namespace TauCeti

variable {X : Type*} {s : ℕ}

variable {𝕜 : Type*} [RCLike 𝕜] [Fintype X] [DecidableEq X] {N : 𝕜}

local notation "G" => unitaryGroupOf (gradedGram X s N)

/-- The Bessel frame at `y` is the family of nonnegative-grade string columns of `y⁻¹`,
viewed as vectors with the Euclidean inner product. -/
def gradedBesselFrameVector (y : G) (i : Fin ((s + 1) / 2)) : EuclideanSpace 𝕜 (X ⊕ Fin s) :=
  WithLp.toLp 2 fun a ↦ ((y⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix _ _ 𝕜) a (gradedBesselFrameIndex X s i)

/-- The coordinates of a frame vector are the corresponding entries of the inverse matrix. -/
@[simp] theorem gradedBesselFrameVector_apply (y : G) (i : Fin ((s + 1) / 2)) (a : X ⊕ Fin s) :
    gradedBesselFrameVector y i a =
      ((y⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix _ _ 𝕜) a (gradedBesselFrameIndex X s i) := (rfl)

/-- The inverse columns of the Bessel frame are linearly independent. -/
theorem linearIndependent_gradedBesselFrameVector (y : G) :
    LinearIndependent 𝕜 (gradedBesselFrameVector y) := by
  let A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜 := ↑(y⁻¹ : GL (X ⊕ Fin s) 𝕜)
  have hA : LinearIndependent 𝕜 A.col :=
    Matrix.linearIndependent_col_iff_isUnit.mpr (y⁻¹ : GL (X ⊕ Fin s) 𝕜).isUnit
  let e := (WithLp.linearEquiv 2 𝕜 ((X ⊕ Fin s) → 𝕜)).symm
  exact ((hA.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)).comp _
    (gradedBesselFrameIndex X s).injective)

/-- Each column of the inverse frame is continuous in the isometry. -/
theorem continuous_gradedBesselFrameVector (i : Fin ((s + 1) / 2)) :
    Continuous (fun y : G ↦ gradedBesselFrameVector y i) := by
  have hval := unitaryGroupOf.continuous_val (A := gradedGram X s N)
  have hc := hval.comp (continuous_inv : Continuous (fun y : G ↦ y⁻¹))
  exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun a ↦
    (continuous_apply _).comp ((continuous_apply a).comp hc)

/-- Each unnormalized Gram–Schmidt residual varies continuously with the isometry. -/
theorem continuous_gramSchmidt_gradedBesselFrameVector (i : Fin ((s + 1) / 2)) :
    Continuous (fun y : G ↦ gramSchmidt 𝕜 (gradedBesselFrameVector y) i) :=
  Continuous.gramSchmidt i (fun j _ ↦ continuous_gradedBesselFrameVector j)
    (fun y ↦ (linearIndependent_gradedBesselFrameVector y).linearIndepOn _)

/-- Left Bessel translation changes the frame only by adding combinations of earlier columns;
therefore all its unnormalized Gram–Schmidt residuals are unchanged. -/
@[simp] theorem gramSchmidt_gradedBesselFrameVector_mul_left (y : G)
    (h : gradedBesselGroup X s N) :
    gramSchmidt 𝕜 (gradedBesselFrameVector (h.val * y)) =
      gramSchmidt 𝕜 (gradedBesselFrameVector y) := by
  classical
  apply gramSchmidt_eq_iff_sub_mem_span_Iio.mpr
  intro i
  let A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜 := ↑(y⁻¹ : GL (X ⊕ Fin s) 𝕜)
  let B : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜 := ↑(h.val⁻¹ : GL (X ⊕ Fin s) 𝕜)
  let e := gradedBesselFrameIndex X s
  -- Only earlier frame rows of the column `e i` of `B - 1` can be nonzero.
  have hzero (a : X ⊕ Fin s) (ha : a ∉ (Iio i).map e) : (B - 1) a (e i) = 0 :=
    gradedBesselGroup.sub_one_apply_gradedBesselFrameIndex_eq_zero (inv_mem h.property) ha
  -- Left translating the isometry multiplies its inverse on the right, by `B`.
  have hdiff : gradedBesselFrameVector (h.val * y) i - gradedBesselFrameVector y i =
      ∑ j ∈ Iio i, (B - 1) (e j) (e i) • gradedBesselFrameVector y j := by
    ext a
    have htrans : gradedBesselFrameVector (h.val * y) i a = (A * B) a (e i) := by
      rw [gradedBesselFrameVector_apply, Subgroup.coe_mul, _root_.mul_inv_rev, Units.val_mul]
    have hsum : (A * (B - 1)) a (e i) =
        ∑ j ∈ Iio i, (B - 1) (e j) (e i) * A a (e j) := by
      rw [Matrix.mul_apply, ← Finset.sum_map (Iio i) e (fun j ↦ (B - 1) j (e i) * A a j)]
      calc
        _ = ∑ j, (B - 1) j (e i) * A a j := sum_congr rfl fun j _ ↦ mul_comm _ _
        _ = _ := (sum_subset (subset_univ _) fun j _ hj ↦ by rw [hzero j hj, zero_mul]).symm
    rw [Matrix.mul_sub, mul_one, Matrix.sub_apply] at hsum
    rw [PiLp.sub_apply, htrans, gradedBesselFrameVector_apply]
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      gradedBesselFrameVector_apply] using hsum
  rw [hdiff]
  exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_image_of_mem _ (mem_Iio.mp hj)))

end TauCeti
