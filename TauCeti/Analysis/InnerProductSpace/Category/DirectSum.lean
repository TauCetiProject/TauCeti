/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.CStarAlgebra.Category.DirectSum
public import TauCeti.Analysis.InnerProductSpace.Category.Basic

/-!
# Direct sums of Hilbert spaces

The `ℓ²`-sum of a family of Hilbert spaces, indexed by any type in the universe of the spaces, is
its direct sum in the C⋆-category of Hilbert spaces and bounded linear maps
(`TauCeti.HilbertCat.isDirectSum_l2SumInclusion`). So this C⋆-category has all direct sums.
-/

public section

noncomputable section

open CategoryTheory TauCeti.CStarCategory
open scoped InnerProductSpace ENNReal

universe v

namespace TauCeti.HilbertCat

variable {J : Type v} (X : J → HilbertCat.{0, v} ℂ)

/-- The `ℓ²`-sum of a family of Hilbert spaces. -/
abbrev l2Sum : HilbertCat.{0, v} ℂ := of ℂ (lp (fun j ↦ X j) 2)

/-- The inclusion of a summand in the `ℓ²`-sum. -/
def l2SumInclusion (j : J) : X j ⟶ l2Sum X :=
  open scoped Classical in ofHom (lp.singleContinuousLinearMap ℂ (fun j ↦ X j) 2 j)

/-- The inclusion of a summand sends `x` to the family that is `x` at its index and `0`
elsewhere. -/
@[simp]
theorem l2SumInclusion_apply [DecidableEq J] (j : J) (x : X j) :
    ConcreteCategory.hom (l2SumInclusion X j) x = lp.single 2 j x := by
  rw [l2SumInclusion, ConcreteCategory.hom_ofHom, @lp.singleContinuousLinearMap_apply]
  congr!

/-- The adjoint of the inclusion of a summand is evaluation at its index. -/
@[simp]
theorem dagger_l2SumInclusion (j : J) :
    dagger (l2SumInclusion X j) = ofHom (lp.evalCLM ℂ (fun j ↦ X j) 2 j) := by
  classical
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f x ↦ ?_).symm
  exact (lp.inner_single_right (𝕜 := ℂ) (G := fun j ↦ X j) j x f).symm

/-- The inclusion of a summand is a contraction. -/
private theorem norm_l2SumInclusion_le_one (j : J) : ‖l2SumInclusion X j‖ ≤ 1 := by
  classical
  rw [l2SumInclusion, norm_ofHom]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, lp.singleContinuousLinearMap_apply, lp.norm_single (by simp)]

/-- **Direct sums of Hilbert spaces.** The `ℓ²`-sum of a family of Hilbert spaces is its direct
sum. -/
theorem isDirectSum_l2SumInclusion : IsDirectSum (l2SumInclusion X) where
  norm_le_one := norm_l2SumInclusion_le_one X
  hom_ext {Y f g} h := by
    classical
    exact lp.ext_continuousLinearMap (by simp) h
  exists_norm_le {Y} g c hc h := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    -- The adjoint of the required arrow sends `y` to the family of the `g_j† y`.
    have hsum (y : Y) (s : Finset J) :
        ∑ j ∈ s, ‖(dagger (g j) : Y →L[ℂ] X j) y‖ ^ (2 : ℝ≥0∞).toReal ≤
          (c * ‖y‖) ^ (2 : ℝ≥0∞).toReal := by
      let K : Y →L[ℂ] Y := (∑ j ∈ s, dagger (g j) ≫ g j : Y ⟶ Y)
      have hK : ∑ j ∈ s, ‖(dagger (g j) : Y →L[ℂ] X j) y‖ ^ 2 = RCLike.re ⟪K y, y⟫_ℂ := by
        -- `K` is the underlying map of a sum in the category.
        change _ = RCLike.re ⟪(ConcreteCategory.hom (∑ j ∈ s, dagger (g j) ≫ g j : Y ⟶ Y)) y, y⟫_ℂ
        simp only [hom_sum, FunLike.coe_sum, Finset.sum_apply, sum_inner, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
        exact congrArg _ (inner_dagger_right (g j) _ y)
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
      rw [hK, mul_pow, sq ‖y‖, ← mul_assoc]
      exact (re_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (K.le_of_opNorm_le (h s) y) (norm_nonneg y))
    let T : Y →L[ℂ] lp (fun j ↦ X j) 2 := LinearMap.mkContinuous
      { toFun y := ⟨fun j ↦ (dagger (g j) : Y →L[ℂ] X j) y, memℓp_gen' (hsum y)⟩
        map_add' y z := by ext j; simp
        map_smul' a y := by ext j; simp } c
      fun y ↦ lp.norm_le_of_forall_sum_le hp (by positivity) (hsum y)
    refine ⟨dagger (X := Y) (Y := l2Sum X) T, ?_, fun j ↦ ?_⟩
    · rw [norm_dagger]
      exact LinearMap.mkContinuous_norm_le _ hc _
    · rw [← dagger_dagger (l2SumInclusion X j ≫ _), dagger_comp, dagger_dagger,
        dagger_l2SumInclusion, ← dagger_dagger (g j)]
      -- Both sides are the dagger of `y ↦ g_j† y`.
      rfl

/-- Hilbert spaces and bounded linear maps have direct sums of families indexed by types in the
universe of the spaces. -/
instance hasDirectSums : HasDirectSums.{v} (HilbertCat.{0, v} ℂ) :=
  ⟨fun X ↦ ⟨_, _, isDirectSum_l2SumInclusion X⟩⟩

end TauCeti.HilbertCat
