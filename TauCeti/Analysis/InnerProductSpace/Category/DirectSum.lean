/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.CStarAlgebra.Category.DirectSum
public import TauCeti.Analysis.InnerProductSpace.Category.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSum

/-!
# Direct sums of Hilbert spaces

Let `𝕜` be `ℝ` or `ℂ`. The `ℓ²`-sum of a family of Hilbert spaces over `𝕜`, indexed by any type in a
universe not above that of the spaces, is its direct sum in the dagger category of Hilbert spaces
and bounded linear maps (`TauCeti.HilbertCat.isDirectSum_l2SumInclusion`). So this category has all
direct sums (`TauCeti.HilbertCat.hasDirectSums`). For `𝕜 = ℂ` it is a C⋆-category.
-/

public section

noncomputable section

open CategoryTheory TauCeti.CStarCategory
open scoped InnerProductSpace ENNReal

universe u v w

namespace TauCeti.HilbertCat

variable {𝕜 : Type u} [RCLike 𝕜] {J : Type w} (X : J → HilbertCat.{u, max w v} 𝕜)

/-- The `ℓ²`-sum of a family of Hilbert spaces. -/
abbrev l2Sum : HilbertCat.{u, max w v} 𝕜 := of 𝕜 (lp (fun j ↦ X j) 2)

/-- The inclusion of a summand in the `ℓ²`-sum. -/
def l2SumInclusion (j : J) : X j ⟶ l2Sum X :=
  open scoped Classical in ofHom (lp.singleContinuousLinearMap 𝕜 (fun j ↦ X j) 2 j)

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
    dagger (l2SumInclusion X j) = ofHom (lp.evalCLM 𝕜 (fun j ↦ X j) 2 j) := by
  classical
  rw [dagger_eq_adjoint]
  exact lp.adjoint_singleContinuousLinearMap (𝕜 := 𝕜) (E := fun j ↦ X j) j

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
    refine lp.ext_continuousLinearMap (by simp) fun j ↦ ?_
    -- `l2SumInclusion X j` is by definition `lp.singleContinuousLinearMap`.
    exact (comp_eq_comp _ _).symm.trans ((h j).trans (comp_eq_comp _ _))
  exists_norm_le {Y} g c hc h := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    -- The adjoint of the required arrow sends `y` to the family of the `g_j† y`.
    have hsum (y : Y) (s : Finset J) :
        ∑ j ∈ s, ‖(dagger (g j) : Y →L[𝕜] X j) y‖ ^ (2 : ℝ≥0∞).toReal ≤
          (c * ‖y‖) ^ (2 : ℝ≥0∞).toReal := by
      let K : Y →L[𝕜] Y := (∑ j ∈ s, dagger (g j) ≫ g j : Y ⟶ Y)
      have hK : ∑ j ∈ s, ‖(dagger (g j) : Y →L[𝕜] X j) y‖ ^ 2 = RCLike.re ⟪K y, y⟫_𝕜 := by
        -- `K` is the underlying map of a sum in the category.
        change _ = RCLike.re ⟪(ConcreteCategory.hom (∑ j ∈ s, dagger (g j) ≫ g j : Y ⟶ Y)) y, y⟫_𝕜
        simp only [hom_sum, FunLike.coe_sum, Finset.sum_apply, sum_inner, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
        exact congrArg _ (inner_dagger_right (g j) _ y)
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
      rw [hK, mul_pow, sq ‖y‖, ← mul_assoc]
      exact (re_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (K.le_of_opNorm_le (h s) y) (norm_nonneg y))
    let T : Y →L[𝕜] lp (fun j ↦ X j) 2 := LinearMap.mkContinuous
      { toFun y := ⟨fun j ↦ (dagger (g j) : Y →L[𝕜] X j) y, memℓp_gen' (hsum y)⟩
        -- The operations of `lp` are those of its coordinates.
        map_add' y z := by ext j; exact map_add (ConcreteCategory.hom (dagger (g j))) y z
        map_smul' a y := by ext j; exact map_smul (ConcreteCategory.hom (dagger (g j))) a y } c
      fun y ↦ lp.norm_le_of_forall_sum_le hp (by positivity) (hsum y)
    have hT (j : J) : (lp.evalCLM 𝕜 (fun j ↦ X j) 2 j).comp T = dagger (g j) :=
      ContinuousLinearMap.ext fun y ↦ by
        rw [ContinuousLinearMap.comp_apply, lp.evalCLM_apply, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        -- A continuous linear map and the morphism it is have the same values by definition.
        rfl
    refine ⟨dagger (X := Y) (Y := l2Sum X) T, ?_, fun j ↦ ?_⟩
    · rw [dagger_eq_adjoint]
      exact (LinearIsometryEquiv.norm_map _ T).trans_le (LinearMap.mkContinuous_norm_le _ hc _)
    · rw [← dagger_dagger (l2SumInclusion X j ≫ _), dagger_comp, dagger_dagger,
        dagger_l2SumInclusion, comp_eq_comp]
      exact (congrArg dagger (hT j)).trans (dagger_dagger _)

/-- Hilbert spaces and bounded linear maps have direct sums of families indexed by types in a
universe not above that of the spaces. -/
instance hasDirectSums : HasDirectSums.{w} (HilbertCat.{u, max w v} 𝕜) :=
  ⟨fun X ↦ ⟨_, _, isDirectSum_l2SumInclusion.{u, v, w} X⟩⟩

end TauCeti.HilbertCat
