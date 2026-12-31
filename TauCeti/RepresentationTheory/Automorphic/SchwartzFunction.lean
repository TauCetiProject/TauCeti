/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Operations
public import TauCeti.RepresentationTheory.Automorphic.SmoothFunction

/-!
# Adelic Schwartz functions as smooth functions of finite level

An adelic Schwartz function on `G × Gf` is smooth in the archimedean variable and right invariant
under one open subgroup in the finite variable, so it belongs to the algebra
`TauCeti.adelicSmoothFunctions I G Gf`. This file defines the inclusion and shows that it is
compatible with right translation and right differentiation. In particular adelic Schwartz functions
are continuous on `G × Gf`.

## Main definitions

* `TauCeti.AdelicSchwartzFunction.toSmoothFunction`: the inclusion, a linear map.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.5,
  pp. 11–12.
-/

public section

noncomputable section

open Function
open scoped ContDiff Manifold

namespace TauCeti.AdelicSchwartzFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {H : GroupHeight G} {Gf : Type*} [Group Gf] [TopologicalSpace Gf]

/-- An adelic Schwartz function in the stage of the level `J` has level `J` as a smooth function. -/
theorem coe_mem_level {Φ : AdelicSchwartzFunction I H Gf} {C : Set Gf} {J : Subgroup Gf}
    (hΦ : slices I H Gf Φ ∈ adelicSchwartzStage I H C J) :
    ⇑Φ ∈ adelicSmoothFunctions.level I G J :=
  adelicSmoothFunctions.mem_level_iff.2 ⟨Φ.contMDiff_slice, fun g u hu ↦
    mem_rightTranslationStabilizer.2 fun h ↦ by
      rw [← slices_apply_apply, (mem_biInvariantSupportedIn.1 hΦ).2.mul_right h hu,
        slices_apply_apply]⟩

variable (I H Gf) in
/-- **The smooth function of finite level underlying an adelic Schwartz function**, a linear map. -/
def toSmoothFunction : AdelicSchwartzFunction I H Gf →ₗ[ℂ] adelicSmoothFunctions I G Gf where
  toFun Φ := ⟨Φ, by
    obtain ⟨C, J, hΦ⟩ := mem_adelicSchwartzSubmodule.1 (slices_mem Φ)
    exact adelicSmoothFunctions.level_le J (coe_mem_level hΦ)⟩
  map_add' _ _ := Subtype.ext (FunLike.coe_add _ _)
  map_smul' _ _ := Subtype.ext (FunLike.coe_smul _ _)

@[simp]
theorem coe_toSmoothFunction (Φ : AdelicSchwartzFunction I H Gf) :
    (toSmoothFunction I H Gf Φ).val = Φ :=
  (rfl)

/-- An adelic Schwartz function is continuous on `G × Gf`. -/
@[fun_prop]
protected theorem continuous [IsTopologicalGroup Gf] (Φ : AdelicSchwartzFunction I H Gf) :
    Continuous Φ :=
  adelicSmoothFunctions.continuous (toSmoothFunction I H Gf Φ)

theorem toSmoothFunction_injective : Injective (toSmoothFunction I H Gf) := fun _ _ h ↦
  DFunLike.coe_injective (congrArg Subtype.val h)

@[simp]
theorem slice_toSmoothFunction (h : Gf) (Φ : AdelicSchwartzFunction I H Gf) :
    adelicSmoothFunctions.slice I G h (toSmoothFunction I H Gf Φ) =
      LieSchwartzFunction.toContMDiffMap I H (slice I H h Φ) :=
  ContMDiffMap.ext fun g ↦ by simp

/-- The inclusion commutes with right differentiation in the archimedean variable. -/
theorem toSmoothFunction_rightDeriv (X : GroupLieAlgebra I G) (Φ : AdelicSchwartzFunction I H Gf) :
    toSmoothFunction I H Gf (rightDeriv X Φ) =
      adelicSmoothFunctions.onSlices I G Gf (smoothRightDeriv X) (toSmoothFunction I H Gf Φ) :=
  adelicSmoothFunctions.ext fun h ↦ by
    rw [adelicSmoothFunctions.slice_onSlices, slice_toSmoothFunction, slice_toSmoothFunction,
      slice_rightDeriv, LieSchwartzFunction.toContMDiffMap_rightDeriv]

/-- The inclusion commutes with right translation. -/
theorem toSmoothFunction_rightTranslate [IsTopologicalGroup Gf] (y : G × Gf)
    (Φ : AdelicSchwartzFunction I H Gf) :
    toSmoothFunction I H Gf (rightTranslate y Φ) =
      adelicSmoothFunctions.rightTranslate I G Gf y (toSmoothFunction I H Gf Φ) :=
  Subtype.ext <| funext fun p ↦ by
    rw [adelicSmoothFunctions.rightTranslate_apply, coe_toSmoothFunction, coe_toSmoothFunction,
      rightTranslate_apply, Prod.mul_def]

end TauCeti.AdelicSchwartzFunction
