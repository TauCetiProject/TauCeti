/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Basic

/-!
# The suspension as an algebra of loops on the circle

The open interval `(0, 1)` is the circle `ℝ / ℤ` without the point `0`. Extension by zero therefore
embeds the suspension `SA = C₀((0, 1), A)` of a C⋆-algebra `A` isometrically into the C⋆-algebra
`C(ℝ / ℤ, A)`, as the loops vanishing at `0` (`TauCeti.CStarSuspension.toCircleMap`).

Its unitization `(SA)⁺` embeds isometrically into the C⋆-algebra `C(ℝ / ℤ, A⁺)` of loops in the
unitization `A⁺` of `A`, by `(r, f) ↦ (x ↦ (r, f x))`
(`TauCeti.CStarSuspension.unitizationToCircleMap`). The image consists of the loops `g` whose scalar
part is constant, equal to the value of `g` at `0`
(`TauCeti.CStarSuspension.mem_range_unitizationToCircleMap_iff`).

## Main declarations

* `TauCeti.CStarSuspension.toCircleMap`, `TauCeti.CStarSuspension.mem_range_toCircleMap_iff`:
  the isometric star homomorphism `SA → C(ℝ / ℤ, A)` and its range.
* `TauCeti.CStarSuspension.unitizationToCircleMap`,
  `TauCeti.CStarSuspension.mem_range_unitizationToCircleMap_iff`: the isometric star homomorphism
  `(SA)⁺ → C(ℝ / ℤ, A⁺)` and its range.
* `TauCeti.CStarSuspension.toCircleMap_comp_map`,
  `TauCeti.CStarSuspension.unitizationToCircleMap_comp_starMap`: naturality of both in `A`.
-/

public section

open Set Topology
open scoped CStarAlgebra

namespace TauCeti.CStarSuspension

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The interval `(0, 1)` as the circle `ℝ / ℤ` without the point `0`. -/
private theorem isOpenEmbedding_coe :
    IsOpenEmbedding fun t : Ioo (0 : ℝ) 1 ↦ ((t : ℝ) : UnitAddCircle) := by
  have h := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).isOpenEmbedding_restrict
  rw [AddCircle.openPartialHomeomorphCoe_source, zero_add] at h
  simpa only [domRestrict_def, AddCircle.openPartialHomeomorphCoe_apply] using h

private theorem mem_range_coe_iff {x : UnitAddCircle} :
    x ∈ range (fun t : Ioo (0 : ℝ) 1 ↦ ((t : ℝ) : UnitAddCircle)) ↔ x ≠ 0 := by
  have h := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) 0).image_source_eq_target
  rw [image_eq_range] at h
  simpa using Set.ext_iff.1 h x

/-- The isometric star homomorphism embedding the suspension of `A` into the loops
`C(ℝ / ℤ, A)`, as the loops vanishing at `0`. -/
noncomputable def toCircleMap : CStarSuspension A →⋆ₙₐ[ℂ] C(UnitAddCircle, A) :=
  (ContinuousMap.liftZeroAtInftyStarAlgEquiv ℂ UnitAddCircle A).symm.toNonUnitalStarAlgHom.comp
    (ZeroAtInftyContinuousMap.extendZeroNonUnitalStarAlgHom ℂ A isOpenEmbedding_coe)

private theorem toCircleMap_eq_extendZero (f : CStarSuspension A) :
    toCircleMap f =
      (ZeroAtInftyContinuousMap.extendZero isOpenEmbedding_coe f).toContinuousMap := by
  ext t; simp [toCircleMap]

/-- The loop of `f` has the value `f t` at the class of `t ∈ (0, 1)`. -/
@[simp]
theorem toCircleMap_apply_coe (f : CStarSuspension A) (t : Ioo (0 : ℝ) 1) :
    toCircleMap f ((t : ℝ) : UnitAddCircle) = f t := by
  rw [toCircleMap_eq_extendZero, ZeroAtInftyContinuousMap.coe_toContinuousMap]
  exact ZeroAtInftyContinuousMap.extendZero_apply isOpenEmbedding_coe f t

/-- The loop of `f` vanishes at `0`. -/
@[simp]
theorem toCircleMap_apply_zero (f : CStarSuspension A) : toCircleMap f 0 = 0 := by
  rw [toCircleMap_eq_extendZero, ZeroAtInftyContinuousMap.coe_toContinuousMap]
  exact ZeroAtInftyContinuousMap.extendZero_apply_of_notMem_range isOpenEmbedding_coe f
    fun h ↦ mem_range_coe_iff.1 h rfl

theorem toCircleMap_injective : Function.Injective (toCircleMap (A := A)) := fun f g h ↦
  ZeroAtInftyContinuousMap.ext fun t ↦ by
    simpa using DFunLike.congr_fun h ((t : ℝ) : UnitAddCircle)

theorem isometry_toCircleMap : Isometry (toCircleMap (A := A)) :=
  NonUnitalStarAlgHom.isometry toCircleMap toCircleMap_injective

/-- The range of `toCircleMap` is the set of loops vanishing at `0`. -/
theorem mem_range_toCircleMap_iff {g : C(UnitAddCircle, A)} :
    g ∈ range (toCircleMap (A := A)) ↔ g 0 = 0 := by
  refine ⟨fun ⟨f, hf⟩ ↦ hf ▸ toCircleMap_apply_zero f, fun hg ↦ ?_⟩
  have hcompl (x : UnitAddCircle) :
      x ∉ range (fun t : Ioo (0 : ℝ) 1 ↦ ((t : ℝ) : UnitAddCircle)) ↔ x = 0 := by
    rw [mem_range_coe_iff, not_not]
  refine ⟨ContinuousMap.restrictStarAlgEquivOfRangeComplSingleton ℂ A isOpenEmbedding_coe hcompl
    ⟨g, ContinuousMap.mem_evalKerSubalgebra.2 hg⟩, ?_⟩
  rw [toCircleMap_eq_extendZero,
    ContinuousMap.toContinuousMap_extendZero_restrictStarAlgEquivOfRangeComplSingleton]

/-- `toCircleMap` commutes with postcomposition by a `⋆`-homomorphism. -/
theorem toCircleMap_comp_map (φ : A →⋆ₙₐ[ℂ] B) :
    toCircleMap.comp (map φ) =
      (ContinuousMap.compNonUnitalStarAlgHom UnitAddCircle φ (map_continuous φ)).comp
        toCircleMap := by
  ext f x
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨t, rfl⟩ := mem_range_coe_iff.2 hx
    simp

/-! ## The unitization -/

/-- The isometric star homomorphism embedding the unitization `(SA)⁺` of the suspension of `A` into
the loops `C(ℝ / ℤ, A⁺)` in the unitization of `A`, by `(r, f) ↦ (x ↦ (r, f x))`. -/
noncomputable def unitizationToCircleMap :
    Unitization ℂ (CStarSuspension A) →⋆ₐ[ℂ] C(UnitAddCircle, Unitization ℂ A) :=
  Unitization.starLift ((ContinuousMap.compNonUnitalStarAlgHom UnitAddCircle
    (Unitization.inrNonUnitalStarAlgHom ℂ A) Unitization.continuous_inr).comp toCircleMap)

/-- The value of the loop of `(r, f)` at `x` is `(r, f x)`. -/
theorem unitizationToCircleMap_apply (y : Unitization ℂ (CStarSuspension A)) (x : UnitAddCircle) :
    unitizationToCircleMap y x = .inl y.fst + (toCircleMap y.snd x : Unitization ℂ A) := by
  have h : ContinuousMap.compNonUnitalStarAlgHom UnitAddCircle
      (Unitization.inrNonUnitalStarAlgHom ℂ A) Unitization.continuous_inr (toCircleMap y.snd) x =
        (toCircleMap y.snd x : Unitization ℂ A) :=
    DFunLike.congr_fun (ContinuousMap.compNonUnitalStarAlgHom_apply _ _ _ _) x
  simpa [unitizationToCircleMap, Unitization.algebraMap_eq_inl] using h

/-- The value of the loop of `y` at the class of `t ∈ (0, 1)` is the image of `y` under the
unitization of the evaluation at `t`. -/
@[simp]
theorem unitizationToCircleMap_apply_coe (y : Unitization ℂ (CStarSuspension A))
    (t : Ioo (0 : ℝ) 1) :
    unitizationToCircleMap y ((t : ℝ) : UnitAddCircle) =
      Unitization.starMap (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A t) y := by
  rw [unitizationToCircleMap_apply]
  ext <;> simp

/-- The value of the loop of `y` at `0` is the scalar part of `y`. -/
@[simp]
theorem unitizationToCircleMap_apply_zero (y : Unitization ℂ (CStarSuspension A)) :
    unitizationToCircleMap y 0 = .inl y.fst := by
  rw [unitizationToCircleMap_apply]
  simp

/-- The scalar part of the loop of `y` is constant, equal to the scalar part of `y`. -/
@[simp]
theorem fst_unitizationToCircleMap_apply (y : Unitization ℂ (CStarSuspension A))
    (x : UnitAddCircle) : (unitizationToCircleMap y x).fst = y.fst := by
  rw [unitizationToCircleMap_apply]
  simp

/-- The `A`-component of the loop of `y` is the loop of the `SA`-component of `y`. -/
@[simp]
theorem snd_unitizationToCircleMap_apply (y : Unitization ℂ (CStarSuspension A))
    (x : UnitAddCircle) : (unitizationToCircleMap y x).snd = toCircleMap y.snd x := by
  rw [unitizationToCircleMap_apply]
  simp

/-- `unitizationToCircleMap` commutes with postcomposition by the unitization of a
`⋆`-homomorphism. -/
theorem unitizationToCircleMap_comp_starMap (φ : A →⋆ₙₐ[ℂ] B) :
    unitizationToCircleMap.comp (Unitization.starMap (map φ)) =
      (ContinuousMap.compStarAlgHom UnitAddCircle (Unitization.starMap φ)
        (map_continuous (Unitization.starMap φ))).comp unitizationToCircleMap := by
  refine StarAlgHom.ext fun y ↦ ContinuousMap.ext fun x ↦ ?_
  have h := DFunLike.congr_fun (DFunLike.congr_fun (toCircleMap_comp_map φ) y.snd) x
  ext
  · simp
  · simpa using h

theorem unitizationToCircleMap_injective :
    Function.Injective (unitizationToCircleMap (A := A)) := fun y y' h ↦ by
  have hx (x) := DFunLike.congr_fun h x
  refine Unitization.ext ?_ (toCircleMap_injective (ContinuousMap.ext fun x ↦ ?_))
  · simpa using congrArg (fun a ↦ a.fst) (hx 0)
  · simpa using congrArg (fun a ↦ a.snd) (hx x)

theorem isometry_unitizationToCircleMap : Isometry (unitizationToCircleMap (A := A)) :=
  NonUnitalStarAlgHom.isometry unitizationToCircleMap unitizationToCircleMap_injective

/-- The range of `unitizationToCircleMap` is the set of the loops in `A⁺` whose scalar part is
constant, equal to the value of the loop at `0`. -/
theorem mem_range_unitizationToCircleMap_iff {g : C(UnitAddCircle, Unitization ℂ A)} :
    g ∈ range (unitizationToCircleMap (A := A)) ↔ ∀ x, .inl (g x).fst = g 0 := by
  refine ⟨fun ⟨y, hy⟩ x ↦ by simp [← hy], fun hg ↦ ?_⟩
  obtain ⟨f, hf⟩ : (⟨fun x ↦ (g x).snd, Unitization.continuous_snd.comp g.continuous⟩ :
      C(UnitAddCircle, A)) ∈ range (toCircleMap (A := A)) :=
    mem_range_toCircleMap_iff.2 (by simpa using congrArg (fun a ↦ a.snd) (hg 0).symm)
  refine ⟨.inl (g 0).fst + f, ContinuousMap.ext fun x ↦ ?_⟩
  have hx : (g x).fst = (g 0).fst := by rw [← hg x, Unitization.fst_inl]
  have hfx : toCircleMap f x = (g x).snd := DFunLike.congr_fun hf x
  rw [unitizationToCircleMap_apply]
  ext <;> simp [hfx, hx]

end TauCeti.CStarSuspension
