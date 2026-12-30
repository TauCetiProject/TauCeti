/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.CategoryTheory.Sites.Units
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic

/-!
# The sheaf of nowhere vanishing holomorphic functions

Let `X` be a complex manifold with structure sheaf `𝒪`. A holomorphic function on an open set `U` is
a unit of the ring `𝒪(U)` exactly when it vanishes nowhere, since its pointwise inverse is then
holomorphic. The sheaf `𝒪ˣ` of units of `𝒪` is therefore the sheaf of nowhere vanishing holomorphic
functions, or of holomorphic maps to the complex Lie group `ℂˣ`. It is written additively, as a
sheaf of abelian groups, so that its cohomology is available as `CategoryTheory.Sheaf.H`.

## Main definitions

* `TauCeti.holomorphicUnitsSheaf I X`: the sheaf `𝒪ˣ` of abelian groups.
* `TauCeti.holomorphicStructureSheaf.unitOfForallNeZero`: the unit given by a nowhere vanishing
  holomorphic function.
* `TauCeti.holomorphicStructureSheaf.unitsMulEquiv I X U`: the group `𝒪(U)ˣ` is that of
  holomorphic maps `U → ℂˣ`.

## Main results

* `TauCeti.holomorphicStructureSheaf.isUnit_iff_forall_ne_zero`: a holomorphic function is a unit
  exactly when it vanishes nowhere.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §6.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- The sheaf `𝒪ˣ` of nowhere vanishing holomorphic functions on `X`, as a sheaf of abelian groups:
its sections over `U` are the units of the ring of holomorphic functions on `U`, written
additively. -/
abbrev holomorphicUnitsSheaf : TopCat.Sheaf AddCommGrpCat (TopCat.of X) :=
  (Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of X))).obj
    (holomorphicStructureSheaf I X)

namespace holomorphicStructureSheaf

variable {I X} {U : Opens X}

/-- A nowhere vanishing holomorphic function, as a unit of the ring of holomorphic functions. -/
def unitOfForallNeZero (s : (holomorphicStructureSheaf I X).obj.obj (op U))
    (hs : ∀ x, s x ≠ 0) : ((holomorphicStructureSheaf I X).obj.obj (op U))ˣ where
  val := s
  inv := ofContMDiff (fun x ↦ (s x)⁻¹) ((contMDiff s).inv₀ hs)
  val_inv := ext fun x ↦ by
    rw [mul_apply, ofContMDiff_apply, one_apply, mul_inv_cancel₀ (hs x)]
  inv_val := ext fun x ↦ by
    rw [mul_apply, ofContMDiff_apply, one_apply, inv_mul_cancel₀ (hs x)]

@[simp]
theorem val_unitOfForallNeZero (s : (holomorphicStructureSheaf I X).obj.obj (op U))
    (hs : ∀ x, s x ≠ 0) : (unitOfForallNeZero s hs).val = s :=
  (rfl)

/-- A unit of the ring of holomorphic functions on `U` vanishes nowhere on `U`. -/
theorem unit_apply_ne_zero (u : ((holomorphicStructureSheaf I X).obj.obj (op U))ˣ) (x : U) :
    toFun I X (op U) u.val x ≠ 0 := fun h ↦ by
  have huv := congrArg (fun s ↦ toFun I X (op U) s x) u.mul_inv
  rw [mul_apply, h, zero_mul, one_apply] at huv
  exact zero_ne_one huv

/-- A holomorphic function is a unit exactly when it vanishes nowhere. -/
theorem isUnit_iff_forall_ne_zero (s : (holomorphicStructureSheaf I X).obj.obj (op U)) :
    IsUnit s ↔ ∀ x, s x ≠ 0 :=
  ⟨by rintro ⟨u, rfl⟩; exact unit_apply_ne_zero u, fun hs ↦ (unitOfForallNeZero s hs).isUnit⟩

variable (I X U) in
/-- The units of the ring of holomorphic functions on `U` are the holomorphic maps from `U` to the
complex Lie group `ℂˣ`. -/
def unitsMulEquiv :
    ((holomorphicStructureSheaf I X).obj.obj (op U))ˣ ≃* C^ω⟮I, U; 𝓘(ℂ), ℂˣ⟯ where
  toFun u := ⟨fun x ↦ Units.mk0 _ (unit_apply_ne_zero u x),
    .of_comp_isOpenEmbedding Units.isOpenEmbedding_val (contMDiff u.val)⟩
  invFun g := unitOfForallNeZero (ofContMDiff (fun x ↦ (g x : ℂ))
    (Units.contMDiff_val.comp g.contMDiff)) fun x ↦ by
      rw [ofContMDiff_apply]
      exact (g x).ne_zero
  left_inv u := Units.ext <| ext fun x ↦ ofContMDiff_apply _ _ x
  right_inv g := ContMDiffMap.ext fun x ↦ Units.ext <| ofContMDiff_apply _ _ x
  map_mul' u v := ContMDiffMap.ext fun x ↦ Units.ext <| mul_apply u.val v.val x

@[simp]
theorem val_unitsMulEquiv_apply (u : ((holomorphicStructureSheaf I X).obj.obj (op U))ˣ) (x : U) :
    (unitsMulEquiv I X U u x : ℂ) = toFun I X (op U) u.val x :=
  (rfl)

@[simp]
theorem val_unitsMulEquiv_symm_apply (g : C^ω⟮I, U; 𝓘(ℂ), ℂˣ⟯) (x : U) :
    toFun I X (op U) ((unitsMulEquiv I X U).symm g).val x = g x := by
  rw [← val_unitsMulEquiv_apply, MulEquiv.apply_symm_apply]

end holomorphicStructureSheaf

end TauCeti
