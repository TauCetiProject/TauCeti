/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.CategoryTheory.Sites.Units
public import TauCeti.Geometry.Manifold.Algebra.Units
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
* `TauCeti.holomorphicUnitsSheaf.comap`: the pullback `𝒪_Yˣ ⟶ f_* 𝒪_Xˣ` along a holomorphic map.

## Main results

* `TauCeti.holomorphicStructureSheaf.isUnit_iff_forall_ne_zero`: a holomorphic function is a unit
  exactly when it vanishes nowhere.
* `TauCeti.holomorphicUnitsSheaf.comap_id`, `TauCeti.holomorphicUnitsSheaf.comap_comp_map_comap`:
  functoriality of the pullback.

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

variable {U : Opens X}

variable (U) in
/-- The units of the ring of holomorphic functions on `U` are the holomorphic maps from `U` to the
complex Lie group `ℂˣ`. -/
def unitsMulEquiv :
    ((holomorphicStructureSheaf I X).obj.obj (op U))ˣ ≃* C^ω⟮I, U; 𝓘(ℂ), ℂˣ⟯ :=
  -- Sections over `U` are bundled analytic maps.
  letI e : (holomorphicStructureSheaf I X).obj.obj (op U) ≃* C^ω⟮I, U; ℂ⟯ :=
    { toFun f := ⟨f, contMDiff f⟩
      invFun f := ofContMDiff f f.contMDiff
      left_inv _ := ext fun x ↦ ofContMDiff_apply _ _ x
      right_inv f := ContMDiffMap.ext fun x ↦ ofContMDiff_apply _ f.contMDiff x
      map_mul' f g := ContMDiffMap.ext fun x ↦ mul_apply f g x }
  (Units.mapEquiv e).trans ContMDiffMap.unitsMulEquiv

variable {I X}

/-- The holomorphic map `U → ℂˣ` given by a unit takes the value of the unit at each point. -/
@[simp]
theorem val_unitsMulEquiv_apply (u : ((holomorphicStructureSheaf I X).obj.obj (op U))ˣ) (x : U) :
    (unitsMulEquiv I X U u x : ℂ) = toFun I X (op U) u.val x := by
  rw [unitsMulEquiv, MulEquiv.trans_apply, ContMDiffMap.unitsMulEquiv_apply,
    ContMDiffMap.coe_evalUnitsHom_apply]
  -- `Units.mapEquiv` acts on the underlying function, which is that of the section `u`.
  rfl

/-- The unit given by a holomorphic map `g : U → ℂˣ` is the function `x ↦ g x`. -/
@[simp]
theorem val_unitsMulEquiv_symm_apply (g : C^ω⟮I, U; 𝓘(ℂ), ℂˣ⟯) (x : U) :
    toFun I X (op U) ((unitsMulEquiv I X U).symm g).val x = g x := by
  rw [← val_unitsMulEquiv_apply, MulEquiv.apply_symm_apply]

/-- A unit of the ring of holomorphic functions on `U` vanishes nowhere on `U`. -/
theorem unit_apply_ne_zero (u : ((holomorphicStructureSheaf I X).obj.obj (op U))ˣ) (x : U) :
    toFun I X (op U) u.val x ≠ 0 := by
  rw [← val_unitsMulEquiv_apply]
  exact (unitsMulEquiv I X U u x).ne_zero

/-- The inverse of a unit of the ring of holomorphic functions is its pointwise inverse. -/
@[simp]
theorem val_inv_unit_apply (u : ((holomorphicStructureSheaf I X).obj.obj (op U))ˣ) (x : U) :
    toFun I X (op U) (u⁻¹).val x = (toFun I X (op U) u.val x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← mul_apply, Units.inv_mul, one_apply]

/-- A nowhere vanishing holomorphic function, as a unit of the ring of holomorphic functions. -/
def unitOfForallNeZero (s : (holomorphicStructureSheaf I X).obj.obj (op U))
    (hs : ∀ x, s x ≠ 0) : ((holomorphicStructureSheaf I X).obj.obj (op U))ˣ :=
  (unitsMulEquiv I X U).symm ⟨fun x ↦ Units.mk0 (s x) (hs x),
    .of_comp_isOpenEmbedding Units.isOpenEmbedding_val (contMDiff s)⟩

/-- The function underlying `unitOfForallNeZero s hs` is `s`. -/
@[simp]
theorem val_unitOfForallNeZero (s : (holomorphicStructureSheaf I X).obj.obj (op U))
    (hs : ∀ x, s x ≠ 0) : (unitOfForallNeZero s hs).val = s :=
  ext fun x ↦ val_unitsMulEquiv_symm_apply _ x

/-- A holomorphic function is a unit exactly when it vanishes nowhere. -/
theorem isUnit_iff_forall_ne_zero (s : (holomorphicStructureSheaf I X).obj.obj (op U)) :
    IsUnit s ↔ ∀ x, s x ≠ 0 :=
  ⟨by rintro ⟨u, rfl⟩; exact unit_apply_ne_zero u,
    fun hs ↦ ⟨unitOfForallNeZero s hs, val_unitOfForallNeZero s hs⟩⟩

end holomorphicStructureSheaf

namespace holomorphicUnitsSheaf

open holomorphicStructureSheaf

variable {I X}
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y] {f : X → Y} (hf : ContMDiff I J ω f)

/-- Pullback of nowhere vanishing holomorphic functions along `f`, as a morphism `𝒪_Yˣ ⟶ f_* 𝒪_Xˣ`
of sheaves of abelian groups. -/
def comap : holomorphicUnitsSheaf J Y ⟶
    (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
      (holomorphicUnitsSheaf I X) :=
  (Sheaf.additiveUnitsFunctor _).map (homOfContMDiff I X f hf)

/-- The pullback of a nowhere vanishing holomorphic function `g` takes the value `g (f x)` at
`x`. -/
theorem comap_app_apply {U : Opens Y} (g : ((holomorphicStructureSheaf J Y).obj.obj (op U))ˣ)
    (x : (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U) :
    toFun I X (op ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U))
      ((@Additive.toMul ((holomorphicStructureSheaf I X).obj.obj
        (op ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U)))ˣ)
          ((comap hf).hom.app (op U) (Additive.ofMul g))).val x =
      toFun J Y (op U) g.val ⟨f x.val, x.property⟩ :=
  -- `(comap hf).hom.app` unfolds to `homOfContMDiff`, through `Sheaf.additiveUnitsFunctor`, which
  -- `rw` does not see.
  (congrArg (fun φ : (holomorphicStructureSheaf J Y).obj.obj (op U) ⟶
      (holomorphicStructureSheaf I X).obj.obj
        (op ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U)) ↦
      toFun I X _ (φ.hom g.val) x) (homOfContMDiff_app I X f hf (op U))).trans
    (precomp_apply I X f hf (op U) g.val x)

/-- Pullback along the identity is the identity. The direct image along the identity of `X` is the
sheaf itself, by definition. -/
@[simp]
theorem comap_id : comap (contMDiff_id (I := I) (M := X)) = 𝟙 (holomorphicUnitsSheaf I X) := by
  ext U : 3
  exact AddCommGrpCat.ext fun g ↦ Additive.toMul.injective <| Units.ext <| ext fun x ↦
    comap_app_apply (U := U.unop) contMDiff_id (Additive.toMul g) x

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℂ E'' H''}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace H'' Z] {g : Y → Z} (hg : ContMDiff J K ω g)

/-- Pullback along `g ∘ f` is pullback along `g` followed by pullback along `f`. The direct image
along `g ∘ f` is the direct image along `g` of that along `f`, by definition. -/
theorem comap_comp_map_comap :
    comap hg ≫ (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom ⟨g, hg.continuous⟩)).map
      (comap hf) = comap (hg.comp hf) := by
  ext U : 3
  refine AddCommGrpCat.ext fun h ↦ Additive.toMul.injective <| Units.ext <| ext fun x ↦ ?_
  refine (comap_app_apply hf (U := (Opens.map (TopCat.ofHom ⟨g, hg.continuous⟩)).obj U.unop)
    (@Additive.toMul ((holomorphicStructureSheaf J Y).obj.obj
      (op ((Opens.map (TopCat.ofHom ⟨g, hg.continuous⟩)).obj U.unop)))ˣ
        ((comap hg).hom.app U h)) x).trans ?_
  exact (comap_app_apply hg (Additive.toMul h) _).trans
    (comap_app_apply (U := U.unop) (hg.comp hf) (Additive.toMul h) x).symm

end holomorphicUnitsSheaf

end TauCeti
