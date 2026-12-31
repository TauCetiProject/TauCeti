/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic
import Mathlib.Algebra.Category.Grp.EpiMono
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# The structure sheaf as a sheaf of abelian groups

Let `X` be a complex manifold. This file views the holomorphic structure sheaf `𝒪` of `X` as a sheaf
of abelian groups, the form in which its cohomology is available as `CategoryTheory.Sheaf.H`. It
defines the pullback `𝒪_Y ⟶ f_* 𝒪_X` along a holomorphic map `f : X → Y`, which is functorial in
`f`, and the inclusion `ℤ_X ⟶ 𝒪` of the locally constant integer-valued functions, which is
injective on sections and on stalks.

## Main definitions

* `TauCeti.holomorphicAddCommGrpSheaf I X`: the structure sheaf as a sheaf of abelian groups.
* `TauCeti.holomorphicAddCommGrpSheaf.comap`: the pullback `𝒪_Y ⟶ f_* 𝒪_X`.
* `TauCeti.holomorphicAddCommGrpSheaf.ofLocallyConstant I X`: the inclusion `ℤ_X ⟶ 𝒪`.

## Main results

* `TauCeti.holomorphicAddCommGrpSheaf.comap_id`,
  `TauCeti.holomorphicAddCommGrpSheaf.comap_comp_map_comap`: functoriality of the pullback.
* `TauCeti.holomorphicAddCommGrpSheaf.stalkFunctor_map_ofLocallyConstant_injective`: the inclusion
  `ℤ_X ⟶ 𝒪` is injective on stalks.

## References

* P. Griffiths, J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0, §3.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H)
  (X : Type) [TopologicalSpace X] [ChartedSpace H X]

/-- The holomorphic structure sheaf `𝒪` of `X` as a sheaf of abelian groups. -/
abbrev holomorphicAddCommGrpSheaf : TopCat.Sheaf AddCommGrpCat (TopCat.of X) :=
  (sheafCompose _ (forget₂ (ModuleCat ℂ) AddCommGrpCat)).obj (holomorphicStructureSheafModules I X)

namespace holomorphicAddCommGrpSheaf

section Comap

variable {I X}

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℂ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y] {f : X → Y} (hf : ContMDiff I J ω f)

/-- Pullback of holomorphic functions along `f`, as a morphism `𝒪_Y ⟶ f_* 𝒪_X` of sheaves of abelian
groups. -/
def comap : holomorphicAddCommGrpSheaf J Y ⟶
    (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
      (holomorphicAddCommGrpSheaf I X) :=
  ⟨Functor.whiskerRight (holomorphicStructureSheafModules.homOfContMDiff I X f hf)
    (forget₂ (ModuleCat ℂ) AddCommGrpCat)⟩

/-- The pullback of a holomorphic function `g` takes the value `g (f x)` at `x`. -/
theorem comap_app_apply {U : Opens Y}
    (g : (holomorphicStructureSheafModules J Y).obj.obj (op U))
    (x : (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U) :
    holomorphicStructureSheafModules.toFun I X
      (op ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U))
        ((holomorphicAddCommGrpSheaf.comap hf).hom.app (op U) g) x = g ⟨f x.val, x.property⟩ :=
  -- `(comap hf).hom.app` unfolds to `homOfContMDiff`, through `forget₂`, which `rw` does not see.
  (congrArg (fun φ : (holomorphicStructureSheafModules J Y).obj.obj (op U) ⟶
      (holomorphicStructureSheafModules I X).obj.obj
        (op ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U)) ↦
      holomorphicStructureSheafModules.toFun I X _ (φ.hom g) x)
        (holomorphicStructureSheafModules.homOfContMDiff_app I X f hf (op U))).trans
    (holomorphicStructureSheafModules.precompLinearMap_apply I X f hf (op U) g x)

/-- Pullback along the identity is the identity. The direct image along the identity of `X` is the
sheaf itself, by definition. -/
@[simp]
theorem comap_id : comap (contMDiff_id (I := I) (M := X)) = 𝟙 (holomorphicAddCommGrpSheaf I X) := by
  ext U : 3
  exact AddCommGrpCat.ext fun g ↦ holomorphicStructureSheafModules.ext fun x ↦
    comap_app_apply (U := U.unop) contMDiff_id g x

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℂ E'' H''}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace H'' Z] {g : Y → Z} (hg : ContMDiff J K ω g)

/-- Pullback along `g ∘ f` is pullback along `g` followed by pullback along `f`. The direct image
along `g ∘ f` is the direct image along `g` of that along `f`, by definition. -/
theorem comap_comp_map_comap :
    comap hg ≫ (TopCat.Sheaf.pushforward AddCommGrpCat (TopCat.ofHom ⟨g, hg.continuous⟩)).map
      (comap hf) = comap (hg.comp hf) := by
  ext U : 3
  refine AddCommGrpCat.ext fun h ↦ holomorphicStructureSheafModules.ext fun x ↦ ?_
  -- By definition, the component of the composite over `U` is `(comap hg).hom.app U` followed by
  -- `(comap hf).hom.app (g⁻¹ U)`, which `rw` does not see.
  refine (comap_app_apply hf (U := (Opens.map (TopCat.ofHom ⟨g, hg.continuous⟩)).obj U.unop)
    ((comap hg).hom.app U h) x).trans ?_
  exact (comap_app_apply hg h _).trans (comap_app_apply (U := U.unop) (hg.comp hf) h x).symm

end Comap

/-- A locally constant integer-valued function on `U`, as a holomorphic function. -/
def ofLocallyConstantHom (U : Opens X) :
    LocallyConstant U ℤ →+ (holomorphicStructureSheafModules I X).obj.obj (op U) where
  toFun n := holomorphicStructureSheafModules.ofContMDiff (fun x ↦ (n x : ℂ))
    (n.isLocallyConstant.comp _).contMDiff
  map_zero' := holomorphicStructureSheafModules.ext fun x ↦ by simp
  map_add' m n := holomorphicStructureSheafModules.ext fun x ↦ by simp

variable {I X} in
/-- The value of `ofLocallyConstantHom I X U n` at `x` is `n x`. -/
@[simp]
theorem ofLocallyConstantHom_apply_apply {U : Opens X} (n : LocallyConstant U ℤ) (x : U) :
    holomorphicStructureSheafModules.toFun I X (op U) (ofLocallyConstantHom I X U n) x = n x :=
  holomorphicStructureSheafModules.ofContMDiff_apply _ _ x

/-- The inclusion `ℤ_X ⟶ 𝒪` of the locally constant integer-valued functions into the holomorphic
functions. -/
def ofLocallyConstant :
    TopCat.locallyConstantAddCommGrpSheaf (TopCat.of X) ℤ ⟶ holomorphicAddCommGrpSheaf I X where
  hom :=
    { app U := AddCommGrpCat.ofHom (ofLocallyConstantHom I X U.unop)
      naturality U V i := AddCommGrpCat.ext fun n ↦
        holomorphicStructureSheafModules.ext fun x ↦ by
          -- The restriction maps of both sheaves unfold to those of `LocallyConstant` and of
          -- `holomorphicStructureSheafModules`, which `rw` does not see.
          refine (ofLocallyConstantHom_apply_apply _ x).trans ?_
          refine Eq.trans ?_ (holomorphicStructureSheafModules.map_apply _ _ i
            (ofLocallyConstantHom I X U.unop n) x).symm
          exact (ofLocallyConstantHom_apply_apply n _).symm }

variable {I X} in
/-- The value at `x` of the holomorphic function given by the locally constant function `n`. Not a
simp lemma: `simp` rewrites the type of the section on its left-hand side first, so use it with `rw`
or as a term. -/
theorem ofLocallyConstant_app_apply {U : Opens X} (n : LocallyConstant U ℤ) (x : U) :
    holomorphicStructureSheafModules.toFun I X (op U)
      ((ofLocallyConstant I X).hom.app (op U) n) x = n x :=
  ofLocallyConstantHom_apply_apply n x

variable {I X} in
/-- The inclusion `ℤ_X ⟶ 𝒪` is injective on sections. -/
theorem ofLocallyConstant_app_injective (U : (Opens (TopCat.of X))ᵒᵖ) :
    Function.Injective ((ofLocallyConstant I X).hom.app U) := fun m n h ↦
  LocallyConstant.ext fun x ↦ by
    have hx := congrArg (fun f ↦ holomorphicStructureSheafModules.toFun I X U f x) h
    exact_mod_cast (ofLocallyConstant_app_apply m x).symm.trans
      (hx.trans (ofLocallyConstant_app_apply n x))

/-- The inclusion `ℤ_X ⟶ 𝒪` is a monomorphism of sheaves. -/
instance mono_ofLocallyConstant : Mono (ofLocallyConstant I X) := by
  have (U : (Opens (TopCat.of X))ᵒᵖ) : Mono ((ofLocallyConstant I X).hom.app U) :=
    (AddCommGrpCat.mono_iff_injective _).2 (ofLocallyConstant_app_injective U)
  have : Mono (ofLocallyConstant I X).hom := NatTrans.mono_of_mono_app _
  exact Sheaf.Hom.mono_of_presheaf_mono _ _ _

/-- **Exactness on stalks at `ℤ_X`.** A germ of a locally constant integer-valued function is
determined by its germ as a holomorphic function. -/
theorem stalkFunctor_map_ofLocallyConstant_injective (x : X) :
    Function.Injective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (X := TopCat.of X) x).map
      (ofLocallyConstant I X).hom) :=
  TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
    (fun U ↦ ofLocallyConstant_app_injective (op U)) x

end holomorphicAddCommGrpSheaf

end TauCeti
