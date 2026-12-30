/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Pullback

import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# The conormal map over an arbitrary base

Let `f : X ⟶ S` and `s : Z ⟶ X` be morphisms of schemes, and let `I` be an ideal sheaf on `X`
contained in the kernel of `s`. The functions in `I` vanish after pullback along `s`, so by the
Leibniz rule `a ↦ da` is linear on `I` after pullback to `Z`. This gives the *conormal map*

`s^* I ⟶ s^* Ω_{X/S}`,

which sends the pullback of a local section `a` of `I` to the pullback of `da`.

The two main cases are `I = s.ker`, for any morphism `s`, and the inclusion `s = I.subschemeι` of
the closed subscheme cut out by `I`. In the second case `s^* I` is the conormal sheaf `I/I²`.
In the first case, if `s` is a quasi-compact immersion, then
`AlgebraicGeometry.Scheme.Hom.conormalObjIsoPullbackKer` identifies the conormal sheaf of `s`
with `s^* I`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.conormalMap`: the conormal map `s^* I ⟶ s^* Ω_{X/S}` for an ideal
  sheaf `I ≤ s.ker`.
* `AlgebraicGeometry.Scheme.Hom.conormalMap_app_pullbackSectionsLE` and
  `AlgebraicGeometry.Scheme.Hom.conormalMap_app_pullbackSections`: its values on pulled-back
  sections of `I`.
* `AlgebraicGeometry.Scheme.Hom.map_sheafHomOfLE_comp_conormalMap`: its restriction to a smaller
  ideal sheaf.
* `CategoryTheory.CommSq.conormalMap_comp_relativeDifferentialsPullbackHom`: for a
  commutative square with upper side `s`, its composite with `s^* Ω_{X/S} ⟶ Ω_{Z/T}` is zero.

## References

* [The Stacks Project, Tag 01UZ](https://stacks.math.columbia.edu/tag/01UZ), for a closed
  immersion `s` and `I = s.ker`.
* The construction is generalized from the one for closed subschemes over an affine base in
  [QPainleve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Modules/Differentials/Conormal.lean)
  (Apache-2.0).
-/

public noncomputable section

open CategoryTheory Opposite PresheafOfModulesOfCommRing

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S Z : Scheme.{u}} (s : Z ⟶ X) (f : X ⟶ S) {I J : X.IdealSheafData}

/-- The derivation `𝒪_X → s_* s^* Ω_{X/S}` over `S` sending a function `a` to the pullback of `da`:
the universal derivation followed by the unit of the adjunction between pullback and
pushforward. -/
private def pullbackDerivation :
    Derivation' (R := X.presheaf)
      ((Modules.pushforward s).obj ((Modules.pullback s).obj f.relativeDifferentials)).val
      f.inverseImageStructurePresheafHom :=
  f.universalDerivation.postcomp
    ((Modules.pullbackPushforwardAdjunction s).unit.app f.relativeDifferentials).val

/-- The derivation `𝒪_X → s_* s^* Ω_{X/S}` sends a function `a` over `U` to the pullback of `da`. -/
private lemma pullbackDerivation_d (U : X.Opens) (a : Γ(X, U)) :
    (s.pullbackDerivation f).d (X := op U) a =
      s.pullbackSections f.relativeDifferentials U (f.universalDerivation.d (X := op U) a) :=
  (Derivation.postcomp_d_apply _ _ _).trans
    ((Modules.Hom.app_apply _ U _).symm.trans (s.pullbackSections_apply _ U _).symm)

/-- The `Γ(X, U)`-linear map sending a section `a` of `I` over `U` to the pullback of `da` along
`s`. It is linear since `a` pulls back to zero. -/
private def conormalMapAdjointApp (h : I ≤ s.ker) (U : X.Opens) :
    Γ(I.sheaf, U) →ₗ[Γ(X, U)]
      Γ((Modules.pushforward s).obj ((Modules.pullback s).obj f.relativeDifferentials), U) where
  toFun a := (s.pullbackDerivation f).d (X := op U) (I.sheafι.app U a)
  map_add' a b := by
    rw [map_add]
    -- `d a` is typed as a section of `.val`, which is by definition a section of `.presheaf`.
    exact map_add (s.pullbackDerivation f).d _ _
  map_smul' r a := by
    let x : Γ(X, U) := I.sheafι.app U a
    let D := s.pullbackDerivation f
    have hx : s.app U x = 0 := s.app_eq_zero_of_mem_sections h (I.sheafι_app_mem U a)
    have hr : x • D.d (X := op U) r = 0 := by
      refine (TauCeti.AlgebraicGeometry.pushforward_obj_smul s _ x _).trans ?_
      rw [hx, zero_smul]
      -- The zero of the sections of the pullback over `s⁻¹ U` is the zero of the pushforward.
      rfl
    -- `D.d_mul` is about sections of `.val`, with the same scalars by definition.
    exact (congrArg D.d (Modules.Hom.app_smul I.sheafι r a)).trans
      ((D.d_mul (X := op U) r x).trans (add_eq_left.mpr hr))

/-- The morphism `I ⟶ s_* s^* Ω_{X/S}` sending a local section `a` of `I` to the pullback of `da`.
It is adjoint to the conormal map. -/
private def conormalMapAdjoint (h : I ≤ s.ker) :
    I.sheaf ⟶ (Modules.pushforward s).obj ((Modules.pullback s).obj f.relativeDifferentials) where
  val :=
    { app := fun U ↦ ConcreteCategory.ofHom (s.conormalMapAdjointApp f h U.unop)
      naturality := fun {U V} i ↦ by
        ext a
        -- `sheafι_app_map` uses restriction in `.presheaf`, which is by definition that in `.val`.
        exact (congrArg (s.pullbackDerivation f).d (I.sheafι_app_map i.unop a)).trans
          ((s.pullbackDerivation f).d_map i _) }

/-- The adjoint of the conormal map sends a section `a` of `I` over `U` to the pullback of `da`. -/
private lemma conormalMapAdjoint_app (h : I ≤ s.ker) (U : X.Opens) (a : Γ(I.sheaf, U)) :
    (s.conormalMapAdjoint f h).app U a =
      s.pullbackSections f.relativeDifferentials U
        (f.universalDerivation.d (X := op U) (I.sheafι.app U a)) :=
  s.pullbackDerivation_d f U _

/-- The conormal map `s^* I ⟶ s^* Ω_{X/S}` for an ideal sheaf `I` contained in the kernel of `s`.
It sends the pullback of a local section `a` of `I` to the pullback of `da`. -/
def conormalMap (h : I ≤ s.ker) :
    (Modules.pullback s).obj I.sheaf ⟶ (Modules.pullback s).obj f.relativeDifferentials :=
  ((Modules.pullbackPushforwardAdjunction s).homEquiv _ _).symm (s.conormalMapAdjoint f h)

/-- Over an open `V ≤ s⁻¹ U`, the conormal map sends the pullback of a section `a` of the ideal
sheaf over `U` to the pullback of `da`. -/
@[simp]
theorem conormalMap_app_pullbackSectionsLE (h : I ≤ s.ker) (U : X.Opens) (V : Z.Opens)
    (hV : V ≤ s ⁻¹ᵁ U) (a : Γ(I.sheaf, U)) :
    (s.conormalMap f h).app V (s.pullbackSectionsLE I.sheaf U V hV a) =
      s.pullbackSectionsLE f.relativeDifferentials U V hV
        (f.universalDerivation.d (X := op U) (I.sheafι.app U a)) := by
  rw [conormalMap, Modules.pullbackPushforwardAdjunction_homEquiv_symm_app_pullbackSectionsLE,
    conormalMapAdjoint_app]
  -- `d a` is typed as a section of `.val`, which is by definition a section of `.presheaf`.
  exact (s.pullbackSectionsLE_apply f.relativeDifferentials U V hV _).symm

/-- The conormal map sends the pullback of a section `a` of the ideal sheaf over `U` to the
pullback of `da`. -/
@[simp]
theorem conormalMap_app_pullbackSections (h : I ≤ s.ker) (U : X.Opens) (a : Γ(I.sheaf, U)) :
    (s.conormalMap f h).app (s ⁻¹ᵁ U) (s.pullbackSections I.sheaf U a) =
      s.pullbackSections f.relativeDifferentials U
        (f.universalDerivation.d (X := op U) (I.sheafι.app U a)) := by
  rw [← pullbackSectionsLE_self, conormalMap_app_pullbackSectionsLE]
  -- `d a` is typed as a section of `.val`, which is by definition a section of `.presheaf`.
  exact s.pullbackSectionsLE_self f.relativeDifferentials U _

/-- The conormal map of an ideal sheaf restricts to the conormal map of every smaller ideal
sheaf. -/
@[reassoc (attr := simp)]
theorem map_sheafHomOfLE_comp_conormalMap (hIJ : I ≤ J) (h : J ≤ s.ker) :
    (Modules.pullback s).map (I.sheafHomOfLE hIJ) ≫ s.conormalMap f h =
      s.conormalMap f (hIJ.trans h) := by
  refine Modules.pullback_hom_ext fun U a ↦ ?_
  rw [Modules.Hom.comp_app, ConcreteCategory.comp_apply, pullbackSections_naturality,
    conormalMap_app_pullbackSections, conormalMap_app_pullbackSections,
    I.sheafι_app_sheafHomOfLE_app]

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.CommSq

open AlgebraicGeometry

/-- For a commutative square with upper side `s : Z ⟶ X`, left side `g : Z ⟶ T` and right side
`f : X ⟶ S`, the conormal map followed by the canonical morphism `s^* Ω_{X/S} ⟶ Ω_{Z/T}` is
zero. -/
@[reassoc (attr := simp)]
theorem conormalMap_comp_relativeDifferentialsPullbackHom {X S Z T : Scheme.{u}}
    {s : Z ⟶ X} {f : X ⟶ S} {g : Z ⟶ T} {c : T ⟶ S} {I : X.IdealSheafData}
    (sq : CommSq s g f c) (h : I ≤ s.ker) :
    s.conormalMap f h ≫ sq.relativeDifferentialsPullbackHom = 0 := by
  refine Scheme.Modules.pullback_hom_ext fun U a ↦ ?_
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    s.conormalMap_app_pullbackSections, Scheme.Modules.Hom.zero_app, AddCommGrpCat.zero_apply]
  -- `d a` is typed as a section of `.val`, which is by definition a section of `.presheaf`.
  exact (sq.relativeDifferentialsPullbackHom_app_pullbackSections_d U _).trans
    ((congrArg g.universalDerivation.d
      (s.app_eq_zero_of_mem_sections h (I.sheafι_app_mem U a))).trans (map_zero _))

end CategoryTheory.CommSq
