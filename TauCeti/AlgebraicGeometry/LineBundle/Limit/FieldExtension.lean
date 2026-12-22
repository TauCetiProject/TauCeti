/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Line bundles on the fibres of a tower of field extensions

Let `f : X ⟶ S` be a morphism of schemes and `g : Spec k ⟶ S` a point of `S` with values in a
field `k`. For a field extension `K / k`, write `X_K = Spec K ×_S X` for the fibre of `f` over
`Spec K ⟶ Spec k ⟶ S`. A tower `k → L → K` gives a morphism of fibres `X_K ⟶ X_L`, along which
`X_K` is the base change of `X_L` to `Spec K`, and an `L`-rational point of `X_L` gives a
`K`-rational point of `X_K`.

For an algebraic extension `K / k`, `Spec K` is the limit of the spectra of the finite
subextensions `F` of `K / k`, so `X_K` is the limit of the fibres `X_F`. When the fibre of `f` over
`g` is quasi-compact and quasi-separated, every line-bundle class on `X_K` is therefore pulled back
from some `X_F`.

## Main declarations

* `TauCeti.AlgebraicGeometry.fiberTowerMap`: the morphism of fibres `X_K ⟶ X_L` of a tower
  `k → L → K`;
* `TauCeti.AlgebraicGeometry.sectionOfTower`: the `K`-rational point of `X_K` given by an
  `L`-rational point of `X_L`;
* `TauCeti.AlgebraicGeometry.pullback_fiberTowerMap_injective`: pullback of line-bundle classes
  along `X_K ⟶ X_L` is injective when `X_L` is integral, universally closed and quasi-separated
  over `L`;
* `TauCeti.AlgebraicGeometry.exists_pullback_fiberTowerMap_eq`: for an algebraic extension `K / k`,
  every line-bundle class on `X_K` is pulled back from a finite subextension.

## References

* The Stacks Project, [Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR), for line bundles on
  limits of schemes.
-/

public section

open CategoryTheory Limits Opposite TauCeti.IntermediateField

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) {k : Type u} [Field k] (g : Spec (.of k) ⟶ S)

section Tower

variable (L K : Type u) [Field L] [Field K] [Algebra k L] [Algebra k K] [Algebra L K]
  [IsScalarTower k L K]

/-- The morphism `Spec K ⟶ Spec L` of a tower `k → L → K`, over `S` through `g : Spec k ⟶ S`. -/
def specTowerOverHom :
    Over.mk (Spec.algebraMap k K ≫ g) ⟶ Over.mk (Spec.algebraMap k L ≫ g) :=
  Over.homMk (Spec.algebraMap L K) (by simp)

/-- The underlying morphism of `specTowerOverHom` is `Spec K ⟶ Spec L`. -/
@[simp]
lemma specTowerOverHom_left : (specTowerOverHom g L K).left = Spec.algebraMap L K := (rfl)

/-- The morphism of fibres `X_K ⟶ X_L` of `f : X ⟶ S` over `Spec K ⟶ Spec k ⟶ S` and
`Spec L ⟶ Spec k ⟶ S`, for a tower `k → L → K`. -/
def fiberTowerMap :
    pullback (Spec.algebraMap k K ≫ g) f ⟶ pullback (Spec.algebraMap k L ≫ g) f :=
  ((Over.pullback f).map (specTowerOverHom g L K)).left

/-- `fiberTowerMap` is the base change of `specTowerOverHom` along `f`. Not `@[simp]`: the
left-hand side is rewritten by `Over.pullback_map_left`. -/
lemma pullback_map_specTowerOverHom_left :
    ((Over.pullback f).map (specTowerOverHom g L K)).left = fiberTowerMap f g L K := (rfl)

/-- `X_K ⟶ X_L` lies over `Spec K ⟶ Spec L`. -/
@[reassoc (attr := simp)]
lemma fiberTowerMap_fst :
    fiberTowerMap f g L K ≫ pullback.fst _ f = pullback.fst _ f ≫ Spec.algebraMap L K := by
  simp [fiberTowerMap]

/-- `X_K ⟶ X_L` lies over `X`. -/
@[reassoc (attr := simp)]
lemma fiberTowerMap_snd : fiberTowerMap f g L K ≫ pullback.snd _ f = pullback.snd _ f := by
  simp [fiberTowerMap]

/-- The fibre `X_K` is the base change of `X_L` along `Spec K ⟶ Spec L`. -/
lemma isPullback_fiberTowerMap :
    IsPullback (fiberTowerMap f g L K) (pullback.fst _ f) (pullback.fst _ f)
      (Spec.algebraMap L K) :=
  Over.isPullback_pullback_map_left f (specTowerOverHom g L K)

/-- If the fibre `X_L` is integral, universally closed and quasi-separated over `L`, then pulling
back line-bundle classes along `X_K ⟶ X_L` is injective. -/
lemma pullback_fiberTowerMap_injective [IsIntegral (pullback (Spec.algebraMap k L ≫ g) f)]
    [UniversallyClosed (pullback.fst (Spec.algebraMap k L ≫ g) f)]
    [QuasiSeparated (pullback.fst (Spec.algebraMap k L ≫ g) f)] :
    Function.Injective (LineBundleClass.pullback (fiberTowerMap f g L K)) :=
  LineBundleClass.pullback_injective (isPullback_fiberTowerMap f g L K)

/-- The morphisms of fibres compose along a tower `k → L → M → K`. -/
@[reassoc (attr := simp)]
lemma fiberTowerMap_comp_fiberTowerMap (M : Type u) [Field M] [Algebra k M] [Algebra L M]
    [Algebra M K] [IsScalarTower k L M] [IsScalarTower k M K] [IsScalarTower L M K] :
    fiberTowerMap f g M K ≫ fiberTowerMap f g L M = fiberTowerMap f g L K :=
  pullback.hom_ext (by simp) (by simp)

variable {L}

/-- The `K`-rational point of the fibre `X_K` given by an `L`-rational point `s` of `X_L`, for a
tower `k → L → K`. -/
def sectionOfTower (s : Spec (.of L) ⟶ pullback (Spec.algebraMap k L ≫ g) f)
    (hs : s ≫ pullback.fst _ f = 𝟙 _) :
    Spec (.of K) ⟶ pullback (Spec.algebraMap k K ≫ g) f :=
  pullback.lift (𝟙 _) (Spec.algebraMap L K ≫ s ≫ pullback.snd _ f) (by
    rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% hs, Category.id_comp,
      Spec.algebraMap_comp_algebraMap_assoc])

/-- `sectionOfTower` is a section of `X_K ⟶ Spec K`. -/
@[reassoc (attr := simp)]
lemma sectionOfTower_fst (s : Spec (.of L) ⟶ pullback (Spec.algebraMap k L ≫ g) f)
    (hs : s ≫ pullback.fst _ f = 𝟙 _) :
    sectionOfTower f g K s hs ≫ pullback.fst _ f = 𝟙 _ :=
  pullback.lift_fst _ _ _

/-- The point `sectionOfTower` of `X` is the point `s` of `X` restricted to `Spec K`. -/
@[reassoc (attr := simp)]
lemma sectionOfTower_snd (s : Spec (.of L) ⟶ pullback (Spec.algebraMap k L ≫ g) f)
    (hs : s ≫ pullback.fst _ f = 𝟙 _) :
    sectionOfTower f g K s hs ≫ pullback.snd _ f = Spec.algebraMap L K ≫ s ≫ pullback.snd _ f :=
  pullback.lift_snd _ _ _

end Tower

section Limit

variable {K : Type u} [Field K] [Algebra k K]

/-- **Line-bundle classes on `X_K` descend to a finite subextension.** Let `f : X ⟶ S` have
quasi-compact and quasi-separated fibre over `g : Spec k ⟶ S`, and let `K / k` be algebraic. Then
every line-bundle class on `X_K = Spec K ×_S X` is pulled back from `X_F` for some finite
subextension `F` of `K / k`. Indeed `Spec K` is the limit of the spectra of the finite
subextensions, and so is `X_K` of the fibres `X_F`, whose Picard groups have colimit `Pic(X_K)`. -/
theorem exists_pullback_fiberTowerMap_eq [Algebra.IsAlgebraic k K]
    [QuasiCompact (pullback.fst g f)] [QuasiSeparated (pullback.fst g f)]
    (b : LineBundleClass (pullback (Spec.algebraMap k K ≫ g) f)) :
    ∃ (F : IntermediateField k K) (_ : FiniteDimensional k F)
      (c : LineBundleClass (pullback (Spec.algebraMap k F ≫ g) f)),
      LineBundleClass.pullback (fiberTowerMap f g F K) c = b := by
  let I := (FiniteSubextension k K)ᵒᵖ
  let D := finiteSubextensionSpecOverDiagram k K g
  -- Base change along `f` preserves the limit, since `I` is connected.
  have : IsConnected I := IsCofiltered.isConnected I
  let hX := isLimitOfPreserves (Over.pullback f ⋙ Over.forget X)
    (isLimitFiniteSubextensionSpecOverCone k K g)
  -- The stages are quasi-compact and quasi-separated, being base changes of the fibre over `g`,
  -- with affine transition morphisms.
  have (i : I) : QuasiCompact (pullback.fst (D.obj i).hom f) := by
    rw [finiteSubextensionSpecOverDiagram_obj_hom]
    exact MorphismProperty.pullback_fst_comp (P := @QuasiCompact) f g _ ‹_›
  have (i : I) : QuasiSeparated (pullback.fst (D.obj i).hom f) := by
    rw [finiteSubextensionSpecOverDiagram_obj_hom]
    exact MorphismProperty.pullback_fst_comp (P := @QuasiSeparated) f g _ ‹_›
  -- `D` is built with `Over.lift`, so the scheme underlying each stage is a spectrum by definition.
  have (i : I) : IsAffine (D.obj i).left := inferInstanceAs (IsAffine (Spec _))
  have (i : I) : CompactSpace ((D ⋙ Over.pullback f ⋙ Over.forget X).obj i) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (D.obj i).hom f)
  have (i : I) : QuasiSeparatedSpace ((D ⋙ Over.pullback f ⋙ Over.forget X).obj i) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (D.obj i).hom f)
  have {i j : I} (t : i ⟶ j) : IsAffineHom ((D ⋙ Over.pullback f ⋙ Over.forget X).map t) :=
    MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left f (D.map t)).flip
      (isAffineHom_of_isAffine (D.map t).left)
  -- Descend the class to a stage `i` and transport it to the fibre `X_F` over `F = i`.
  obtain ⟨⟨F⟩, c, hc⟩ := hX.exists_lineBundleClass_pullback_eq (op ⟨⊥, inferInstance⟩) b
  let e := finiteSubextensionSpecOverDiagramObjIso k K g F
  refine ⟨F.val, F.property, LineBundleClass.pullback ((Over.pullback f).map e.inv).left c, ?_⟩
  -- Up to `e`, the morphism `Spec K ⟶ Spec F` over `S` is the limit projection.
  have key : specTowerOverHom g F.val K ≫ e.inv =
      (finiteSubextensionSpecOverCone k K g).π.app (op F) := by
    ext
    simp [e]
  rw [LineBundleClass.pullback_comp, ← pullback_map_specTowerOverHom_left, ← Over.comp_left,
    ← Functor.map_comp, key]
  exact hc

end Limit

end

end TauCeti.AlgebraicGeometry
