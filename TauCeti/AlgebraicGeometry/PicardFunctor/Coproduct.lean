/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Constant
public import TauCeti.CategoryTheory.Sites.Over.Basic
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import TauCeti.CategoryTheory.Sites.Representable
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Picard classes on a coproduct of schemes over the base

A family of relative Picard sheaf sections on schemes over a common base glues to a section
on their disjoint union. Copies of the base give the constant-family special case. Pullback to each
summand recovers its prescribed section. Families of line bundles are a special case. For copies
of the base, the classifying map is injective if the sections remain distinct at every field-valued
point, and represents the relative Picard sheaf when it is also locally surjective.

The gluing of sections is supplied by `existsUnique_section_sigmaOver`.
The general site criterion `GrothendieckTopology.representableByOfInjectiveOfIsLocallySurjective`
applies to any classifying map. Its specialization `relativePicardRepresentableByCoproduct`
gives a representing equivalence for the projective-line and genus-zero Picard sheaves.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u v

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S)

variable {ι : Type v} [Small.{u} ι]

section Family

variable (Y : ι → Over S)

private theorem exists_picardSectionSigmaOver_section
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i))) :
    ∃! s : (relativePicardFppfSheaf f).obj.obj (op (sigmaOver Y)),
      ∀ i, (relativePicardFppfSheaf f).obj.map (sigmaOverι Y i).op s = a i :=
  existsUnique_section_sigmaOver Y (isSheaf_sigmaPresheaf_relativePicardFppfSheaf f) a

/-- The section on a coproduct obtained by gluing the given summand sections. -/
def picardSectionSigmaOver
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i))) :
    (relativePicardFppfSheaf f).obj.obj (op (sigmaOver Y)) :=
  (exists_picardSectionSigmaOver_section f Y a).exists.choose

/-- Restricting the glued section to a summand recovers its prescribed section. -/
theorem picardSectionSigmaOver_map_sigmaOverι
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i))) (i : ι) :
    (relativePicardFppfSheaf f).obj.map (sigmaOverι Y i).op (picardSectionSigmaOver f Y a) = a i :=
  (exists_picardSectionSigmaOver_section f Y a).exists.choose_spec i

/-- Glue a specified Picard sheaf class on each summand, with no requirement that it come
from a line bundle. -/
def picardSectionSigmaOverMap
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i))) :
    uliftYoneda.{u + 1}.obj (sigmaOver Y) ⟶
      (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  uliftYonedaEquiv.symm (picardSectionSigmaOver f Y a)

/-- The classifying map pulls back the glued section along the given test morphism. -/
theorem picardSectionSigmaOverMap_app
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i)))
    {T : Over S} (g : T ⟶ sigmaOver Y) :
    (picardSectionSigmaOverMap f Y a).app (op T) ⟨g⟩ =
      (relativePicardFppfSheaf f).obj.map g.op (picardSectionSigmaOver f Y a) := by
  rw [picardSectionSigmaOverMap, uliftYonedaEquiv_symm_apply_app, TypeCat.ofHom_apply]
  rfl

/-- The inclusion of a summand classifies its prescribed Picard section. -/
@[simp]
theorem picardSectionSigmaOverMap_app_sigmaOverι
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i))) (i : ι) :
    (ConcreteCategory.hom ((picardSectionSigmaOverMap f Y a).app (op (Y i))) :
      TypeCat.Fun (ULift.{u + 1} (Y i ⟶ sigmaOver Y))
        (ToType ((relativePicardFppfSheaf f).obj.obj (op (Y i)))))
      ⟨sigmaOverι Y i⟩ = a i := by
  -- Return from the simp-normal coercion to the natural transformation application.
  change (picardSectionSigmaOverMap f Y a).app (op (Y i)) ⟨sigmaOverι Y i⟩ = _
  rw [picardSectionSigmaOverMap_app, picardSectionSigmaOver_map_sigmaOverι]

/-- A map into a single summand pulls back that summand's chosen Picard class. -/
@[simp]
theorem picardSectionSigmaOverMap_app_comp_sigmaOverι
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i)))
    {T : Over S} (i : ι) (g : T ⟶ Y i) :
    (ConcreteCategory.hom ((picardSectionSigmaOverMap f Y a).app (op T)) :
      TypeCat.Fun (ULift.{u + 1} (T ⟶ sigmaOver Y))
        (ToType ((relativePicardFppfSheaf f).obj.obj (op T)))) ⟨g ≫ sigmaOverι Y i⟩ =
      (relativePicardFppfSheaf f).obj.map g.op (a i) := by
  -- The explicit source and target types are the simp-normal forms of the sheaf objects.
  change (picardSectionSigmaOverMap f Y a).app (op T) ⟨g ≫ sigmaOverι Y i⟩ = _
  rw [picardSectionSigmaOverMap_app, op_comp, Functor.map_comp_apply,
    picardSectionSigmaOver_map_sigmaOverι]

/-- A map from the coproduct is determined by its prescribed Picard sections on the summands. -/
theorem picardSectionSigmaOverMap_unique
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i)))
    (φ : uliftYoneda.{u + 1}.obj (sigmaOver Y) ⟶
      (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat)
    (hφ : ∀ i, φ.app (op (Y i)) ⟨sigmaOverι Y i⟩ = a i) :
    φ = picardSectionSigmaOverMap f Y a := by
  let h := exists_picardSectionSigmaOver_section f Y a
  apply uliftYonedaEquiv.injective
  rw [picardSectionSigmaOverMap, Equiv.apply_symm_apply, picardSectionSigmaOver]
  refine h.unique ?_ h.exists.choose_spec
  intro i
  have he := congrArg (fun ψ ↦ ψ.app (op (Y i)) ⟨sigmaOverι Y i⟩)
    (uliftYonedaEquiv.symm_apply_apply φ)
  rw [uliftYonedaEquiv_symm_apply_app] at he
  simp only [TypeCat.ofHom_apply, Functor.comp_map] at he
  exact he.trans (hφ i)

end Family

/-- Glue a specified Picard sheaf class on each summand, with no requirement that it come
from a line bundle. -/
def picardSectionCoproductMap
    (a : ι → (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S)))) :
    uliftYoneda.{u + 1}.obj (sigmaConstOver (S := S) ι) ⟶
      (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  picardSectionSigmaOverMap f (fun _ ↦ Over.mk (𝟙 S)) a

/-- The inclusion of a summand classifies its prescribed Picard section. -/
@[simp]
theorem picardSectionCoproductMap_app_ι
    (a : ι → (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S)))) (i : ι) :
    (ConcreteCategory.hom ((picardSectionCoproductMap f a).app (op (Over.mk (𝟙 S)))) :
      TypeCat.Fun (ULift.{u + 1} (Over.mk (𝟙 S) ⟶ sigmaConstOver ι))
        (ToType ((relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S))))))
      ⟨sigmaConstOverι i⟩ = a i :=
  picardSectionSigmaOverMap_app_sigmaOverι f _ a i

/-- A map into a single summand pulls back that summand's chosen Picard class. -/
@[simp]
theorem picardSectionCoproductMap_app_comp_ι
    (a : ι → (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S))))
    {T : Over S} (g : T ⟶ Over.mk (𝟙 S)) (i : ι) :
    (ConcreteCategory.hom ((picardSectionCoproductMap f a).app (op T)) :
      TypeCat.Fun (ULift.{u + 1} (T ⟶ sigmaConstOver ι))
        (ToType ((relativePicardFppfSheaf f).obj.obj (op T)))) ⟨g ≫ sigmaConstOverι i⟩ =
      (relativePicardFppfSheaf f).obj.map g.op (a i) :=
  picardSectionSigmaOverMap_app_comp_sigmaOverι f _ a i g

/-- A map from the coproduct is determined by its prescribed Picard sections on the summands. -/
theorem picardSectionCoproductMap_unique
    (a : ι → (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S))))
    (φ : uliftYoneda.{u + 1}.obj (sigmaConstOver (S := S) ι) ⟶
      (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat)
    (hφ : ∀ i, φ.app (op (Over.mk (𝟙 S))) ⟨sigmaConstOverι i⟩ = a i) :
    φ = picardSectionCoproductMap f a :=
  picardSectionSigmaOverMap_unique f _ a φ hφ

/-- Pointwise injectivity and local surjectivity of the chosen coproduct map give a
representation of the relative Picard fppf sheaf. -/
def relativePicardRepresentableByCoproduct
    (a : ι → (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S))))
    (hinj : ∀ T : Over S, Function.Injective ((picardSectionCoproductMap f a).app (op T)))
    (hsurj : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (picardSectionCoproductMap f a)) :
    ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy
      (sigmaConstOver (S := S) ι) :=
  GrothendieckTopology.representableByOfInjectiveOfIsLocallySurjective
    (isSheaf_forget_relativePicardFppfSheaf f)
    (picardSectionCoproductMap f a) hinj hsurj

/-- The representing equivalence is evaluation of the chosen coproduct map. -/
theorem relativePicardRepresentableByCoproduct_homEquiv
    (a : ι → (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S))))
    (hinj : ∀ T : Over S, Function.Injective ((picardSectionCoproductMap f a).app (op T)))
    (hsurj : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (picardSectionCoproductMap f a)) {T : Over S} (g : T ⟶ sigmaConstOver (S := S) ι) :
    (relativePicardRepresentableByCoproduct f a hinj hsurj).homEquiv g =
      (picardSectionCoproductMap f a).app (op T) ⟨g⟩ :=
  GrothendieckTopology.representableByOfInjectiveOfIsLocallySurjective_homEquiv
    (isSheaf_forget_relativePicardFppfSheaf f) _ hinj hsurj g

/-- On a single summand, the representing equivalence pulls back its prescribed section. -/
@[simp↓]
theorem relativePicardRepresentableByCoproduct_homEquiv_comp_ι
    (a : ι → (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S))))
    (hinj : ∀ T : Over S, Function.Injective ((picardSectionCoproductMap f a).app (op T)))
    (hsurj : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (picardSectionCoproductMap f a)) {T : Over S} (g : T ⟶ Over.mk (𝟙 S)) (i : ι) :
    (relativePicardRepresentableByCoproduct f a hinj hsurj).homEquiv (g ≫ sigmaConstOverι i) =
      (relativePicardFppfSheaf f).obj.map g.op (a i) := by
  rw [relativePicardRepresentableByCoproduct_homEquiv, picardSectionCoproductMap_app_comp_ι]

/-- The inclusion of a summand represents its prescribed section. -/
@[simp↓]
theorem relativePicardRepresentableByCoproduct_homEquiv_ι
    (a : ι → (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S))))
    (hinj : ∀ T : Over S, Function.Injective ((picardSectionCoproductMap f a).app (op T)))
    (hsurj : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (picardSectionCoproductMap f a)) (i : ι) :
    (relativePicardRepresentableByCoproduct f a hinj hsurj).homEquiv (sigmaConstOverι i) = a i := by
  rw [relativePicardRepresentableByCoproduct_homEquiv, picardSectionCoproductMap_app_ι]

/-- If the chosen sections remain distinct in the relative Picard sheaf on
every field-valued test point, the coproduct map is injective on every test scheme. -/
theorem picardSectionCoproductMap_app_injective
    (a : ι → (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S))))
    (h : ∀ (K : Type u) [Field K] (g : Spec (.of K) ⟶ S),
      Function.Injective (fun i : ι ↦ (relativePicardFppfSheaf f).obj.map
        (Over.mkIdTerminal.from (Over.mk g)).op (a i)))
    (T : Over S) :
    Function.Injective ((picardSectionCoproductMap f a).app (op T)) := by
  rintro ⟨b⟩ ⟨c⟩ hbc
  congr 1
  apply sigmaConstOver_hom_ext
  intro x
  let k := T.left.fromSpecResidueField x
  let A := Over.mk (k ≫ T.hom)
  let : ConnectedSpace A.left :=
    inferInstanceAs (ConnectedSpace (Spec (.of (T.left.residueField x))))
  let s : A ⟶ T := Over.homMk k rfl
  obtain ⟨i, hi⟩ := exists_eq_comp_sigmaConstOverι_of_connectedSpace (s ≫ b)
  obtain ⟨j, hj⟩ := exists_eq_comp_sigmaConstOverι_of_connectedSpace (s ≫ c)
  have hnat (d : T ⟶ sigmaConstOver ι) :
      (relativePicardFppfSheaf f).obj.map s.op
          ((picardSectionCoproductMap f a).app (op T) ⟨d⟩) =
        (picardSectionCoproductMap f a).app (op A) ⟨s ≫ d⟩ :=
    (NatTrans.naturality_apply (picardSectionCoproductMap f a) s.op ⟨d⟩).symm
  have eqclasses := (hnat b).symm.trans ((congrArg
    (fun z ↦ (relativePicardFppfSheaf f).obj.map s.op z) hbc).trans (hnat c))
  let image (z : A ⟶ sigmaConstOver ι) := (picardSectionCoproductMap f a).app (op A) ⟨z⟩
  have hfields := (congrArg image hi).symm.trans (eqclasses.trans (congrArg image hj))
  have e (i : ι) := picardSectionCoproductMap_app_comp_ι f a (Over.mkIdTerminal.from A) i
  have hij := h (T.left.residueField x) (k ≫ T.hom) ((e i).symm.trans (hfields.trans (e j)))
  subst j
  let p := IsLocalRing.closedPoint (T.left.residueField x)
  have hpoint (d : T ⟶ sigmaConstOver ι)
      (hd : s ≫ d = Over.mkIdTerminal.from A ≫ sigmaConstOverι i) :
      d.left x ∈ Set.range (sigmaConstOverι (S := S) i).left := by
    refine ⟨(k ≫ T.hom) p, ?_⟩
    have hp := congrArg (fun z : A ⟶ sigmaConstOver ι ↦ z.left p) hd.symm
    have hs : s.left = k := rfl
    have hA : A.hom = k ≫ T.hom := rfl
    calc
      _ = ((k ≫ T.hom) ≫ (sigmaConstOverι (S := S) i).left) p :=
        (Scheme.Hom.comp_apply _ _ _).symm
      _ = (k ≫ d.left) p := by
        simpa only [Over.comp_left, Over.mkIdTerminal_from_left, hs, hA] using hp
      _ = d.left x := (Scheme.Hom.comp_apply k d.left p).trans
        (congrArg d.left (T.left.fromSpecResidueField_apply x p))
  exact ⟨i, hpoint b hi, hpoint c hj⟩

end

end TauCeti.AlgebraicGeometry
