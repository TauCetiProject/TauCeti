/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf.Basic
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Constant
public import TauCeti.CategoryTheory.Sites.Representable.Basic
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Sites.Big.DisjointCover
import TauCeti.CategoryTheory.Limits.Types.Products

/-!
# Picard classes on a coproduct of schemes over the base

A family of relative Picard sheaf sections on schemes over a common base glues to a section
on their disjoint union. Copies of the base give the constant-family special case. Pullback to each
summand recovers its prescribed section. Families of line bundles are a special case. For copies
of the base, the classifying map is injective if the sections remain distinct at every field-valued
point, and represents the relative Picard sheaf when it is also locally surjective.

The gluing of sections is supplied by `Scheme.isLimitSectionsSigmaOver`.
The general site criterion `Presheaf.IsSheaf.representableByOfInjectiveOfIsLocallySurjective`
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
    ∃! s : (relativePicardFppfSheaf f).obj.obj (op (Scheme.sigmaOver Y)),
      ∀ i, (relativePicardFppfSheaf f).obj.map (Scheme.sigmaOverι Y i).op s = a i := by
  let F : Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) :=
    (sheafCompose (Scheme.fppfTopology.over S) (forget AddCommGrpCat.{u + 1})).obj
      (relativePicardFppfSheaf f)
  let h := Scheme.isLimitSectionsSigmaOver Y Scheme.zariskiTopology_le_fppfTopology F
  have hb := (Types.nonempty_isLimit_fan_iff_bijective _).mp ⟨h⟩
  obtain ⟨s, hs, hs'⟩ := (Function.bijective_iff_existsUnique _).mp hb a
  -- The fan projection at `i` for the sheaf obtained by `sheafCompose` with
  -- `forget AddCommGrpCat` is the underlying function of Picard restriction along
  -- `(Scheme.sigmaOverι Y i).op`. Thus `congrFun hs i` gives the restriction of `s`,
  -- and `funext ht` assembles the restrictions of `t` into the family equality required by `hs'`.
  exact ⟨s, fun i ↦ congrFun hs i, fun t ht ↦ hs' t (funext ht)⟩

/-- The section on a coproduct obtained by gluing the given summand sections. -/
def picardSectionSigmaOver
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i))) :
    (relativePicardFppfSheaf f).obj.obj (op (Scheme.sigmaOver Y)) :=
  (exists_picardSectionSigmaOver_section f Y a).exists.choose

/-- Restricting the glued section to a summand recovers its prescribed section. -/
@[simp]
theorem picardSectionSigmaOver_map_sigmaOverι
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i))) (i : ι) :
    (relativePicardFppfSheaf f).obj.map (Scheme.sigmaOverι Y i).op
      (picardSectionSigmaOver f Y a) = a i :=
  (exists_picardSectionSigmaOver_section f Y a).exists.choose_spec i

/-- A section with the given restrictions agrees with the glued section. -/
theorem picardSectionSigmaOver_unique
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i)))
    (s : (relativePicardFppfSheaf f).obj.obj (op (Scheme.sigmaOver Y)))
    (hs : ∀ i, (relativePicardFppfSheaf f).obj.map (Scheme.sigmaOverι Y i).op s = a i) :
    s = picardSectionSigmaOver f Y a :=
  (exists_picardSectionSigmaOver_section f Y a).unique hs
    (picardSectionSigmaOver_map_sigmaOverι f Y a)

/-- Glue a specified Picard sheaf class on each summand, with no requirement that it come
from a line bundle. -/
def picardSectionSigmaOverMap
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i))) :
    uliftYoneda.{u + 1}.obj (Scheme.sigmaOver Y) ⟶
      (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  uliftYonedaEquiv.symm (picardSectionSigmaOver f Y a)

/-- The classifying map pulls back the glued section along the given test morphism. -/
theorem picardSectionSigmaOverMap_app
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i)))
    {T : Over S} (g : T ⟶ Scheme.sigmaOver Y) :
    (picardSectionSigmaOverMap f Y a).app (op T) ⟨g⟩ =
      (relativePicardFppfSheaf f).obj.map g.op (picardSectionSigmaOver f Y a) := by
  rw [picardSectionSigmaOverMap, uliftYonedaEquiv_symm_apply_app]
  simp

/-- The inclusion of a summand classifies its prescribed Picard section. -/
@[simp]
theorem picardSectionSigmaOverMap_app_sigmaOverι
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i))) (i : ι) :
    (ConcreteCategory.hom ((picardSectionSigmaOverMap f Y a).app (op (Y i))) :
      TypeCat.Fun (ULift.{u + 1} (Y i ⟶ Scheme.sigmaOver Y))
        (ToType ((relativePicardFppfSheaf f).obj.obj (op (Y i)))))
      ⟨Scheme.sigmaOverι Y i⟩ = a i := by
  -- Return from the simp-normal coercion to the natural transformation application.
  change (picardSectionSigmaOverMap f Y a).app (op (Y i)) ⟨Scheme.sigmaOverι Y i⟩ = _
  rw [picardSectionSigmaOverMap_app, picardSectionSigmaOver_map_sigmaOverι]

/-- A map into a single summand pulls back that summand's chosen Picard class. -/
@[simp]
theorem picardSectionSigmaOverMap_app_comp_sigmaOverι
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i)))
    {T : Over S} (i : ι) (g : T ⟶ Y i) :
    (ConcreteCategory.hom ((picardSectionSigmaOverMap f Y a).app (op T)) :
      TypeCat.Fun (ULift.{u + 1} (T ⟶ Scheme.sigmaOver Y))
        (ToType ((relativePicardFppfSheaf f).obj.obj (op T)))) ⟨g ≫ Scheme.sigmaOverι Y i⟩ =
      (relativePicardFppfSheaf f).obj.map g.op (a i) := by
  -- The explicit source and target types are the simp-normal forms of the sheaf objects.
  change (picardSectionSigmaOverMap f Y a).app (op T) ⟨g ≫ Scheme.sigmaOverι Y i⟩ = _
  rw [picardSectionSigmaOverMap_app, op_comp, Functor.map_comp_apply,
    picardSectionSigmaOver_map_sigmaOverι]

/-- A map from the coproduct is determined by its prescribed Picard sections on the summands. -/
theorem picardSectionSigmaOverMap_unique
    (a : ∀ i, (relativePicardFppfSheaf f).obj.obj (op (Y i)))
    (φ : uliftYoneda.{u + 1}.obj (Scheme.sigmaOver Y) ⟶
      (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat)
    (hφ : ∀ i, φ.app (op (Y i)) ⟨Scheme.sigmaOverι Y i⟩ = a i) :
    φ = picardSectionSigmaOverMap f Y a := by
  apply uliftYonedaEquiv.injective
  rw [picardSectionSigmaOverMap, Equiv.apply_symm_apply]
  apply picardSectionSigmaOver_unique
  intro i
  have he := congrArg (fun ψ ↦ ψ.app (op (Y i)) ⟨Scheme.sigmaOverι Y i⟩)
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

/-- Pointwise injectivity and local surjectivity of the chosen coproduct map give a
representation of the relative Picard fppf sheaf. -/
def relativePicardRepresentableByCoproduct
    (a : ι → (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S))))
    (hinj : ∀ T : Over S, Function.Injective ((picardSectionCoproductMap f a).app (op T)))
    (hsurj : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (picardSectionCoproductMap f a)) :
    ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy
      (sigmaConstOver (S := S) ι) :=
  ((sheafCompose (Scheme.fppfTopology.over S) (forget AddCommGrpCat.{u + 1})).obj
    (relativePicardFppfSheaf f)).property
    |>.representableByOfInjectiveOfIsLocallySurjective
    (picardSectionCoproductMap f a) hinj hsurj

/-- The representing equivalence is evaluation of the chosen coproduct map. -/
theorem relativePicardRepresentableByCoproduct_homEquiv
    (a : ι → (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S))))
    (hinj : ∀ T : Over S, Function.Injective ((picardSectionCoproductMap f a).app (op T)))
    (hsurj : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (picardSectionCoproductMap f a)) {T : Over S} (g : T ⟶ sigmaConstOver (S := S) ι) :
    (relativePicardRepresentableByCoproduct f a hinj hsurj).homEquiv g =
      (picardSectionCoproductMap f a).app (op T) ⟨g⟩ :=
  Presheaf.IsSheaf.representableByOfInjectiveOfIsLocallySurjective_homEquiv
    ((sheafCompose (Scheme.fppfTopology.over S) (forget AddCommGrpCat.{u + 1})).obj
      (relativePicardFppfSheaf f)).property
    _ hinj hsurj g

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
