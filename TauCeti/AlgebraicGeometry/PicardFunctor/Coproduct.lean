/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf.Basic
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Constant
public import TauCeti.CategoryTheory.Sites.Over.Basic
public import Mathlib.AlgebraicGeometry.Sites.BigZariski

/-!
# Picard classes on a coproduct of copies of the base

A family of line bundles on the total space gives a section of the relative Picard sheaf on
the disjoint union of correspondingly indexed copies of the base. Pullback to each summand
recovers its prescribed class.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u v

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S)

variable {ι : Type v} [Small.{u} ι]

private theorem isSheaf_sigmaPresheaf_relativePicardFppfSheaf :
    Presieve.IsSheaf Scheme.zariskiTopology
      (Over.sigmaPresheaf ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat)) := by
  let P := (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat
  have hP : Presieve.IsSheaf (Scheme.fppfTopology.over S) P := by
    rw [← isSheaf_iff_isSheaf_of_type]
    exact Presheaf.isSheaf_comp_of_isSheaf (Scheme.fppfTopology.over S)
      (relativePicardFppfSheaf f).obj (forget AddCommGrpCat.{u + 1})
      (relativePicardFppfSheaf f).property
  exact Presieve.isSheaf_of_le _
    (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage)
    ((Over.isSheaf_over_iff_isSheaf_sigmaPresheaf _
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj S))).mp hP)

private theorem exists_picardClassCoproduct_section
    (a : ι → (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S)))) :
    ∃! s : (relativePicardFppfSheaf f).obj.obj (op (sigmaConstOver (S := S) ι)),
      ∀ i, (relativePicardFppfSheaf f).obj.map (sigmaConstOverι (S := S) i).op s = a i :=
  existsUnique_section_sigmaConstOver (isSheaf_sigmaPresheaf_relativePicardFppfSheaf f) a

/-- The map to the relative Picard sheaf which classifies the prescribed line bundle on
each summand of the coproduct. The projection of `S ×[_S] X` to `X` transports a line
bundle on `X` to each copy of the base. -/
def picardClassCoproductMap (L : ι → LineBundleClass X) :
    uliftYoneda.{u + 1}.obj (sigmaConstOver (S := S) ι) ⟶
      (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat := by
  let a (i : ι) := (relativePicardToFppfSheaf f).app (op (Over.mk (𝟙 S)))
    (relativePicardAddPresheafMk f _ (LineBundleClass.pullback (pullback.snd _ _) (L i)))
  exact uliftYonedaEquiv.symm (exists_picardClassCoproduct_section f a).exists.choose

/-- The map on a summand is the relative Picard class of the corresponding line bundle. -/
@[simp]
theorem picardClassCoproductMap_app_ι (L : ι → LineBundleClass X) (i : ι) :
    (ConcreteCategory.hom ((picardClassCoproductMap f L).app (op (Over.mk (𝟙 S)))) :
      TypeCat.Fun (ULift.{u + 1} (Over.mk (𝟙 S) ⟶ sigmaConstOver ι))
        (ToType ((relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S))))))
        ⟨sigmaConstOverι i⟩ =
      (relativePicardToFppfSheaf f).app (op (Over.mk (𝟙 S)))
        (relativePicardAddPresheafMk f _ (LineBundleClass.pullback (pullback.snd _ _) (L i))) := by
  rw [picardClassCoproductMap, uliftYonedaEquiv_symm_apply_app]
  exact (exists_picardClassCoproduct_section f _).exists.choose_spec i

/-- A map from the coproduct is determined by the Picard classes it assigns on the summands. -/
theorem picardClassCoproductMap_unique (L : ι → LineBundleClass X)
    (φ : uliftYoneda.{u + 1}.obj (sigmaConstOver (S := S) ι) ⟶
      (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat)
    (hφ : ∀ i, φ.app (op (Over.mk (𝟙 S))) ⟨sigmaConstOverι i⟩ =
      (relativePicardToFppfSheaf f).app (op (Over.mk (𝟙 S)))
        (relativePicardAddPresheafMk f _ (LineBundleClass.pullback (pullback.snd _ _) (L i)))) :
    φ = picardClassCoproductMap f L := by
  let a (i : ι) := (relativePicardToFppfSheaf f).app (op (Over.mk (𝟙 S)))
    (relativePicardAddPresheafMk f _ (LineBundleClass.pullback (pullback.snd _ _) (L i)))
  let h := exists_picardClassCoproduct_section f a
  apply uliftYonedaEquiv.injective
  rw [picardClassCoproductMap, Equiv.apply_symm_apply]
  refine h.unique ?_ h.exists.choose_spec
  intro i
  have he := congrArg (fun ψ ↦ ψ.app (op (Over.mk (𝟙 S))) ⟨sigmaConstOverι i⟩)
    (uliftYonedaEquiv.symm_apply_apply φ)
  exact he.trans (hφ i)

private theorem picardClassCoproductMap_app_comp {T U : Over S} (L : ι → LineBundleClass X)
    (g : U ⟶ T) (a : T ⟶ sigmaConstOver ι) :
    (picardClassCoproductMap f L).app (op U) ⟨g ≫ a⟩ =
      (relativePicardFppfSheaf f).obj.map g.op
        ((picardClassCoproductMap f L).app (op T) ⟨a⟩) := by
  let P := uliftYoneda.{u + 1}.obj (sigmaConstOver (S := S) ι)
  let x : P.obj (op T) := ⟨a⟩
  exact ConcreteCategory.congr_hom ((picardClassCoproductMap f L).naturality g.op) x

/-- After a map into one summand, the coproduct map gives the base change of that summand's
line-bundle class. -/
@[simp]
theorem picardClassCoproductMap_app_comp_ι {T : Over S} (L : ι → LineBundleClass X)
    (g : T ⟶ Over.mk (𝟙 S)) (i : ι) :
    (ConcreteCategory.hom ((picardClassCoproductMap f L).app (op T)) :
      TypeCat.Fun (ULift.{u + 1} (T ⟶ sigmaConstOver ι))
        (ToType ((relativePicardFppfSheaf f).obj.obj (op T)))) ⟨g ≫ sigmaConstOverι i⟩ =
      (relativePicardToFppfSheaf f).app (op T)
        (relativePicardAddPresheafMk f _ (LineBundleClass.pullback (pullback.snd _ _) (L i))) := by
  rw [picardClassCoproductMap_app_comp, picardClassCoproductMap_app_ι,
    ← NatTrans.naturality_apply, relativePicardAddPresheaf_map_mk, LineBundleClass.pullback_comp]
  have hπ : ((Over.pullback f).map g).left ≫ pullback.snd (𝟙 S) f =
      pullback.snd T.hom f := by
    exact Over.w ((Over.pullback f).map g)
  simp only [unop_op, Quiver.Hom.unop_op, Over.mk_hom, hπ]

/-- If the chosen line-bundle classes remain distinct in the relative Picard sheaf on
every field-valued test point, the coproduct map is injective on every test scheme. -/
theorem picardClassCoproductMap_app_injective (L : ι → LineBundleClass X)
    (h : ∀ (K : Type u) [Field K] (g : Spec (.of K) ⟶ S),
      Function.Injective (fun i : ι ↦ (relativePicardToFppfSheaf f).app (op (Over.mk g))
        (relativePicardAddPresheafMk f _ (LineBundleClass.pullback (pullback.snd _ _) (L i)))))
    (T : Over S) :
    Function.Injective ((picardClassCoproductMap f L).app (op T)) := by
  rintro ⟨a⟩ ⟨b⟩ hab
  congr 1
  apply sigmaConstOver_hom_ext
  intro x
  let k := T.left.fromSpecResidueField x
  let A := Over.mk (k ≫ T.hom)
  let : ConnectedSpace A.left :=
    inferInstanceAs (ConnectedSpace (Spec (.of (T.left.residueField x))))
  let s : A ⟶ T := Over.homMk k rfl
  obtain ⟨i, hi⟩ := exists_eq_comp_sigmaConstOverι_of_connectedSpace (s ≫ a)
  obtain ⟨j, hj⟩ := exists_eq_comp_sigmaConstOverι_of_connectedSpace (s ≫ b)
  have eqclasses := congrArg
    (fun z ↦ (relativePicardFppfSheaf f).obj.map s.op z) hab
  rw [← picardClassCoproductMap_app_comp, ← picardClassCoproductMap_app_comp] at eqclasses
  let image (z : A ⟶ sigmaConstOver ι) := (picardClassCoproductMap f L).app (op A) ⟨z⟩
  have hfields := (congrArg image hi).symm.trans (eqclasses.trans (congrArg image hj))
  have c (i : ι) := picardClassCoproductMap_app_comp_ι f L (Over.mkIdTerminal.from A) i
  have hij := h (T.left.residueField x) (k ≫ T.hom) ((c i).symm.trans (hfields.trans (c j)))
  subst j
  let p := IsLocalRing.closedPoint (T.left.residueField x)
  have hpoint (a : T ⟶ sigmaConstOver ι)
      (ha : s ≫ a = Over.mkIdTerminal.from A ≫ sigmaConstOverι i) :
      a.left x ∈ Set.range (sigmaConstOverι (S := S) i).left := by
    refine ⟨(k ≫ T.hom) p, ?_⟩
    have hp := congrArg (fun z : A ⟶ sigmaConstOver ι ↦ z.left p) ha.symm
    have hs : s.left = k := rfl
    have hA : A.hom = k ≫ T.hom := rfl
    calc
      _ = ((k ≫ T.hom) ≫ (sigmaConstOverι (S := S) i).left) p :=
        (Scheme.Hom.comp_apply _ _ _).symm
      _ = (k ≫ a.left) p := by
        simpa only [Over.comp_left, Over.mkIdTerminal_from_left, hs, hA] using hp
      _ = a.left x := (Scheme.Hom.comp_apply k a.left p).trans
        (congrArg a.left (T.left.fromSpecResidueField_apply x p))
  exact ⟨i, hpoint a hi, hpoint b hj⟩

end

end TauCeti.AlgebraicGeometry
