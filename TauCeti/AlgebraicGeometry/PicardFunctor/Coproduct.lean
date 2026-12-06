/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf
public import TauCeti.CategoryTheory.Sites.Over.Basic
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.Topology.Compactness.LocallyFinite
import TauCeti.AlgebraicGeometry.Limits.Coproduct
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

/-!
# Picard classes on a coproduct of copies of the base

A family of line bundles on the total space gives a section of the relative Picard sheaf on
the disjoint union of correspondingly indexed copies of the base. Pullback to each summand
recovers its prescribed class.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u v

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A coproduct of copies of the base regarded as a scheme over the base. -/
def picardClassCoproduct (ι : Type v) [Small.{u} ι] : Over S :=
  Over.mk (Sigma.desc (fun _ : ι ↦ 𝟙 S))

/-- The inclusion of one copy of the base into the coproduct. -/
def picardClassCoproductι {ι : Type v} [Small.{u} ι] (i : ι) :
    Over.mk (𝟙 S) ⟶ picardClassCoproduct (S := S) ι :=
  Over.homMk (Sigma.ι (fun _ : ι ↦ S) i) (Sigma.ι_comp_desc _ _)

variable {ι : Type v} [Small.{u} ι]

/-- Each copy of the base is an open subscheme of the coproduct. -/
instance (i : ι) : IsOpenImmersion (picardClassCoproductι (S := S) i).left :=
  inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : ι ↦ S) i))

/-- Each copy of the base is a closed subscheme of the coproduct. -/
instance (i : ι) : IsClosedImmersion (picardClassCoproductι (S := S) i).left :=
  inferInstanceAs (IsClosedImmersion (Sigma.ι (fun _ : ι ↦ S) i))

/-- The projection from the coproduct of copies of the base is flat. -/
instance : Flat (picardClassCoproduct (S := S) ι).hom :=
  inferInstanceAs (Flat (Sigma.desc (fun _ : ι ↦ 𝟙 S)))

/-- The projection from the coproduct of copies of the base is locally of finite presentation. -/
instance : LocallyOfFinitePresentation (picardClassCoproduct (S := S) ι).hom :=
  inferInstanceAs (LocallyOfFinitePresentation (Sigma.desc (fun _ : ι ↦ 𝟙 S)))

/-- Infinitely many copies of a nonempty base give a noncompact scheme. -/
theorem not_compactSpace_picardClassCoproduct [Infinite ι] [Nonempty S] :
    ¬CompactSpace (picardClassCoproduct (S := S) ι).left := by
  intro h
  let X : ι → Scheme.{u} := fun _ ↦ S
  let : CompactSpace (∐ X : Scheme) := h
  exact Set.infinite_univ ((locallyFinite_range_sigmaι X).finite_of_compact fun i ↦
    Set.range_nonempty (f := Sigma.ι X i))

private theorem eq_comp_picardClassCoproductι_of_range {T : Over S}
    (a : T ⟶ picardClassCoproduct ι) (i : ι)
    (h : Set.range a.left ⊆ Set.range (picardClassCoproductι (S := S) i).left) :
    a = Over.mkIdTerminal.from T ≫ picardClassCoproductι i := by
  let j := picardClassCoproductι (S := S) i
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : ι ↦ S) i))
  let l := IsOpenImmersion.lift j.left a.left h
  have hl : l ≫ j.left = a.left := IsOpenImmersion.lift_fac _ _ _
  have hlj : l = T.hom := by
    have hj : j.left ≫ (picardClassCoproduct (S := S) ι).hom = 𝟙 S := Over.w j
    rw [← Over.w a, ← hl, Category.assoc, hj]
    exact (Category.comp_id l).symm
  apply Over.OverMorphism.ext
  rw [← hl, hlj, Over.comp_left, Over.mkIdTerminal_from_left]

/-- Two maps into the coproduct agree if, at each point, their images lie in a common
summand. On the open where they land in one summand, both maps are the structure morphism. -/
theorem picardClassCoproduct_hom_ext {T : Over S} {a b : T ⟶ picardClassCoproduct ι}
    (h : ∀ x : T.left, ∃ i : ι,
      a.left x ∈ Set.range (picardClassCoproductι (S := S) i).left ∧
      b.left x ∈ Set.range (picardClassCoproductι (S := S) i).left) : a = b := by
  let j (i : ι) := (picardClassCoproductι (S := S) i).left
  have (i : ι) : IsOpenImmersion (j i) :=
    inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : ι ↦ S) i))
  let U (i : ι) := a.left ⁻¹ᵁ (j i).opensRange ⊓ b.left ⁻¹ᵁ (j i).opensRange
  have hc : IsOpenCover U := by
    refine .mk (top_unique fun x _ ↦ ?_)
    obtain ⟨i, ha, hb⟩ := h x
    exact Opens.mem_iSup.mpr ⟨i, ⟨ha, hb⟩⟩
  apply Over.OverMorphism.ext
  refine Scheme.Cover.hom_ext (T.left.openCoverOfIsOpenCover U hc) _ _ fun i ↦ ?_
  let t : Over S := Over.mk ((U i).ι ≫ T.hom)
  let g : t ⟶ T := Over.homMk (U i).ι rfl
  have ha : Set.range (g ≫ a).left ⊆ Set.range (j i) := by
    rintro _ ⟨x, rfl⟩
    exact x.property.1
  have hb : Set.range (g ≫ b).left ⊆ Set.range (j i) := by
    rintro _ ⟨x, rfl⟩
    exact x.property.2
  exact congrArg Over.Hom.left
    ((eq_comp_picardClassCoproductι_of_range _ _ ha).trans
      (eq_comp_picardClassCoproductι_of_range _ _ hb).symm)

private theorem exists_eq_comp_picardClassCoproductι_of_field {K : Type u} [Field K]
    {g : Spec (.of K) ⟶ S} (a : Over.mk g ⟶ picardClassCoproduct ι) :
    ∃ i : ι, a = Over.mkIdTerminal.from (Over.mk g) ≫ picardClassCoproductι i := by
  let D : ι → Scheme.{u} := fun _ ↦ S
  obtain ⟨i, y, hy⟩ := (sigmaOpenCover D).exists_eq (a.left (IsLocalRing.closedPoint K))
  refine ⟨i, eq_comp_picardClassCoproductι_of_range a i ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx : x = IsLocalRing.closedPoint K :=
    Subsingleton.elim (α := ↑(Spec (.of K))) _ _
  rw [hx]
  exact ⟨y, hy⟩

private theorem exists_picardClassCoproduct_section
    (a : ι → (relativePicardFppfSheaf f).obj.obj (op (Over.mk (𝟙 S)))) :
    ∃ s : (relativePicardFppfSheaf f).obj.obj (op (picardClassCoproduct (S := S) ι)),
      ∀ i, (relativePicardFppfSheaf f).obj.map (picardClassCoproductι (S := S) i).op s = a i := by
  let P := (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat
  let Q := picardClassCoproduct (S := S) ι
  let D : ι → Scheme.{u} := fun _ ↦ S
  let F := Over.sigmaPresheaf P
  have hP : Presieve.IsSheaf (Scheme.fppfTopology.over S) P := by
    rw [← isSheaf_iff_isSheaf_of_type]
    exact Presheaf.isSheaf_comp_of_isSheaf (Scheme.fppfTopology.over S)
      (relativePicardFppfSheaf f).obj (forget AddCommGrpCat.{u + 1})
      (relativePicardFppfSheaf f).property
  have hF : Presieve.IsSheaf Scheme.zariskiTopology F :=
    Presieve.isSheaf_of_le F
      (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage)
      ((Over.isSheaf_over_iff_isSheaf_sigmaPresheaf _
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj S))).mp hP)
  have : Small.{u + 1} ι := Small.mk' ((equivShrink.{u} ι).trans (Equiv.ulift.{u + 1}).symm)
  have : PreservesLimitsOfShape (Discrete ι) F :=
    preservesLimitsOfShape_discrete_of_isSheaf_zariskiTopology (F := F) hF
  let hlim := isLimitFanMkObjOfIsLimit F _ _ (Cofan.IsColimit.op (coproductIsCoproduct D))
  let points (i : ι) : PUnit.{u + 2} ⟶ F.obj (op S) :=
    TypeCat.ofHom fun _ ↦ ⟨𝟙 S, a i⟩
  generalize ht : Fan.IsLimit.lift hlim points PUnit.unit = t
  have hres (i : ι) : F.map (Sigma.ι D i).op t = ⟨𝟙 S, a i⟩ := by
    rw [← ht]
    exact ConcreteCategory.congr_hom (Fan.IsLimit.fac hlim points i) PUnit.unit
  obtain ⟨q, s⟩ := t
  have hq : q = Q.hom := by
    apply Sigma.hom_ext
    intro i
    have hi := congrArg (fun x : F.obj (op S) ↦ x.1) (hres i)
    -- The first projection of a restricted section is its structure map on the summand.
    change Sigma.ι D i ≫ q = 𝟙 S at hi
    -- The coproduct structure map restricts to the identity on this same summand.
    change Sigma.ι D i ≫ q = Sigma.ι D i ≫ Sigma.desc (fun _ : ι ↦ 𝟙 S)
    rw [Sigma.ι_comp_desc]
    exact hi
  subst q
  refine ⟨s, fun i ↦ ?_⟩
  have h := (Over.sigmaPresheaf_map_left_mk (P := P)
    (picardClassCoproductι (S := S) i) s).symm.trans (hres i)
  exact eq_of_heq (Sigma.mk.inj h).2

/-- The map to the relative Picard sheaf which classifies the prescribed line bundle on
each summand of the coproduct. The projection of `S ×[_S] X` to `X` transports a line
bundle on `X` to each copy of the base. -/
def picardClassCoproductMap (L : ι → LineBundleClass X) :
    uliftYoneda.{u + 1}.obj (picardClassCoproduct (S := S) ι) ⟶
      (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat := by
  let a (i : ι) := (relativePicardToFppfSheaf f).app (op (Over.mk (𝟙 S)))
    (relativePicardAddPresheafMk f _ (LineBundleClass.pullback (pullback.snd _ _) (L i)))
  exact uliftYonedaEquiv.symm (exists_picardClassCoproduct_section f a).choose

/-- The map on a summand is the relative Picard class of the corresponding line bundle. -/
theorem picardClassCoproductMap_app_ι (L : ι → LineBundleClass X) (i : ι) :
    (picardClassCoproductMap f L).app (op (Over.mk (𝟙 S))) ⟨picardClassCoproductι i⟩ =
      (relativePicardToFppfSheaf f).app (op (Over.mk (𝟙 S)))
        (relativePicardAddPresheafMk f _ (LineBundleClass.pullback (pullback.snd _ _) (L i))) := by
  rw [picardClassCoproductMap, uliftYonedaEquiv_symm_apply_app]
  exact (exists_picardClassCoproduct_section f _).choose_spec i

private theorem picardClassCoproductMap_app_comp {T U : Over S} (L : ι → LineBundleClass X)
    (g : U ⟶ T) (a : T ⟶ picardClassCoproduct ι) :
    (picardClassCoproductMap f L).app (op U) ⟨g ≫ a⟩ =
      (relativePicardFppfSheaf f).obj.map g.op
        ((picardClassCoproductMap f L).app (op T) ⟨a⟩) := by
  let P := uliftYoneda.{u + 1}.obj (picardClassCoproduct (S := S) ι)
  let x : P.obj (op T) := ⟨a⟩
  exact ConcreteCategory.congr_hom ((picardClassCoproductMap f L).naturality g.op) x

/-- After a map into one summand, the coproduct map gives the base change of that summand's
line-bundle class. -/
theorem picardClassCoproductMap_app_comp_ι {T : Over S} (L : ι → LineBundleClass X)
    (g : T ⟶ Over.mk (𝟙 S)) (i : ι) :
    (picardClassCoproductMap f L).app (op T) ⟨g ≫ picardClassCoproductι i⟩ =
      (relativePicardToFppfSheaf f).app (op T)
        (relativePicardAddPresheafMk f _ (LineBundleClass.pullback (pullback.snd _ _) (L i))) := by
  rw [picardClassCoproductMap_app_comp, picardClassCoproductMap_app_ι,
    ← NatTrans.naturality_apply, relativePicardAddPresheaf_map_mk, LineBundleClass.pullback_comp]
  congr 3
  simp [Over.pullback]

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
  apply picardClassCoproduct_hom_ext
  intro x
  let k := T.left.fromSpecResidueField x
  let A := Over.mk (k ≫ T.hom)
  let s : A ⟶ T := Over.homMk k rfl
  obtain ⟨i, hi⟩ := exists_eq_comp_picardClassCoproductι_of_field (s ≫ a)
  obtain ⟨j, hj⟩ := exists_eq_comp_picardClassCoproductι_of_field (s ≫ b)
  have eqclasses := congrArg
    (fun z ↦ (relativePicardFppfSheaf f).obj.map s.op z) hab
  rw [← picardClassCoproductMap_app_comp, ← picardClassCoproductMap_app_comp] at eqclasses
  let image (z : A ⟶ picardClassCoproduct ι) := (picardClassCoproductMap f L).app (op A) ⟨z⟩
  have hfields := (congrArg image hi).symm.trans (eqclasses.trans (congrArg image hj))
  have c (i : ι) := picardClassCoproductMap_app_comp_ι f L (Over.mkIdTerminal.from A) i
  have hij := h (T.left.residueField x) (k ≫ T.hom) ((c i).symm.trans (hfields.trans (c j)))
  subst j
  let p := IsLocalRing.closedPoint (T.left.residueField x)
  have hpoint (a : T ⟶ picardClassCoproduct ι)
      (ha : s ≫ a = Over.mkIdTerminal.from A ≫ picardClassCoproductι i) :
      a.left x ∈ Set.range (picardClassCoproductι (S := S) i).left := by
    refine ⟨(k ≫ T.hom) p, ?_⟩
    have hp := congrArg (fun z : A ⟶ picardClassCoproduct ι ↦ z.left p) ha.symm
    have hs : s.left = k := rfl
    have hA : A.hom = k ≫ T.hom := rfl
    calc
      _ = ((k ≫ T.hom) ≫ (picardClassCoproductι (S := S) i).left) p :=
        (Scheme.Hom.comp_apply _ _ _).symm
      _ = (k ≫ a.left) p := by
        simpa only [Over.comp_left, Over.mkIdTerminal_from_left, hs, hA] using hp
      _ = a.left x := (Scheme.Hom.comp_apply k a.left p).trans
        (congrArg a.left (T.left.fromSpecResidueField_apply x p))
  exact ⟨i, hpoint a hi, hpoint b hj⟩

end

end TauCeti.AlgebraicGeometry
