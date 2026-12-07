/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Comma
public import TauCeti.CategoryTheory.Idempotents.FunctorExtension
public import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.ObjectProperty.Presented
public import TauCeti.CategoryTheory.Preadditive.Mat
public import TauCeti.CategoryTheory.Preadditive.ModCat.FiniteFree
public import TauCeti.CategoryTheory.Preadditive.Projective.FiniteProducts
import TauCeti.CategoryTheory.Idempotents.Karoubi

/-!
# Finitely generated projectives over a preadditive category

The finitely generated projective modules over a preadditive category `C` are precisely the
retracts of finite sums of representables. The extension of Yoneda to the matrix category
`Mat_ C` sends a finite family to the biproduct of its representables. Passing to the Karoubi
envelope yields an equivalence with the category of finitely generated projective modules.
For an idempotent-complete `C` with finite biproducts, Yoneda already gives the equivalence.
If `C` has hom universe `v`, the ambient category is `ModCat.{v} C`, with the value
universe of Yoneda. A morphism between finitely generated projectives is a presentation, and
`ModCat.presentationCokernel` takes it, functorially, to its finitely presented cokernel; every
map of these cokernels comes from a morphism of presentations. The module map of cokernels
induced by a morphism of presentations is `ModCat.presentationCokernelMap`.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161, §1, pp. 10–12
  (idempotent and additive completions) and §3, pp. 17–18 (finite generation, finite free
  functors and the Yoneda description of the finitely generated projectives).
-/

public section

open CategoryTheory CategoryTheory.Idempotents Limits Opposite

noncomputable section

universe v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable (C) in
/-- The object property of finitely generated projectives in `ModCat.{v} C`, where `v` is
the hom universe of `C` and hence the value universe of Yoneda. -/
def proj : ObjectProperty (ModCat.{v} C) :=
  fun F ↦ Projective F ∧ IsFinitelyGeneratedFunctor F.obj

/-- Membership in `ModCat.proj C` means projectivity and finite generation. -/
@[simp]
theorem proj_iff {F : ModCat.{v} C} :
    proj C F ↔ Projective F ∧ IsFinitelyGeneratedFunctor F.obj :=
  Iff.rfl

/-- The underlying module of a finitely generated projective is projective in
the ambient category `ModCat.{v} C`. -/
instance (P : (proj C).FullSubcategory) : Projective P.obj :=
  (proj_iff.1 P.property).1

/-- The underlying functor of a finitely generated projective module is finitely generated. -/
theorem isFinitelyGeneratedFunctor_of_proj (P : (proj C).FullSubcategory) :
    IsFinitelyGeneratedFunctor P.obj.obj :=
  (proj_iff.1 P.property).2

private abbrev inclusion (C : Type u) [Category.{v} C] [Preadditive C] :=
  (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι

local instance : HasFiniteBiproducts (Cᵒᵖ ⥤ AddCommGrpCat.{v}) :=
  HasFiniteBiproducts.of_hasFiniteProducts

end TauCeti.ModCat

namespace CategoryTheory.Mat_

open TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The matrix extension of Yoneda has underlying functor the coproduct of the
representables indexed by the finite family. -/
def liftToBiproductsYonedaObjIsoCoproduct (X : Mat_ C) :
    ((TauCeti.ModCat.yoneda C).liftToBiproducts.obj X).obj ≅
      ∐ fun i ↦ preadditiveYoneda.obj (X.X i) :=
  (inclusion C).mapIso ((TauCeti.ModCat.yoneda C).liftToBiproductsObjIso X) ≪≫
    (inclusion C).mapBiproduct _ ≪≫ biproduct.isoCoproduct _

/-- The Yoneda coproduct comparison sends each transported biproduct inclusion to the
corresponding coproduct injection. -/
@[reassoc (attr := simp)]
theorem ι_hom_liftToBiproductsObjIso_inv_hom_liftToBiproductsYonedaObjIsoCoproduct_hom
    (X : Mat_ C) (i : X.ι) :
    (biproduct.ι (fun j ↦ (TauCeti.ModCat.yoneda C).obj (X.X j)) i).hom ≫
      ((TauCeti.ModCat.yoneda C).liftToBiproductsObjIso X).inv.hom ≫
        X.liftToBiproductsYonedaObjIsoCoproduct.hom =
        Sigma.ι (fun j ↦ preadditiveYoneda.obj (X.X j)) i := by
  let F := fun j ↦ (TauCeti.ModCat.yoneda C).obj (X.X j)
  rw [← ObjectProperty.ι_map (f := biproduct.ι F i),
    ← ObjectProperty.ι_map (f := ((TauCeti.ModCat.yoneda C).liftToBiproductsObjIso X).inv),
    ← Functor.map_comp_assoc]
  simp only [liftToBiproductsYonedaObjIsoCoproduct, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc]
  have hi : (inclusion C).map (biproduct.ι F i) ≫ ((inclusion C).mapBiproduct F).hom =
      biproduct.ι ((inclusion C).obj ∘ F) i := by
    rw [← Iso.eq_comp_inv, Functor.mapBiproduct_inv, biproduct.ι_desc]
  rw [hi, biproduct.isoCoproduct_hom, biproduct.ι_desc]
  -- The underlying functors of the additive Yoneda objects are the representables.
  rfl

end CategoryTheory.Mat_

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable (C) in
/-- The finite free modules are the essential image of the matrix extension of Yoneda. -/
theorem isFiniteFree_eq_essImage_liftToBiproducts :
    isFiniteFree C = (yoneda C).liftToBiproducts.essImage := by
  ext F
  constructor
  · intro h
    obtain ⟨n, Y, ⟨e⟩⟩ := isFiniteFree_iff_exists_iso_biproduct.mp h
    let X : Mat_ C := ⟨Fin n, Y⟩
    exact ⟨X, ⟨(yoneda C).liftToBiproductsObjIso X ≪≫ e.symm⟩⟩
  · rintro ⟨X, ⟨e⟩⟩
    obtain ⟨n, ⟨i⟩⟩ := Finite.exists_equiv_fin X.ι
    exact isFiniteFree_iff_exists_iso_biproduct.mpr ⟨n, X.X ∘ i.symm,
      ⟨e.symm ≪≫ (yoneda C).liftToBiproductsObjIso X ≪≫
        (biproduct.reindex i.symm ((yoneda C).obj ∘ X.X)).symm⟩⟩

/-- A module is finitely generated exactly when it is a quotient of a finite free module. -/
theorem isFinitelyGeneratedFunctor_iff_exists_epi_finiteFree {F : ModCat.{v} C} :
    IsFinitelyGeneratedFunctor F.obj ↔
      ∃ (P : ModCat.{v} C) (_ : isFiniteFree C P) (p : P ⟶ F), Epi p := by
  rw [isFinitelyGeneratedFunctor_def]
  constructor
  · rintro ⟨n, Y, p, hp⟩
    let X : Mat_ C := ⟨Fin n, Y⟩
    let q : (yoneda C).liftToBiproducts.obj X ⟶ F :=
      ObjectProperty.homMk (X.liftToBiproductsYonedaObjIsoCoproduct.hom ≫ p)
    rw [isFiniteFree_eq_essImage_liftToBiproducts]
    exact ⟨_, (yoneda C).liftToBiproducts.obj_mem_essImage X, q,
      (inclusion C).epi_of_epi_map (epi_comp _ _)⟩
  · rintro ⟨P, hP, p, hp⟩
    rw [isFiniteFree_eq_essImage_liftToBiproducts] at hP
    obtain ⟨X, ⟨e⟩⟩ := hP
    obtain ⟨n, ⟨i⟩⟩ := Finite.exists_equiv_fin X.ι
    let s := Sigma.reindex i.symm (fun j ↦ preadditiveYoneda.obj (X.X j))
    have : Epi ((inclusion C).map (e.hom ≫ p)) := (inclusion C).map_epi _
    exact ⟨n, X.X ∘ i.symm, s.hom ≫ X.liftToBiproductsYonedaObjIsoCoproduct.inv ≫
      (inclusion C).map (e.hom ≫ p), epi_comp _ _⟩

/-- Maps out of a finitely generated module form a type small in the value universe. -/
theorem small_hom_of_isFinitelyGeneratedFunctor {P : ModCat.{v} C}
    (hP : IsFinitelyGeneratedFunctor P.obj) (M : ModCat.{v} C) : Small.{v} (P ⟶ M) := by
  obtain ⟨F, hF, r, hr⟩ := isFinitelyGeneratedFunctor_iff_exists_epi_finiteFree.mp hP
  obtain ⟨n, X, ⟨e⟩⟩ := isFiniteFree_def.mp hF
  let p := e.inv ≫ r
  have : Epi p := inferInstance
  refine small_of_injective (f := fun f : P ⟶ M ↦
    fun i : Fin n ↦ yonedaHomEquiv (Sigma.ι ((yoneda C).obj ∘ X) i ≫ p ≫ f)) ?_
  intro f g h
  apply (cancel_epi p).mp
  apply Sigma.hom_ext
  intro i
  exact yonedaHomEquiv.injective (congrFun h i)

/-- The maps out of a finitely generated projective fit in the module-value universe. -/
instance (P : (proj C).FullSubcategory) (M : ModCat.{v} C) : Small.{v} (P.obj ⟶ M) :=
  small_hom_of_isFinitelyGeneratedFunctor (isFinitelyGeneratedFunctor_of_proj P) M

/-- A finitely generated projective module is precisely a retract of a finite free module.
The finite family may be empty. -/
theorem proj_iff_exists_retract_finiteFree {F : ModCat.{v} C} :
    proj C F ↔ ∃ (P : ModCat.{v} C) (_ : isFiniteFree C P), Nonempty (Retract F P) := by
  constructor
  · intro h
    obtain ⟨hP, hF⟩ := proj_iff.1 h
    obtain ⟨P, h, p, hp⟩ := isFinitelyGeneratedFunctor_iff_exists_epi_finiteFree.1 hF
    obtain ⟨i, hi⟩ := Projective.factors (𝟙 F) p
    exact ⟨P, h, ⟨⟨i, p, hi⟩⟩⟩
  · rintro ⟨P, hP, ⟨r⟩⟩
    let : Projective P := projective_of_isFiniteFree hP
    exact proj_iff.2 ⟨r.projective,
      isFinitelyGeneratedFunctor_iff_exists_epi_finiteFree.2 ⟨P, hP, r.r, inferInstance⟩⟩

/-- A projective module is finitely generated exactly when its underlying functor is
finitely presented. -/
theorem proj_iff_projective_and_isFinitelyPresentedFunctor {F : ModCat.{v} C} :
    proj C F ↔ Projective F ∧ IsFinitelyPresentedFunctor F.obj := by
  refine ⟨fun h ↦ ⟨(proj_iff.1 h).1, ?_⟩, fun h ↦
    proj_iff.2 ⟨h.1, h.2.isFinitelyGeneratedFunctor⟩⟩
  obtain ⟨P, hP, ⟨r⟩⟩ := proj_iff_exists_retract_finiteFree.1 h
  exact ((isFinitelyPresentedFunctor C).inverseImage (inclusion C)).prop_of_retract r
    (isFinitelyPresentedFunctor_of_isFiniteFree hP)

variable (C) in
/-- The finitely generated projectives among the finitely presented functors. -/
def projInMod : ObjectProperty (isFinitelyPresentedFunctor C).FullSubcategory :=
  (proj C).inverseImage (ofFinitelyPresented C)

variable (C) in
/-- A finitely presented functor is in `projInMod C` exactly when its associated module is
projective. -/
@[simp]
theorem projInMod_iff (X : (isFinitelyPresentedFunctor C).FullSubcategory) :
    projInMod C X ↔ Projective ((ofFinitelyPresented C).obj X) := by
  rw [projInMod, ObjectProperty.prop_inverseImage_iff,
    proj_iff_projective_and_isFinitelyPresentedFunctor, ObjectProperty.ιOfLE_obj_obj]
  exact and_iff_left X.property

/-- A finite free module is finitely generated and projective. -/
theorem proj_of_isFiniteFree {F : ModCat.{v} C} (hF : isFiniteFree C F) : proj C F :=
  proj_iff_projective_and_isFinitelyPresentedFunctor.2
    ⟨projective_of_isFiniteFree hF, isFinitelyPresentedFunctor_of_isFiniteFree hF⟩

private theorem proj_liftToBiproducts_yoneda_obj (X : Mat_ C) :
    proj C ((yoneda C).liftToBiproducts.obj X) := by
  apply proj_of_isFiniteFree
  rw [isFiniteFree_eq_essImage_liftToBiproducts]
  exact (yoneda C).liftToBiproducts.obj_mem_essImage X

/-- A module has a finite presentation exactly when it is a cokernel of a morphism between
finitely generated projective modules. -/
theorem isFinitelyPresentedFunctor_iff_presented_proj (F : ModCat.{v} C) :
    IsFinitelyPresentedFunctor F.obj ↔ (proj C).presented F := by
  constructor
  · intro hF
    obtain ⟨U, V, hU, hV, d, p, hp, ⟨hc⟩⟩ :=
      isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation.mp hF
    have hproj {W : ModCat.{v} C} (hW : isFiniteFree C W) : proj C W :=
      proj_iff_exists_retract_finiteFree.2 ⟨W, hW, ⟨Retract.refl W⟩⟩
    exact .of_isColimit d (CokernelCofork.ofπ p hp) hc ⟨hproj hU, hproj hV⟩
  · rintro ⟨d, c, hc, h₁, h₀⟩
    exact isFinitelyPresentedFunctor_of_isColimit_cokernelCofork hc
      (proj_iff_projective_and_isFinitelyPresentedFunctor.1 h₁).2.isFinitelyGeneratedFunctor
      (proj_iff_projective_and_isFinitelyPresentedFunctor.1 h₀).2

variable (C) in
/-- The cokernel of a presentation by finitely generated projectives, as a finitely presented
module, functorially in the presentation. -/
@[expose, simps! obj_obj map_hom]
def presentationCokernel :
    Arrow (proj C).FullSubcategory ⥤ (isFinitelyPresentedFunctor C).FullSubcategory :=
  ObjectProperty.lift _
    ((proj C).ι.mapArrow ⋙ coker (ModCat.{v} C) ⋙ (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι)
    fun f ↦ isFinitelyPresentedFunctor_of_isColimit_cokernelCofork (colimit.isColimit _)
      (isFinitelyGeneratedFunctor_of_proj f.left)
      (proj_iff_projective_and_isFinitelyPresentedFunctor.1 f.right.property).2

instance : (presentationCokernel C).Additive where
  map_add {f g a b} := by
    let K := (proj C).ι.mapArrow ⋙ coker (ModCat.{v} C)
    have h : K.map (a + b) = K.map a + K.map b := by
      refine coequalizer.hom_ext ?_
      simp only [K, Functor.comp_map, coker_map, Functor.mapArrow_map, cokernel.π_desc,
        Preadditive.comp_add, Arrow.homMk_right, Arrow.Hom.add_right]
      -- The sum of two morphisms of a full subcategory has the sum of their underlying maps.
      exact Preadditive.add_comp _ _ _ _ _ _
    exact ObjectProperty.hom_ext _ (congrArg (fun φ ↦ φ.hom) h)

/-- Every map between cokernels of presentations by finitely generated projectives is induced
by a morphism of presentations. -/
instance : (presentationCokernel C).Full where
  map_surjective {f g} m := by
    -- The map lifts along the cokernel projection of the target from the projective target of
    -- the source presentation, and the lift restricts along the source presentation through the
    -- kernel of that projection.
    let m' : cokernel f.hom.hom ⟶ cokernel g.hom.hom := ObjectProperty.homMk m.hom
    let a₀ := Projective.factorThru (cokernel.π f.hom.hom ≫ m') (cokernel.π g.hom.hom)
    have h₀ : (f.hom.hom ≫ a₀) ≫ cokernel.π g.hom.hom = 0 := by
      simp [a₀]
    let a₁ := (ShortComplex.exact_cokernel g.hom.hom).liftFromProjective _ h₀
    have h₁ : a₁ ≫ g.hom.hom = f.hom.hom ≫ a₀ :=
      (ShortComplex.exact_cokernel g.hom.hom).liftFromProjective_comp _ h₀
    refine ⟨Arrow.homMk (ObjectProperty.homMk a₁) (ObjectProperty.homMk a₀)
      (ObjectProperty.hom_ext _ h₁), ObjectProperty.hom_ext _ ?_⟩
    -- `m'` repackages `m.hom` as a morphism of modules, with the same underlying map.
    have hm : m'.hom = m.hom := ObjectProperty.homMk_hom _
    rw [presentationCokernel_map_hom, ← hm]
    refine congrArg InducedCategory.Hom.hom (coequalizer.hom_ext ?_)
    simp [a₀, m']

section PresentationCokernelMap

variable {f g h : Arrow (proj C).FullSubcategory}

/-- The map of cokernels induced by a morphism `a : f ⟶ g` of presentations: the module map
underlying `(presentationCokernel C).map a`. -/
def presentationCokernelMap (a : f ⟶ g) : cokernel f.hom.hom ⟶ cokernel g.hom.hom :=
  (ofFinitelyPresented C).map ((presentationCokernel C).map a)

/-- The induced map of cokernels is the module map of `presentationCokernel`. -/
theorem ofFinitelyPresented_map_presentationCokernel_map (a : f ⟶ g) :
    (ofFinitelyPresented C).map ((presentationCokernel C).map a) = presentationCokernelMap a :=
  (rfl)

/-- The induced map of cokernels is induced by the target component. -/
@[reassoc (attr := simp)]
theorem π_presentationCokernelMap (a : f ⟶ g) :
    cokernel.π f.hom.hom ≫ presentationCokernelMap a = a.right.hom ≫ cokernel.π g.hom.hom :=
  cokernel.π_desc _ _ _

/-- The identity of a presentation induces the identity of its cokernel. -/
@[simp]
theorem presentationCokernelMap_id (f : Arrow (proj C).FullSubcategory) :
    presentationCokernelMap (𝟙 f) = 𝟙 _ :=
  ((ofFinitelyPresented C).congr_map ((presentationCokernel C).map_id f)).trans
    ((ofFinitelyPresented C).map_id _)

/-- The induced map of cokernels preserves composition. -/
@[simp]
theorem presentationCokernelMap_comp (a : f ⟶ g) (b : g ⟶ h) :
    presentationCokernelMap (a ≫ b) = presentationCokernelMap a ≫ presentationCokernelMap b :=
  ((ofFinitelyPresented C).congr_map ((presentationCokernel C).map_comp a b)).trans
    ((ofFinitelyPresented C).map_comp _ _)

/-- The induced map of cokernels is additive in the morphism of presentations. -/
@[simp]
theorem presentationCokernelMap_add (a b : f ⟶ g) :
    presentationCokernelMap (a + b) = presentationCokernelMap a + presentationCokernelMap b :=
  ((ofFinitelyPresented C).congr_map ((presentationCokernel C).map_add)).trans
    ((ofFinitelyPresented C).map_add)

/-- The zero morphism of presentations induces the zero map of cokernels. -/
@[simp]
theorem presentationCokernelMap_zero : presentationCokernelMap (0 : f ⟶ g) = 0 :=
  ((ofFinitelyPresented C).congr_map ((presentationCokernel C).map_zero f g)).trans
    ((ofFinitelyPresented C).map_zero _ _)

end PresentationCokernelMap

/-- Finitely generated projectives are closed under retracts. -/
instance : (proj C).IsStableUnderRetracts where
  of_retract r h := by
    obtain ⟨P, hP, ⟨s⟩⟩ := proj_iff_exists_retract_finiteFree.1 h
    exact proj_iff_exists_retract_finiteFree.2 ⟨P, hP, ⟨r.trans s⟩⟩

/-- Finitely generated projectives are closed under finite products. In `Mod C` these are
also finite coproducts. -/
instance : (proj C).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    let P := (isFinitelyPresentedFunctor C).inverseImage (inclusion C)
    refine ⟨fun X ⟨hX⟩ ↦ proj_iff_projective_and_isFinitelyPresentedFunctor.2 ⟨?_, ?_⟩⟩
    · exact (hX.ofLE fun _ h ↦ (proj_iff.1 h).1 : (isProjective _).LimitOfShape _ X).prop
    · exact (hX.ofLE fun _ h ↦
        (proj_iff_projective_and_isFinitelyPresentedFunctor.1 h).2 : P.LimitOfShape _ X).prop

open scoped ZeroObject in
/-- The zero finitely presented functor is a finitely generated projective. -/
instance : (projInMod C).ContainsZero := by
  let : HasZeroObject (isFinitelyPresentedFunctor C).FullSubcategory :=
    hasZeroObject_of_hasTerminal_object
  exact ⟨0, isZero_zero _, (projInMod_iff C 0).2
    ((ofFinitelyPresented C).map_isZero (isZero_zero _)).projective⟩

/-- Retracts of finitely generated projectives among finitely presented functors. -/
instance : (projInMod C).IsStableUnderRetracts :=
  inferInstanceAs (((proj C).inverseImage (ofFinitelyPresented C)).IsStableUnderRetracts)

/-- Binary products of finitely generated projectives among finitely presented functors. -/
instance : (projInMod C).IsClosedUnderBinaryProducts := by
  have : PreservesLimitsOfShape (Discrete WalkingPair) (ofFinitelyPresented C ⋙ inclusion C) :=
    inferInstanceAs (PreservesLimitsOfShape (Discrete WalkingPair) (isFinitelyPresentedFunctor C).ι)
  have : PreservesLimitsOfShape (Discrete WalkingPair) (ofFinitelyPresented C) :=
    preservesLimitsOfShape_of_reflects_of_preserves _ (inclusion C)
  unfold projInMod
  infer_instance

variable (C) in
/-- Yoneda with codomain the finitely generated projectives. -/
abbrev projYoneda : C ⥤ (proj C).FullSubcategory :=
  (proj C).lift (yoneda C) fun X ↦ proj_iff.2
    ⟨inferInstance, isFinitelyGeneratedFunctor_preadditiveYoneda_obj X⟩

private def matToProj (C : Type u) [Category.{v} C] [Preadditive C] :
    Mat_ C ⥤ (proj C).FullSubcategory :=
  (proj C).lift ((yoneda C).liftToBiproducts) proj_liftToBiproducts_yoneda_obj

private def matToProjFullyFaithful : (matToProj C).FullyFaithful :=
  let h := (Functor.FullyFaithful.ofFullyFaithful (yoneda C)).liftToBiproducts
  let : ((yoneda C).liftToBiproducts).Full := h.full
  let : ((yoneda C).liftToBiproducts).Faithful := h.faithful
  Functor.FullyFaithful.ofFullyFaithful
    ((proj C).lift ((yoneda C).liftToBiproducts) proj_liftToBiproducts_yoneda_obj)

variable (C) in
/-- The Karoubi envelope of the matrix category is equivalent to the category of finitely
generated projective modules. On objects embedded by `toKaroubi`, the forward functor recovers
the finite sum of representables up to `karoubiMatEquivProjRestrictIso` after inclusion into the
ambient module category. -/
def karoubiMatEquivProj : Karoubi (Mat_ C) ≌ (proj C).FullSubcategory := by
  let G := (functorExtension (Mat_ C) (proj C).FullSubcategory).obj (matToProj C)
  let hG : G.FullyFaithful := (matToProjFullyFaithful (C := C)).functorExtension
  let : G.Full := hG.full
  let : G.Faithful := hG.faithful
  let : G.EssSurj := ⟨fun P ↦ by
    rw [(matToProjFullyFaithful (C := C)).essImage_functorExtension]
    obtain ⟨Q, hQ, ⟨r⟩⟩ := proj_iff_exists_retract_finiteFree.1 P.property
    rw [isFiniteFree_eq_essImage_liftToBiproducts] at hQ
    obtain ⟨X, ⟨e⟩⟩ := hQ
    let r' := r.trans e.symm.retract
    refine ⟨(matToProj C).obj X, (matToProj C).obj_mem_essImage X, ⟨?_⟩⟩
    exact ⟨ObjectProperty.homMk r'.i, ObjectProperty.homMk r'.r,
      ObjectProperty.hom_ext _ r'.retract⟩⟩
  let : G.IsEquivalence := {}
  exact G.asEquivalence

variable (C) in
/-- Restricting the equivalence along `toKaroubi` and including into the ambient module
category gives a functor naturally isomorphic to the biproduct extension of Yoneda. -/
def karoubiMatEquivProjRestrictIso :
    (toKaroubi (Mat_ C) ⋙ (karoubiMatEquivProj C).functor) ⋙ (proj C).ι ≅
      (yoneda C).liftToBiproducts :=
  Functor.isoWhiskerRight ((matToProj C).toKaroubiCompFunctorExtensionIso) (proj C).ι ≪≫
    (proj C).liftCompιIso ((yoneda C).liftToBiproducts) proj_liftToBiproducts_yoneda_obj

variable (C) in
/-- Restricting the Karoubi equivalence to matrices gives the biproduct extension of
projective Yoneda, as a functor into finitely generated projectives. -/
def karoubiMatEquivProjLiftIso :
    toKaroubi (Mat_ C) ⋙ (karoubiMatEquivProj C).functor ≅
      (projYoneda C).liftToBiproducts :=
  let ι := (proj C).ι
  let e := (yoneda C).liftToBiproductsUnique ((projYoneda C).liftToBiproducts ⋙ ι)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((projYoneda C).embeddingLiftToBiproductsIso) ι ≪≫
      (proj C).liftCompιIso _ _)
  ((proj C).fullyFaithfulι.whiskeringRight _).preimageIso
    (karoubiMatEquivProjRestrictIso C ≪≫ e.symm)

variable (C) in
/-- The one-term families in the additive idempotent completion correspond to the representable
modules under the equivalence with the finitely generated projectives. -/
def embeddingCompKaroubiMatEquivProjIso :
    Mat_.embedding C ⋙ toKaroubi (Mat_ C) ⋙ (karoubiMatEquivProj C).functor ≅ projYoneda C :=
  ((proj C).fullyFaithfulι.whiskeringRight C).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (Mat_.embedding C) (karoubiMatEquivProjRestrictIso C) ≪≫
      (yoneda C).embeddingLiftToBiproductsIso)

/-- In the ambient module category, the comparison for a one-term family first identifies the
Karoubi extension with the biproduct lift and then projects to the representable. -/
@[simp]
theorem embeddingCompKaroubiMatEquivProjIso_hom_app_hom (X : C) :
    ((embeddingCompKaroubiMatEquivProjIso C).hom.app X).hom =
      (karoubiMatEquivProjRestrictIso C).hom.app ((Mat_.embedding C).obj X) ≫
        (yoneda C).embeddingLiftToBiproductsIso.hom.app X := by
  simp only [embeddingCompKaroubiMatEquivProjIso, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.whiskeringRight_preimage_app, ObjectProperty.homMk_hom,
    Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  exact Category.id_comp _

variable (C) in
/-- The category of finitely generated projective modules is equivalent to
`Karoubi (Mat_ C)`. -/
theorem nonempty_projEquivKaroubiMat :
    Nonempty ((proj C).FullSubcategory ≌ Karoubi (Mat_ C)) :=
  ⟨(karoubiMatEquivProj C).symm⟩

/-- When the source has finite biproducts and split idempotents, every finitely generated
projective module is representable. -/
instance [HasFiniteBiproducts C] [IsIdempotentComplete C] : (projYoneda C).IsEquivalence where
  essSurj := ⟨fun P ↦ by
    obtain ⟨Y, p, hp⟩ := (isFinitelyGeneratedFunctor_iff_exists_single _).1
      (isFinitelyGeneratedFunctor_of_proj P)
    let q : (yoneda C).obj Y ⟶ P.obj := ObjectProperty.homMk p
    let : Epi q := (inclusion C).epi_of_epi_map hp
    obtain ⟨i, hi⟩ := Projective.factors (𝟙 P.obj) q
    obtain ⟨X, ⟨e⟩⟩ := (yoneda C).essImage.prop_of_retract
      (Retract.mk i q hi) ((yoneda C).obj_mem_essImage Y)
    exact ⟨X, ⟨(proj C).fullyFaithfulι.preimageIso e⟩⟩⟩

end TauCeti.ModCat

namespace CategoryTheory.Idempotents.Karoubi

open TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The image of a formal summand is a retract of the matrix lift of its underlying object.
The maps are obtained from the Karoubi summand maps via the restriction isomorphism. -/
def matEquivProjRetract (P : Karoubi (Mat_ C)) :
    Retract ((karoubiMatEquivProj C).functor.obj P).obj
      ((TauCeti.ModCat.yoneda C).liftToBiproducts.obj P.X) :=
  (P.retract.map ((karoubiMatEquivProj C).functor ⋙ (proj C).ι)).trans
    ((karoubiMatEquivProjRestrictIso C).app P.X).retract

/-- The inclusion of the retract is the mapped Karoubi inclusion followed by the restriction
isomorphism. -/
theorem matEquivProjRetract_i (P : Karoubi (Mat_ C)) :
    (matEquivProjRetract P).i =
      ((karoubiMatEquivProj C).functor ⋙ (proj C).ι).map P.decompId_i ≫
        (karoubiMatEquivProjRestrictIso C).hom.app P.X := by
  simp only [matEquivProjRetract, Retract.trans_i, Retract.map_i, Iso.retract_i, Iso.app_hom,
    retract_i_eq_decompId_i]

/-- The projection of the retract is the inverse restriction isomorphism followed by the mapped
Karoubi projection. -/
theorem matEquivProjRetract_r (P : Karoubi (Mat_ C)) :
    (matEquivProjRetract P).r =
      (karoubiMatEquivProjRestrictIso C).inv.app P.X ≫
        ((karoubiMatEquivProj C).functor ⋙ (proj C).ι).map P.decompId_p := by
  simp only [matEquivProjRetract, Retract.trans_r, Retract.map_r, Iso.retract_r, Iso.app_inv,
    retract_r_eq_decompId_p]

/-- The other composite of the retract maps is the image of the matrix idempotent. -/
@[reassoc (attr := simp)]
theorem matEquivProjRetract_r_i (P : Karoubi (Mat_ C)) :
    (matEquivProjRetract P).r ≫ (matEquivProjRetract P).i =
      (TauCeti.ModCat.yoneda C).liftToBiproducts.map P.p := by
  rw [matEquivProjRetract_r, matEquivProjRetract_i]
  rw [Category.assoc, ← Functor.map_comp_assoc, ← P.decomp_p]
  have h := (karoubiMatEquivProjRestrictIso C).hom.naturality P.p
  simp only [Functor.comp_map] at h ⊢
  rw [h, Iso.inv_hom_id_app_assoc]

end CategoryTheory.Idempotents.Karoubi
