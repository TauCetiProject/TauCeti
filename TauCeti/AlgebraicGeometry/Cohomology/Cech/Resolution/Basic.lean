/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Restriction.Pushforward
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import TauCeti.Algebra.Homology.Single.Kernel
import TauCeti.AlgebraicGeometry.Modules.Restriction.Exactness
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor

/-!
# Čech complexes of module sheaves on a scheme

The sheaf-valued Čech complex of an open cover uses the pushforwards of the
module restricted to the finite intersections. The Čech augmentation is the
unit of restriction on each factor in degree zero.

Exactness on the members of a cover uses the split Čech augmentation
`quasiIso_cechAugmentation_of_hom`, from
[The Stacks Project, Tag 0G6S](https://stacks.math.columbia.edu/tag/0G6S).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

variable {ι : Type u} (U : ι → X.Opens)

/-- The sheaf-valued Čech complex of a family of opens, functorially in the module sheaf. -/
def cechSheafComplexFunctor : X.Modules ⥤ CochainComplex X.Modules ℕ :=
  X.restrictPushforwardPresheaf.flip ⋙ cechComplexFunctor U

/-- The sheaf-valued Čech complex uses the presheaf of restricted direct images. -/
theorem cechSheafComplexFunctor_obj (M : X.Modules) :
    (cechSheafComplexFunctor U).obj M =
      (cechComplexFunctor U).obj (X.restrictPushforwardPresheaf.flip.obj M) :=
  (rfl)

/-- Degree `n` of the sheaf-valued Čech complex is the product of the restricted direct
images on the intersections indexed by tuples of length `n + 1`. -/
def cechSheafComplexXIso (M : X.Modules) (n : ℕ) :
    ((cechSheafComplexFunctor U).obj M).X n ≅
      ∏ᶜ (fun a : Fin (n + 1) → ι ↦ (∏ᶜ (U ∘ a)).restrictPushforward.obj M) :=
  cechXIso U (X.restrictPushforwardPresheaf.flip.obj M) n ≪≫
    Limits.Pi.mapIso (fun a ↦ restrictPushforwardPresheafObjIso M (op (∏ᶜ (U ∘ a))))

/-- The projection from degree `n` of the sheaf-valued Čech complex to the coefficient
on the intersection indexed by `a`. -/
def cechSheafComplexπ (M : X.Modules) (n : ℕ) (a : Fin (n + 1) → ι) :
    ((cechSheafComplexFunctor U).obj M).X n ⟶
      (X.restrictPushforwardPresheaf.flip.obj M).obj (op (∏ᶜ fun j ↦ U (a j))) :=
  Pi.π (fun b : Fin (n + 1) → ι ↦
    (X.restrictPushforwardPresheaf.flip.obj M).obj (op (∏ᶜ fun j ↦ U (b j)))) a

/-- The degreewise product identification takes each projection to its chart restriction
followed by the chart coefficient identification. -/
@[reassoc (attr := simp)]
theorem cechSheafComplexXIso_hom_π (M : X.Modules) (n : ℕ) (a : Fin (n + 1) → ι) :
    (cechSheafComplexXIso U M n).hom ≫
        Pi.π (fun b ↦ (pushforward (∏ᶜ (U ∘ b)).ι).obj
          ((restrictFunctor (∏ᶜ (U ∘ b)).ι).obj M)) a =
      cechSheafComplexπ U M n a ≫
        (restrictPushforwardPresheafObjIso M (op (∏ᶜ (U ∘ a)))).hom := by
  -- Use the two constituent isomorphisms to apply the product projection rule.
  change ((cechXIso U (X.restrictPushforwardPresheaf.flip.obj M) n).hom ≫
    (Pi.mapIso fun a ↦ restrictPushforwardPresheafObjIso M (op (∏ᶜ (U ∘ a)))).hom) ≫
      Pi.π _ a = _
  rw [Category.assoc, Pi.mapIso_hom_π]
  exact cechXIso_hom_π_assoc U (X.restrictPushforwardPresheaf.flip.obj M) n a _

/-- Maps to a degree of the sheaf-valued Čech complex are determined by their projections. -/
@[ext]
theorem cechSheafComplex_hom_ext (M : X.Modules) (n : ℕ) {A : X.Modules}
    {f g : A ⟶ ((cechSheafComplexFunctor U).obj M).X n}
    (h : ∀ a : Fin (n + 1) → ι, f ≫ cechSheafComplexπ U M n a =
      g ≫ cechSheafComplexπ U M n a) : f = g :=
  Pi.hom_ext f g h

/-- A map of coefficient sheaves acts on each chart by its restricted direct image. -/
@[reassoc]
theorem cechSheafComplexFunctor_map_f_π {M N : X.Modules} (f : M ⟶ N)
    (n : ℕ) (a : Fin (n + 1) → ι) :
    ((cechSheafComplexFunctor U).map f).f n ≫ cechSheafComplexπ U N n a =
      cechSheafComplexπ U M n a ≫
        (X.restrictPushforwardPresheaf.flip.map f).app (op (∏ᶜ fun j ↦ U (a j))) :=
  cechComplexFunctor_map_f_π U _ (X.restrictPushforwardPresheaf.flip.map f) n a

/-- The differential on a chart is the alternating sum of the restrictions from its faces. -/
@[reassoc]
theorem cechSheafComplex_d_π (M : X.Modules) (n : ℕ) (a : Fin (n + 2) → ι) :
    ((cechSheafComplexFunctor U).obj M).d n (n + 1) ≫ cechSheafComplexπ U M (n + 1) a =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        (cechSheafComplexπ U M n (a ∘ j.succAbove) ≫
          (X.restrictPushforwardPresheaf.flip.obj M).map
            (Pi.lift fun k ↦ Pi.π (fun l ↦ U (a l)) (j.succAbove k)).op) :=
  cechComplexFunctor_obj_d_comp_π U (X.restrictPushforwardPresheaf.flip.obj M) n a

section CoefficientChange

variable {B : Type*} [Category B] [Preadditive B] [HasProducts.{u} B]
  (F : X.Modules ⥤ B) [F.Additive]

/-- Applying an additive functor to the sheaf-valued Čech complex maps to the Čech
complex of the presheaf of mapped chart coefficients. -/
def cechSheafComplexFunctorMap :
    cechSheafComplexFunctor U ⋙ F.mapHomologicalComplex (.up ℕ) ⟶
      X.restrictPushforwardPresheaf.flip ⋙
        (Functor.whiskeringRight X.Opensᵒᵖ X.Modules B).obj F ⋙ cechComplexFunctor U :=
  Functor.whiskerLeft X.restrictPushforwardPresheaf.flip (cechComplexFunctorMap U F)

/-- Projections of the sheaf-valued Čech coefficient comparison are the mapped projections. -/
@[reassoc]
theorem cechSheafComplexFunctorMap_app_f_π (M : X.Modules) (n : ℕ) (a : Fin (n + 1) → ι) :
    ((cechSheafComplexFunctorMap U F).app M).f n ≫
        Pi.π (fun b : Fin (n + 1) → ι ↦
          F.obj ((X.restrictPushforwardPresheaf.flip.obj M).obj
            (op (∏ᶜ fun j ↦ U (b j))))) a =
      F.map (cechSheafComplexπ U M n a) :=
  cechComplexFunctorMap_app_f_π U F (X.restrictPushforwardPresheaf.flip.obj M) n a

variable [∀ n : ℕ, PreservesLimitsOfShape (Discrete (Fin (n + 1) → ι)) F]

/-- The sheaf-valued comparison is invertible if the coefficient functor preserves the products. -/
theorem isIso_cechSheafComplexFunctorMap_app (M : X.Modules) :
    IsIso ((cechSheafComplexFunctorMap U F).app M) :=
  isIso_cechComplexFunctorMap_app U F (X.restrictPushforwardPresheaf.flip.obj M)

/-- Applying an additive functor that preserves the chart products to the sheaf-valued Čech
complex agrees with taking the Čech complex of the presheaf of mapped chart coefficients. -/
def cechSheafComplexFunctorMapIso :
    cechSheafComplexFunctor U ⋙ F.mapHomologicalComplex (.up ℕ) ≅
      X.restrictPushforwardPresheaf.flip ⋙
        (Functor.whiskeringRight X.Opensᵒᵖ X.Modules B).obj F ⋙ cechComplexFunctor U :=
  Functor.isoWhiskerLeft X.restrictPushforwardPresheaf.flip (cechComplexFunctorMapIso U F)

/-- The forward map of the sheaf coefficient isomorphism is the sheaf coefficient comparison. -/
@[simp]
theorem cechSheafComplexFunctorMapIso_hom :
    (cechSheafComplexFunctorMapIso U F).hom = cechSheafComplexFunctorMap U F := by
  rw [cechSheafComplexFunctorMapIso, Functor.isoWhiskerLeft_hom, cechComplexFunctorMapIso_hom]
  rfl

end CoefficientChange

/-- The Čech augmentation from the coefficient module concentrated in degree zero. -/
def cechSheafComplexAugmentation (M : X.Modules) :
    (CochainComplex.single₀ X.Modules).obj M ⟶ (cechSheafComplexFunctor U).obj M :=
  (CochainComplex.single₀ X.Modules).map
      ((restrictAdjunction (⊤ : X.Opens).ι).unit.app M ≫
        (restrictPushforwardPresheafObjIso M (op ⊤)).inv) ≫
    cechAugmentation U isTerminalTop (X.restrictPushforwardPresheaf.flip.obj M)

/-- In degree zero the projection of the augmentation onto a chart restricts the section
from the top open to that chart. -/
@[reassoc]
theorem cechSheafComplexAugmentation_f_zero_π (M : X.Modules) (a : Fin 1 → ι) :
    (cechSheafComplexAugmentation U M).f 0 ≫
        cechSheafComplexπ U M 0 a =
      (restrictAdjunction (⊤ : X.Opens).ι).unit.app M ≫
        (restrictPushforwardPresheafObjIso M (op ⊤)).inv ≫
        (X.restrictPushforwardPresheaf.flip.obj M).map
          (isTerminalTop.from (∏ᶜ fun j ↦ U (a j))).op := by
  let P := X.restrictPushforwardPresheaf.flip.obj M
  let η := (restrictAdjunction (⊤ : X.Opens).ι).unit.app M ≫
    (restrictPushforwardPresheafObjIso M (op ⊤)).inv
  -- The augmentation target is the Čech functor evaluated at the chart presheaf.
  change (((CochainComplex.single₀ X.Modules).map η ≫
    cechAugmentation U isTerminalTop P).f 0) ≫ _ = _
  simp only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero, cechSheafComplexπ]
  -- Reduce the degree-zero Čech object to the product of the chart objects.
  erw [Category.assoc, cechAugmentation_f_zero_comp_π U isTerminalTop P a]
  simp only [P, η, Category.assoc]

/-- The Čech augmentation commutes with morphisms of coefficient modules. -/
theorem cechSheafComplexAugmentation_naturality {M N : X.Modules} (f : M ⟶ N) :
    cechSheafComplexAugmentation U M ≫ (cechSheafComplexFunctor U).map f =
      (CochainComplex.single₀ X.Modules).map f ≫ cechSheafComplexAugmentation U N := by
  let F := CochainComplex.single₀ X.Modules
  let P := X.restrictPushforwardPresheaf.flip
  let e (K : X.Modules) := restrictPushforwardPresheafObjIso K (op ⊤)
  let η := (restrictAdjunction (⊤ : X.Opens).ι).unit
  have h : (e M).inv ≫ (P.map f).app (op ⊤) =
      (restrictFunctor (⊤ : X.Opens).ι ⋙ pushforward (⊤ : X.Opens).ι).map f ≫ (e N).inv := by
    apply (cancel_mono (e N).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [restrictPushforwardPresheafObjIso_naturality, Iso.inv_hom_id_assoc]
  have hη : (η.app M ≫ (e M).inv) ≫ (P.map f).app (op ⊤) =
      f ≫ η.app N ≫ (e N).inv := by
    rw [Category.assoc, h, ← Category.assoc _ _ (e N).inv, ← η.naturality f]
    simp only [Functor.id_map, Category.assoc]
  -- Evaluating the sheaf-valued complex uses the underlying Čech functor on presheaves.
  change (F.map (η.app M ≫ (e M).inv) ≫ cechAugmentation U isTerminalTop (P.obj M)) ≫
    (cechComplexFunctor U).map (P.map f) =
    F.map f ≫ F.map (η.app N ≫ (e N).inv) ≫ cechAugmentation U isTerminalTop (P.obj N)
  rw [Category.assoc, cechAugmentation_naturality, ← F.map_comp_assoc, hη, F.map_comp_assoc]

private abbrev sectionsAb (W : X.Opens) : X.Modules ⥤ AddCommGrpCat.{u} :=
  sectionsFunctor W ⋙ forget₂ _ AddCommGrpCat

private abbrev restrictedPresheaf (M : X.Modules) (W : X.Opens) :
    W.toScheme.Opensᵒᵖ ⥤ AddCommGrpCat.{u} :=
  ((toSheaf W.toScheme).obj (M.restrict W.ι)).obj

private def chartSectionsIso (M : X.Modules) (W : X.Opens) (V : X.Opensᵒᵖ) :
    (sectionsAb W).obj ((Scheme.Opens.restrictPushforward V.unop).obj M) ≅
      ((Opens.map W.ι.base).op ⋙ restrictedPresheaf M W).obj V :=
  M.presheaf.mapIso (eqToIso (V.unop.ι_image_preimage_comm W).symm).op

private theorem chartSectionsIso_naturality (M : X.Modules) (W : X.Opens)
    {V V' : X.Opensᵒᵖ} (f : V ⟶ V') :
    (sectionsAb W).map ((restrictPushforwardMap (leOfHom f.unop)).app M) ≫
        (chartSectionsIso M W V').hom =
      (chartSectionsIso M W V).hom ≫ ((Opens.map W.ι.base).op ⋙ restrictedPresheaf M W).map f := by
  have hle : W.ι ''ᵁ W.ι ⁻¹ᵁ V'.unop ≤ W.ι ''ᵁ W.ι ⁻¹ᵁ V.unop :=
    W.ι.image_mono (W.ι.preimage_mono (leOfHom f.unop))
  -- Evaluate in the original module presheaf on the two intersections.
  change ((restrictPushforwardMap (leOfHom f.unop)).app M).app W ≫
      (chartSectionsIso M W V').hom =
    (chartSectionsIso M W V).hom ≫ M.presheaf.map (homOfLE hle).op
  rw [restrictPushforwardMap_app_app]
  dsimp only [chartSectionsIso, Functor.mapIso_hom, Iso.op_hom]
  -- The category of open sets is thin, so both composites induce one restriction.
  erw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg M.presheaf.map (Subsingleton.elim _ _)

/-- On a test open, the sections of the restriction-pushforward presheaf are the sections
of the original module on intersections with the test open. -/
private def restrictPushforwardSectionsIso (M : X.Modules) (W : X.Opens) :
    X.restrictPushforwardPresheaf.flip.obj M ⋙ sectionsAb W ≅
      (Opens.map W.ι.base).op ⋙ restrictedPresheaf M W :=
  restrictPushforwardPresheafNatIso M (sectionsAb W) _
    (chartSectionsIso M W) (chartSectionsIso_naturality M W)

/-- The augmentation is a quasi-isomorphism on the sections over any open contained in
one member of the cover. -/
private theorem quasiIso_sectionsAb_map_cechSheafComplexAugmentation (M : X.Modules)
    {W : X.Opens} {j : ι} (hW : W ≤ U j) :
    QuasiIso (((sectionsAb W).mapHomologicalComplex (.up ℕ)).map
      (cechSheafComplexAugmentation U M)) := by
  let F := sectionsAb W
  let P := X.restrictPushforwardPresheaf.flip.obj M
  let G := Opens.map W.ι.base
  let Q := restrictedPresheaf M W
  let E := restrictPushforwardSectionsIso M W
  let hprod (n : ℕ) (a : Fin (n + 1) → ι) :
      IsIso (piComparison G fun i ↦ U (a i)) := inferInstance
  let hTop : IsTerminal (G.obj (⊤ : X.Opens)) := isTerminalTop
  have hlocal : QuasiIso (cechAugmentation U isTerminalTop (G.op ⋙ Q)) := by
    apply (CategoryTheory.Functor.quasiIso_cechAugmentation_op_comp_iff G U Q hprod
      isTerminalTop hTop).2
    refine quasiIso_cechAugmentation_of_hom _ _ _ (i₀ := j) (homOfLE ?_)
    -- The chosen member pulls back to the whole test open because `W ≤ U j`.
    change W.ι ⁻¹ᵁ (⊤ : X.Opens) ≤ W.ι ⁻¹ᵁ U j
    simpa only [W.ι.preimage_top, W.ι_preimage_self] using W.ι.preimage_mono hW
  have hAug : QuasiIso (cechAugmentation U isTerminalTop (P ⋙ F)) :=
    (quasiIso_cechAugmentation_iff_of_iso U isTerminalTop (P ⋙ F) E).2 hlocal
  let C := cechComplexFunctorMapIso U F
  let e := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).app
    (P.obj (op ⊤))
  have hcomp : (F.mapHomologicalComplex _).map (cechAugmentation U isTerminalTop P) ≫
      (C.app P).hom = e.hom ≫ cechAugmentation U isTerminalTop (P ⋙ F) := by
    rw [← cancel_epi e.inv, Iso.inv_hom_id_assoc]
    refine HomologicalComplex.from_single_hom_ext ?_
    rw [← Category.assoc, HomologicalComplex.comp_f]
    exact (CochainComplex.singleMapHomologicalComplex_inv_app_comp_map_f_zero F
      (cechAugmentation U isTerminalTop P) =≫ _).trans
      (map_cechAugmentation_f_zero_comp_cechComplexFunctorMapIso U F isTerminalTop P)
  have hmap : QuasiIso ((F.mapHomologicalComplex _).map (cechAugmentation U isTerminalTop P)) :=
    (quasiIso_iff_comp_right _ (C.app P).hom).mp (hcomp ▸ inferInstance)
  have : IsIso ((restrictAdjunction (⊤ : X.Opens).ι).unit.app M) :=
    isIso_restrictAdjunction_unit_app_of_opensRange_eq_top _ M (Scheme.Opens.opensRange_ι _)
  let η := (CochainComplex.single₀ X.Modules).map
    ((restrictAdjunction (⊤ : X.Opens).ι).unit.app M ≫
      (restrictPushforwardPresheafObjIso M (op ⊤)).inv)
  have hη : IsIso η := Functor.map_isIso _ _
  have : IsIso ((F.mapHomologicalComplex (.up ℕ)).map η) := Functor.map_isIso _ _
  dsimp only [cechSheafComplexAugmentation]
  -- The target is the composite Čech functor evaluated on the restricted direct images.
  erw [Functor.map_comp]
  exact (quasiIso_iff_comp_left ((F.mapHomologicalComplex (.up ℕ)).map η) _).2 hmap

private def singleToSectionsAbCechSheafComplex (M : X.Modules) (W : X.Opens) :
    (CochainComplex.single₀ AddCommGrpCat.{u}).obj ((sectionsAb W).obj M) ⟶
      ((sectionsAb W).mapHomologicalComplex (.up ℕ)).obj
        ((cechSheafComplexFunctor U).obj M) :=
  (HomologicalComplex.singleMapHomologicalComplex (sectionsAb W) (.up ℕ) 0).inv.app M ≫
    ((sectionsAb W).mapHomologicalComplex (.up ℕ)).map (cechSheafComplexAugmentation U M)

private theorem quasiIso_singleToSectionsAbCechSheafComplex (M : X.Modules)
    {W : X.Opens} {j : ι} (hW : W ≤ U j) :
    QuasiIso (singleToSectionsAbCechSheafComplex U M W) := by
  unfold singleToSectionsAbCechSheafComplex
  have := quasiIso_sectionsAb_map_cechSheafComplexAugmentation U M hW
  exact quasiIso_comp _ _

private theorem exact_and_mono_sectionsAb_cechSheafComplexAugmentation (M : X.Modules)
    {W : X.Opens} {j : ι} (hW : W ≤ U j) :
    let K := (cechSheafComplexFunctor U).obj M
    let φ := cechSheafComplexAugmentation U M
    ((ShortComplex.mk (φ.f 0) (K.d 0 1) (HomologicalComplex.single_f_d φ 1)).map
      (sectionsAb W)).Exact ∧ Mono ((sectionsAb W).map (φ.f 0)) := by
  have : QuasiIso (singleToSectionsAbCechSheafComplex U M W) :=
    quasiIso_singleToSectionsAbCechSheafComplex U M hW
  exact (CochainComplex.quasiIsoAt_zero_singleMap_comp_iff_exact_and_mono
    (sectionsAb W) (cechSheafComplexAugmentation U M)).1
    (inferInstance : QuasiIsoAt (singleToSectionsAbCechSheafComplex U M W) 0)

/-- On an open cover the Čech augmentation resolves the coefficient module sheaf. -/
theorem quasiIso_cechSheafComplexAugmentation (M : X.Modules) (hU : ⨆ i, U i = ⊤) :
    QuasiIso (cechSheafComplexAugmentation U M) := by
  let K := (cechSheafComplexFunctor U).obj M
  let φ := cechSheafComplexAugmentation U M
  constructor
  intro n
  cases n with
  | zero =>
    apply (CochainComplex.quasiIsoAt_zero_iff_exact_and_mono_f_zero φ).2
    constructor
    · refine (ShortComplex.mk (φ.f 0) (K.d 0 1)
        (HomologicalComplex.single_f_d φ 1)).exact_of_sections_le_cover U hU ?_
      intro W j hW
      exact (exact_and_mono_sectionsAb_cechSheafComplexAugmentation U M hW).1
    · let S := ShortComplex.mk (0 : ((CochainComplex.single₀ X.Modules).obj M).X 0 ⟶ _)
        (φ.f 0) zero_comp
      have he : S.Exact := S.exact_of_sections_le_cover U hU (by
        intro W j hW
        exact ((S.map (sectionsAb W)).exact_iff_mono ((sectionsAb W).map_zero _ _)).2
          (exact_and_mono_sectionsAb_cechSheafComplexAugmentation U M hW).2)
      exact (S.exact_iff_mono rfl).1 he
  | succ n =>
    refine (quasiIsoAt_iff_exactAt φ (n + 1) (CochainComplex.exactAt_succ_single_obj _ _)).2 ?_
    rw [HomologicalComplex.exactAt_iff]
    refine (K.sc (n + 1)).exact_of_sections_le_cover U hU ?_
    intro W j hW
    let φ' := singleToSectionsAbCechSheafComplex U M W
    have : QuasiIso φ' := quasiIso_singleToSectionsAbCechSheafComplex U M hW
    exact (HomologicalComplex.exactAt_iff _ _).1 (CochainComplex.exactAt_succ_of_quasiIsoAt φ' n)

end AlgebraicGeometry.Scheme.Modules
