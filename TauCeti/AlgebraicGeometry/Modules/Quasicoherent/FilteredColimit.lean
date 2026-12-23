/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FiniteType
public import Mathlib.Order.Shrink
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GeneratingSections
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
import Mathlib.Data.Fintype.Order

/-!
# Quasi-coherent sheaves as filtered colimits of finite-type subsheaves

On a quasi-compact quasi-separated scheme the finite-type quasi-coherent subobjects of a
quasi-coherent module form a small filtered diagram whose colimit is the module itself.
To see that it exhausts the module, a section on an affine open first lies in a finite-type
submodule there, and this submodule extends to one on the scheme. As the finite-type subobjects are
directed, finitely many sections over affine opens lie in a single finite-type quasi-coherent
submodule (`AlgebraicGeometry.Scheme.Modules.exists_isFiniteType_mono_app_eq`); this is how
finitely many sections of a pushforward are packaged into a finite-type module on the base.

Smallness of ambient subobjects uses Mathlib's `IsGrothendieckAbelian.wellPowered` and
`small_subobject`.

## References

* [Stacks Project, Lemma 01PG](https://stacks.math.columbia.edu/tag/01PG)
* R. Hartshorne, *Algebraic Geometry*, Exercise II.5.15.
-/

public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {X : Scheme.{u}} (M : X.Modules)

/-- A quasi-coherent subobject of finite type. -/
abbrev FiniteTypeSubobject :=
  {S : Subobject M // (S : X.Modules).IsQuasicoherent ∧ (S : X.Modules).IsFiniteType}

private abbrev finiteTypeSubobjectMk {N : X.Modules} [N.IsQuasicoherent] [N.IsFiniteType]
    (i : N ⟶ M) [Mono i] : FiniteTypeSubobject M := by
  let e := Subobject.underlyingIso i
  exact ⟨Subobject.mk i,
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e.symm inferInstance,
    SheafOfModules.IsFiniteType.of_iso (R := X.ringCatSheaf) e.symm⟩

instance instNonemptyFiniteTypeSubobject [M.IsQuasicoherent] :
    Nonempty (FiniteTypeSubobject M) := by
  obtain ⟨N, _, _, i, _, _, _⟩ :=
    exists_isFiniteType_mono_sections (N := M) (I := PEmpty.{u + 1}) PEmpty.elim
  exact ⟨finiteTypeSubobjectMk M i⟩

instance instIsDirectedOrderFiniteTypeSubobject [M.IsQuasicoherent] :
    IsDirectedOrder (FiniteTypeSubobject M) where
  directed A B := by
    have := A.property.1
    have := A.property.2
    have := B.property.1
    have := B.property.2
    obtain ⟨N, _, _, i, _, a, b, ha, hb⟩ :=
      exists_isFiniteType_mono_factors A.val.arrow B.val.arrow
    exact ⟨finiteTypeSubobjectMk M i,
      Subobject.le_mk_of_comm a ha, Subobject.le_mk_of_comm b hb⟩

/-- The small index type of finite-type quasi-coherent subobjects of `M`. -/
abbrev FiniteTypeSubobjectIndex := Shrink.{u} (FiniteTypeSubobject M)

instance [M.IsQuasicoherent] : IsFiltered (FiniteTypeSubobjectIndex M) :=
  IsFiltered.of_equivalence (orderIsoShrink (FiniteTypeSubobject M)).equivalence

private def finiteTypeSubobjectMonoDiagram : FiniteTypeSubobjectIndex M ⥤ MonoOver M :=
  ((orderIsoShrink (FiniteTypeSubobject M)).symm.monotone.functor) ⋙
    (Subtype.val_monotone (p := fun S : Subobject M ↦
      (S : X.Modules).IsQuasicoherent ∧ (S : X.Modules).IsFiniteType)).functor ⋙
    Subobject.representative

/-- The filtered diagram of finite-type quasi-coherent subobjects of `M`. -/
def finiteTypeSubobjectDiagram : FiniteTypeSubobjectIndex M ⥤ X.Modules :=
  (finiteTypeSubobjectMonoDiagram M ⋙ MonoOver.forget M) ⋙ Over.forget M

theorem finiteTypeSubobjectDiagram_obj (j : FiniteTypeSubobjectIndex M) :
    (finiteTypeSubobjectDiagram M).obj j =
      (((equivShrink (FiniteTypeSubobject M)).symm j).val : X.Modules) := by
  rw [finiteTypeSubobjectDiagram, finiteTypeSubobjectMonoDiagram]
  rfl

theorem finiteTypeSubobjectDiagram_map {i j : FiniteTypeSubobjectIndex M} (f : i ⟶ j) :
    (finiteTypeSubobjectDiagram M).map f =
      eqToHom (finiteTypeSubobjectDiagram_obj M i) ≫
      Subobject.ofLE ((equivShrink (FiniteTypeSubobject M)).symm i).val
        ((equivShrink (FiniteTypeSubobject M)).symm j).val
        ((orderIsoShrink (FiniteTypeSubobject M)).symm.monotone (leOfHom f)) ≫
      eqToHom (finiteTypeSubobjectDiagram_obj M j).symm := by
  let g := Subobject.ofLE ((equivShrink (FiniteTypeSubobject M)).symm i).val
    ((equivShrink (FiniteTypeSubobject M)).symm j).val
    ((orderIsoShrink (FiniteTypeSubobject M)).symm.monotone (leOfHom f))
  -- On the representative functor, the comparison transports are identities.
  change g = 𝟙 _ ≫ g ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

private def finiteTypeSubobjectOverCocone :
    Cocone (finiteTypeSubobjectMonoDiagram M ⋙ MonoOver.forget M) where
  pt := Over.mk (𝟙 M)
  ι :=
    { app j := Over.homMk ((finiteTypeSubobjectMonoDiagram M).obj j).obj.hom
      naturality _ _ f := Over.OverMorphism.ext (by
        simp only [Functor.const_obj_map, Over.comp_left, Over.homMk_left, Over.id_left]
        exact MonoOver.w ((finiteTypeSubobjectMonoDiagram M).map f)) }

/-- The cocone whose legs are the inclusions of the finite-type subobjects into `M`. -/
def finiteTypeSubobjectCocone : Cocone (finiteTypeSubobjectDiagram M) :=
  (Over.forget M).mapCocone (finiteTypeSubobjectOverCocone M)

theorem finiteTypeSubobjectCocone_pt : (finiteTypeSubobjectCocone M).pt = M := by
  rw [finiteTypeSubobjectCocone, finiteTypeSubobjectOverCocone]
  rfl

theorem finiteTypeSubobjectCocone_ι_app (j : FiniteTypeSubobjectIndex M) :
    (finiteTypeSubobjectCocone M).ι.app j =
      eqToHom (finiteTypeSubobjectDiagram_obj M j) ≫
      ((equivShrink (FiniteTypeSubobject M)).symm j).val.arrow ≫
      eqToHom (finiteTypeSubobjectCocone_pt M).symm := by
  let g := ((equivShrink (FiniteTypeSubobject M)).symm j).val.arrow
  -- Forgetting the over category gives the representative inclusion into `M`.
  change g = 𝟙 _ ≫ g ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- The diagram stage corresponding to a finite-type quasi-coherent subobject. -/
def finiteTypeSubobjectStage (S : Subobject M)
    (hq : (S : X.Modules).IsQuasicoherent) (hf : (S : X.Modules).IsFiniteType) :
    FiniteTypeSubobjectIndex M :=
  orderIsoShrink (FiniteTypeSubobject M) ⟨S, hq, hf⟩

@[simp]
theorem equivShrink_symm_finiteTypeSubobjectStage (S : Subobject M)
    (hq : (S : X.Modules).IsQuasicoherent) (hf : (S : X.Modules).IsFiniteType) :
    (equivShrink (FiniteTypeSubobject M)).symm (finiteTypeSubobjectStage M S hq hf) =
      ⟨S, hq, hf⟩ :=
  (equivShrink (FiniteTypeSubobject M)).symm_apply_apply _

/-- The diagram object at the stage of a finite-type quasi-coherent subobject is that subobject. -/
theorem finiteTypeSubobjectDiagram_obj_stage (S : Subobject M)
    (hq : (S : X.Modules).IsQuasicoherent) (hf : (S : X.Modules).IsFiniteType) :
    (finiteTypeSubobjectDiagram M).obj (finiteTypeSubobjectStage M S hq hf) = (S : X.Modules) := by
  rw [finiteTypeSubobjectDiagram_obj, equivShrink_symm_finiteTypeSubobjectStage]

/-- The cocone leg at the stage of a finite-type quasi-coherent subobject is its inclusion. -/
theorem finiteTypeSubobjectCocone_ι_app_stage (S : Subobject M)
    (hq : (S : X.Modules).IsQuasicoherent) (hf : (S : X.Modules).IsFiniteType) :
    (finiteTypeSubobjectCocone M).ι.app (finiteTypeSubobjectStage M S hq hf) =
      eqToHom (finiteTypeSubobjectDiagram_obj_stage M S hq hf) ≫ S.arrow ≫
        eqToHom (finiteTypeSubobjectCocone_pt M).symm := by
  let j := finiteTypeSubobjectStage M S hq hf
  have transport (T : FiniteTypeSubobject M)
      (h : (equivShrink (FiniteTypeSubobject M)).symm j = T) :
      eqToHom (finiteTypeSubobjectDiagram_obj M j) ≫
          ((equivShrink (FiniteTypeSubobject M)).symm j).val.arrow =
        eqToHom ((finiteTypeSubobjectDiagram_obj M j).trans
          (congrArg (fun A => (A.val : X.Modules)) h)) ≫ T.val.arrow := by
    subst T
    rfl
  rw [finiteTypeSubobjectCocone_ι_app M j, ← Category.assoc,
    transport _ (equivShrink_symm_finiteTypeSubobjectStage M S hq hf), Category.assoc]

instance mono_finiteTypeSubobjectCocone_ι_app (j : FiniteTypeSubobjectIndex M) :
    Mono ((finiteTypeSubobjectCocone M).ι.app j) := by
  rw [finiteTypeSubobjectCocone_ι_app]
  infer_instance

instance instIsQuasicoherentFiniteTypeSubobjectDiagramObj (j : FiniteTypeSubobjectIndex M) :
    ((finiteTypeSubobjectDiagram M).obj j).IsQuasicoherent := by
  rw [finiteTypeSubobjectDiagram_obj]
  exact ((equivShrink (FiniteTypeSubobject M)).symm j).property.1

instance instIsFiniteTypeFiniteTypeSubobjectDiagramObj (j : FiniteTypeSubobjectIndex M) :
    ((finiteTypeSubobjectDiagram M).obj j).IsFiniteType := by
  rw [finiteTypeSubobjectDiagram_obj]
  exact ((equivShrink (FiniteTypeSubobject M)).symm j).property.2

variable [M.IsQuasicoherent]

/-- Every section on an affine open lifts to a finite-type quasi-coherent subobject. -/
theorem exists_lift_section_finiteTypeSubobject [CompactSpace X] [QuasiSeparatedSpace X]
    {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(M, U)) :
    ∃ j : FiniteTypeSubobjectIndex M, ∃ t : Γ(
      (((equivShrink (FiniteTypeSubobject M)).symm j).val : X.Modules), U),
      ((equivShrink (FiniteTypeSubobject M)).symm j).val.arrow.app U t = s := by
  let j := hU.fromSpec
  have : IsOpenImmersion j := hU.isOpenImmersion_fromSpec
  have : IsAffine (Spec Γ(X, U)) := inferInstance
  let V := M.restrict j
  let s' := M.fromSpecSectionsEquiv hU s
  obtain ⟨P, _, _, a, _, t, ht⟩ :=
    exists_isFiniteType_mono_sections (N := V) (I := PUnit.{u + 1})
      fun _ ↦ V.sectionsEquivTop.symm s'
  obtain ⟨Q, _, _, i, _, e, he⟩ := exists_isFiniteType_mono_restrict_iso j a
  let T := finiteTypeSubobjectMk M i
  let E := (sectionsFunctor (⊤ : (Spec Γ(X, U)).Opens)).mapIso e
  let q : Γ(Q.restrict hU.fromSpec, ⊤) := E.inv (P.sectionsEquivTop (t ⟨⟩))
  have hq : ((restrictFunctor j).map i).app ⊤ q = s' := by
    have hs := congrArg V.sectionsEquivTop (ht ⟨⟩)
    rw [sectionsEquivTop_sectionsMap, Equiv.apply_symm_apply] at hs
    rw [he, Hom.comp_app, ConcreteCategory.comp_apply]
    exact (congrArg (a.app ⊤) (Iso.inv_hom_id_apply E _)).trans hs
  have hqi : i.app U ((Q.fromSpecSectionsEquiv hU).symm q) = s := by
    apply (M.fromSpecSectionsEquiv hU).injective
    rw [← Hom.fromSpecSectionsEquiv_naturality, LinearEquiv.apply_symm_apply]
    exact hq
  let b := equivShrink (FiniteTypeSubobject M) T
  have hb : Subobject.mk i ≤ ((equivShrink (FiniteTypeSubobject M)).symm b).val := by
    rw [Equiv.symm_apply_apply]
  let g := Subobject.ofMkLE i _ hb
  refine ⟨b, g.app U ((Q.fromSpecSectionsEquiv hU).symm q), ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Subobject.ofMkLE_arrow hb]
  exact hqi

/-- **Finitely many local sections lie in one finite-type submodule.** On a quasi-compact
quasi-separated scheme, finitely many sections of a quasi-coherent module over affine opens are
the images of sections of a single finite-type quasi-coherent submodule. -/
theorem exists_isFiniteType_mono_app_eq [CompactSpace X] [QuasiSeparatedSpace X] {ι : Type*}
    [Finite ι] {U : ι → X.Opens} (hU : ∀ i, IsAffineOpen (U i)) (s : ∀ i, Γ(M, U i)) :
    ∃ (N : X.Modules) (_ : N.IsQuasicoherent) (_ : N.IsFiniteType) (j : N ⟶ M) (_ : Mono j)
      (t : ∀ i, Γ(N, U i)), ∀ i, j.app (U i) (t i) = s i := by
  choose k t ht using fun i ↦ exists_lift_section_finiteTypeSubobject M (hU i) (s i)
  obtain ⟨B, hB⟩ := Finite.exists_le fun i ↦ (equivShrink (FiniteTypeSubobject M)).symm (k i)
  refine ⟨(B.val : X.Modules), B.property.1, B.property.2, B.val.arrow, inferInstance,
    fun i ↦ (Subobject.ofLE _ _ (hB i)).app (U i) (t i), fun i ↦ ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Subobject.ofLE_arrow]
  exact ht i

/-- A quasi-coherent module on a quasi-compact quasi-separated scheme is the filtered colimit
of its finite-type quasi-coherent subobjects. -/
def finiteTypeSubobjectIsColimit [CompactSpace X] [QuasiSeparatedSpace X] :
    IsColimit (finiteTypeSubobjectCocone M) := by
  let F := finiteTypeSubobjectMonoDiagram M
  let c := finiteTypeSubobjectOverCocone M
  let S (j : FiniteTypeSubobjectIndex M) := ((equivShrink (FiniteTypeSubobject M)).symm j).val
  let P := ⨆ j, S j
  have hP : Epi P.arrow := by
    apply P.arrow.epi_of_forall_surjective_app (fun U : X.affineOpens ↦ U.property)
      (iSup_affineOpens_eq_top X)
    intro U x
    obtain ⟨j, s, hs⟩ := exists_lift_section_finiteTypeSubobject M U.property x
    let g := Subobject.ofLE (S j) P (le_iSup S j)
    refine ⟨g.app U.val s, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Subobject.ofLE_arrow (le_iSup S j)]
    exact hs
  have htop : P = ⊤ := by
    simpa only [Subobject.mk_arrow] using (Subobject.epi_iff_mk_eq_top P.arrow).mp hP
  -- The cocone point is `Over.mk (𝟙 M)`, whose structure map is definitionally the identity.
  haveI : Mono c.pt.hom := inferInstanceAs (Mono (𝟙 M))
  refine IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup F c ?_
  have hS (j : FiniteTypeSubobjectIndex M) : Subobject.mk (F.obj j).obj.hom = S j :=
    Subobject.mk_arrow _
  -- The identity structure map also identifies the subobject of the cocone point.
  change Subobject.mk (𝟙 M) = ⨆ j, Subobject.mk (F.obj j).obj.hom
  rw [Subobject.mk_eq_top_of_isIso]
  simpa only [hS] using htop.symm

end

end AlgebraicGeometry.Scheme.Modules
