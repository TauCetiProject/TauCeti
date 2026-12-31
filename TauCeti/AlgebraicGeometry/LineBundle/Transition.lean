/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cocycle
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Unit
import Mathlib.Algebra.Group.Idempotent
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Invertible sheaves from transition functions

Coordinate coefficients `a i j` that obey the overlap multiplication law and satisfy `a i i = 1`
determine a unit cocycle on the overlaps of an open cover. Its twist of the trivial descent datum
gives the line bundle. Full faithfulness of descent glues the local coefficient maps from the
structure sheaf into global coordinate sections. If the coefficients cut out the overlaps, each
coordinate section has nonvanishing locus equal to its chart.

## References

* The Stacks Project, Proposition 35.5.2 (023T), for fpqc descent of quasi-coherent modules.
-/

public section

open CategoryTheory Limits Opposite TopCat.Presheaf AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat Descent Scheme.Modules MonoidalCategory

universe u

variable {X : Scheme.{u}}

/-- Coordinate coefficients on a family of opens obey the overlap multiplication law. -/
structure IsCoordinateCocycle {I : Type*} (U : I → X.Opens) (a : ∀ i : I, I → Γ(X, U i)) :
    Prop where
  /-- The product of the first two coefficients equals the third on the first overlap. -/
  mul_eq (i j k : I) :
    X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (a i j) *
      X.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (a j k) =
    X.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (a i k)

/-- The coordinate cocycle identity restricts to every open inside the first overlap. -/
theorem IsCoordinateCocycle.restrictOpen_mul_eq {I : Type*} {U : I → X.Opens}
    {a : ∀ i : I, I → Γ(X, U i)} (h : IsCoordinateCocycle U a) (i j k : I)
    {W : X.Opens} (hW : W ≤ U i ⊓ U j) :
    TopCat.Presheaf.restrictOpen (F := X.presheaf) (a i j) W (hW.trans inf_le_left) *
      TopCat.Presheaf.restrictOpen (F := X.presheaf) (a j k) W (hW.trans inf_le_right) =
    TopCat.Presheaf.restrictOpen (F := X.presheaf) (a i k) W (hW.trans inf_le_left) := by
  have hc := h.mul_eq i j k
  simp only [← restrictOpenCommRingCat_apply] at hc
  have hres := congrArg (fun s ↦ (X.presheaf.map (homOfLE hW).op).hom s) hc
  simpa only [map_mul, ← restrictOpenCommRingCat_apply, restrict_restrict] using hres

/-- A diagonal coefficient equals one when its basic open is the whole chart. -/
theorem IsCoordinateCocycle.apply_self_eq_one_of_basicOpen_eq {I : Type*} {U : I → X.Opens}
    {a : ∀ i : I, I → Γ(X, U i)} (h : IsCoordinateCocycle U a) (i : I)
    (hBasic : X.basicOpen (a i i) = U i) : a i i = 1 := by
  have hUnit : IsUnit (a i i) := by
    simpa only [← restrictOpenCommRingCat_apply, restrict_self] using
      (X.isUnit_res_iff_le_basicOpen le_rfl (a i i)).mpr hBasic.ge
  have hMul : a i i * a i i = a i i := by
    simpa only [restrict_self] using
      h.restrictOpen_mul_eq i i i (le_inf le_rfl le_rfl : U i ≤ U i ⊓ U i)
  exact (IsIdempotentElem.iff_eq_one_of_isUnit hUnit).mp hMul

/-- The transition from chart `i` to chart `j` is the restriction of `a j i` to their overlap. -/
noncomputable def IsCoordinateCocycle.toUnitCocycle {I : Type*} {U : I → X.Opens}
    {a : ∀ i : I, I → Γ(X, U i)} (hmul : IsCoordinateCocycle U a) (hself : ∀ i, a i i = 1) :
    UnitCocycle fun i ↦ (U i).ι := by
  refine UnitCocycle.ofOpens (U := U)
    (fun i j ↦ (U i ⊓ U j).topIso.inv
      (TopCat.Presheaf.restrictOpen (F := X.presheaf) (a j i) _ inf_le_right)) ?_ ?_
  · intro i
    simp only [TopCat.Presheaf.restrict, hself, map_one]
  · intro i j k
    simp only [homOfLE_appTop_topIso_inv, ← map_mul]
    apply congrArg (U i ⊓ U j ⊓ U k).topIso.inv
    have h := IsCoordinateCocycle.restrictOpen_mul_eq hmul k j i
      (le_inf inf_le_right (inf_le_left.trans inf_le_right) : U i ⊓ U j ⊓ U k ≤ U k ⊓ U j)
    rw [mul_comm]
    simpa only [← restrictOpenCommRingCat_apply, restrict_restrict] using h

/-- The overlap value of the unit cocycle is the restricted coordinate coefficient. -/
@[simp]
theorem IsCoordinateCocycle.toUnitCocycle_valInf {I : Type*} {U : I → X.Opens}
    {a : ∀ i : I, I → Γ(X, U i)} (hmul : IsCoordinateCocycle U a) (hself : ∀ i, a i i = 1)
    (i j : I) :
    (hmul.toUnitCocycle hself).valInf i j =
      (U i ⊓ U j).topIso.inv
        (TopCat.Presheaf.restrictOpen (F := X.presheaf) (a j i) _ inf_le_right) := by
  unfold IsCoordinateCocycle.toUnitCocycle
  exact UnitCocycle.valInf_ofOpens _ _ _ i j

variable {I : Type*} (U : I → X.Opens) (a : ∀ i : I, I → Γ(X, U i))

private noncomputable abbrev coverDescent := qcohPseudofunctor.toDescentData (fun i ↦ (U i).ι)

private noncomputable abbrev unitDescent := (coverDescent U).obj (𝟙_ (QuasicoherentSheaf X))

variable (hcover : ⨆ i, U i = ⊤) (hself : ∀ i, a i i = 1)
  (hmul : IsCoordinateCocycle U a)

private noncomputable def coordinateDescentModule : QuasicoherentSheaf X :=
  ((hmul.toUnitCocycle hself).exists_isInvertible_iso_twist
    (Scheme.ofArrows_opens_mem_fpqcTopology U hcover)).choose

private noncomputable def coordinateDescentIso :
    (coverDescent U).obj (coordinateDescentModule U a hcover hself hmul) ≅
      (hmul.toUnitCocycle hself).twist (unitDescent U) :=
  ((hmul.toUnitCocycle hself).exists_isInvertible_iso_twist
    (Scheme.ofArrows_opens_mem_fpqcTopology U hcover)).choose_spec.2.some

private lemma coordinateSection_overlap (i j k : I) :
    (X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).appTop ((U i).topIso.inv (a i k)) *
        (hmul.toUnitCocycle hself).valInf i j =
      (X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).appTop ((U j).topIso.inv (a j k)) := by
  rw [IsCoordinateCocycle.toUnitCocycle_valInf, homOfLE_appTop_topIso_inv,
    homOfLE_appTop_topIso_inv, ← map_mul, mul_comm]
  apply congrArg (U i ⊓ U j).topIso.inv
  simpa only [← restrictOpenCommRingCat_apply] using
    hmul.restrictOpen_mul_eq j i k (inf_comm (U i) (U j)).le

-- In the local basis given by the pulled-back unit, a coefficient acts by multiplication.
private noncomputable def coordinateSectionToTwistHom (k : I) :
    unitDescent U ⟶ (hmul.toUnitCocycle hself).twist (unitDescent U) :=
  (hmul.toUnitCocycle hself).smulToTwistHom (unitDescent U) (fun i ↦ (U i).topIso.inv (a i k))
    (fun i j ↦ coordinateSection_overlap U a hself hmul i j k)

private noncomputable def coordinateSectionHom (k : I) :
    (𝟙_ (QuasicoherentSheaf X)) ⟶ coordinateDescentModule U a hcover hself hmul :=
  (qcohPseudofunctor.fullyFaithfulToDescentData _
    (Scheme.ofArrows_opens_mem_fpqcTopology U hcover)).preimage
    (coordinateSectionToTwistHom U a hself hmul k ≫
      (coordinateDescentIso U a hcover hself hmul).inv)

namespace InvertibleSheaf

/-- The line bundle obtained by descent from the unit cocycle of the coordinate coefficients. -/
noncomputable def ofCoordinateCover : InvertibleSheaf X :=
  ⟨(coordinateDescentModule U a hcover hself hmul).obj,
    ((hmul.toUnitCocycle hself).exists_isInvertible_iso_twist
      (Scheme.ofArrows_opens_mem_fpqcTopology U hcover)).choose_spec.1⟩

/-- The line bundle's chart trivialization supplied by descent. -/
noncomputable def ofCoordinateCoverPullbackIso (i : I) :
    (Modules.pullback (U i).ι).obj (ofCoordinateCover U a hcover hself hmul).obj ≅
      Scheme.Modules.unit (U i).toScheme :=
  qcohPullbackIsoOfToDescentDataIso (coordinateDescentIso U a hcover hself hmul) i ≪≫
    pullbackObjUnitIso (U i).ι

/-- The global coordinate section obtained from the compatible family of chart coefficients. -/
noncomputable def ofCoordinateCoverSection (k : I) :
    Γ((ofCoordinateCover U a hcover hself hmul).obj, ⊤) :=
  (ofCoordinateCover U a hcover hself hmul).obj.unitHomEquivTop
    (coordinateSectionHom U a hcover hself hmul k).hom

/-- In the descent trivialization over the whole chart `i`, the coordinate section indexed by `k`
is represented by the coefficient `a i k`. -/
@[simp↓] -- Evaluate the chart before simplifying the pullback to the whole chart.
theorem ofCoordinateCoverPullbackIso_hom_app_pullbackSectionsLE (i k : I) :
    let M := (ofCoordinateCover U a hcover hself hmul).obj
    let s := ofCoordinateCoverSection U a hcover hself hmul k
    (ofCoordinateCoverPullbackIso U a hcover hself hmul i).hom.app ⊤
        ((U i).ι.pullbackSectionsLE M ⊤ ⊤ (U i).ι.preimage_top.ge s) =
      (U i).topIso.inv (a i k) := by
  let M := (ofCoordinateCover U a hcover hself hmul).obj
  let f := coordinateSectionHom U a hcover hself hmul k
  let φ : Scheme.Modules.unit X ⟶ M := f.hom
  let j := (U i).ι
  let e := coordinateDescentIso U a hcover hself hmul
  let τ := ofCoordinateCoverPullbackIso U a hcover hself hmul i
  let r := (U i).topIso.inv (a i k)
  let E := pullbackObjUnitIso j
  let γ : (Modules.pullback j).obj M ⟶ (Modules.pullback j).obj (Scheme.Modules.unit X) :=
    (e.hom.hom i).hom
  have hchart : (Modules.pullback j).map φ ≫ γ = globalSectionsSmul _ r := by
    let ψ := coordinateSectionToTwistHom U a hself hmul k
    have hφ := DescentData.toDescentData_preimage_hom
      (qcohPseudofunctor.fullyFaithfulToDescentData _
        (Scheme.ofArrows_opens_mem_fpqcTopology U hcover)) (ψ ≫ e.inv) i
    have hcancel : (ψ ≫ e.inv).hom i ≫ e.hom.hom i = ψ.hom i := by
      rw [← DescentData.comp_hom, Category.assoc, e.inv_hom_id, Category.comp_id]
    have hmap : (Modules.pullback j).map φ = ((ψ ≫ e.inv).hom i).hom := calc
      _ = ((qcohPseudofunctor.map (U i).ι.op.toLoc).toFunctor.map f).hom :=
        (qcohPseudofunctor_map_toFunctor_map_hom (U i).ι.op.toLoc f).symm
      _ = _ := congrArg InducedCategory.Hom.hom hφ
    have hcancel' : ((ψ ≫ e.inv).hom i).hom ≫ γ = (ψ.hom i).hom := calc
      _ = ((ψ ≫ e.inv).hom i ≫ e.hom.hom i).hom :=
        (ObjectProperty.FullSubcategory.comp_hom _ ((ψ ≫ e.inv).hom i) (e.hom.hom i)).symm
      _ = _ := congrArg InducedCategory.Hom.hom hcancel
    have hcomp : (Modules.pullback j).map φ ≫ γ = (ψ.hom i).hom := by
      rw [hmap]
      exact hcancel'
    rw [hcomp]
    exact (hmul.toUnitCocycle hself).smulToTwistHom_hom_hom (unitDescent U)
      (fun l ↦ (U l).topIso.inv (a l k))
      (fun l m ↦ coordinateSection_overlap U a hself hmul l m k) i
  have hτ : τ.hom = γ ≫ E.hom := by
    -- Take the underlying map of the chart component, then identify the pulled-back unit.
    exact congrArg (· ≫ E.hom) (qcohPullbackIsoOfToDescentDataIso_hom e i)
  refine (congrArg (τ.hom.app ⊤) (j.pullbackSectionsLE_top M (M.unitHomEquivTop φ))).trans ?_
  apply app_pullbackSections_unitHomEquivTop_eq_of_comp_eq j φ τ.hom r
  rw [hτ, ← Category.assoc ((Modules.pullback j).map φ), hchart,
    globalSectionsSmul_naturality, E.inv_hom_id_assoc]

/-- On the overlap of charts `i` and `j`, the change from the chart `i` trivialization to the
chart `j` trivialization is multiplication by the restriction of `a j i`. -/
@[simp↓] -- Compute the transition before simplifying the pullback comparison maps.
theorem ofCoordinateCoverPullbackIso_transition_eq_globalSectionsSmul (i j : I) :
    let M := (ofCoordinateCover U a hcover hself hmul).obj
    let p := X.homOfLE (inf_le_left : U i ⊓ U j ≤ U i)
    let q := X.homOfLE (inf_le_right : U i ⊓ U j ≤ U j)
    (pullbackObjUnitIso p).inv ≫
      (Modules.pullback p).map (ofCoordinateCoverPullbackIso U a hcover hself hmul i).inv ≫
      (pullbackCompIsoOfCommSq (isPullback_opens_inf (U i) (U j)).toCommSq).hom.app M ≫
      (Modules.pullback q).map (ofCoordinateCoverPullbackIso U a hcover hself hmul j).hom ≫
      (pullbackObjUnitIso q).hom =
    globalSectionsSmul (Scheme.Modules.unit (U i ⊓ U j).toScheme)
      ((U i ⊓ U j).topIso.inv (TopCat.Presheaf.restrictOpen (F := X.presheaf) (a j i) _
        inf_le_right)) := by
  dsimp only
  let M := (ofCoordinateCover U a hcover hself hmul).obj
  let s := ofCoordinateCoverSection U a hcover hself hmul i
  let W := U i ⊓ U j
  let p := X.homOfLE (inf_le_left : W ≤ U i)
  let q := X.homOfLE (inf_le_right : W ≤ U j)
  let N := Scheme.Modules.unit W.toScheme
  let τ (k : I) := ofCoordinateCoverPullbackIso U a hcover hself hmul k
  let sectionOnChart (k : I) := (U k).ι.pullbackSectionsLE M ⊤ ⊤ (U k).ι.preimage_top.ge s
  have hi : (τ i).inv.app ⊤ (1 : Γ((U i).toScheme, ⊤)) = sectionOnChart i := by
    have h := ofCoordinateCoverPullbackIso_hom_app_pullbackSectionsLE U a hcover hself hmul i i
    rw [hself i, map_one] at h
    exact (congrArg (fun x ↦ (τ i).inv.app ⊤ x) h.symm).trans
      ((τ i).modules_hom_inv_id_app_apply ⊤ _)
  let e := (pullbackCompIsoOfCommSq (isPullback_opens_inf (U i) (U j)).toCommSq).hom.app M
  let r := W.topIso.inv (TopCat.Presheaf.restrictOpen (F := X.presheaf) (a j i) W inf_le_right)
  -- These local names are definitionally equal to the original maps and coefficient, so use
  -- `change` to present the composite in the same form as the evaluation laws below.
  change (pullbackObjUnitIso p).inv ≫ (Modules.pullback p).map (τ i).inv ≫ e ≫
      (Modules.pullback q).map (τ j).hom ≫ (pullbackObjUnitIso q).hom = globalSectionsSmul N r
  let one : Γ(N, ⊤) := (1 : Γ(W.toScheme, ⊤))
  have heval (φ : N ⟶ N) : N.unitHomEquivTop φ = φ.app ⊤ one :=
    unitHomEquivTop_apply N φ
  apply N.unitHomEquivTop.injective
  simp only [heval, Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hp := p.pullbackObjUnitIso_inv_app_one
  have hq : ((Modules.pullback q).map (τ j).hom).app ⊤
        (q.pullbackSections _ ⊤ (sectionOnChart j)) =
      q.pullbackSections (Scheme.Modules.unit (U j).toScheme) ⊤ ((U j).topIso.inv (a j i)) :=
    (q.pullbackSections_naturality _ ⊤ (τ j).hom _).trans
      (congrArg (q.pullbackSections _ ⊤)
        (ofCoordinateCoverPullbackIso_hom_app_pullbackSectionsLE U a hcover hself hmul j i))
  have hpi : ((Modules.pullback p).map (τ i).inv).app ⊤
        ((pullbackObjUnitIso p).inv.app ⊤ one) =
      p.pullbackSections _ ⊤ (sectionOnChart i) :=
    (congrArg (((Modules.pullback p).map (τ i).inv).app ⊤) hp).trans
      ((p.pullbackSections_naturality _ ⊤ (τ i).inv _).trans (congrArg (p.pullbackSections _ ⊤) hi))
  have he : e.app ⊤ (p.pullbackSections _ ⊤ (sectionOnChart i)) =
      q.pullbackSections _ ⊤ (sectionOnChart j) := by
    simpa only [sectionOnChart, Scheme.Hom.pullbackSectionsLE_top] using
      pullbackCompIsoOfCommSq_hom_app_pullbackSections
        (isPullback_opens_inf (U i) (U j)).toCommSq M s
  rw [hpi, he, hq]
  refine (q.pullbackObjUnitIso_hom_app_pullbackSections ⊤ _).trans ?_
  rw [← heval, unitHomEquivTop_globalSectionsSmul_unit]
  exact homOfLE_appTop_topIso_inv inf_le_right (a j i)

/-- If the ratio basic opens are exactly the overlaps, each global coordinate section
has nonvanishing locus equal to its indexed chart. -/
@[simp]
theorem nonvanishingLocus_ofCoordinateCoverSection
    (hBasic : ∀ i j, X.basicOpen (a i j) = U i ⊓ U j) (k : I) :
    (ofCoordinateCover U a hcover hself hmul).obj.nonvanishingLocus
      (ofCoordinateCoverSection U a hcover hself hmul k) = U k := by
  let L := ofCoordinateCover U a hcover hself hmul
  let M := L.obj
  let : SheafOfModules.isInvertible X M := L.property
  let s : Γ(M, ⊤) := ofCoordinateCoverSection U a hcover hself hmul k
  have hLocal (i : I) : U i ⊓ M.nonvanishingLocus s = U i ⊓ U k := by
    let j := (U i).ι
    let τ := ofCoordinateCoverPullbackIso U a hcover hself hmul i
    have hNv : j ⁻¹ᵁ M.nonvanishingLocus s =
        (U i).toScheme.basicOpen ((U i).topIso.inv (a i k)) := by
      rw [← j.nonvanishingLocus_pullbackSectionsLE_top s, ← Modules.nonvanishingLocus_hom_app τ]
      exact (congrArg (Scheme.Modules.unit (U i).toScheme).nonvanishingLocus
        (ofCoordinateCoverPullbackIso_hom_app_pullbackSectionsLE U a hcover hself hmul i k)).trans
        (Modules.nonvanishingLocus_unit _)
    have hImage := congrArg (j ''ᵁ ·) hNv
    simpa only [j, Hom.image_preimage_eq_opensRange_inf, Opens.opensRange_ι,
      Opens.ι_image_basicOpen_topIso_inv, hBasic] using hImage
  calc
    M.nonvanishingLocus s = (⨆ i, U i) ⊓ M.nonvanishingLocus s := by rw [hcover, top_inf_eq]
    _ = ⨆ i, U i ⊓ U k := by rw [iSup_inf_eq]; exact iSup_congr hLocal
    _ = U k := by rw [← iSup_inf_eq, hcover, top_inf_eq]

end InvertibleSheaf

/-- A cover by basic opens of compatible coordinate ratios comes from global sections of an
invertible sheaf whose coordinate sections have the given nonvanishing loci. -/
theorem exists_invertibleSheaf_of_coordinateCover
    (hcover : ⨆ i, U i = ⊤) (hBasic : ∀ i j, X.basicOpen (a i j) = U i ⊓ U j)
    (hmul : IsCoordinateCocycle U a) :
    ∃ (L : InvertibleSheaf X) (s : I → Γ(L.obj, ⊤)), ∀ i, L.obj.nonvanishingLocus (s i) = U i := by
  have hself (i : I) := hmul.apply_self_eq_one_of_basicOpen_eq i ((hBasic i i).trans (inf_idem _))
  open InvertibleSheaf in
  exact ⟨ofCoordinateCover U a hcover hself hmul, ofCoordinateCoverSection U a hcover hself hmul,
    nonvanishingLocus_ofCoordinateCoverSection U a hcover hself hmul hBasic⟩

end TauCeti.AlgebraicGeometry
