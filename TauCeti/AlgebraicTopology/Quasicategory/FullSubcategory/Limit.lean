/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Join
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.TerminalVertex

/-!
# Limits in full subcategories of quasicategories

For a diagram in a full subcategory, its cone quasicategory is the full subcategory of the
ambient cone quasicategory on the cones whose apices belong to the subcategory. The dual
statement holds for cocones. An ambient limit (or colimit) whose apex belongs to the full
subcategory therefore lifts, and the inclusion preserves and reflects the universal property
of other cones (or cocones) on that diagram.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.12.4 and Lemma 4.2.4.3.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe u

namespace SSet

variable {C K : SSet.{u}} (P : C _⦋0⦌ → Prop)

/-- A map over the full-subcategory inclusion has range the full subcategory on the
ambient projection's vertex predicate if the inclusion of that subcategory lifts through it. -/
private lemma range_eq_fullEnhancedSubcategory_of_lift {X Y : SSet.{u}}
    (m : X ⟶ Y) (a : X ⟶ (C.fullEnhancedSubcategory P : SSet)) (b : Y ⟶ C)
    (h : m ≫ b = a ≫ (C.fullEnhancedSubcategory P).ι)
    (hlift : ∃ g : (Y.fullEnhancedSubcategory (fun y ↦ P (b.app _ y)) : SSet) ⟶ X,
      g ≫ m = (Y.fullEnhancedSubcategory (fun y ↦ P (b.app _ y))).ι) :
    Subcomplex.range m = Y.fullEnhancedSubcategory (fun y ↦ P (b.app _ y)) := by
  refine le_antisymm ((range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦ ?_) ?_
  · have hx := ConcreteCategory.congr_hom (NatTrans.congr_app h _) x
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hx
    rw [hx]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (a.app _ x).property
  · obtain ⟨g, hg⟩ := hlift
    have hr : Subcomplex.range (g ≫ m) ≤ Subcomplex.range m := Subfunctor.range_comp_le g m
    rw [hg] at hr
    simpa only [Subfunctor.range_ι] using hr

namespace slice

variable (p : K ⟶ (C.fullEnhancedSubcategory P : SSet))

/-- The image of the cone map consists of the cones whose vertices have apices satisfying `P`. -/
lemma range_map_fullEnhancedSubcategory_ι :
    Subcomplex.range (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (by simp) :
      slice p ⟶ slice (p ≫ (C.fullEnhancedSubcategory P).ι)) =
      (slice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
        (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c)) := by
  let m : slice p ⟶ slice (p ≫ (C.fullEnhancedSubcategory P).ι) :=
    map (𝟙 K) (C.fullEnhancedSubcategory P).ι (by simp)
  let A := (slice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
    (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c))
  refine range_eq_fullEnhancedSubcategory_of_lift P m (π p) (π (p ≫
    (C.fullEnhancedSubcategory P).ι)) (map_π (𝟙 K) _ (Category.id_comp _)) ?_
  have hF : Subcomplex.range (homEquiv A.ι).val ≤ C.fullEnhancedSubcategory P := by
    rw [join.range_le_fullEnhancedSubcategory_iff P, ← comp_π, (homEquiv A.ι).property]
    constructor
    · exact (range_le_fullEnhancedSubcategory_iff P _).2 fun c ↦
        (mem_fullEnhancedSubcategory_obj_zero_iff
          (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c)) _).1 c.property
    · exact (range_le_fullEnhancedSubcategory_iff P _).2 fun k ↦
        (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (p.app _ k).property
  let F := Subcomplex.lift (homEquiv A.ι).val hF
  have hbase : join.inr _ _ ≫ F = p := by
    apply (cancel_mono (C.fullEnhancedSubcategory P).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, (homEquiv A.ι).property]
  let g := homEquiv.symm ⟨F, hbase⟩
  refine ⟨g, ?_⟩
  change g ≫ m = A.ι
  apply hom_ext
  simp [g, m, F]

/-- The slice of a full subcategory over a diagram is the full subcategory of the ambient
slice on cones whose apices satisfy the vertex predicate. -/
noncomputable def fullSubcategoryIso : slice p ≅
    ((slice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
      (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c)) : SSet) :=
  Subcomplex.isoOfRangeEq
    (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _))
    ((slice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
      (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c))).ι
    ((range_map_fullEnhancedSubcategory_ι P p).trans (Subfunctor.range_ι _).symm)

/-- The comparison of cone quasicategories commutes with their maps to the ambient slice. -/
@[reassoc (attr := simp)]
lemma fullSubcategoryIso_hom_ι : (fullSubcategoryIso P p).hom ≫
    ((slice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
      (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c))).ι =
      map (𝟙 K) (C.fullEnhancedSubcategory P).ι (by simp) := by
  rw [fullSubcategoryIso, Subcomplex.isoOfRangeEq_hom_comp]

/-- The inverse comparison sends a cone to the lift with the same ambient cone. -/
@[reassoc (attr := simp)]
lemma fullSubcategoryIso_inv_map : (fullSubcategoryIso P p).inv ≫
    (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)) =
      ((slice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
        (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c))).ι := by
  rw [Iso.inv_comp_eq, fullSubcategoryIso_hom_ι]

/-- The forward comparison sends each simplex to its image under the ambient inclusion. -/
@[simp]
lemma fullSubcategoryIso_hom_app_val {n : SimplexCategoryᵒᵖ} (c : (slice p).obj n) :
    dsimp% ((fullSubcategoryIso P p).hom.app n c).val =
      (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app n c := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (fullSubcategoryIso_hom_ι P p) n) c
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  exact h

/-- The inverse comparison lifts each simplex with its original ambient image. -/
@[simp]
lemma fullSubcategoryIso_inv_app_map {n : SimplexCategoryᵒᵖ}
    (c : ((slice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
      (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c))).obj n) :
    dsimp% (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app n
      ((fullSubcategoryIso P p).inv.app n c) = c.val :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (fullSubcategoryIso_inv_map P p) n) c

/-- Every ambient cone with apex in the full subcategory lifts to a cone over the original
diagram. -/
lemma exists_map_fullEnhancedSubcategory_ι_eq
    (c : (slice (p ≫ (C.fullEnhancedSubcategory P).ι)) _⦋0⦌)
    (hc : P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c)) :
    ∃ d : (slice p) _⦋0⦌,
      (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app _ d = c := by
  let v : ((slice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
      (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c))).obj (op ⦋0⦌) :=
    ⟨c, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hc⟩
  exact ⟨(fullSubcategoryIso P p).inv.app _ v, fullSubcategoryIso_inv_app_map P p v⟩

/-- An ambient limit cone on a diagram in the full subcategory is a limit there whenever it
is the image of a cone in the full subcategory. -/
lemma isLimit_of_map_fullEnhancedSubcategory_ι (c : (slice p) _⦋0⦌)
    (hc : IsLimit (p ≫ (C.fullEnhancedSubcategory P).ι)
      ((map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app _ c)) :
    IsLimit p c := by
  let e := fullSubcategoryIso P p
  rw [isLimit_iff] at hc ⊢
  rw [← isTerminalVertex_iff_of_iso e c]
  apply fullEnhancedSubcategory.isTerminalVertex_of_app
  change (slice (p ≫ (C.fullEnhancedSubcategory P).ι)).IsTerminalVertex
    (dsimp% (e.hom.app _ c).val)
  simpa only [e, fullSubcategoryIso_hom_app_val] using hc

/-- A limit cone whose apex lies in the full subcategory lifts to a limit cone on the original
diagram, with exactly the given image in the ambient category. -/
lemma exists_isLimit_map_fullEnhancedSubcategory_ι_eq
    (c : (slice (p ≫ (C.fullEnhancedSubcategory P).ι)) _⦋0⦌)
    (hc : IsLimit (p ≫ (C.fullEnhancedSubcategory P).ι) c)
    (hP : P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c)) :
    ∃ d : (slice p) _⦋0⦌, IsLimit p d ∧
      (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app _ d = c := by
  obtain ⟨d, hd⟩ := exists_map_fullEnhancedSubcategory_ι_eq P p c hP
  exact ⟨d, isLimit_of_map_fullEnhancedSubcategory_ι P p d (by rw [hd]; exact hc), hd⟩

/-- If an ambient limit lies in the full subcategory, the limiting property of any cone on the
diagram is preserved and reflected by the inclusion. -/
theorem isLimit_map_fullEnhancedSubcategory_ι_iff [C.Quasicategory]
    (t : (slice (p ≫ (C.fullEnhancedSubcategory P).ι)) _⦋0⦌)
    (ht : IsLimit (p ≫ (C.fullEnhancedSubcategory P).ι) t)
    (hP : P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ t)) (c : (slice p) _⦋0⦌) :
    IsLimit (p ≫ (C.fullEnhancedSubcategory P).ι)
      ((map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app _ c) ↔
      IsLimit p c := by
  obtain ⟨d, hd⟩ := exists_map_fullEnhancedSubcategory_ι_eq P p t hP
  let e := fullSubcategoryIso P p
  have h (v : (slice p) _⦋0⦌) :=
    fullSubcategoryIso_hom_app_val P p v
  rw [isLimit_iff] at ht
  rw [isLimit_iff, isLimit_iff, ← h c, ← isTerminalVertex_iff_of_iso e c]
  apply fullEnhancedSubcategory.isTerminalVertex_app_iff (t := e.hom.app _ d)
  change (slice (p ≫ (C.fullEnhancedSubcategory P).ι)).IsTerminalVertex
    (dsimp% (e.hom.app _ d).val)
  rw [h d, hd]
  exact ht

end slice

namespace coslice

variable (p : K ⟶ (C.fullEnhancedSubcategory P : SSet))

/-- The image of the cocone map consists of the cocones whose apices satisfy `P`. -/
lemma range_map_fullEnhancedSubcategory_ι :
    Subcomplex.range (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (by simp) :
      coslice p ⟶ coslice (p ≫ (C.fullEnhancedSubcategory P).ι)) =
      (coslice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
        (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c)) := by
  let m : coslice p ⟶ coslice (p ≫ (C.fullEnhancedSubcategory P).ι) :=
    map (𝟙 K) (C.fullEnhancedSubcategory P).ι (by simp)
  let A := (coslice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
    (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c))
  refine range_eq_fullEnhancedSubcategory_of_lift P m (π p) (π (p ≫
    (C.fullEnhancedSubcategory P).ι)) (map_π (𝟙 K) _ (Category.id_comp _)) ?_
  have hF : Subcomplex.range (homEquiv A.ι).val ≤ C.fullEnhancedSubcategory P := by
    rw [join.range_le_fullEnhancedSubcategory_iff P, ← comp_π, (homEquiv A.ι).property]
    constructor
    · exact (range_le_fullEnhancedSubcategory_iff P _).2 fun k ↦
        (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (p.app _ k).property
    · exact (range_le_fullEnhancedSubcategory_iff P _).2 fun c ↦
        (mem_fullEnhancedSubcategory_obj_zero_iff
          (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c)) _).1 c.property
  let F := Subcomplex.lift (homEquiv A.ι).val hF
  have hbase : join.inl _ _ ≫ F = p := by
    apply (cancel_mono (C.fullEnhancedSubcategory P).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, (homEquiv A.ι).property]
  let g := homEquiv.symm ⟨F, hbase⟩
  refine ⟨g, ?_⟩
  change g ≫ m = A.ι
  apply hom_ext
  simp [g, m, F]

/-- The coslice of a full subcategory over a diagram is the full subcategory of the ambient
coslice on cocones whose apices satisfy the vertex predicate. -/
noncomputable def fullSubcategoryIso : coslice p ≅
    ((coslice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
      (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c)) : SSet) :=
  Subcomplex.isoOfRangeEq
    (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _))
    ((coslice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
      (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c))).ι
    ((range_map_fullEnhancedSubcategory_ι P p).trans (Subfunctor.range_ι _).symm)

/-- The comparison of cocone quasicategories commutes with their maps to the ambient coslice. -/
@[reassoc (attr := simp)]
lemma fullSubcategoryIso_hom_ι : (fullSubcategoryIso P p).hom ≫
    ((coslice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
      (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c))).ι =
      map (𝟙 K) (C.fullEnhancedSubcategory P).ι (by simp) := by
  rw [fullSubcategoryIso, Subcomplex.isoOfRangeEq_hom_comp]

/-- The inverse comparison sends a cocone to the lift with the same ambient cocone. -/
@[reassoc (attr := simp)]
lemma fullSubcategoryIso_inv_map : (fullSubcategoryIso P p).inv ≫
    (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)) =
      ((coslice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
        (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c))).ι := by
  rw [Iso.inv_comp_eq, fullSubcategoryIso_hom_ι]

/-- The forward comparison sends each simplex to its image under the ambient inclusion. -/
@[simp]
lemma fullSubcategoryIso_hom_app_val {n : SimplexCategoryᵒᵖ} (c : (coslice p).obj n) :
    dsimp% ((fullSubcategoryIso P p).hom.app n c).val =
      (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app n c := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (fullSubcategoryIso_hom_ι P p) n) c
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  exact h

/-- The inverse comparison lifts each simplex with its original ambient image. -/
@[simp]
lemma fullSubcategoryIso_inv_app_map {n : SimplexCategoryᵒᵖ}
    (c : ((coslice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
      (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c))).obj n) :
    dsimp% (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app n
      ((fullSubcategoryIso P p).inv.app n c) = c.val :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (fullSubcategoryIso_inv_map P p) n) c

/-- Every ambient cocone with apex in the full subcategory lifts to a cocone over the original
diagram. -/
lemma exists_map_fullEnhancedSubcategory_ι_eq
    (c : (coslice (p ≫ (C.fullEnhancedSubcategory P).ι)) _⦋0⦌)
    (hc : P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c)) :
    ∃ d : (coslice p) _⦋0⦌,
      (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app _ d = c := by
  let v : ((coslice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
      (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c))).obj (op ⦋0⦌) :=
    ⟨c, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hc⟩
  exact ⟨(fullSubcategoryIso P p).inv.app _ v, fullSubcategoryIso_inv_app_map P p v⟩

/-- An ambient colimit cocone on a diagram in the full subcategory is a colimit there whenever it
is the image of a cocone in the full subcategory. -/
lemma isColimit_of_map_fullEnhancedSubcategory_ι (c : (coslice p) _⦋0⦌)
    (hc : IsColimit (p ≫ (C.fullEnhancedSubcategory P).ι)
      ((map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app _ c)) :
    IsColimit p c := by
  let e := fullSubcategoryIso P p
  rw [isColimit_iff] at hc ⊢
  rw [← isInitialVertex_iff_of_iso e c]
  apply fullEnhancedSubcategory.isInitialVertex_of_app
  change (coslice (p ≫ (C.fullEnhancedSubcategory P).ι)).IsInitialVertex
    (dsimp% (e.hom.app _ c).val)
  simpa only [e, fullSubcategoryIso_hom_app_val] using hc

/-- A colimit cocone whose apex lies in the full subcategory lifts to a colimit cocone on the
original diagram, with exactly the given image in the ambient category. -/
lemma exists_isColimit_map_fullEnhancedSubcategory_ι_eq
    (c : (coslice (p ≫ (C.fullEnhancedSubcategory P).ι)) _⦋0⦌)
    (hc : IsColimit (p ≫ (C.fullEnhancedSubcategory P).ι) c)
    (hP : P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ c)) :
    ∃ d : (coslice p) _⦋0⦌, IsColimit p d ∧
      (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app _ d = c := by
  obtain ⟨d, hd⟩ := exists_map_fullEnhancedSubcategory_ι_eq P p c hP
  exact ⟨d, isColimit_of_map_fullEnhancedSubcategory_ι P p d (by rw [hd]; exact hc), hd⟩

/-- If an ambient colimit lies in the full subcategory, the colimiting property of any cocone on the
diagram is preserved and reflected by the inclusion. -/
theorem isColimit_map_fullEnhancedSubcategory_ι_iff [C.Quasicategory]
    (t : (coslice (p ≫ (C.fullEnhancedSubcategory P).ι)) _⦋0⦌)
    (ht : IsColimit (p ≫ (C.fullEnhancedSubcategory P).ι) t)
    (hP : P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app _ t)) (c : (coslice p) _⦋0⦌) :
    IsColimit (p ≫ (C.fullEnhancedSubcategory P).ι)
      ((map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app _ c) ↔
      IsColimit p c := by
  obtain ⟨d, hd⟩ := exists_map_fullEnhancedSubcategory_ι_eq P p t hP
  let e := fullSubcategoryIso P p
  have h (v : (coslice p) _⦋0⦌) :=
    fullSubcategoryIso_hom_app_val P p v
  rw [isColimit_iff] at ht
  rw [isColimit_iff, isColimit_iff, ← h c, ← isInitialVertex_iff_of_iso e c]
  apply fullEnhancedSubcategory.isInitialVertex_app_iff (t := e.hom.app _ d)
  change (coslice (p ≫ (C.fullEnhancedSubcategory P).ι)).IsInitialVertex
    (dsimp% (e.hom.app _ d).val)
  rw [h d, hd]
  exact ht

/-- An ambient colimit cocone whose diagram and apex lie in the full subcategory lifts
together with its diagram, with exactly the prescribed ambient image. -/
theorem exists_lift_isColimit (r : K ⟶ C) (hr : ∀ x : K _⦋0⦌, P (r.app _ x))
    (c : (coslice r) _⦋0⦌) (hc : IsColimit r c) (hP : P ((π r).app _ c)) :
    ∃ (q : K ⟶ (C.fullEnhancedSubcategory P : SSet))
      (h : 𝟙 K ≫ q ≫ (C.fullEnhancedSubcategory P).ι = r)
      (d : (coslice q) _⦋0⦌), IsColimit q d ∧
      (map (𝟙 K) (C.fullEnhancedSubcategory P).ι h).app _ d = c := by
  let q := Subcomplex.lift r ((range_le_fullEnhancedSubcategory_iff P r).2 hr)
  have hq : q ≫ (C.fullEnhancedSubcategory P).ι = r := Subcomplex.lift_ι _ _
  generalize hs : r = s at c hc hP ⊢
  have he := hq.trans hs
  clear hs hq
  subst s
  obtain ⟨d, hd, he⟩ := exists_isColimit_map_fullEnhancedSubcategory_ι_eq P q c hc hP
  exact ⟨q, Category.id_comp _, d, hd, he⟩

/-- A coproduct in the ambient quasicategory of a family of vertices in a full subcategory,
whose coproduct vertex also lies in the full subcategory, is a coproduct in that subcategory.
The discrete diagram and the colimit cocone both lift, with the original cocone as image. -/
theorem exists_lift_isColimit_constHomEquiv {I : Type u}
    (v : I → C _⦋0⦌) (hv : ∀ i, P (v i))
    (c : (coslice ((constHomEquiv I).symm v)) _⦋0⦌)
    (hc : IsColimit ((constHomEquiv I).symm v) c)
    (hP : P ((π ((constHomEquiv I).symm v)).app _ c)) :
    ∃ (q : (Functor.const SimplexCategoryᵒᵖ).obj I ⟶ (C.fullEnhancedSubcategory P : SSet))
      (h : 𝟙 _ ≫ q ≫ (C.fullEnhancedSubcategory P).ι = (constHomEquiv I).symm v)
      (d : (coslice q) _⦋0⦌), IsColimit q d ∧
      (map (𝟙 _) (C.fullEnhancedSubcategory P).ι h).app _ d = c := by
  apply exists_lift_isColimit P _ ?_ c hc hP
  intro i
  exact (constHomEquiv_symm_app_zero I v i).symm ▸ hv i

end coslice

namespace IsClosedUnderEquivalences

variable {P} {p : K ⟶ C}

/-- For a predicate invariant under equivalences, membership of the apex of a limit cone
is independent of the choice of limit cone. -/
lemma mem_apex_iff_of_isLimit (hP : IsClosedUnderEquivalences P)
    {c d : (slice p) _⦋0⦌} (hc : slice.IsLimit p c) (hd : slice.IsLimit p d) :
    P ((slice.π p).app _ c) ↔ P ((slice.π p).app _ d) := by
  obtain ⟨e⟩ := hd.nonempty_edge c
  have he := (hc.isEquivalence hd e).map (slice.π p)
  exact ⟨isClosedUnderEquivalences_iff.1 hP _ he,
    isClosedUnderEquivalences_iff.1 hP _ he.invStruct.invStructInv.isEquivalence⟩

/-- For a predicate invariant under equivalences, membership of the apex of a colimit cocone
is independent of the choice of colimit cocone. -/
lemma mem_apex_iff_of_isColimit (hP : IsClosedUnderEquivalences P)
    {c d : (coslice p) _⦋0⦌} (hc : coslice.IsColimit p c) (hd : coslice.IsColimit p d) :
    P ((coslice.π p).app _ c) ↔ P ((coslice.π p).app _ d) := by
  obtain ⟨e⟩ := hc.nonempty_edge d
  have he := (hc.isEquivalence hd e).map (coslice.π p)
  exact ⟨isClosedUnderEquivalences_iff.1 hP _ he,
    isClosedUnderEquivalences_iff.1 hP _ he.invStruct.invStructInv.isEquivalence⟩

end IsClosedUnderEquivalences

end SSet
