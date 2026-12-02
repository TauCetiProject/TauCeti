/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.Functor
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.CategoryTheory.DG.FullSubcategory

/-!
# Full subcategories of the differential graded nerve

The dg nerve commutes with restriction to a full dg subcategory. More precisely,
`TauCeti.DGFullSubcategory.dgNerveIso` identifies the nerve of the full dg subcategory
on `P` with the full enhanced subcategory of the ambient nerve on the vertices satisfying
`P`. The isomorphism intertwines the two inclusions. In particular the dg nerve of a full
dg inclusion is fully faithful on mapping spaces, not merely on homotopy categories.

A simplex lifts precisely when all its objects satisfy `P`: its coherences and their
identities are unchanged. More generally, a map of simplicial sets into the ambient nerve
whose vertices all satisfy `P` lifts along the inclusion
(`TauCeti.DGFullSubcategory.liftDGNerve`), and the inclusion is a monomorphism, so the lift is
unique. This applies, for example, to the full dg subcategory of K-injective complexes inside
all cochain complexes. Recognizing its nerve as a full subcategory allows limits and colimits
constructed in the ambient enhancement to be restricted once closure of the chosen objects has
been established.

## References

* J. Lurie, *Higher Algebra*, Construction 1.3.1.6 and Definition 1.3.5.8.
* J. Lurie, *Higher Topos Theory*, §1.2.11.
-/

public section

open CategoryTheory Finset Opposite Simplicial

namespace TauCeti

universe v u

noncomputable section

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C] {P : C → Prop}

namespace DGNerve.Simplex

/-- Lift a dg simplex to the full dg subcategory when each of its objects satisfies the
predicate. Its coherences are the original coherences. -/
-- The object field must reduce to identify the types of the original and lifted coherences.
@[expose]
def liftDGFullSubcategory {n : ℕ} (x : Simplex R C n) (hx : ∀ i, P (x.obj i)) :
    Simplex R (DGFullSubcategory P) n where
  obj i := ⟨x.obj i, hx i⟩
  coh := x.coh
  coh_self i := by simpa only [DGFullSubcategory.dgId_eq] using x.coh_self i
  dgDifferential_coh i j S d hij hS hd := by
    rw [DGFullSubcategory.dgDifferential_eq, boundary_def]
    simpa only [boundary_def, DGFullSubcategory.dgComp_eq] using
      x.dgDifferential_coh i j S d hij hS hd

/-- The objects of the lifted simplex are the original objects with their witnesses. -/
@[simp]
lemma liftDGFullSubcategory_obj {n : ℕ} (x : Simplex R C n) (hx : ∀ i, P (x.obj i))
    (i : Fin (n + 1)) :
    (x.liftDGFullSubcategory hx).obj i = ⟨x.obj i, hx i⟩ :=
  (rfl)

/-- Lifting to the full dg subcategory does not change a coherence. -/
@[simp]
lemma liftDGFullSubcategory_coh {n : ℕ} (x : Simplex R C n) (hx : ∀ i, P (x.obj i))
    (i j : Fin (n + 1)) (S : Finset (Fin (n + 1))) (d : ℤ) (hij : i ≤ j)
    (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    (x.liftDGFullSubcategory hx).coh i j S d hij hS hd = x.coh i j S d hij hS hd :=
  (rfl)

/-- Forgetting a lift to a full dg subcategory recovers the original simplex. -/
@[simp]
lemma mapDGNerveSimplex_inclusion_liftDGFullSubcategory {n : ℕ} (x : Simplex R C n)
    (hx : ∀ i, P (x.obj i)) :
    (DGFullSubcategory.inclusion (R := R)).mapDGNerveSimplex
      (x.liftDGFullSubcategory hx) = x := by
  refine Simplex.ext (by ext i; simp) fun i j S d hij hS hd ↦ ?_
  exact DGFullSubcategory.inclusion_dgMap_heq R
    (X := (x.liftDGFullSubcategory hx).obj i) (Y := (x.liftDGFullSubcategory hx).obj j)
    (x.coh i j S d hij hS hd)

/-- Lifting the image of a simplex in a full dg subcategory recovers that simplex. -/
@[simp]
lemma liftDGFullSubcategory_mapDGNerveSimplex_inclusion {n : ℕ}
    (x : Simplex R (DGFullSubcategory P) n) :
    ((DGFullSubcategory.inclusion (R := R)).mapDGNerveSimplex x).liftDGFullSubcategory
      (fun i ↦ by simpa only [CategoryTheory.EnrichedFunctor.mapDGNerveSimplex_obj,
        DGFullSubcategory.inclusion_obj] using (x.obj i).property) = x := by
  refine Simplex.ext (by ext i; simp) fun i j S d hij hS hd ↦ ?_
  exact DGFullSubcategory.inclusion_dgMap_heq R (x.coh i j S d hij hS hd)

/-- Lifting a simplex to a full dg subcategory commutes with every simplicial operator. -/
lemma liftDGFullSubcategory_map {n m : ℕ} (x : Simplex R C n) (hx : ∀ i, P (x.obj i))
    (α : Fin (m + 1) →o Fin (n + 1)) :
    (x.map α).liftDGFullSubcategory
      (fun i ↦ by simpa only [map_obj, Function.comp_apply] using hx (α i)) =
      (x.liftDGFullSubcategory hx).map α := by
  simpa only [CategoryTheory.EnrichedFunctor.mapDGNerveSimplex_map,
    mapDGNerveSimplex_inclusion_liftDGFullSubcategory] using
    ((x.liftDGFullSubcategory hx).map α).liftDGFullSubcategory_mapDGNerveSimplex_inclusion

end DGNerve.Simplex

namespace dgNerve

/-- A dg simplex belongs to the full enhanced subcategory on `P` exactly when all its
objects satisfy `P`. -/
@[simp]
lemma mem_fullEnhancedSubcategory_obj_iff_forall_fin {n : ℕ} (x : (dgNerve R C) _⦋n⦌) :
    x ∈ ((dgNerve R C).fullEnhancedSubcategory (fun v ↦ P (v.obj 0))).obj
      (op ⦋n⦌) ↔ ∀ i, P (x.obj i) := by
  simp only [SSet.mem_fullEnhancedSubcategory_obj_iff_forall_fin, dgNerve_map_apply]
  -- The object map of a simplex restricts by composition; the constant operator evaluates to i.
  rfl

/-- The map classifying a dg simplex lands in the full enhanced subcategory on `P` exactly
when all objects of the simplex satisfy `P`. -/
lemma range_yonedaEquiv_symm_le_fullEnhancedSubcategory_iff {n : ℕ} (x : (dgNerve R C) _⦋n⦌) :
    SSet.Subcomplex.range (SSet.yonedaEquiv.symm x) ≤
        (dgNerve R C).fullEnhancedSubcategory (fun v ↦ P (v.obj 0)) ↔ ∀ i, P (x.obj i) := by
  rw [SSet.Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply,
    SSet.Subcomplex.ofSimplex_le_iff, mem_fullEnhancedSubcategory_obj_iff_forall_fin]

end dgNerve

namespace DGFullSubcategory

/-- The native dg nerve of a restriction commutes with the full-subcategory inclusion. -/
theorem restrict_mapDGNerve_comp_inclusion
    {D : Type u} [DGCategory R D] {Q : D → Prop}
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (hF : ∀ X, P X → Q (F.obj X)) :
    (restrict R F hF).mapDGNerve ≫ (inclusion (R := R)).mapDGNerve =
      (inclusion (R := R)).mapDGNerve ≫ F.mapDGNerve := by
  rw [← EnrichedFunctor.comp_mapDGNerve, restrict_comp_inclusion,
    EnrichedFunctor.comp_mapDGNerve]


variable (R P)

/-- The dg nerve of a full dg subcategory is the full enhanced subcategory of the ambient
dg nerve on the same objects. This is an isomorphism of simplicial sets in every degree. -/
def dgNerveIso :
    dgNerve R (DGFullSubcategory P) ≅
      ((dgNerve R C).fullEnhancedSubcategory (fun v ↦ P (v.obj 0)) : SSet) where
  hom := SSet.Subcomplex.lift (inclusion (R := R)).mapDGNerve <| by
    rw [SSet.range_le_fullEnhancedSubcategory_iff]
    intro y
    rw [CategoryTheory.EnrichedFunctor.mapDGNerve_app]
    -- Reduce the dg-nerve object wrapper to match the simplex-level object formula.
    erw [CategoryTheory.EnrichedFunctor.mapDGNerveSimplex_obj, inclusion_obj]
    exact (y.obj 0).property
  inv :=
    { app n := ↾fun x ↦ x.val.liftDGFullSubcategory
        ((dgNerve.mem_fullEnhancedSubcategory_obj_iff_forall_fin x.val).1 x.property)
      naturality _ _ α := by
        ext x
        exact x.val.liftDGFullSubcategory_map _ α.unop.toOrderHom }
  hom_inv_id := by
    ext n x
    -- Normalize component composition and the subtype lift before using the action lemma.
    change ((inclusion (R := R)).mapDGNerve.app n x).liftDGFullSubcategory _ = x
    simp only [CategoryTheory.EnrichedFunctor.mapDGNerve_app]
    exact x.liftDGFullSubcategory_mapDGNerveSimplex_inclusion
  inv_hom_id := by
    ext n x
    apply Subtype.ext
    -- Normalize component composition and the subtype lift before using the action lemma.
    change (inclusion (R := R)).mapDGNerve.app n (x.val.liftDGFullSubcategory _) = x.val
    exact (CategoryTheory.EnrichedFunctor.mapDGNerve_app (inclusion (R := R))
      (Δ := n) _).trans (x.val.mapDGNerveSimplex_inclusion_liftDGFullSubcategory _)

/-- The comparison identifies the inclusion of the full enhanced subcategory with the
dg nerve of the enriched inclusion. -/
@[reassoc (attr := simp)]
lemma dgNerveIso_hom_ι :
    (dgNerveIso R P).hom ≫ SSet.Subcomplex.ι _ =
      (inclusion (R := R) (P := P)).mapDGNerve := by
  dsimp only [dgNerveIso]
  exact SSet.Subcomplex.lift_ι _ _

/-- The inverse comparison identifies the dg inclusion with the full enhanced inclusion. -/
@[reassoc (attr := simp)]
lemma dgNerveIso_inv_mapDGNerve :
    (dgNerveIso R P).inv ≫ (inclusion (R := R) (P := P)).mapDGNerve =
      SSet.Subcomplex.ι _ := by
  rw [Iso.inv_comp_eq]
  exact (dgNerveIso_hom_ι R P).symm

/-- On simplices, the forward comparison applies the enriched inclusion. -/
@[simp]
lemma dgNerveIso_hom_app_coe (n : SimplexCategoryᵒᵖ)
    (x : (dgNerve R (DGFullSubcategory P)).obj n) :
    dsimp% ((dgNerveIso R P).hom.app n x).val =
      (inclusion (R := R) (P := P)).mapDGNerveSimplex x := by
  dsimp only [dgNerveIso]
  rw [SSet.Subcomplex.lift_app_coe]
  exact CategoryTheory.EnrichedFunctor.mapDGNerve_app _ x

/-- The inverse comparison lifts the objects and retains every coherence. -/
@[simp]
lemma dgNerveIso_inv_app (n : SimplexCategoryᵒᵖ)
    (x : ((dgNerve R C).fullEnhancedSubcategory
      (fun v ↦ P (v.obj 0))).obj n) :
    dsimp% (dgNerveIso R P).inv.app n x =
      x.val.liftDGFullSubcategory
        ((dgNerve.mem_fullEnhancedSubcategory_obj_iff_forall_fin x.val).1 x.property) :=
  (rfl)

/-- The nerve of a full dg inclusion is a monomorphism of simplicial sets. -/
instance mono_mapDGNerve_inclusion : Mono (inclusion (R := R) (P := P)).mapDGNerve := by
  rw [← dgNerveIso_hom_ι R P]
  infer_instance

variable {R P} in
/-- Lift a map into the dg nerve whose vertices all satisfy `P` to the dg nerve of the full
dg subcategory on `P`. -/
def liftDGNerve {A : SSet.{max u v}} (F : A ⟶ dgNerve R C)
    (hF : ∀ a : A _⦋0⦌, P ((F.app _ a).obj 0)) : A ⟶ dgNerve R (DGFullSubcategory P) :=
  SSet.Subcomplex.lift F ((SSet.range_le_fullEnhancedSubcategory_iff _ F).2 hF) ≫
    (dgNerveIso R P).inv

variable {R P} in
/-- Forgetting a lift to the full dg subcategory recovers the original map. -/
@[reassoc (attr := simp)]
lemma liftDGNerve_comp_mapDGNerve {A : SSet.{max u v}} (F : A ⟶ dgNerve R C)
    (hF : ∀ a : A _⦋0⦌, P ((F.app _ a).obj 0)) :
    liftDGNerve F hF ≫ (inclusion (R := R) (P := P)).mapDGNerve = F := by
  rw [liftDGNerve, Category.assoc, dgNerveIso_inv_mapDGNerve, SSet.Subcomplex.lift_ι]

variable {R P} in
/-- If `F` restricts along `g` to the map classifying a dg simplex `x`, then the lift of `F`
to the full dg subcategory restricts along `g` to the map classifying any simplex `y` lying
over `x`. -/
lemma comp_liftDGNerve_eq_yonedaEquiv_symm {A : SSet.{max u v}} {n : ℕ} {g : Δ[n] ⟶ A}
    {F : A ⟶ dgNerve R C} (hF : ∀ a : A _⦋0⦌, P ((F.app _ a).obj 0))
    {x : (dgNerve R C) _⦋n⦌} {y : (dgNerve R (DGFullSubcategory P)) _⦋n⦌}
    (hy : (inclusion (R := R)).mapDGNerveSimplex y = x) (h : g ≫ F = SSet.yonedaEquiv.symm x) :
    g ≫ liftDGNerve F hF = SSet.yonedaEquiv.symm y := by
  rw [← cancel_mono (inclusion (R := R) (P := P)).mapDGNerve, Category.assoc,
    liftDGNerve_comp_mapDGNerve, h, SSet.yonedaEquiv_symm_comp, EnrichedFunctor.mapDGNerve_app, hy]

/-- The nerve of a full dg inclusion is fully faithful on right mapping spaces. -/
instance isFullyFaithful_mapDGNerve_inclusion :
    SSet.IsFullyFaithful (inclusion (R := R) (P := P)).mapDGNerve := by
  rw [← dgNerveIso_hom_ι R P]
  infer_instance

end DGFullSubcategory

end

end TauCeti
