/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CWComplex
public import TauCeti.Topology.CWComplex.Classical.Sigma
public import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# The category of CW pairs

A topological pair `(X, A)` is a **CW pair** (`TopPair.isCWPair`) if `X` is Hausdorff and has a CW
structure for which the image of `A` is a subcomplex. As for `TauCeti.PointedCWHomotopyCat`, the
existence of the structure is a property and no structure is chosen. `TauCeti.CWPair` is the full
subcategory of `TopPair` on the CW pairs, closed under isomorphism: its morphisms are all
continuous maps of pairs, not only the cellular ones, and the subspace may be empty.

* `CWPair.absolute`, `CWPair.ofSubcomplex`, `CWPair.ofLE`: the pairs `(X, ∅)`, `(X, A)` and `(B, A)`
  for a CW complex `X` and subcomplexes `A ⊆ B`.
* `CWPair.ambient`, `CWPair.subspace`: the endofunctors `(X, A) ↦ (X, ∅)` and `(X, A) ↦ (A, ∅)`,
  with the natural maps `(A, ∅) ⟶ (X, ∅) ⟶ (X, A)`.
* `CWPair.excision`: for subcomplexes `A` and `B` of `X`, the inclusion `(A, A ∩ B) ⟶ (X, B)`.
* `CWPair.sigma`: the disjoint union of a family of CW pairs.
* `CWPair.pointed`: the pair `(X, *)` of a pointed CW complex.
* `CWPair.point`: the one-point space, with `CWPair.ambientToPoint : (X, ∅) ⟶ (*, ∅)` and the
  inclusion `CWPair.basepointι : (*, ∅) ⟶ (X, ∅)` of the basepoint of a pointed CW complex.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

/-- A topological pair `(X, A)` is a **CW pair** if `X` is Hausdorff and admits a CW structure on
the whole space for which `A` is a subcomplex. -/
def TopPair.isCWPair : ObjectProperty TopPair.{u} := fun P ↦
  ∃ (_ : T2Space P.fst) (_ : CWComplex (univ : Set P.fst))
    (A : CWComplex.Subcomplex (univ : Set P.fst)), (A : Set P.fst) = range P.map

lemma TopPair.isCWPair_iff (P : TopPair.{u}) :
    isCWPair P ↔ ∃ (_ : T2Space P.fst) (_ : CWComplex (univ : Set P.fst))
      (A : CWComplex.Subcomplex (univ : Set P.fst)), (A : Set P.fst) = range P.map :=
  Iff.rfl

namespace TopPair

open TauCeti

/-! ### Examples of CW pairs -/

/-- A pair is a CW pair if its ambient space is a CW complex and its subspace is closed and contains
every open cell it meets. The base `D` is empty, but only propositionally so. -/
private lemma isCWPair_of_openCell_subset {P : TopPair.{u}} [T2Space P.fst] {D : Set P.fst}
    (hD : D = ∅) [RelCWComplex (univ : Set P.fst) D] (hP : IsClosed (range P.map))
    (h : ∀ n (j : cell (univ : Set P.fst) n), ∀ x ∈ openCell n j, x ∈ range P.map →
      openCell n j ⊆ range P.map) : isCWPair P := by
  subst hD
  exact ⟨‹_›, RelCWComplex.toCWComplex _,
    Subcomplex.ofIsClosed hP (empty_subset _) (subset_univ _) fun n j ⟨x, hx, hxP⟩ ↦
      h n j x hx hxP, Subcomplex.coe_ofIsClosed ..⟩

/-- Being a CW pair is invariant under isomorphism of pairs: the CW structure is carried along the
homeomorphism of ambient spaces. -/
instance : isCWPair.{u}.IsClosedUnderIsomorphisms where
  of_iso {P Q} e h := by
    obtain ⟨_, _, A, hA⟩ := h
    let e₁ : P.fst ≃ₜ Q.fst := TopCat.homeoOfIso (proj₁.mapIso e)
    have hr (x : P.fst) : e₁ x ∈ range Q.map ↔ x ∈ A := by
      rw [← SetLike.mem_coe, hA]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨Hom.snd e.inv y, (Hom.w_apply e.inv y).trans ?_⟩
        rw [hy]
        exact e₁.symm_apply_apply x
      · rintro ⟨y, rfl⟩
        exact ⟨Hom.snd e.hom y, Hom.w_apply e.hom y⟩
    have hQ : range Q.map = e₁ '' A := Set.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := e₁.surjective y
      rw [hr, e₁.injective.mem_set_image, SetLike.mem_coe]
    have hC : e₁ '' univ = univ := image_univ_of_surjective e₁.surjective
    let _ : RelCWComplex (univ : Set Q.fst) ∅ :=
      e₁.isClosedEmbedding.relCWComplex hC (image_empty _)
    have : T2Space Q.fst := e₁.symm.isEmbedding.t2Space
    refine isCWPair_of_openCell_subset rfl (hQ ▸ e₁.isClosedMap _ A.closed)
      fun n j y hy hyQ z hz ↦ ?_
    obtain ⟨x, hx, rfl⟩ :=
      (e₁.isClosedEmbedding.openCell_relCWComplex hC (image_empty _) n j).subset hy
    obtain ⟨w, hw, rfl⟩ :=
      (e₁.isClosedEmbedding.openCell_relCWComplex hC (image_empty _) n j).subset hz
    exact (hr w).2 ((A.mem_I_iff_of_mem_openCell hw).1
      ((A.mem_I_iff_of_mem_openCell hx).2 ((hr x).1 hyQ)))

section Subcomplex

variable (X : TopCat.{u}) [T2Space X] [CWComplex (univ : Set X)]

lemma isCWPair_ofSubset (A : CWComplex.Subcomplex (univ : Set X)) :
    isCWPair (TopPair.ofSubset (A : Set X)) :=
  ⟨‹_›, ‹_›, A, range_ofSubset_map.symm⟩

lemma isCWPair_ofTopCat : isCWPair (TopPair.ofTopCat X) :=
  ⟨‹_›, ‹_›, ⊥, Subcomplex.coe_bot.trans (range_eq_empty (ι := PEmpty) _).symm⟩

variable {X}

/-- Nested subcomplexes `A ⊆ B` of a CW complex form a CW pair `(B, A)`. -/
lemma isCWPair_ofInclusion {A B : CWComplex.Subcomplex (univ : Set X)}
    (h : (A : Set X) ⊆ B) : isCWPair (TopPair.ofInclusion h) := by
  let _ := (toRelativeCWComplex (B : Set X)).toRelCWComplex
  let A' : Subcomplex (B : Set X) := Subcomplex.ofLE (F := A) (E := B) h
  have hA (x : (B : Set X)) : (x : X) ∈ A' ↔ x ∈ range (TopPair.ofInclusion h).map := by
    rw [range_ofInclusion_map, ← SetLike.mem_coe,
      show (A' : Set X) = A from Subcomplex.coe_ofLE _, mem_preimage]
  refine @isCWPair_of_openCell_subset (TopPair.ofInclusion h) (inferInstanceAs (T2Space B)) _
    (range_eq_empty _) ‹_› ?_ ?_
  · rw [range_ofInclusion_map]
    exact A.closed.preimage continuous_subtypeVal
  · -- The open cells of `B` as a space are the open cells of `B` in `X`.
    rintro n j _ ⟨x, hx, rfl⟩ hxA _ ⟨y, hy, rfl⟩
    have key (z) (hz : z ∈ Metric.ball (0 : Fin n → ℝ) 1) :
        (RelCWComplex.map (C := (univ : Set (B : Set X))) n j z : X) ∈
          openCell (C := (B : Set X)) n
            ((toRelativeCWComplex (B : Set X)).toRelCWComplexCellEquiv n j) :=
      ⟨z, hz, (categoricalRoundTrip_map_apply (B : Set X) n j
        ⟨z, Metric.ball_subset_closedBall hz⟩).symm⟩
    exact (hA _).1 ((A'.mem_I_iff_of_mem_openCell (key y hy)).1
      ((A'.mem_I_iff_of_mem_openCell (key x hx)).2 ((hA _).2 hxA)))

end Subcomplex

lemma isCWPair_ofTopCat_fst {P : TopPair.{u}} (h : isCWPair P) :
    isCWPair (TopPair.ofTopCat P.fst) := by
  obtain ⟨_, _, _, -⟩ := h
  exact isCWPair_ofTopCat _

lemma isCWPair_ofTopCat_snd {P : TopPair.{u}} (h : isCWPair P) :
    isCWPair (TopPair.ofTopCat P.snd) := by
  obtain ⟨_, _, A, hA⟩ := h
  let e : (A : Set P.fst) ≃ₜ P.snd :=
    (Homeomorph.setCongr hA).trans P.isEmbedding_map.toHomeomorph.symm
  have hC : e '' univ = univ := image_univ_of_surjective e.surjective
  let _ := cwComplexUniv (A : Set P.fst)
  let _ : RelCWComplex (univ : Set P.snd) ∅ :=
    e.isClosedEmbedding.relCWComplex hC (image_empty _)
  let _ : CWComplex (univ : Set P.snd) := RelCWComplex.toCWComplex _
  have : T2Space P.snd := e.symm.isEmbedding.t2Space
  exact isCWPair_ofTopCat _

/-- A disjoint union of CW pairs is a CW pair. -/
lemma isCWPair_sigma {ι : Type u} {P : ι → TopPair.{u}} (h : ∀ i, isCWPair (P i)) :
    isCWPair (TopPair.sigma P) := by
  choose _ _ A hA using h
  have hP (x : Σ i, (P i).fst) : x ∈ range (TopPair.sigma P).map ↔ x.2 ∈ A x.1 := by
    rw [mem_range_sigma_map, ← hA, SetLike.mem_coe]
  refine @isCWPair_of_openCell_subset (TopPair.sigma P) (inferInstanceAs (T2Space (Σ i, (P i).fst)))
    ∅ rfl (inferInstanceAs (RelCWComplex (univ : Set (Σ i, (P i).fst)) ∅))
    (isClosed_sigma_iff.2 fun i ↦ ?_) fun n j x hx hxS y hy ↦ ?_
  · convert (A i).closed using 1
    exact Set.ext fun x ↦ hP ⟨i, x⟩
  · obtain ⟨⟨i, c⟩, rfl⟩ := (CWComplex.sigmaUnivCellEquiv n).symm.surjective j
    obtain ⟨x, hx', rfl⟩ := (CWComplex.openCell_sigmaUniv n i c).subset hx
    obtain ⟨y, hy', rfl⟩ := (CWComplex.openCell_sigmaUniv n i c).subset hy
    exact (hP _).2 (((A i).mem_I_iff_of_mem_openCell hy').1
      (((A i).mem_I_iff_of_mem_openCell hx').2 ((hP _).1 hxS)))

/-- The pair `(X, *)` of a pointed CW complex is a CW pair. -/
lemma isCWPair_toTopPair {X : BasedTopologicalSpace.{u}} (h : BasedTopologicalSpace.isPointedCW X) :
    isCWPair (BasedTopologicalSpace.toTopPair.obj X) := by
  obtain ⟨h₁, h₂, hX⟩ := (BasedTopologicalSpace.isPointedCW_iff X).1 h
  exact ⟨h₁, h₂, singletonSubcomplex (X := X.carrier) hX,
    (coe_singletonSubcomplex (X := X.carrier) hX).trans (range_const (ι := PUnit)).symm⟩

end TopPair

namespace TauCeti

/-- The category of **CW pairs** and all continuous maps of pairs. -/
abbrev CWPair : Type (u + 1) := TopPair.isCWPair.{u}.FullSubcategory

namespace CWPair

open TopPair

/-! ### The objects -/

section Subcomplex

variable (X : TopCat.{u}) [T2Space X] [CWComplex (univ : Set X)]

/-- The CW pair `(X, A)` of a Hausdorff CW complex and a subcomplex. -/
abbrev ofSubcomplex (A : CWComplex.Subcomplex (univ : Set X)) : CWPair.{u} :=
  ⟨TopPair.ofSubset (A : Set X), isCWPair_ofSubset X A⟩

/-- The CW pair `(X, ∅)` of a Hausdorff CW complex. -/
abbrev absolute : CWPair.{u} :=
  ⟨TopPair.ofTopCat X, isCWPair_ofTopCat X⟩

variable {X}

/-- The CW pair `(B, A)` of nested subcomplexes `A ⊆ B` of a CW complex. -/
abbrev ofLE {A B : CWComplex.Subcomplex (univ : Set X)} (h : (A : Set X) ⊆ B) : CWPair.{u} :=
  ⟨TopPair.ofInclusion h, isCWPair_ofInclusion h⟩

/-- For subcomplexes `A` and `B` of a CW complex `X`, the inclusion of CW pairs
`(A, A ∩ B) ⟶ (X, B)`. When `A ∪ B = X` it is the excision map of the axioms. -/
def excision (A B : CWComplex.Subcomplex (univ : Set X)) :
    ofLE (A := A ⊓ B) (B := A) inter_subset_left ⟶ ofSubcomplex X B :=
  ObjectProperty.homMk <| TopPair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨x.val, x.property.2⟩, by fun_prop⟩)

@[simp]
lemma excision_hom_fst_apply (A B : CWComplex.Subcomplex (univ : Set X)) (x : (A : Set X)) :
    Hom.fst (excision A B).hom x = (x : X) := (rfl)

/-- On subspaces, excision is the inclusion of `A ∩ B` into `B`. This is an equation of morphisms,
since `simp` rewrites the type of `Hom.snd (excision A B).hom x`. -/
@[simp]
lemma excision_hom_snd (A B : CWComplex.Subcomplex (univ : Set X)) :
    Hom.snd (excision A B).hom = TopCat.ofHom ⟨fun x ↦ ⟨x.val, x.property.2⟩, by fun_prop⟩ := (rfl)

end Subcomplex

/-! ### Functors

The bodies of `ambient`, `subspace` and `pointed` are exposed: the types of the maps below, and of
the lemmas computing the functors on maps, use the values of these functors on objects. -/

/-- The endofunctor `(X, A) ↦ (X, ∅)` of CW pairs. -/
@[expose] def ambient : CWPair.{u} ⥤ CWPair.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ proj₁ ⋙ incl) fun X ↦ isCWPair_ofTopCat_fst X.property

@[simp]
lemma ambient_obj_obj (X : CWPair.{u}) : (ambient.obj X).obj = TopPair.ofTopCat X.obj.fst := rfl

@[simp]
lemma ambient_map_hom {X Y : CWPair.{u}} (f : X ⟶ Y) :
    (ambient.map f).hom = incl.map (Hom.fst f.hom) := rfl

/-- The endofunctor `(X, A) ↦ (A, ∅)` of CW pairs. -/
@[expose] def subspace : CWPair.{u} ⥤ CWPair.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ proj₂ ⋙ incl) fun X ↦ isCWPair_ofTopCat_snd X.property

@[simp]
lemma subspace_obj_obj (X : CWPair.{u}) : (subspace.obj X).obj = TopPair.ofTopCat X.obj.snd := rfl

@[simp]
lemma subspace_map_hom {X Y : CWPair.{u}} (f : X ⟶ Y) :
    (subspace.map f).hom = incl.map (Hom.snd f.hom) := rfl

/-- The natural inclusion `(A, ∅) ⟶ (X, ∅)`. -/
def subspaceι : subspace.{u} ⟶ ambient where
  app X := ObjectProperty.homMk (incl.map X.obj.map)
  naturality X Y f := by
    refine ObjectProperty.hom_ext _ ?_
    exact (incl.map_comp _ _).symm.trans
      ((congrArg incl.map (TopPair.Hom.w f.hom)).trans (incl.map_comp _ _))

@[simp]
lemma subspaceι_app_hom (X : CWPair.{u}) : (subspaceι.app X).hom = incl.map X.obj.map := (rfl)

/-- The natural map `(X, ∅) ⟶ (X, A)`, the identity of `X`. -/
def ambientπ : ambient.{u} ⟶ 𝟭 _ where
  app X := ObjectProperty.homMk X.obj.j
  naturality _ _ f := ObjectProperty.hom_ext _ (inclAdjProj₁.counit.naturality f.hom)

@[simp]
lemma ambientπ_app_hom (X : CWPair.{u}) : (ambientπ.app X).hom = X.obj.j := (rfl)

section Sigma

variable {ι : Type u} (X : ι → CWPair.{u})

/-- The disjoint union of a family of CW pairs. -/
abbrev sigma : CWPair.{u} :=
  ⟨TopPair.sigma fun i ↦ (X i).obj, isCWPair_sigma fun i ↦ (X i).property⟩

/-- The inclusion of a summand into the disjoint union. -/
abbrev sigmaι (i : ι) : X i ⟶ sigma X :=
  ObjectProperty.homMk (TopPair.sigmaι (fun i ↦ (X i).obj) i)

/-- The disjoint union is the coproduct of CW pairs. -/
def sigmaIsColimit : IsColimit (Cofan.mk (sigma X) (sigmaι X)) :=
  isColimitOfReflects (ObjectProperty.ι _)
    ((isColimitMapCoconeCofanMkEquiv _ _ _).symm (TopPair.sigmaCofanIsColimit fun i ↦ (X i).obj))

end Sigma

/-- The functor `X ↦ (X, *)` from pointed CW complexes and based maps to CW pairs. -/
@[expose] def pointed : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory ⥤ CWPair.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ BasedTopologicalSpace.toTopPair)
    fun X ↦ isCWPair_toTopPair X.property

@[simp]
lemma pointed_obj_obj (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (pointed.obj X).obj = BasedTopologicalSpace.toTopPair.obj X.obj := rfl

@[simp]
lemma pointed_map_hom {X Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory} (f : X ⟶ Y) :
    (pointed.map f).hom = BasedTopologicalSpace.toTopPair.map f.hom := rfl

/-- The one-point space with empty subspace, a CW pair. -/
abbrev point : CWPair.{u} := absolute (TopCat.of PUnit.{u + 1})

/-- The subspace of the pair `(X, *)` is a point. -/
@[simp]
lemma subspace_obj_pointed_obj (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    subspace.obj (pointed.obj X) = point := rfl

/-- The map `(X, ∅) ⟶ (*, ∅)` to a point, for the ambient space `X` of a CW pair. -/
def ambientToPoint (X : CWPair.{u}) : ambient.obj X ⟶ point :=
  ObjectProperty.homMk (incl.map (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)))

@[simp]
lemma ambientToPoint_hom (X : CWPair.{u}) : (ambientToPoint X).hom =
    incl.map (TopCat.ofHom (ContinuousMap.const X.obj.fst PUnit.unit)) := (rfl)

/-- The map to a point is natural. -/
@[reassoc (attr := simp)]
lemma ambient_map_comp_ambientToPoint {X Y : CWPair.{u}} (f : X ⟶ Y) :
    ambient.map f ≫ ambientToPoint Y = ambientToPoint X :=
  ObjectProperty.hom_ext _ <| (incl.map_comp _ _).symm.trans <|
    congrArg incl.map (TopCat.isTerminalPUnit.hom_ext _ _)

/-- The inclusion `(*, ∅) ⟶ (X, ∅)` of the basepoint of a pointed CW complex. -/
def basepointι (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    point ⟶ ambient.obj (pointed.obj X) :=
  ObjectProperty.homMk (incl.map (TopCat.ofHom (ContinuousMap.const _ X.obj.basepoint)))

@[simp]
lemma basepointι_hom (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    (basepointι X).hom =
      incl.map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} X.obj.basepoint)) := (rfl)

/-- The inclusion of the basepoint is the inclusion of the subspace of the pair `(X, *)`. The
pair `subspace.obj (pointed.obj X)` is `point` by definition, since the subspace of
`BasedTopologicalSpace.toTopPair.obj X` is `PUnit`; the statement uses this. -/
@[simp]
lemma subspaceι_app_pointed (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    subspaceι.app (pointed.obj X) = basepointι X := (rfl)

/-- A based map is the identity on the basepoint. As in `subspaceι_app_pointed`, the subspace of
the pair `(X, *)` is `point` by definition. -/
@[simp]
lemma subspace_map_pointed_map {X Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory}
    (f : X ⟶ Y) : subspace.map (pointed.map f) = 𝟙 point :=
  ObjectProperty.hom_ext _ <|
    (congrArg incl.map (TopCat.isTerminalPUnit.hom_ext _ _)).trans (incl.map_id _)

/-- The inclusion of the basepoint is natural in based maps. -/
@[reassoc (attr := simp)]
lemma basepointι_comp_ambient_map {X Y : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory}
    (f : X ⟶ Y) : basepointι X ≫ ambient.map (pointed.map f) = basepointι Y :=
  ObjectProperty.hom_ext _ <| (incl.map_comp _ _).symm.trans <| congrArg incl.map <|
    TopCat.hom_ext <| ContinuousMap.ext fun x ↦
      (Hom.w_apply (BasedTopologicalSpace.toTopPair.map f.hom) x).symm

@[reassoc (attr := simp)]
lemma basepointι_comp_ambientToPoint (X : BasedTopologicalSpace.isPointedCW.{u}.FullSubcategory) :
    basepointι X ≫ ambientToPoint (pointed.obj X) = 𝟙 point :=
  ObjectProperty.hom_ext _ <| (incl.map_comp _ _).symm.trans <|
    (congrArg incl.map (TopCat.isTerminalPUnit.hom_ext _ _)).trans (incl.map_id _)

end CWPair

end TauCeti
