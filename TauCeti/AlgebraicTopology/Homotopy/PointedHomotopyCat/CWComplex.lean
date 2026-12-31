/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.ReducedSuspension
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.WedgeSum
public import TauCeti.Topology.Category.BasedTopologicalSpace.PairQuotient
public import TauCeti.Topology.CWComplex.Classical.Image
public import TauCeti.Topology.CWComplex.Classical.PairQuotient
public import TauCeti.Topology.CWComplex.Classical.ReducedSuspension
public import TauCeti.Topology.CWComplex.Classical.WedgeSum.Basic
public import TauCeti.Topology.CWComplex.Comparison

/-!
# The pointed homotopy category of pointed CW complexes

A based space is a **pointed CW complex** (`TauCeti.BasedTopologicalSpace.isPointedCW`) when it is
Hausdorff and carries a classical CW structure on the whole space in which its basepoint is a
`0`-cell. Only the existence of such a structure is recorded: morphisms are all based maps, so
the choice of cells plays no role in the homotopy category. The property is invariant under
homeomorphisms preserving the basepoints
(`TauCeti.BasedTopologicalSpace.isPointedCW_of_homeomorph`), and such a homeomorphism is an
isomorphism of `TauCeti.PointedCWHomotopyCat` (`TauCeti.PointedCWHomotopyCat.isoOfHomeo`).

The full subcategory of the pointed homotopy category on these spaces is
`TauCeti.PointedCWHomotopyCat`. It is the domain of reduced cohomology theories, and it is closed
under the operations their axioms use:

* reduced suspension, giving the endofunctor `TauCeti.PointedCWHomotopyCat.reducedSuspension`;
* wedge sums of arbitrary families (`TauCeti.PointedCWHomotopyCat.wedge`), which are the
  coproducts of `TauCeti.PointedCWHomotopyCat` (`TauCeti.PointedCWHomotopyCat.wedgeIsColimit`);
* for a Hausdorff CW complex `X` based at a `0`-cell and a subcomplex `A` containing the
  basepoint, the subcomplex `A` and the quotient `X/A`, with the maps `A → X → X/A` of the
  cofiber sequence of the pair (`TauCeti.PointedCWHomotopyCat.ofSubcomplexι`,
  `TauCeti.PointedCWHomotopyCat.pairQuotientπ`), whose composite is the class of the
  basepoint-constant map (`TauCeti.PointedCWHomotopyCat.ofSubcomplexι_comp_pairQuotientπ`), and
  the inclusions `A → B` of subcomplexes `A ≤ B`, which contain the basepoint
  (`TauCeti.PointedCWHomotopyCat.ofSubcomplexHomOfLE`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (operations on
  CW complexes) and Section 4.E, p. 448 (reduced cohomology theories on pointed CW complexes).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace BasedTopologicalSpace

/-- A based space is a **pointed CW complex** if it is Hausdorff and admits a CW structure on the
whole space in which the basepoint is a `0`-cell. -/
def isPointedCW : ObjectProperty BasedTopologicalSpace.{u} := fun X ↦
  ∃ (_ : T2Space X.carrier) (_ : CWComplex (univ : Set X.carrier)),
    X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1

lemma isPointedCW_iff (X : BasedTopologicalSpace.{u}) :
    isPointedCW X ↔ ∃ (_ : T2Space X.carrier) (_ : CWComplex (univ : Set X.carrier)),
      X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1 :=
  Iff.rfl

/-- A Hausdorff CW complex based at a `0`-cell is a pointed CW complex. -/
lemma isPointedCW_of_cwComplex (X : BasedTopologicalSpace.{u}) [T2Space X.carrier]
    [CWComplex (univ : Set X.carrier)] (hX : X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1) :
    isPointedCW X :=
  ⟨‹_›, ‹_›, hX⟩

/-- A based space homeomorphic to a pointed CW complex by a homeomorphism preserving the basepoints
is a pointed CW complex: the CW structure is carried along the homeomorphism. -/
lemma isPointedCW_of_homeomorph {X Y : BasedTopologicalSpace.{u}} (hX : isPointedCW X)
    (e : X.carrier ≃ₜ Y.carrier) (he : e X.basepoint = Y.basepoint) : isPointedCW Y := by
  obtain ⟨_, _, h⟩ := hX
  have hC : e '' univ = univ := image_univ_of_surjective e.surjective
  have hD : e '' ∅ = ∅ := image_empty _
  let _ : RelCWComplex (univ : Set Y.carrier) ∅ := e.isClosedEmbedding.relCWComplex hC hD
  let _ : CWComplex (univ : Set Y.carrier) := RelCWComplex.toCWComplex _
  have : T2Space Y.carrier := e.symm.isEmbedding.t2Space
  refine ⟨inferInstance, inferInstance, ?_⟩
  -- The `0`-skeleton of `Y` is the image of that of `X`.
  rw [← SetLike.mem_coe, e.isClosedEmbedding.coe_skeletonLT_relCWComplex hC hD 1, ← he]
  exact mem_image_of_mem e h

/-- A wedge sum of pointed CW complexes is a pointed CW complex. -/
lemma isPointedCW_wedgeSum {ι : Type u} {X : ι → BasedTopologicalSpace.{u}}
    (hX : ∀ i, isPointedCW (X i)) : isPointedCW (wedgeSum X) := by
  choose t2 cw hcw using hX
  have : ∀ i, Fact ((X i).basepoint ∈ skeletonLT (univ : Set (X i).carrier) 1) := fun i ↦ ⟨hcw i⟩
  exact ⟨inferInstanceAs (T2Space (WedgeSum fun i ↦ (X i).basepoint)), WedgeSum.cwComplex,
    WedgeSum.base_mem_skeletonLT_one⟩

/-- The reduced suspension of a pointed CW complex is a pointed CW complex. -/
lemma isPointedCW_reducedSuspension {X : BasedTopologicalSpace.{u}} (hX : isPointedCW X) :
    isPointedCW (reducedSuspension.obj X) := by
  obtain ⟨_, _, h⟩ := hX
  have : Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1) := ⟨h⟩
  exact ⟨inferInstanceAs (T2Space (ReducedSuspension X.carrier X.basepoint)),
    ReducedSuspension.cwComplex, ReducedSuspension.basepoint_mem_skeletonLT_one⟩

section Pair

variable (X : BasedTopologicalSpace.{u}) [T2Space X.carrier] [CWComplex (univ : Set X.carrier)]

/-- The quotient `X/A` of a Hausdorff CW complex by a subcomplex is a pointed CW complex. -/
lemma isPointedCW_pairQuotient (A : CWComplex.Subcomplex (univ : Set X.carrier)) :
    isPointedCW (pairQuotient X A) :=
  ⟨inferInstanceAs (T2Space (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotient),
    inferInstanceAs (CWComplex
      (univ : Set (TopPair.ofSubset (X := TopCat.of X.carrier) A).ordinaryPairQuotient)),
    A.instFactBasepointMemSkeletonLTOneOrdinaryPairQuotient.out⟩

/-- A subcomplex `A` of a Hausdorff CW complex `X` based at a `0`-cell, containing the basepoint,
is itself a pointed CW complex. -/
lemma isPointedCW_ofSubset (hX : X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)
    (A : CWComplex.Subcomplex (univ : Set X.carrier)) (hA : X.basepoint ∈ A) :
    isPointedCW (ofSubset X A hA) := by
  refine ⟨inferInstanceAs (T2Space (A : Set X.carrier)), cwComplexUniv (A : Set X.carrier), ?_⟩
  -- The basepoint lies in a `0`-cell of `X`, which is a cell of `A` since its open cell meets `A`.
  obtain ⟨m, hm, j, hj⟩ := CWComplex.mem_skeletonLT_iff.1 hX
  have hA' : X.basepoint ∈ skeletonLT (A : Set X.carrier) 1 :=
    CWComplex.mem_skeletonLT_iff.2 ⟨m, hm, ⟨j, (A.mem_I_iff_of_mem_openCell hj).2 hA⟩, hj⟩
  -- The skeleta of `cwComplexUniv A` are those of `A`, read in the subtype.
  let _ := cwComplexUniv (A : Set X.carrier)
  have h : Subtype.val '' (skeletonLT (univ : Set (A : Set X.carrier)) 1 : Set (A : Set X.carrier))
      = skeletonLT (A : Set X.carrier) 1 := by
    exact_mod_cast image_cwComplexUniv_skeletonLT (A : Set X.carrier) 1
  rw [← SetLike.mem_coe, ← h] at hA'
  obtain ⟨x, hx, hxA⟩ := hA'
  obtain rfl : x = ⟨X.basepoint, hA⟩ := Subtype.ext hxA
  exact hx

end Pair

end BasedTopologicalSpace

namespace PointedHomotopyCat

/-- The objects of the pointed homotopy category that are pointed CW complexes. -/
@[expose] def isPointedCW : ObjectProperty PointedHomotopyCat.{u} := fun X ↦
  BasedTopologicalSpace.isPointedCW X.as

end PointedHomotopyCat

/-- The **pointed homotopy category of pointed CW complexes**: the full subcategory of the pointed
homotopy category on the Hausdorff CW complexes based at a `0`-cell. -/
abbrev PointedCWHomotopyCat : Type (u + 1) :=
  PointedHomotopyCat.isPointedCW.{u}.FullSubcategory

namespace PointedCWHomotopyCat

open BasedTopologicalSpace

/-- A pointed CW complex, as an object of `TauCeti.PointedCWHomotopyCat`. -/
abbrev of (X : BasedTopologicalSpace.{u}) (hX : isPointedCW X) : PointedCWHomotopyCat.{u} :=
  ⟨PointedHomotopyCat.quotient.obj X, hX⟩

/-- The pointed homotopy class of a based map between pointed CW complexes. -/
abbrev homMk {X Y : BasedTopologicalSpace.{u}} {hX : isPointedCW X} {hY : isPointedCW Y}
    (f : X ⟶ Y) : of X hX ⟶ of Y hY :=
  ObjectProperty.homMk (PointedHomotopyCat.quotient.map f)

/-- The class of the identity is the identity. The identity of `X` is written
`BasedTopologicalSpace.Hom.id X`, the simp normal form of `𝟙 X`. -/
@[simp]
lemma homMk_id {X : BasedTopologicalSpace.{u}} (hX : isPointedCW X) :
    homMk (hX := hX) (hY := hX) (BasedTopologicalSpace.Hom.id X) = 𝟙 (of X hX) :=
  ObjectProperty.hom_ext _ (PointedHomotopyCat.quotient.map_id X)

/-- The class of a composite is the composite of the classes. The composite `f ≫ g` is written
`BasedTopologicalSpace.Hom.comp g f`, its simp normal form. -/
@[simp]
lemma homMk_comp {X Y Z : BasedTopologicalSpace.{u}} {hX : isPointedCW X} {hY : isPointedCW Y}
    {hZ : isPointedCW Z} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homMk (hX := hX) (hY := hZ) (BasedTopologicalSpace.Hom.comp g f) =
      homMk (hY := hY) f ≫ homMk g :=
  ObjectProperty.hom_ext _ (PointedHomotopyCat.quotient.map_comp f g)

/-- Two based maps between pointed CW complexes have the same class exactly when they are
homotopic relative to the basepoint. -/
lemma homMk_eq_homMk_iff {X Y : BasedTopologicalSpace.{u}} {hX : isPointedCW X}
    {hY : isPointedCW Y} (f g : X ⟶ Y) :
    homMk (hX := hX) (hY := hY) f = homMk g ↔
      f.toContinuousMap.HomotopicRel g.toContinuousMap {X.basepoint} :=
  ObjectProperty.hom_ext_iff.trans (PointedHomotopyCat.quotient_map_eq_iff f g)

/-- The isomorphism of pointed CW complexes given by a homeomorphism preserving the basepoints. -/
def isoOfHomeo {X Y : BasedTopologicalSpace.{u}} {hX : isPointedCW X} {hY : isPointedCW Y}
    (e : X.carrier ≃ₜ Y.carrier) (he : e X.basepoint = Y.basepoint) : of X hX ≅ of Y hY where
  hom := homMk ⟨⟨e, e.continuous⟩, he⟩
  inv := homMk ⟨⟨e.symm, e.symm.continuous⟩, e.symm_apply_eq.2 he.symm⟩
  hom_inv_id := by
    rw [← homMk_comp, ← homMk_id]
    exact congrArg homMk (BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun _ ↦ by simp))
  inv_hom_id := by
    rw [← homMk_comp, ← homMk_id]
    exact congrArg homMk (BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun _ ↦ by simp))

@[simp]
lemma isoOfHomeo_hom {X Y : BasedTopologicalSpace.{u}} {hX : isPointedCW X}
    {hY : isPointedCW Y} (e : X.carrier ≃ₜ Y.carrier) (he : e X.basepoint = Y.basepoint) :
    (isoOfHomeo (hX := hX) (hY := hY) e he).hom = homMk ⟨⟨e, e.continuous⟩, he⟩ :=
  (rfl)

@[simp]
lemma isoOfHomeo_inv {X Y : BasedTopologicalSpace.{u}} {hX : isPointedCW X}
    {hY : isPointedCW Y} (e : X.carrier ≃ₜ Y.carrier) (he : e X.basepoint = Y.basepoint) :
    (isoOfHomeo (hX := hX) (hY := hY) e he).inv =
      homMk ⟨⟨e.symm, e.symm.continuous⟩, e.symm_apply_eq.2 he.symm⟩ :=
  (rfl)

/-- Every morphism of `TauCeti.PointedCWHomotopyCat` is the class of a based map. -/
lemma homMk_surjective {X Y : BasedTopologicalSpace.{u}} {hX : isPointedCW X}
    {hY : isPointedCW Y} (f : of X hX ⟶ of Y hY) : ∃ g : X ⟶ Y, homMk g = f :=
  let ⟨g, hg⟩ := PointedHomotopyCat.quotient.map_surjective f.hom
  ⟨g, ObjectProperty.hom_ext _ hg⟩

/-! ### Reduced suspension -/

/-- The **reduced suspension** endofunctor of `TauCeti.PointedCWHomotopyCat`, restricting the
reduced suspension of the pointed homotopy category. -/
@[expose] def reducedSuspension : PointedCWHomotopyCat.{u} ⥤ PointedCWHomotopyCat.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ PointedHomotopyCat.reducedSuspension)
    fun X ↦ isPointedCW_reducedSuspension X.property

@[simp]
lemma reducedSuspension_obj_of (X : BasedTopologicalSpace.{u}) (hX : isPointedCW X) :
    reducedSuspension.obj (of X hX) =
      of (BasedTopologicalSpace.reducedSuspension.obj X) (isPointedCW_reducedSuspension hX) :=
  (rfl)

@[simp]
lemma reducedSuspension_map_homMk {X Y : BasedTopologicalSpace.{u}} {hX : isPointedCW X}
    {hY : isPointedCW Y} (f : X ⟶ Y) :
    reducedSuspension.map (homMk (hX := hX) (hY := hY) f) =
      homMk (BasedTopologicalSpace.reducedSuspension.map f) :=
  (rfl)

/-! ### Wedge sums -/

section Wedge

variable {ι : Type u} (X : ι → PointedCWHomotopyCat.{u})

/-- The **wedge sum** of a family of pointed CW complexes. -/
abbrev wedge : PointedCWHomotopyCat.{u} :=
  of (wedgeSum fun i ↦ (X i).obj.as) (isPointedCW_wedgeSum fun i ↦ (X i).property)

/-- The inclusion of a summand into the wedge sum. -/
abbrev wedgeι (i : ι) : X i ⟶ wedge X :=
  ObjectProperty.homMk (PointedHomotopyCat.quotient.map (wedgeSumι (fun i ↦ (X i).obj.as) i))

/-- **The wedge sum is the coproduct** in `TauCeti.PointedCWHomotopyCat`, with the classes of the
inclusions of the summands as coprojections. -/
def wedgeIsColimit : IsColimit (Cofan.mk (wedge X) (wedgeι X)) :=
  isColimitOfReflects (ObjectProperty.ι _)
    ((isColimitMapCoconeCofanMkEquiv _ _ _).symm
      (PointedHomotopyCat.wedgeSumCofanIsColimit fun i ↦ (X i).obj.as))

variable {X} {Y : ι → PointedCWHomotopyCat.{u}}

/-- The map of wedges induced by a family of pointed homotopy classes. -/
def wedgeMap (f : ∀ i, X i ⟶ Y i) : wedge X ⟶ wedge Y :=
  (wedgeIsColimit X).map (Cofan.mk (wedge Y) (wedgeι Y)) (Discrete.natTrans fun i ↦ f i.as)

/-- On each summand the map of wedges acts by the corresponding member of the family. -/
@[reassoc (attr := simp)]
lemma wedgeι_wedgeMap (f : ∀ i, X i ⟶ Y i) (i : ι) :
    wedgeι X i ≫ wedgeMap f = f i ≫ wedgeι Y i :=
  (wedgeIsColimit X).ι_map (Cofan.mk (wedge Y) (wedgeι Y)) (Discrete.natTrans fun j ↦ f j.as) ⟨i⟩

/-- The wedge of identity maps is the identity. -/
@[simp]
lemma wedgeMap_id : wedgeMap (fun i ↦ 𝟙 (X i)) = 𝟙 (wedge X) := by
  refine (wedgeIsColimit X).hom_ext fun ⟨i⟩ ↦ ?_
  simp

/-- Composing maps of wedges amounts to composing on each summand. -/
@[reassoc (attr := simp)]
lemma wedgeMap_comp_wedgeMap {Z : ι → PointedCWHomotopyCat.{u}}
    (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    wedgeMap f ≫ wedgeMap g = wedgeMap (fun i ↦ f i ≫ g i) := by
  refine (wedgeIsColimit X).hom_ext fun ⟨i⟩ ↦ ?_
  simp

instance : HasCoproducts.{u} PointedCWHomotopyCat.{u} :=
  hasCoproducts_of_colimit_cofans _ fun X ↦ wedgeIsColimit X

end Wedge

/-! ### The cofiber sequence of a CW pair -/

section Pair

variable (X : BasedTopologicalSpace.{u}) [T2Space X.carrier] [CWComplex (univ : Set X.carrier)]
  [hX : Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)]
  (A : CWComplex.Subcomplex (univ : Set X.carrier)) (hA : X.basepoint ∈ A)

/-- A Hausdorff CW complex based at a `0`-cell, as an object of `TauCeti.PointedCWHomotopyCat`. -/
abbrev ofCWComplex : PointedCWHomotopyCat.{u} :=
  of X (isPointedCW_of_cwComplex X hX.out)

/-- A subcomplex containing the basepoint, as an object of `TauCeti.PointedCWHomotopyCat`. -/
abbrev ofSubcomplex : PointedCWHomotopyCat.{u} :=
  of (ofSubset X A hA) (isPointedCW_ofSubset X hX.out A hA)

/-- The inclusion `A ⟶ X` of a subcomplex containing the basepoint. -/
abbrev ofSubcomplexι : ofSubcomplex X A hA ⟶ ofCWComplex X :=
  homMk (ofSubsetι X hA)

/-- The quotient `X/A` of a CW complex by a subcomplex, as an object of
`TauCeti.PointedCWHomotopyCat`. -/
abbrev pairQuotient : PointedCWHomotopyCat.{u} :=
  of (BasedTopologicalSpace.pairQuotient X A) (isPointedCW_pairQuotient X A)

/-- The collapse map `X ⟶ X/A` of a CW pair whose subcomplex contains the basepoint. -/
abbrev pairQuotientπ : ofCWComplex X ⟶ pairQuotient X A :=
  homMk (BasedTopologicalSpace.pairQuotientπ X hA)

/-- The composite `A ⟶ X ⟶ X/A` of the cofiber sequence of a CW pair is the class of the
basepoint-constant map. -/
@[reassoc]
lemma ofSubcomplexι_comp_pairQuotientπ :
    ofSubcomplexι X A hA ≫ pairQuotientπ X A hA =
      homMk ⟨ContinuousMap.const _ (BasedTopologicalSpace.pairQuotient X A).basepoint, rfl⟩ := by
  rw [← homMk_comp, ← comp_eq_hom_comp, ofSubsetι_comp_pairQuotientπ]

variable {A} in
/-- The inclusion of a subcomplex containing the basepoint into a larger one. -/
def ofSubcomplexHomOfLE {B : CWComplex.Subcomplex (univ : Set X.carrier)} (h : A ≤ B) :
    ofSubcomplex X A hA ⟶ ofSubcomplex X B (h hA) :=
  homMk ⟨ContinuousMap.inclusion h, rfl⟩

variable {A} in
/-- The morphism `TauCeti.PointedCWHomotopyCat.ofSubcomplexHomOfLE` is the pointed homotopy class of
the inclusion of subspaces. -/
theorem ofSubcomplexHomOfLE_def {B : CWComplex.Subcomplex (univ : Set X.carrier)} (h : A ≤ B) :
    ofSubcomplexHomOfLE X hA h =
      homMk (X := ofSubset X A hA) (Y := ofSubset X B (h hA))
        ⟨ContinuousMap.inclusion h, rfl⟩ :=
  (rfl)

/-- The inclusion of a subcomplex into itself is the identity. -/
@[simp]
lemma ofSubcomplexHomOfLE_refl : ofSubcomplexHomOfLE X hA le_rfl = 𝟙 (ofSubcomplex X A hA) := by
  rw [ofSubcomplexHomOfLE_def, ← homMk_id]
  exact congrArg homMk (BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun a ↦
    (Set.inclusion_self a).trans (Hom.id_apply a).symm))

variable {A} in
/-- Inclusions of subcomplexes compose. -/
@[reassoc (attr := simp)]
lemma ofSubcomplexHomOfLE_comp {B C : CWComplex.Subcomplex (univ : Set X.carrier)} (h : A ≤ B)
    (h' : B ≤ C) : ofSubcomplexHomOfLE X hA h ≫ ofSubcomplexHomOfLE X (h hA) h' =
      ofSubcomplexHomOfLE X hA (h.trans h') := by
  rw [ofSubcomplexHomOfLE_def, ofSubcomplexHomOfLE_def, ofSubcomplexHomOfLE_def, ← homMk_comp]
  exact congrArg homMk <| BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun a ↦
    (Hom.comp_apply _ _ a).trans <|
      DFunLike.congr_fun (ContinuousMap.inclusion_comp_inclusion h' h) a

variable {A} in
/-- The inclusion of a subcomplex into a larger one, followed by the inclusion of the larger one
into the complex, is the inclusion of the smaller one. -/
@[reassoc (attr := simp)]
lemma ofSubcomplexHomOfLE_comp_ofSubcomplexι {B : CWComplex.Subcomplex (univ : Set X.carrier)}
    (h : A ≤ B) : ofSubcomplexHomOfLE X hA h ≫ ofSubcomplexι X B (h hA) = ofSubcomplexι X A hA := by
  rw [ofSubcomplexHomOfLE_def, ← homMk_comp]
  exact congrArg homMk (BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun a ↦
    (Hom.comp_apply _ _ a).trans <| (ofSubsetι_apply X (h hA) _).trans <|
      (Set.coe_inclusion h a).trans (ofSubsetι_apply X hA a).symm))

end Pair

end PointedCWHomotopyCat

end TauCeti
