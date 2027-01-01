/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CWApproximation
public import TauCeti.Topology.Homotopy.ReducedTelescope

/-!
# Weak colimits of sequences of pointed CW complexes

Let `D : ℕ ⥤ PointedCWHomotopyCat` be a sequence of pointed CW complexes and pointed homotopy
classes. Its **telescope** `TauCeti.PointedCWHomotopyCat.telescope D` is the pointed CW
approximation of the reduced mapping telescope of representatives of these classes. It is a weak
colimit of `D` (`TauCeti.PointedCWHomotopyCat.exists_telescopeCocone_desc`): a compatible family of
classes `D n ⟶ Z` comes from a class `telescope D ⟶ Z`, in general not from a unique one. Every map
from a compact pointed CW complex to the telescope factors through a stage
(`TauCeti.PointedCWHomotopyCat.exists_comp_telescopeι_eq`), and the telescope of
path-connected complexes is path-connected.

No cell structure on the mapping telescope itself is needed, because pointed CW complexes are
coreflective in the pointed homotopy category (`TauCeti.PointedHomotopyCat.cwApproximation`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.F (mapping
  telescopes) and Section 4.E.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits

namespace TauCeti.PointedCWHomotopyCat

open BasedTopologicalSpace

section MkHom

variable {K L M : PointedHomotopyCat.{u}}

/-- The class of a based map between the spaces underlying two objects of the pointed homotopy
category. An object `K` is `quotient.obj K.as` only by eta for structures, so equations between
classes of maps cannot be rewritten when they are stated with `quotient.map`; this definition and
the two lemmas below contain all uses of that identification. -/
private def mkHom (f : K.as ⟶ L.as) : K ⟶ L :=
  PointedHomotopyCat.quotient.map f

private theorem exists_mkHom_eq (φ : K ⟶ L) : ∃ f, mkHom f = φ :=
  PointedHomotopyCat.quotient.map_surjective (X := K.as) (Y := L.as) φ

private theorem mkHom_comp_mkHom_eq_iff {f : K.as ⟶ L.as} {g : L.as ⟶ M.as} {h : K.as ⟶ M.as} :
    mkHom f ≫ mkHom g = mkHom h ↔ (g.toContinuousMap.comp f.toContinuousMap).HomotopicRel
      h.toContinuousMap {K.as.basepoint} := by
  rw [← Hom.toContinuousMap_comp, ← comp_eq_hom_comp]
  exact (Eq.congr_left (PointedHomotopyCat.quotient.map_comp f g)).symm.trans
    (PointedHomotopyCat.quotient_map_eq_iff _ _)

end MkHom

variable (D : ℕ ⥤ PointedCWHomotopyCat.{u})

/-- A based map representing the transition `D n ⟶ D (n + 1)`. -/
def telescopeStep (n : ℕ) : (D.obj n).obj.as ⟶ (D.obj (n + 1)).obj.as :=
  PointedHomotopyCat.quotient.preimage (D.map (homOfLE n.le_succ)).hom

/-- The class of `telescopeStep D n` is the transition of `D`. -/
@[simp]
theorem quotient_map_telescopeStep (n : ℕ) :
    PointedHomotopyCat.quotient.map (telescopeStep D n) = (D.map (homOfLE n.le_succ)).hom :=
  PointedHomotopyCat.quotient.map_preimage _

/-- The reduced mapping telescope of representatives of the transitions of `D`, as a based
space. -/
abbrev telescopeSpace : BasedTopologicalSpace.{u} :=
  reducedTelescope (fun n ↦ (D.obj n).obj.as) (telescopeStep D)

/-- The **telescope** of a sequence of pointed CW complexes: the pointed CW approximation of the
reduced mapping telescope. -/
def telescope : PointedCWHomotopyCat.{u} :=
  PointedHomotopyCat.cwApproximation.obj (PointedHomotopyCat.quotient.obj (telescopeSpace D))

/-- The map from the telescope to the reduced mapping telescope which it approximates. -/
def telescopeCounit :
    (telescope D).obj ⟶ PointedHomotopyCat.quotient.obj (telescopeSpace D) :=
  PointedHomotopyCat.cwApproximationAdjunction.counit.app _

/-- The telescope is weakly homotopy equivalent to the reduced mapping telescope. -/
theorem weakEquivalences_telescopeCounit :
    PointedHomotopyCat.weakEquivalences (telescopeCounit D) :=
  PointedHomotopyCat.weakEquivalences_cwApproximationAdjunction_counit_app _

/-- The inclusion of a stage into the telescope. -/
def telescopeι (n : ℕ) : D.obj n ⟶ telescope D :=
  PointedHomotopyCat.cwApproximationAdjunction.homEquiv _ _
    (PointedHomotopyCat.quotient.map (reducedTelescope.ι _ (telescopeStep D) n))

/-- The inclusion of a stage lifts its inclusion into the reduced mapping telescope. -/
@[reassoc (attr := simp)]
theorem telescopeι_hom_comp_telescopeCounit (n : ℕ) :
    (telescopeι D n).hom ≫ telescopeCounit D =
      PointedHomotopyCat.quotient.map (reducedTelescope.ι _ (telescopeStep D) n) :=
  (PointedHomotopyCat.cwApproximationAdjunction.homEquiv_counit _ _ _).symm.trans
    (Equiv.symm_apply_apply _ _)

private theorem map_hom_eq_mkHom (n : ℕ) :
    (D.map (homOfLE n.le_succ)).hom = mkHom (telescopeStep D n) :=
  (quotient_map_telescopeStep D n).symm

private theorem telescopeι_hom_comp_telescopeCounit_eq_mkHom (n : ℕ) :
    (telescopeι D n).hom ≫ telescopeCounit D =
      mkHom (L := PointedHomotopyCat.quotient.obj (telescopeSpace D))
        (reducedTelescope.ι _ (telescopeStep D) n) :=
  telescopeι_hom_comp_telescopeCounit D n

/-- Classes of maps from a pointed CW complex to the telescope are the same as classes of maps to
the reduced mapping telescope. -/
theorem bijective_hom_comp_telescopeCounit (K : PointedCWHomotopyCat.{u}) :
    Function.Bijective fun g : K ⟶ telescope D ↦ g.hom ≫ telescopeCounit D :=
  (PointedHomotopyCat.bijective_comp_of_weakEquivalences K.property
    (weakEquivalences_telescopeCounit D)).comp (ObjectProperty.fullyFaithfulι _).homEquiv.bijective

/-- The step case of `TauCeti.PointedCWHomotopyCat.map_comp_telescopeι`. -/
private theorem map_succ_comp_telescopeι (n : ℕ) :
    D.map (homOfLE n.le_succ) ≫ telescopeι D (n + 1) = telescopeι D n := by
  refine (bijective_hom_comp_telescopeCounit D _).1 ?_
  dsimp only
  rw [ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
    telescopeι_hom_comp_telescopeCounit_eq_mkHom, telescopeι_hom_comp_telescopeCounit_eq_mkHom,
    map_hom_eq_mkHom]
  exact mkHom_comp_mkHom_eq_iff.2 (reducedTelescope.homotopicRel_ι_ι_comp _ _ n).symm

/-- The telescope as a cocone. Its body is exposed because the equation
`TauCeti.PointedCWHomotopyCat.telescopeCocone_ι_app` type-checks only when its point is known. -/
@[expose] def telescopeCocone : Cocone D where
  pt := telescope D
  ι := NatTrans.ofSequence (telescopeι D) fun n ↦ by
    exact (map_succ_comp_telescopeι D n).trans (Category.comp_id _).symm

@[simp]
theorem telescopeCocone_pt : (telescopeCocone D).pt = telescope D := (rfl)

@[simp]
theorem telescopeCocone_ι_app (n : ℕ) : (telescopeCocone D).ι.app n = telescopeι D n := (rfl)

/-- The inclusions of the stages are compatible with the transitions of `D`. -/
@[reassoc (attr := simp)]
theorem map_comp_telescopeι {n m : ℕ} (g : n ⟶ m) : D.map g ≫ telescopeι D m = telescopeι D n :=
  (telescopeCocone D).w g

/-- **The telescope is a weak colimit**: every cocone over `D` receives a map from the
telescope. -/
theorem exists_telescopeCocone_desc (s : Cocone D) :
    ∃ d : telescope D ⟶ s.pt, ∀ n, telescopeι D n ≫ d = s.ι.app n := by
  choose h hh using fun n ↦
    exists_mkHom_eq (K := (D.obj n).obj) (L := s.pt.obj) (s.ι.app n).hom
  have H (n : ℕ) : (h n).toContinuousMap.HomotopicRel
      ((h (n + 1)).toContinuousMap.comp (telescopeStep D n).toContinuousMap)
      {(D.obj n).obj.as.basepoint} := by
    have w := congrArg InducedCategory.Hom.hom (s.w (homOfLE n.le_succ))
    rw [ObjectProperty.FullSubcategory.comp_hom, map_hom_eq_mkHom] at w
    refine (mkHom_comp_mkHom_eq_iff.1 ?_).symm
    rw [hh, hh]
    exact w
  -- The homotopies glue to a based map out of the reduced mapping telescope.
  obtain ⟨d, hd⟩ := (reducedTelescope.exists_comp_ι_eq_iff
    (X := fun n ↦ (D.obj n).obj.as) (f := telescopeStep D)
    (Z := s.pt.obj.as) h).2 H
  refine ⟨ObjectProperty.homMk (telescopeCounit D ≫
    mkHom (K := PointedHomotopyCat.quotient.obj (telescopeSpace D)) d), fun n ↦
      ObjectProperty.hom_ext _ ?_⟩
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, ← Category.assoc,
    telescopeι_hom_comp_telescopeCounit_eq_mkHom]
  refine (mkHom_comp_mkHom_eq_iff.2 ?_).trans (hh n)
  rw [← hd n, Hom.toContinuousMap_comp]
  exact .refl _

/-- **Maps from a compact complex to the telescope factor through a stage.** -/
theorem exists_comp_telescopeι_eq (K : PointedCWHomotopyCat.{u}) [CompactSpace K.obj.as.carrier]
    (g : K ⟶ telescope D) : ∃ (n : ℕ) (g' : K ⟶ D.obj n), g' ≫ telescopeι D n = g := by
  have (n : ℕ) : T1Space (D.obj n).obj.as.carrier :=
    have ⟨_, _, _⟩ := (isPointedCW_iff _).1 (D.obj n).property
    inferInstance
  obtain ⟨g₀, hg₀⟩ := exists_mkHom_eq (g.hom ≫ telescopeCounit D)
  obtain ⟨n, g', h⟩ := reducedTelescope.exists_homotopicRel_ι_comp _ _ g₀
  refine ⟨n, ObjectProperty.homMk (mkHom g'), (bijective_hom_comp_telescopeCounit D K).1 ?_⟩
  dsimp only
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, Category.assoc,
    telescopeι_hom_comp_telescopeCounit_eq_mkHom, ← hg₀]
  exact mkHom_comp_mkHom_eq_iff.2 h.symm

/-- The telescope of a sequence of path-connected complexes is path-connected. -/
theorem pathConnectedSpace_telescope [∀ n, PathConnectedSpace (D.obj n).obj.as.carrier] :
    PathConnectedSpace (telescope D).obj.as.carrier :=
  -- The based space underlying `quotient.obj (telescopeSpace D)` is by definition
  -- `telescopeSpace D`.
  (PointedHomotopyCat.pathConnectedSpace_cwApproximation_obj_iff _).2
    (inferInstanceAs (PathConnectedSpace (telescopeSpace D).carrier))

end TauCeti.PointedCWHomotopyCat
