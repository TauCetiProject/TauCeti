/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.HomotopyPresheaf
public import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Fiberwise
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Detecting fibrewise weak equivalences after change of base

For maps of right fibrations, it suffices to test the fibres at representatives of the
isomorphism classes in the homotopy category of the base. Indeed the homotopy presheaf
sends the comparison to a natural transformation whose invertibility detects precisely
fibrewise weak equivalences. This gives a test after any essentially surjective base
change. If the comparison is itself a right fibration, the test detects whether it
is a trivial fibration.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 2.1.3.4 and §2.2.3.
-/

public section

open CategoryTheory MorphismProperty Opposite Simplicial

universe u v

namespace SSet

namespace RightFibration

variable {E F S : SSet.{u}} {p : E ⟶ S} {q : F ⟶ S} [RightFibration p] [RightFibration q]
    (g : E ⟶ F) (hg : g ≫ q = p)

/-- The component of a map of homotopy presheaves at a vertex is invertible
exactly when the map on that fibre is a weak homotopy equivalence. -/
lemma isIso_homotopyPresheafMap_app_iff (x : S _⦋0⦌) :
    IsIso ((homotopyPresheafMap g hg).app (op (HomotopyCategory.mk x))) ↔
      IsWeakHomotopyEquivalence (fiber.map g hg x) := by
  rw [homotopyPresheafMap_app_mk, fiberMapClass_eq_homotopyClass]
  exact SpacesΔ.isIso_homotopyClass_iff (A := fiberSpace p x) (B := fiberSpace q x) _

/-- The map of homotopy presheaves detects weak homotopy equivalences on all fibres. -/
lemma isIso_homotopyPresheafMap_iff :
    IsIso (homotopyPresheafMap g hg) ↔
      ∀ x : S _⦋0⦌, IsWeakHomotopyEquivalence (fiber.map g hg x) := by
  rw [NatTrans.isIso_iff_isIso_app]
  refine ⟨fun h x ↦ (isIso_homotopyPresheafMap_app_iff g hg x).mp (h _), ?_⟩
  rintro h ⟨X⟩
  cases X with | mk x => exact (isIso_homotopyPresheafMap_app_iff g hg x).mpr (h x)

/-- It suffices to test a map between right fibrations over one vertex in every
isomorphism class of the homotopy category of the base. -/
lemma forall_isWeakHomotopyEquivalence_fiber_map_iff_of_representatives
    {ι : Type v} (vertex : ι → S _⦋0⦌)
    (cover : ∀ x : S _⦋0⦌, ∃ i, Nonempty (HomotopyCategory.mk (vertex i) ≅
      HomotopyCategory.mk x)) :
    (∀ x : S _⦋0⦌, IsWeakHomotopyEquivalence (fiber.map g hg x)) ↔
      ∀ i, IsWeakHomotopyEquivalence (fiber.map g hg (vertex i)) := by
  refine ⟨fun h i ↦ h (vertex i), fun h ↦ ?_⟩
  rw [← isIso_homotopyPresheafMap_iff, NatTrans.isIso_iff_isIso_app]
  rintro ⟨X⟩
  cases X with
  | mk x =>
    obtain ⟨i, ⟨e⟩⟩ := cover x
    rw [NatTrans.isIso_app_iff_of_iso _ e.op, isIso_homotopyPresheafMap_app_iff]
    exact h i

omit [RightFibration p] in
/-- A right fibration between right fibrations is trivial if and only if its
fibre maps over representatives are weak homotopy equivalences. -/
lemma rlp_monomorphisms_iff_of_representatives [RightFibration g]
    {ι : Type v} (vertex : ι → S _⦋0⦌)
    (cover : ∀ x : S _⦋0⦌, ∃ i, Nonempty (HomotopyCategory.mk (vertex i) ≅
      HomotopyCategory.mk x)) :
    (monomorphisms SSet.{u}).rlp g ↔
      ∀ i, IsWeakHomotopyEquivalence (fiber.map g hg (vertex i)) := by
  have : RightFibration p := hg ▸ inferInstanceAs (RightFibration (g ≫ q))
  rw [rlp_monomorphisms_iff_forall_isWeakHomotopyEquivalence_fiber_map g q hg
    (fiber.kanComplex_of_rightFibration q)]
  exact forall_isWeakHomotopyEquivalence_fiber_map_iff_of_representatives g hg vertex cover

/-- Base change along a map essentially surjective on homotopy categories both preserves
and reflects fibrewise weak equivalences of right fibrations. The pullbacks need not be
chosen limits. -/
lemma forall_isWeakHomotopyEquivalence_fiber_map_iff_of_isPullback
    {E' F' S' : SSet.{u}} {p' : E' ⟶ S'} {q' : F' ⟶ S'} {a : E' ⟶ E} {b : F' ⟶ F}
    {f : S' ⟶ S} [(mapHomotopyCategory f).EssSurj]
    (hp : IsPullback a p' p f) (hq : IsPullback b q' q f)
    (g' : E' ⟶ F') (hg' : g' ≫ q' = p') (comm : g' ≫ b = a ≫ g) :
    (∀ x : S _⦋0⦌, IsWeakHomotopyEquivalence (fiber.map g hg x)) ↔
      ∀ y : S' _⦋0⦌, IsWeakHomotopyEquivalence (fiber.map g' hg' y) := by
  rw [forall_isWeakHomotopyEquivalence_fiber_map_iff_of_representatives g hg (f.app _)
    (by
      intro x
      obtain ⟨Y, e⟩ :=
        Functor.EssSurj.mem_essImage (mapHomotopyCategory f) (HomotopyCategory.mk x)
      cases Y with | mk y => exact ⟨y, e⟩)]
  refine forall_congr' fun y ↦ ?_
  have h : fiber.map g' hg' y ≫ (fiber.isoOfIsPullback hq y).hom =
      (fiber.isoOfIsPullback hp y).hom ≫ fiber.map g hg (f.app _ y) := by
    rw [← cancel_mono (fiber q (f.app _ y)).ι]
    simp [comm]
  constructor
  · intro _
    have : IsWeakHomotopyEquivalence (fiber.map g' hg' y ≫ (fiber.isoOfIsPullback hq y).hom) := by
      rw [h]
      infer_instance
    exact IsWeakHomotopyEquivalence.of_postcomp _ (fiber.isoOfIsPullback hq y).hom
  · intro _
    have : IsWeakHomotopyEquivalence
        ((fiber.isoOfIsPullback hp y).hom ≫ fiber.map g hg (f.app _ y)) := by
      rw [← h]
      infer_instance
    exact IsWeakHomotopyEquivalence.of_precomp (fiber.isoOfIsPullback hp y).hom _

end RightFibration

end SSet
