/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.HomotopyCategory
public import TauCeti.CategoryTheory.DG.CochainComplex.HomotopyCategory
public import TauCeti.AlgebraicTopology.DGNerve.Quasicategory
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory

/-!
# Equivalences in the differential graded nerve

A closed degree-zero morphism gives an equivalence in the differential graded nerve exactly
when its class in `H⁰` is invertible. This connects the simplicial notion of equivalence to
computations with closed morphisms modulo boundaries, and in particular allows equivalences
in dg models of derived categories to be detected by quasi-isomorphisms. In the dg nerve of
cochain complexes the equivalences are the homotopy equivalences. In particular,
`isEquivalence_edgeMk_id` gives the equivalence for the identity of any complex.

The comparison uses the canonical equivalence `TauCeti.dgNerve.homotopyCategoryEquiv`, not an
identification of the dg nerve itself with an ordinary nerve: higher mapping spaces are retained.

## References

* J. Lurie, *Higher Algebra*, Remarks 1.3.1.5 and 1.3.1.11.
* J. Lurie, *Higher Topos Theory*, §1.2.4.
-/

public section

open CategoryTheory

namespace TauCeti.dgNerve

universe v u

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]

/-- A closed degree-zero morphism is an equivalence in the dg nerve if and only if its
class in the homotopy category of the dg category is an isomorphism. -/
theorem isEquivalence_edgeMk_iff {X Y : C} (f : dgCycles R X Y) :
    (edgeMk R C f).IsEquivalence ↔ IsIso (DGHomotopyCategory.homOf R f.val f.property) := by
  have : (fromHomotopyCategory R C).IsEquivalence := by
    rw [← homotopyCategoryEquiv_inverse]
    infer_instance
  rw [SSet.Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk,
    ← isIso_iff_of_reflects_iso _ (fromHomotopyCategory R C),
    fromHomotopyCategory_map_homMk_edgeMk]
  simp

/-- A map of cochain complexes is an equivalence in the dg nerve of complexes if and only if its
homotopy class is an isomorphism, that is, if it is a homotopy equivalence. -/
theorem isEquivalence_edgeMk_cochainComplex_iff {D : Type u} [Category.{v} D] [Preadditive D]
    [Linear R D] {K L : CochainComplex D ℤ} (f : K ⟶ L) :
    (edgeMk R (CochainComplex D ℤ) (cochainHomLinearEquivDGCycles R K L f)).IsEquivalence ↔
      IsIso ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map f) :=
  -- Transport the predicate as a whole: the implicit endpoints of `IsIso` lie in the image of the
  -- comparison functor, so rewriting the map would give an ill-typed target.
  (isEquivalence_edgeMk_iff _).trans
    ((Iff.of_eq (congrArg (fun g ↦ IsIso g)
      (homotopyCategoryToDGHomotopyCategory_map_quotient_map R f).symm)).trans
        (isIso_iff_of_reflects_iso _ (homotopyCategoryToDGHomotopyCategory R D)))

variable (R) in
/-- The identity edge on a complex in the dg nerve is an equivalence. -/
lemma isEquivalence_edgeMk_id {D : Type u} [Category.{v} D] [Preadditive D]
    [Linear R D] (K : CochainComplex D ℤ) :
    (edgeMk R (CochainComplex D ℤ)
      (cochainHomLinearEquivDGCycles R _ _ (𝟙 K))).IsEquivalence := by
  rw [isEquivalence_edgeMk_cochainComplex_iff, CategoryTheory.Functor.map_id]
  infer_instance

end TauCeti.dgNerve
