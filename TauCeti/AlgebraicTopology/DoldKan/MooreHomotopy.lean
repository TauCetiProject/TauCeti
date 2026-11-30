/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DoldKan.Normalized
public import TauCeti.AlgebraicTopology.DoldKan.SimplicialHomotopy
import TauCeti.Algebra.Homology.Homotopy

/-!
# Simplicial homotopies and normalized Moore complexes

In an abelian category `A`, this file transports Dold–Puppe Satz 3.31 from the pseudoabelian
normalized chain complex `Idempotents.DoldKan.N`
(`TauCeti.AlgebraicTopology.DoldKan.SimplicialHomotopy`) to the normalized Moore complex
`AlgebraicTopology.normalizedMooreComplex A` across `Abelian.DoldKan.comparisonN`.

## Main definitions and results

* `CategoryTheory.SimplicialObject.Homotopy.toNormalizedMooreComplexHomotopy`,
  `CategoryTheory.SimplicialObject.Homotopy.ofNormalizedMooreComplexHomotopy`:
  transporting homotopies between simplicial objects and normalized Moore complexes.
* `CategoryTheory.SimplicialObject.nonempty_homotopy_iff_normalizedMooreComplex`:
  Dold–Puppe, Satz 3.31 (abelian normalized Moore complex form).
-/

public noncomputable section

universe v u

open CategoryTheory AlgebraicTopology AlgebraicTopology.DoldKan

namespace CategoryTheory.SimplicialObject

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Homotopy

/-- A simplicial homotopy `Homotopy f g` in an abelian category induces a chain homotopy on
normalized Moore complexes. -/
def toNormalizedMooreComplexHomotopy {X Y : SimplicialObject A} {f g : X ⟶ Y} (h : Homotopy f g) :
    _root_.Homotopy ((normalizedMooreComplex A).map f) ((normalizedMooreComplex A).map g) :=
  h.toNHomotopy.compLeftRightOfEq
    (Abelian.DoldKan.comparisonN.hom.app X) (Abelian.DoldKan.comparisonN.inv.app Y)
    (NatIso.naturality_2 Abelian.DoldKan.comparisonN f).symm
    (NatIso.naturality_2 Abelian.DoldKan.comparisonN g).symm

/-- The components of `Homotopy.toNormalizedMooreComplexHomotopy` are obtained by precomposing
with `comparisonN.hom` and postcomposing with `comparisonN.inv` around `toNHomotopy`. -/
@[simp]
lemma toNormalizedMooreComplexHomotopy_hom {X Y : SimplicialObject A} {f g : X ⟶ Y}
    (h : Homotopy f g) (p q : ℕ) :
    h.toNormalizedMooreComplexHomotopy.hom p q =
      (Abelian.DoldKan.comparisonN.hom.app X).f p ≫
        h.toNHomotopy.hom p q ≫ (Abelian.DoldKan.comparisonN.inv.app Y).f q :=
  _root_.Homotopy.compLeftRightOfEq_hom _ _ _ _ _ p q

/-- A chain homotopy on normalized Moore complexes lifts to a simplicial homotopy `Homotopy f g`. -/
def ofNormalizedMooreComplexHomotopy {X Y : SimplicialObject A} {f g : X ⟶ Y}
    (H : _root_.Homotopy ((normalizedMooreComplex A).map f) ((normalizedMooreComplex A).map g)) :
    Homotopy f g :=
  ofNHomotopy <| H.compLeftRightOfEq
    (Abelian.DoldKan.comparisonN.inv.app X) (Abelian.DoldKan.comparisonN.hom.app Y)
    (NatIso.naturality_1 Abelian.DoldKan.comparisonN f).symm
    (NatIso.naturality_1 Abelian.DoldKan.comparisonN g).symm

end Homotopy

/-- **Dold–Puppe, Satz 3.31** (abelian normalized Moore complex form): two morphisms of simplicial
objects in an abelian category are simplicially homotopic if and only if their normalized Moore
complex morphisms are chain homotopic. -/
theorem nonempty_homotopy_iff_normalizedMooreComplex {X Y : SimplicialObject A} (f g : X ⟶ Y) :
    Nonempty (Homotopy f g) ↔
      Nonempty (_root_.Homotopy ((normalizedMooreComplex A).map f)
        ((normalizedMooreComplex A).map g)) :=
  ⟨fun ⟨h⟩ ↦ ⟨h.toNormalizedMooreComplexHomotopy⟩,
    fun ⟨H⟩ ↦ ⟨Homotopy.ofNormalizedMooreComplexHomotopy H⟩⟩

end CategoryTheory.SimplicialObject
