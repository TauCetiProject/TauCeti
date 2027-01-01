/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ExactSequence
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CW.Complex

/-!
# Reduced cohomology theories

A **reduced cohomology theory** on pointed CW complexes, valued in a category `C` with zero
morphisms (`TauCeti.ReducedCohomologyTheory`), consists of contravariant functors
`Eⁿ : TauCeti.PointedCWHomotopyCatᵒᵖ ⥤ C` for every integer `n`, defined on the pointed homotopy
category of pointed CW complexes, together with

* natural **suspension isomorphisms** `Eⁿ(X) ≅ Eⁿ⁺¹(ΣX)`;
* **exactness**: for every Hausdorff CW complex `X` based at a `0`-cell and every subcomplex `A`
  containing the basepoint, the sequence `Eⁿ(X/A) → Eⁿ(X) → Eⁿ(A)` induced by the cofiber
  sequence `A → X → X/A` is exact;
* the **wedge axiom**: for every family of pointed CW complexes indexed by a type in the CW
  carrier universe `u`, the restrictions to the summands exhibit `Eⁿ(⋁ᵢ Xᵢ)` as the
  product of the `Eⁿ(Xᵢ)`.

Since the functors are defined on the homotopy category, pointed-homotopic maps induce the same
morphism (`TauCeti.PointedCWHomotopyCat.homMk_eq_homMk_iff`). No dimension axiom is
imposed, so the theories include extraordinary ones such as complex K-theory, and the wedge axiom
is stated for products, as cohomology requires: for an infinite wedge of circles the reduced first
cohomology group is a product, not a direct sum.

A **morphism of reduced cohomology theories** (`TauCeti.ReducedCohomologyTheory.Hom`) is a family
of natural transformations in every degree commuting with the suspension isomorphisms; a merely
degreewise natural family is not enough. Reduced cohomology theories and their morphisms form a
category.

The structure and its morphisms follow the shape of Mathlib's `TopPair.HomologyPretheory`
and `TopPair.HomologyPretheory.Hom` in `Mathlib.AlgebraicTopology.EilenbergSteenrod`.

The value of a theory on a one-point space vanishes
(`TauCeti.ReducedCohomologyTheory.isZero_obj_of_subsingleton`): the one-point space is the wedge
of the empty family, whose value is an empty product. Consequently a based map that is constant
at the basepoint induces the zero morphism
(`TauCeti.ReducedCohomologyTheory.map_homMk_eq_zero_of_forall_eq_basepoint`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.1, p. 202, and
  Section 4.E, p. 448 (the axioms of reduced cohomology theories on pointed CW complexes).
* J. P. May, *A Concise Course in Algebraic Topology*, University of Chicago Press, 1999,
  Chapter 18, Section 1, p. 137.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite Set Topology Topology.RelCWComplex

namespace TauCeti

open PointedCWHomotopyCat

/-- A **reduced cohomology theory** on pointed CW complexes with values in `C`: contravariant
functors `Eⁿ` on the pointed homotopy category of pointed CW complexes, one for every integer `n`,
with natural suspension isomorphisms `Eⁿ(X) ≅ Eⁿ⁺¹(ΣX)`, exact on the cofiber sequence
`A → X → X/A` of every CW pair, and taking wedge sums to products. -/
structure ReducedCohomologyTheory (C : Type*) [Category* C] [HasZeroMorphisms C] where
  /-- The functor `X ↦ Eⁿ(X)` in degree `n`. -/
  E (n : ℤ) : PointedCWHomotopyCat.{u}ᵒᵖ ⥤ C
  /-- The natural suspension isomorphism `Eⁿ(X) ≅ Eⁿ⁺¹(ΣX)`. -/
  suspensionIso (n : ℤ) : E n ≅ PointedCWHomotopyCat.reducedSuspension.op ⋙ E (n + 1)
  /-- **Exactness.** For a Hausdorff CW complex `X` based at a `0`-cell and a subcomplex `A`
  containing the basepoint, the sequence `Eⁿ(X/A) → Eⁿ(X) → Eⁿ(A)` is exact. -/
  exact_pairQuotient (n : ℤ) (X : BasedTopologicalSpace.{u}) [T2Space X.carrier]
    [CWComplex (univ : Set X.carrier)] [Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)]
    (A : CWComplex.Subcomplex (univ : Set X.carrier)) (hA : X.basepoint ∈ A) :
    (ComposableArrows.mk₂ ((E n).map (pairQuotientπ X A hA).op)
      ((E n).map (ofSubcomplexι X A hA).op)).Exact
  /-- **The wedge axiom.** For `ι : Type u` in the CW carrier universe, the restrictions to
  the summands exhibit `Eⁿ(⋁ᵢ Xᵢ)` as the product of the `Eⁿ(Xᵢ)`. -/
  wedgeIsLimit (n : ℤ) {ι : Type u} (X : ι → PointedCWHomotopyCat.{u}) :
    IsLimit (Fan.mk ((E n).obj (op (wedge X))) fun i ↦ (E n).map (wedgeι X i).op)

namespace ReducedCohomologyTheory

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- A **morphism of reduced cohomology theories**: natural transformations `Eⁿ ⟶ Fⁿ` in every
degree, commuting with the suspension isomorphisms. -/
@[ext]
structure Hom (E F : ReducedCohomologyTheory.{u} C) where
  /-- The natural transformation in degree `n`. -/
  hom (n : ℤ) : E.E n ⟶ F.E n
  /-- The natural transformations commute with the suspension isomorphisms. -/
  comm (n : ℤ) : (E.suspensionIso n).hom ≫
      PointedCWHomotopyCat.reducedSuspension.op.whiskerLeft (hom (n + 1)) =
    hom n ≫ (F.suspensionIso n).hom := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

@[simps]
instance : Category (ReducedCohomologyTheory.{u} C) where
  Hom := Hom
  id _ := { hom _ := 𝟙 _ }
  comp f g := { hom n := f.hom n ≫ g.hom n }

variable {E F : ReducedCohomologyTheory.{u} C}

@[ext]
lemma hom_ext {f g : E ⟶ F} (h : ∀ n, f.hom n = g.hom n) : f = g :=
  Hom.ext (funext h)

/-- A morphism of reduced cohomology theories commutes with the suspension isomorphisms, at a
pointed CW complex. -/
@[reassoc (attr := simp)]
lemma Hom.comm_app (f : E ⟶ F) (n : ℤ) (X : PointedCWHomotopyCat.{u}ᵒᵖ) :
    (E.suspensionIso n).hom.app X ≫ (f.hom (n + 1)).app (op (reducedSuspension.obj X.unop)) =
      (f.hom n).app X ≫ (F.suspensionIso n).hom.app X :=
  congr($(f.comm n).app X)

/-- Desuspension commutes with a map of theories at each pointed CW complex. -/
@[reassoc (attr := simp)]
lemma Hom.comm_inv_app (f : E ⟶ F) (n : ℤ) (X : PointedCWHomotopyCat.{u}ᵒᵖ) :
    (f.hom (n + 1)).app (op (reducedSuspension.obj X.unop)) ≫ (F.suspensionIso n).inv.app X =
      (E.suspensionIso n).inv.app X ≫ (f.hom n).app X :=
  (CommSq.horiz_inv (f := (E.suspensionIso n).app X) (i := (F.suspensionIso n).app X)
    ⟨f.comm_app n X⟩).w.symm

variable (E)

/-- The value of a reduced cohomology theory on the wedge of the empty family vanishes. -/
lemma isZero_obj_wedge_of_isEmpty (n : ℤ) {ι : Type u} [IsEmpty ι]
    (X : ι → PointedCWHomotopyCat.{u}) : IsZero ((E.E n).obj (op (wedge X))) :=
  (IsZero.iff_id_eq_zero _).2 <|
    (E.wedgeIsLimit n X).hom_ext fun j ↦ isEmptyElim j.as

/-- A based map between pointed CW complexes that is constant at the basepoint induces the zero
morphism in every degree. -/
lemma map_homMk_eq_zero_of_forall_eq_basepoint (n : ℤ) {X Y : BasedTopologicalSpace.{u}}
    {hX : BasedTopologicalSpace.isPointedCW X} {hY : BasedTopologicalSpace.isPointedCW Y}
    (f : X ⟶ Y) (hf : ∀ x, f.toContinuousMap x = Y.basepoint) :
    (E.E n).map (homMk (hX := hX) (hY := hY) f).op = 0 := by
  -- `f` factors through the wedge `W` of the empty family, a point, whose value vanishes.
  let W := wedge (PEmpty.elim : PEmpty.{u + 1} → PointedCWHomotopyCat.{u})
  let g : X ⟶ W.obj.as := ⟨ContinuousMap.const _ W.obj.as.basepoint, rfl⟩
  let h : W.obj.as ⟶ Y := ⟨ContinuousMap.const _ Y.basepoint, rfl⟩
  have hgh : h.comp g = f :=
    BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun x ↦ by
      rw [BasedTopologicalSpace.Hom.toContinuousMap_comp, hf]; rfl)
  have hW : IsZero ((E.E n).obj (op W)) := E.isZero_obj_wedge_of_isEmpty n _
  rw [← hgh, homMk_comp (hY := W.property), op_comp, Functor.map_comp]
  exact (congrArg ((E.E n).map (homMk h).op ≫ ·) (hW.eq_of_src _ 0)).trans comp_zero

/-- **The value of a reduced cohomology theory on a point vanishes**: `Eⁿ(*) = 0` in every
degree. -/
lemma isZero_obj_of_subsingleton (n : ℤ) (X : BasedTopologicalSpace.{u})
    (hX : BasedTopologicalSpace.isPointedCW X) [Subsingleton X.carrier] :
    IsZero ((E.E n).obj (op (of X hX))) := by
  rw [IsZero.iff_id_eq_zero, ← (E.E n).map_id, ← op_id, ← homMk_id hX,
    E.map_homMk_eq_zero_of_forall_eq_basepoint n _ fun _ ↦ Subsingleton.elim _ _]

end ReducedCohomologyTheory

end TauCeti
