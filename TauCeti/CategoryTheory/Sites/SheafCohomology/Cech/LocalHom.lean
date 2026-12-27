/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic

/-!
# Čech cochains and local maps that agree up to homotopy

Let `U : ι → C` be a family of objects, for instance an open cover, and let `P` and `Q` be
presheaves of complexes on `C`. Suppose that over each `U i` there is a map `P ⟶ Q`, and that over
`U i` and `U j` the two maps are homotopic, by homotopies whose sum over `(i, j)` and `(j, k)` is
the homotopy over `(i, k)`. This file defines such families of local maps and the maps
`Čⁿ(U, P) ⟶ Čⁿ(U, Q)` that they induce: on the factor of the Čech cochains indexed by
`a = (a 0, …, a n)`, use the map given over `U (a 0)`.

An example is the action of a vector field of the base on the relative de Rham complex of a smooth
morphism. Over each member of an affine cover the vector field lifts, and the Lie derivatives along
two lifts are homotopic by the contraction with the difference of the lifts.

## Main definitions

* `TauCeti.CategoryTheory.CechLocalHom U P Q`: the local maps and the homotopies between them.
* `TauCeti.CategoryTheory.CechLocalHom.ofHom`: the case of a map `P ⟶ Q`, with zero homotopies.
* `TauCeti.CategoryTheory.CechLocalHom.column`: the map `Čⁿ(U, P) ⟶ Čⁿ(U, Q)`.

## Main results

* `TauCeti.CategoryTheory.CechLocalHom.column_ofHom`: for a map `P ⟶ Q` the maps
  `CechLocalHom.column` are the components of the induced map of Čech complexes.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), §3.4, for the example of the de Rham complex.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe w v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A] [Preadditive A]
  {I : Type*} {c : ComplexShape I} {ι : Type w}

/-- Maps `P ⟶ Q` of presheaves of complexes given over each member of a family `U`, together with
homotopies between any two of them, such that the homotopies add up. The map over `U i` is a
natural family of maps `P(V) ⟶ Q(V)` for the objects `V` with a map to `U i`. -/
structure CechLocalHom (U : ι → C) (P Q : Cᵒᵖ ⥤ HomologicalComplex A c) where
  /-- The map over the member `U i`. -/
  app (i : ι) {V : C} (x : V ⟶ U i) : P.obj (op V) ⟶ Q.obj (op V)
  /-- The map over `U i` is natural. -/
  map_app (i : ι) {V W : C} (g : W ⟶ V) (x : V ⟶ U i) :
    P.map g.op ≫ app i (g ≫ x) = app i x ≫ Q.map g.op
  /-- The homotopy between the maps over `U j` and over `U i`. -/
  homotopy (i j : ι) {V : C} (x : V ⟶ U i) (y : V ⟶ U j) : Homotopy (app j y) (app i x)
  /-- The homotopies are natural. -/
  map_homotopy (i j : ι) {V W : C} (g : W ⟶ V) (x : V ⟶ U i) (y : V ⟶ U j) (q q' : I) :
    (P.map g.op).f q ≫ (homotopy i j (g ≫ x) (g ≫ y)).hom q q' =
      (homotopy i j x y).hom q q' ≫ (Q.map g.op).f q'
  /-- The homotopies add up. -/
  homotopy_add (i j k : ι) {V : C} (x : V ⟶ U i) (y : V ⟶ U j) (z : V ⟶ U k) (q q' : I) :
    (homotopy i j x y).hom q q' + (homotopy j k y z).hom q q' = (homotopy i k x z).hom q q'

namespace CechLocalHom

variable {U : ι → C} {P Q : Cᵒᵖ ⥤ HomologicalComplex A c}

/-- The homotopy between a local map and itself is zero. -/
@[simp]
theorem homotopy_self_hom (D : CechLocalHom U P Q) (i : ι) {V : C} (x : V ⟶ U i) (q q' : I) :
    (D.homotopy i i x x).hom q q' = 0 := by
  simpa using D.homotopy_add i i i x x x q q'

/-- Exchanging the two local maps changes the sign of the homotopy. -/
theorem homotopy_hom_swap (D : CechLocalHom U P Q) (i j : ι) {V : C} (x : V ⟶ U i) (y : V ⟶ U j)
    (q q' : I) : (D.homotopy j i y x).hom q q' = -(D.homotopy i j x y).hom q q' := by
  rw [eq_neg_iff_add_eq_zero, D.homotopy_add, homotopy_self_hom]

variable (U) in
/-- A map of presheaves of complexes, as a family of local maps with zero homotopies. -/
def ofHom (α : P ⟶ Q) : CechLocalHom U P Q where
  app _ _ _ := α.app _
  map_app _ _ _ g _ := α.naturality g.op
  homotopy _ _ _ _ _ := Homotopy.refl _
  map_homotopy _ _ _ _ _ _ _ _ _ := by simp
  homotopy_add _ _ _ _ _ _ _ _ _ := by simp

/-- The local maps of `CechLocalHom.ofHom α` are the components of `α`. -/
@[simp]
theorem ofHom_app (α : P ⟶ Q) (i : ι) {V : C} (x : V ⟶ U i) :
    (ofHom U α).app i x = α.app (op V) :=
  (rfl)

/-- The homotopies of `CechLocalHom.ofHom α` are zero. -/
@[simp]
theorem ofHom_homotopy_hom (α : P ⟶ Q) (i j : ι) {V : C} (x : V ⟶ U i) (y : V ⟶ U j) (q q' : I) :
    ((ofHom U α).homotopy i j x y).hom q q' = 0 := by
  simp [ofHom]

variable [HasFiniteProducts C] [HasProducts.{w} (HomologicalComplex A c)] (D : CechLocalHom U P Q)

/-- The map `Čⁿ(U, P) ⟶ Čⁿ(U, Q)` that is, on the factor indexed by `a`, the local map over the
first member `U (a 0)`. -/
def column (n : ℕ) :
    ((cechComplexFunctor U).obj P).X n ⟶ ((cechComplexFunctor U).obj Q).X n :=
  (cechXIso U P n).hom ≫ Limits.Pi.map (fun a ↦ D.app (a 0) (Pi.π (fun j ↦ U (a j)) 0)) ≫
    (cechXIso U Q n).inv

/-- The factors of `CechLocalHom.column`. -/
@[reassoc (attr := simp)]
theorem column_π (n : ℕ) (a : Fin (n + 1) → ι) :
    D.column n ≫ (cechXIso U Q n).hom ≫ Pi.π _ a =
      (cechXIso U P n).hom ≫ Pi.π _ a ≫ D.app (a 0) (Pi.π (fun j ↦ U (a j)) 0) := by
  simp [column]

/-- For a map of presheaves of complexes, the maps of columns are the components of the induced map
of Čech complexes. -/
@[simp]
theorem column_ofHom (α : P ⟶ Q) (n : ℕ) :
    (ofHom U α).column n = ((cechComplexFunctor U).map α).f n := by
  rw [← cancel_mono (cechXIso U Q n).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  simp [cechComplexFunctor_map_f_comp_cechXIso_hom_π]

end CechLocalHom

end TauCeti.CategoryTheory
