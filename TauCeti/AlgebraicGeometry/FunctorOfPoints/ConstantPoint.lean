/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Constant points of a functor of points

Let `F` be a presheaf on the affine site of a commutative ring `k`. A rational point `z ∈ F(k)`
gives a point of `F` with values in every `k`-algebra `A`, its image under the structure map
`k → A`. These points are compatible with maps of algebras and with morphisms of presheaves.

## Main definitions

* `TauCeti.FunctorOfPoints.constPt z A`: the image in `F(A)` of `z ∈ F(k)` under `k → A`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/General/Geometry/EtaleCharts.lean` (declaration `New.Variety.map_map_structureMap`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. The compatibility of constant points with maps of
  algebras is adapted from this declaration.
-/

public section

open CategoryTheory Opposite

universe u v

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat

variable {k : Type u} [CommRing k] {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type v}

/-- The *constant point* of `F` with values in a `k`-algebra `A` given by `z ∈ F(k)`: the image of
`z` under the structure map `k → A`. -/
def constPt (z : F.obj (op (op (of k k)))) (A : CommAlgCat.{u} k) : F.obj (op (op A)) :=
  F.map (ofHom (Algebra.ofId k A)).op.op z

/-- The defining formula of `TauCeti.FunctorOfPoints.constPt`. -/
lemma constPt_def (z : F.obj (op (op (of k k)))) (A : CommAlgCat.{u} k) :
    constPt z A = F.map (ofHom (Algebra.ofId k A)).op.op z :=
  (rfl)

/-- The constant point with values in `A` is the image of `z` under any morphism `k ⟶ A`, since
there is only one. -/
lemma constPt_eq_map (z : F.obj (op (op (of k k)))) {A : CommAlgCat.{u} k} (φ : of k k ⟶ A) :
    constPt z A = F.map φ.op.op z := by
  have h : ofHom (Algebra.ofId k A) = φ := CommAlgCat.hom_ext (Subsingleton.elim _ _)
  rw [constPt, h]

/-- Maps of `k`-algebras carry constant points to constant points. -/
@[simp]
lemma map_constPt (z : F.obj (op (op (of k k)))) {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    F.map φ.op.op (constPt z A) = constPt z B := by
  rw [constPt, ← Functor.map_comp_apply, ← op_comp, ← op_comp, constPt_eq_map]

/-- The constant point with values in `k` given by `z` is `z`. -/
@[simp]
lemma constPt_self (z : F.obj (op (op (of k k)))) : constPt z (of k k) = z := by
  rw [constPt_eq_map z (𝟙 _), op_id, op_id, Functor.map_id_apply]

/-- Morphisms of presheaves carry constant points to constant points. -/
@[simp]
lemma app_constPt {G : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type v} (p : F ⟶ G)
    (z : F.obj (op (op (of k k)))) (A : CommAlgCat.{u} k) :
    p.app _ (constPt z A) = constPt (p.app _ z) A :=
  NatTrans.naturality_apply p _ z

end TauCeti.FunctorOfPoints
