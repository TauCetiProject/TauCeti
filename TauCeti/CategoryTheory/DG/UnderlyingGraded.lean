/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Forget
public import TauCeti.CategoryTheory.DG.Basic

/-!
# The underlying graded category of a differential graded category

Forgetting the differentials of the Hom complexes leaves a category enriched in graded modules.
Mathlib's `CategoryTheory.TransportEnrichment` supplies this enrichment along the monoidal
forgetful functor. The formulas for composition and identity let calculations in the graded
enrichment use the existing homogeneous morphisms of the DG category.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u

variable (R : Type v) [CommRing R] (C : Type u)

/-- Objects of a DG category viewed with the enrichment in graded modules obtained by forgetting
the differentials of all its Hom complexes. -/
-- The object accessors use the same underlying type across imports.
@[expose]
noncomputable def DGUnderlyingGradedCategory :=
  TransportEnrichment (HomologicalComplex.forget (ModuleCat.{v} R) (ComplexShape.up ℤ)) C

namespace DGUnderlyingGradedCategory

variable {C}

/-- View a DG object in the underlying graded category. -/
noncomputable abbrev of (X : C) : DGUnderlyingGradedCategory R C := X

/-- Recover the DG object from an object of the underlying graded category. -/
noncomputable abbrev underlying (X : DGUnderlyingGradedCategory R C) : C := X

variable [DGCategory R C]

/-- Transport the DG enrichment along the forgetful functor. The Hom field computes on the
original DG Hom complex so homogeneous morphisms use the same modules in both enrichments. -/
@[reducible]
noncomputable instance instEnrichedCategory :
    EnrichedCategory (GradedObject ℤ (ModuleCat.{v} R)) (DGUnderlyingGradedCategory R C) :=
  { (inferInstance : EnrichedCategory (GradedObject ℤ (ModuleCat.{v} R))
      (TransportEnrichment
        (HomologicalComplex.forget (ModuleCat.{v} R) (ComplexShape.up ℤ)) C)) with
    Hom X Y := (dgHomComplex R (underlying R X) (underlying R Y)).X }

/-- The enriched Hom object is the graded object of the original Hom complex. Its `n`-th
component is the module of degree-`n` DG morphisms. -/
theorem hom_eq (X Y : C) :
    (of R X ⟶[GradedObject ℤ (ModuleCat.{v} R)] of R Y) =
      (dgHomComplex R X Y).X :=
  (rfl)

/-- The bidegree component of graded composition is the corresponding component of the DG
composition, in the same factor order. -/
@[reassoc]
theorem ιTensorObj_eComp (X Y Z : C) (p q n : ℤ) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (dgHomComplex R X Y).X (dgHomComplex R Y Z).X p q n h ≫
      eComp (GradedObject ℤ (ModuleCat.{v} R)) (of R X) (of R Y) (of R Z) n =
        dgCompMap R X Y Z p q n h := by
  have hcomp := TransportEnrichment.eComp_eq
    (HomologicalComplex.forget (ModuleCat.{v} R) (ComplexShape.up ℤ))
    (of R X) (of R Y) (of R Z)
  -- Evaluate the equality of graded maps at degree `n` before rewriting in `ModuleCat`.
  have hn := (GradedObject.eval n).congr_map hcomp
  refine (congrArg (_ ≫ ·) hn).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (HomologicalComplex.ιTensorObj_forget_μ
      (dgHomComplex R X Y) (dgHomComplex R Y Z) p q n h)).trans (dgCompMap_def ..).symm)

/-- The graded composition evaluated on two homogeneous morphisms is their DG composition. -/
-- The pure tensor must still be present when one of the inputs is zero.
@[simp↓]
theorem eComp_tmul {X Y Z : C} {p q n : ℤ} (h : p + q = n)
    (f : DGHom R p X Y) (g : DGHom R q Y Z) :
    (eComp (GradedObject ℤ (ModuleCat.{v} R)) (of R X) (of R Y) (of R Z) n).hom
      ((GradedObject.Monoidal.ιTensorObj (dgHomComplex R X Y).X (dgHomComplex R Y Z).X
        p q n h).hom (f ⊗ₜ g)) = dgComp R f g h := by
  exact (congrArg (fun k ↦ ModuleCat.Hom.hom k (f ⊗ₜ g))
    (ιTensorObj_eComp R X Y Z p q n h)).trans (dgCompMap_tmul R h f g)

/-- The enriched identity evaluated on the degree-zero unit is the DG identity. -/
@[simp]
theorem eId_apply (X : C) :
    (eId (GradedObject ℤ (ModuleCat.{v} R)) (of R X) 0).hom
      ((GradedObject.Monoidal.tensorUnit₀ (I := ℤ) (C := ModuleCat.{v} R)).inv 1) =
        dgId R X := by
  have hid := (GradedObject.eval (0 : ℤ)).congr_map (TransportEnrichment.eId_eq
    (HomologicalComplex.forget (ModuleCat.{v} R) (ComplexShape.up ℤ)) (of R X))
  have hunit := HomologicalComplex.tensorUnit₀_inv_forget_ε_assoc
    (c := ComplexShape.up ℤ) ((eId (CochainComplex (ModuleCat.{v} R) ℤ) X).f 0)
  have h := (congrArg ((GradedObject.Monoidal.tensorUnit₀ (I := ℤ)).inv ≫ ·) hid).trans hunit
  exact (congrArg (fun k ↦ ModuleCat.Hom.hom k 1) h).trans (dgId_def R X).symm

end DGUnderlyingGradedCategory

end TauCeti
