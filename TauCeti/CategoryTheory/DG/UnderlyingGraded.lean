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
forgetful functor. The degree-`n` Hom module is definitionally the module of degree-`n` DG
morphisms. The formulas for composition and identity let calculations in the graded enrichment
use those morphisms directly.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u

variable (R : Type v) [CommRing R] (C : Type u)

/-- Objects of a DG category viewed with the enrichment in graded modules obtained by forgetting
the differentials of all its Hom complexes. -/
noncomputable abbrev DGUnderlyingGradedCategory :=
  TransportEnrichment (HomologicalComplex.forget (ModuleCat.{v} R) (ComplexShape.up ℤ)) C

namespace DGUnderlyingGradedCategory

variable {C}

/-- View a DG object in the underlying graded category. -/
noncomputable abbrev of (X : C) : DGUnderlyingGradedCategory R C := X

/-- Recover the DG object from an object of the underlying graded category. -/
noncomputable abbrev underlying (X : DGUnderlyingGradedCategory R C) : C := X

variable [DGCategory R C]

/-- Graded composition on the pure tensor of homogeneous DG morphisms `f` and `g` gives
their DG composite in degree `n = p + q`, with `f` as the first tensor factor. -/
-- The pure tensor must still be present when one of the inputs is zero.
@[simp↓]
theorem eComp_tmul {X Y Z : C} {p q n : ℤ} (h : p + q = n)
    (f : DGHom R p X Y) (g : DGHom R q Y Z) :
    (eComp (GradedObject ℤ (ModuleCat.{v} R)) (of R X) (of R Y) (of R Z) n).hom
      ((GradedObject.Monoidal.ιTensorObj (dgHomComplex R X Y).X (dgHomComplex R Y Z).X
        p q n h).hom (f ⊗ₜ g)) = dgComp R f g h := by
  let ι := HomologicalComplex.ιTensorObj (dgHomComplex R X Y) (dgHomComplex R Y Z) p q n h
  have hcomp : ι ≫ eComp (GradedObject ℤ (ModuleCat.{v} R)) (of R X) (of R Y) (of R Z) n =
      dgCompMap R X Y Z p q n h := by
    let F := HomologicalComplex.forget (ModuleCat.{v} R) (ComplexShape.up ℤ)
    -- `Monoidal.inducingFunctorData` takes the identity as the tensor comparison.
    have hμ : Functor.LaxMonoidal.μ F (dgHomComplex R X Y) (dgHomComplex R Y Z) = 𝟙 _ := rfl
    have hgraded := TransportEnrichment.eComp_eq F (of R X) (of R Y) (of R Z)
    rw [hμ, Category.id_comp] at hgraded
    have hn := (GradedObject.eval n).congr_map hgraded
    simp only [GradedObject.eval_map, F, HomologicalComplex.forget_map] at hn
    exact (congrArg (ι ≫ ·) hn).trans (dgCompMap_def R X Y Z p q n h).symm
  exact (congrArg (fun k ↦ ModuleCat.Hom.hom k (f ⊗ₜ g)) hcomp).trans (dgCompMap_tmul R h f g)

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
