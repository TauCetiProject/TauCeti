/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Resolution.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.Abelian.RightDerived.Acyclic
import TauCeti.CategoryTheory.Limits.Lattice

/-!
# Higher direct images from Čech resolutions

For a separated morphism and a finite open cover whose charts are affine over
the target, the direct image of the sheaf-valued Čech resolution computes the
higher direct images of a quasi-coherent module.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

variable {ι : Type u} (U : ι → X.Opens)

variable [Finite ι]

private theorem rightAcyclic_cechSheafComplex_X (f : X ⟶ Y) [IsSeparated f]
    (hU : ∀ i, IsAffineHom ((U i).ι ≫ f)) (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    (pushforward f).rightAcyclic (((cechSheafComplexFunctor U).obj M).X n) := by
  let P : X.Opensᵒᵖ ⥤ X.Modules := X.restrictPushforwardPresheaf.flip.obj M
  let terms (a : Fin (n + 1) → ι) : X.Modules :=
    (Scheme.Opens.restrictPushforward (∏ᶜ fun j ↦ U (a j))).obj M
  have hTerms (a : Fin (n + 1) → ι) : (pushforward f).rightAcyclic (terms a) := by
    have : IsAffineHom ((∏ᶜ fun j ↦ U (a j)).ι ≫ f) :=
      CompleteLattice.finite_product_of_forall_finset_inf
        (p := fun V : X.Opens ↦ IsAffineHom (V.ι ≫ f)) U (IsAffineHom.finset_inf_comp f U hU) a
    exact rightAcyclic_restrictPushforward f M _
  let e : ((cechSheafComplexFunctor U).obj M).X n ≅ ∏ᶜ terms :=
    (HomologicalComplex.eval _ (.up ℕ) n).mapIso (eqToIso (cechSheafComplexFunctor_obj U M)) ≪≫
      cechXIso U P n ≪≫
      Limits.Pi.mapIso (fun a ↦ restrictPushforwardPresheafObjIso M (op (∏ᶜ fun j ↦ U (a j))))
  exact (pushforward f).rightAcyclic.prop_of_iso e.symm
    ((pushforward f).rightAcyclic.prop_product (f := terms) hTerms)

/-- For a separated morphism and a finite cover by opens affine over the target, the direct
image of the Čech resolution computes the higher direct images of a quasi-coherent module. -/
def higherDirectImageIsoHomologyPushforwardCechSheafComplex (f : X ⟶ Y) [IsSeparated f]
    (hU : ∀ i, IsAffineHom ((U i).ι ≫ f)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) :
    (f.higherDirectImage q).obj M ≅
      (((pushforward f).mapHomologicalComplex (.up ℕ)).obj
        ((cechSheafComplexFunctor U).obj M)).homology q := by
  have := quasiIso_cechSheafComplexAugmentation U M hcover
  exact (pushforward f).rightDerivedObjIsoOfAcyclicResolution
    (cechSheafComplexAugmentation U M) (rightAcyclic_cechSheafComplex_X U f hU M) q

end AlgebraicGeometry.Scheme.Modules
