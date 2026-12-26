/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.LinearYonedaObj
public import TauCeti.AlgebraicTopology.CosimplicialObject.CechResolution
import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex

/-!
# Computing presheaf cohomology by a weakly initial Čech diagram

For coefficients in modules, applying Hom to the projective Čech resolution gives
the alternating-coface complex. The resulting identification with Ext computes
presheaf cohomology. The universe lift on the right accounts for potentially large
categories with small morphisms.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicTopology HomologicalComplex

universe u v

namespace CategoryTheory.CechCoproduct

variable {C : Type u} [Category.{v} C] {U : C} (X : CechCoproduct U)
  {R : Type v} [CommRing R] (h : ∀ T : C, Nonempty (U ⟶ T)) (F : C ⥤ ModuleCat.{v} R)

/-- Evaluation transforms precomposition with the alternating sum of the faces into
the alternating sum of the cofaces of the coefficient diagram. -/
theorem homEquiv_d (n : ℕ) (φ : (freeCoyoneda R C).obj (op (X.obj n)) ⟶ F) :
    freeCoyoneda.homEquiv (X.obj (n + 1)) F
      ((X.resolution R h).complex.d (n + 1) n ≫ φ) =
    ((X.complex.obj F).d n (n + 1)).hom (freeCoyoneda.homEquiv (X.obj n) F φ) := by
  erw [AlternatingFaceMapComplex.obj_d_eq (X.freeNerve R).left,
    AlternatingCofaceMapComplex.obj_d_eq (X.cosimplicial ⋙ F)]
  erw [Preadditive.sum_comp, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [Preadditive.zsmul_comp, map_zsmul, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  exact congrArg ((-1 : ℤ) ^ i.val • ·)
    (freeCoyoneda.homEquiv_map_comp (X.cosimplicial.δ i) φ)

/-- The Yoneda comparison of the Hom complex with the Čech complex. -/
@[expose] def linearYonedaIso :
    (X.resolution R h).complex.linearYonedaObj R F ≅
      ((ModuleCat.uliftFunctor.{u, v} R).mapHomologicalComplex _).obj (X.complex.obj F) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦
    ((freeCoyoneda.homEquiv (X.obj n) F).trans
      (ULift.moduleEquiv (R := R) (M := F.obj (X.obj n))).symm).toModuleIso)
    (fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
      exact congrArg ULift.up (X.homEquiv_d h F i φ).symm)

/-- Presheaf cohomology as Ext out of the constant rank-one module. -/
def extIso [HasExt.{max u v} (C ⥤ ModuleCat.{v} R)] (n : ℕ) :
    ModuleCat.of R (Abelian.Ext ((Functor.const C).obj (ModuleCat.of R R)) F n) ≅
      (ModuleCat.uliftFunctor.{u, v} R).obj ((X.complex.obj F).homology n) :=
  (X.resolution R h).extIsoHomologyLinearYonedaObj F n ≪≫
    homologyMapIso (X.linearYonedaIso h F) n ≪≫
    ((X.complex.obj F).sc n).mapHomologyIso (ModuleCat.uliftFunctor.{u, v} R)

/-- The linear equivalence with Čech cohomology, removing the universe lift. -/
def extEquiv [HasExt.{max u v} (C ⥤ ModuleCat.{v} R)] (n : ℕ) :
    Abelian.Ext ((Functor.const C).obj (ModuleCat.of R R)) F n ≃ₗ[R]
      (X.complex.obj F).homology n :=
  (X.extIso h F n).toLinearEquiv.trans ULift.moduleEquiv

end CategoryTheory.CechCoproduct
