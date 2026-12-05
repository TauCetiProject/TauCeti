/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Monoidal
public import TauCeti.Algebra.Category.GradedModuleCat.Shift

/-!
# Coherence of internal shifts with tensor products

The comparison `tensorShiftIso M N a b : M{a} ⊗ N{b} ≅ (M ⊗ N){a+b}`
is compatible with associators, unitors, the unsigned symmetry and successive shifts.
Consequently, moving shifts through a tensor expression does not depend on its
parenthesization, on whether shifts are combined first, or on which factor is moved first.
The equalities below include the transports along the corresponding integer identities.

These are internal shifts over a graded commutative coefficient ring. No Koszul signs,
finite generation or concentration of the coefficient ring in degree zero are required.
The conventions and tensor comparisons are those of
`TauCeti.Algebra.Category.GradedModuleCat.Monoidal` and
`TauCeti.Algebra.Category.GradedModuleCat.Shift`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.GradedModuleCat

universe uk u

variable {k : Type uk} {A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

variable (M N P : GradedModuleCat.{u} 𝒜) (a b c d : ℤ)

/-- Moving shifts through a triple tensor commutes with the associator. -/
@[reassoc]
theorem tensorShiftIso_associator :
    ((tensorShiftIso M N a b).hom ▷ P.shiftObj c) ≫
        (tensorShiftIso (M ⊗ N) P (a + b) c).hom ≫
        (shiftFunctor ((a + b) + c)).map (α_ M N P).hom ≫
        eqToHom (congrArg (fun n ↦ (M ⊗ (N ⊗ P)).shiftObj n) (add_assoc a b c)) =
      (α_ (M.shiftObj a) (N.shiftObj b) (P.shiftObj c)).hom ≫
        (M.shiftObj a ◁ (tensorShiftIso N P b c).hom) ≫
        (tensorShiftIso M (N ⊗ P) a (b + c)).hom := by
  apply hom_ext
  ext x
  simp [hom_comp, hom_shiftFunctor_map,
    whiskerRight_hom, whiskerLeft_hom, tensorShiftIso_hom_hom, associator_hom_hom]
  simpa only [LinearMap.id_apply] using LinearMap.congr_fun
    (hom_eqToHom_shiftObj 𝒜 (M ⊗ (N ⊗ P)) (add_assoc a b c)) _

/-- Moving two shifts through the unsigned swap exchanges their order without a sign. -/
@[reassoc]
theorem tensorShiftIso_braiding :
    (tensorShiftIso M N a b).hom ≫
        (shiftFunctor (a + b)).map (β_ M N).hom ≫
        eqToHom (congrArg (fun n ↦ (N ⊗ M).shiftObj n) (add_comm a b)) =
      (β_ (M.shiftObj a) (N.shiftObj b)).hom ≫ (tensorShiftIso N M b a).hom := by
  apply hom_ext
  ext x
  simp [hom_comp, hom_shiftFunctor_map,
    tensorShiftIso_hom_hom, braiding_hom_hom]
  simpa only [LinearMap.id_apply] using LinearMap.congr_fun
    (hom_eqToHom_shiftObj 𝒜 (N ⊗ M) (add_comm a b)) _

/-- Moving zero shifts out of both factors agrees with removing them separately. -/
@[reassoc]
theorem tensorShiftIso_zero :
    (tensorShiftIso M N 0 0).hom ≫ (shiftFunctorZeroIso 𝒜).hom.app (M ⊗ N) =
      (shiftFunctorZeroIso 𝒜).hom.app M ⊗ₘ (shiftFunctorZeroIso 𝒜).hom.app N := by
  apply tensor_ext
  intro m n
  simp [hom_comp, hom_shiftFunctorZeroIso_hom_app, tensorShiftIso_hom_hom]

/-- Moving a shift through the tensor unit agrees with the left unitor. -/
@[reassoc]
theorem tensorShiftIso_leftUnitor :
    ((shiftFunctorZeroIso 𝒜).inv.app (𝟙_ (GradedModuleCat.{u} 𝒜)) ▷ M.shiftObj a) ≫
        (tensorShiftIso (𝟙_ (GradedModuleCat.{u} 𝒜)) M 0 a).hom ≫
        (shiftFunctor (0 + a)).map (λ_ M).hom ≫
        eqToHom (congrArg M.shiftObj (zero_add a)) =
      (λ_ (M.shiftObj a)).hom := by
  apply hom_ext
  ext x
  simp [hom_comp, hom_shiftFunctor_map,
    whiskerRight_hom, hom_shiftFunctorZeroIso_inv_app, tensorShiftIso_hom_hom,
    leftUnitor_hom_hom]

/-- Moving a shift through the tensor unit agrees with the right unitor. -/
@[reassoc]
theorem tensorShiftIso_rightUnitor :
    (M.shiftObj a ◁ (shiftFunctorZeroIso 𝒜).inv.app (𝟙_ (GradedModuleCat.{u} 𝒜))) ≫
        (tensorShiftIso M (𝟙_ (GradedModuleCat.{u} 𝒜)) a 0).hom ≫
        (shiftFunctor (a + 0)).map (ρ_ M).hom ≫
        eqToHom (congrArg M.shiftObj (add_zero a)) =
      (ρ_ (M.shiftObj a)).hom := by
  apply hom_ext
  ext x
  simp [hom_comp, hom_shiftFunctor_map,
    whiskerLeft_hom, hom_shiftFunctorZeroIso_inv_app, tensorShiftIso_hom_hom,
    rightUnitor_hom_hom]

/-- Combining successive shifts in each factor before taking the tensor comparison agrees
with taking the tensor comparisons first and then combining their shifts. -/
@[reassoc]
theorem tensorShiftIso_add :
    ((shiftFunctorAddIso 𝒜 a c).hom.app M ⊗ₘ
        (shiftFunctorAddIso 𝒜 b d).hom.app N) ≫
        (tensorShiftIso M N (a + c) (b + d)).hom =
      (tensorShiftIso (M.shiftObj a) (N.shiftObj b) c d).hom ≫
        (shiftFunctor (c + d)).map (tensorShiftIso M N a b).hom ≫
        (shiftFunctorAddIso 𝒜 (a + b) (c + d)).hom.app (M ⊗ N) ≫
        eqToHom (congrArg (fun n ↦ (M ⊗ N).shiftObj n) (by omega :
          (a + b) + (c + d) = (a + c) + (b + d))) := by
  apply hom_ext
  ext x
  simp [hom_comp, hom_shiftFunctor_map,
    tensorHom_hom, hom_shiftFunctorAddIso_hom_app, tensorShiftIso_hom_hom]
  simpa only [LinearMap.id_apply] using (LinearMap.congr_fun
    (hom_eqToHom_shiftObj 𝒜 (M ⊗ N) (by omega :
      (a + b) + (c + d) = (a + c) + (b + d))) x).symm

end TauCeti.GradedModuleCat
