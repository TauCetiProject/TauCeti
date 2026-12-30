/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Cotangent maps along formally étale morphisms

Pullback along a formally étale morphism over an affine base preserves the sheaf of relative
differentials. This is stated for the cotangent map
(`TauCeti.AlgebraicGeometry.isIso_cotangentMap_of_formallyEtale`) and for the morphism
`relativeDifferentialsPullbackHom` of the commutative square over the identity of the base
(`TauCeti.AlgebraicGeometry.isIso_relativeDifferentialsPullbackHom_of_formallyEtale`).
-/

public section

open AlgebraicGeometry CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry

universe u

/-- The cotangent map of a formally étale morphism is an isomorphism. -/
instance isIso_cotangentMap_of_formallyEtale (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    [FormallyEtale f] : IsIso (cotangentMap R f) := by
  refine Scheme.Modules.Hom.isIso_of_isBasis _ f.isBasis_range_affineOpens_le_preimage ?_
  rintro ⟨⟨U, V⟩, hUV⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let : Algebra R Γ(Y, V) := ((Y.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  let : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
  have := Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R f V.val U.val hUV
  have : Algebra.FormallyEtale Γ(Y, V) Γ(X, U) := f.formallyEtale_appLE V.property U.property hUV
  let e := pullbackRelativeDifferentialsSectionsEquiv R f V U hUV
  -- On `U` the cotangent map is the base change map of Kähler differentials.
  have hcomp : (cotangentMap R f).app U.val ∘ e = relativeDifferentialsSectionsEquiv R X U ∘
      KaehlerDifferential.mapBaseChange R Γ(Y, V) Γ(X, U) :=
    funext (cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv R f V U hUV)
  -- That map is the isomorphism `tensorKaehlerEquivOfFormallyEtale` for a formally étale algebra.
  have hbij : Function.Bijective (KaehlerDifferential.mapBaseChange R Γ(Y, V) Γ(X, U)) := by
    rw [← funext (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply R Γ(Y, V) Γ(X, U))]
    exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R Γ(Y, V) Γ(X, U)).bijective
  apply (Function.Bijective.of_comp_iff _ e.bijective).mp
  rw [hcomp]
  exact (relativeDifferentialsSectionsEquiv R X U).bijective.comp hbij

/-- Differentials pull back to differentials along a formally étale morphism over `Spec R`. -/
instance isIso_relativeDifferentialsPullbackHom_of_formallyEtale (R : Type u) [CommRing R]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y)
    [f.IsOver (Spec (.of R))] [FormallyEtale f] :
    IsIso (relativeDifferentialsPullbackHom (f.commSq_specMap_algebraMap_self R)) := by
  rw [← cotangentMap_eq_relativeDifferentialsPullbackHom]
  infer_instance

end TauCeti.AlgebraicGeometry
