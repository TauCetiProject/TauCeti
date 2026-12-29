/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Affine
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Cotangent maps along formally étale morphisms

Pullback along a formally étale morphism over an affine base preserves the sheaf of relative
differentials. This is stated for the cotangent map
(`TauCeti.AlgebraicGeometry.isIso_cotangentMap_of_formallyEtale`) and for the morphism
`relativeDifferentialsPullbackHom` of the commutative square over the identity of the base
(`TauCeti.AlgebraicGeometry.isIso_relativeDifferentialsPullbackHom_of_formallyEtale`).
For a formally étale affine chart of a scheme over an affine base, the resulting comparison of
the pulled-back relative differentials with those of the chart is
`TauCeti.AlgebraicGeometry.relativeDifferentialsPullbackIsoOfFormallyEtale`.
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

/-- For a formally étale morphism `chart : Spec B ⟶ G` over `Spec R`, pulling back the relative
differentials of `G` over `Spec R` gives the relative differentials of `Spec B` over `Spec R`. -/
noncomputable def relativeDifferentialsPullbackIsoOfFormallyEtale
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] (chart : Spec (.of B) ⟶ X)
    [TauCeti.AlgebraicGeometry.FormallyEtale chart]
    (hchart : chart ≫ (X ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    (Scheme.Modules.pullback chart).obj (X ↘ Spec (.of R)).relativeDifferentials ≅
      (Spec (.of B) ↘ Spec (.of R)).relativeDifferentials := by
  haveI : chart.IsOver (Spec (.of R)) := ⟨hchart⟩
  let C : CommSq chart (Spec (.of B) ↘ Spec (.of R)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R))) :=
    chart.commSq_specMap_algebraMap_self R
  have hC : IsIso C.relativeDifferentialsPullbackHom := by
    have hrel : C.relativeDifferentialsPullbackHom ≫
          ((Spec (.of B)).relativeDifferentialsOverSpecIso R).hom =
        (Scheme.Modules.pullback chart).map (X.relativeDifferentialsOverSpecIso R).hom ≫
          TauCeti.AlgebraicGeometry.relativeDifferentialsPullbackHom C :=
      CommSq.relativeDifferentialsPullbackHom_comp_relativeDifferentialsOverSpecIso_hom
        (R := R) (S := R) C
    have hbase : IsIso (TauCeti.AlgebraicGeometry.relativeDifferentialsPullbackHom C) := by
      change IsIso (TauCeti.AlgebraicGeometry.relativeDifferentialsPullbackHom
        (chart.commSq_specMap_algebraMap_self R))
      infer_instance
    have hmap : IsIso ((Scheme.Modules.pullback chart).map
        (X.relativeDifferentialsOverSpecIso R).hom) := inferInstance
    have hrhs : IsIso ((Scheme.Modules.pullback chart).map
          (X.relativeDifferentialsOverSpecIso R).hom ≫
        TauCeti.AlgebraicGeometry.relativeDifferentialsPullbackHom C) :=
      IsIso.comp_isIso' hmap hbase
    have hlhs : IsIso (C.relativeDifferentialsPullbackHom ≫
        ((Spec (.of B)).relativeDifferentialsOverSpecIso R).hom) := by
      rw [hrel]
      exact hrhs
    exact IsIso.of_isIso_comp_right C.relativeDifferentialsPullbackHom
      ((Spec (.of B)).relativeDifferentialsOverSpecIso R).hom
  exact @asIso _ _ _ _ C.relativeDifferentialsPullbackHom hC

/-- On sections, `relativeDifferentialsPullbackIsoOfFormallyEtale` sends the pullback of `d b`
to the differential of `chart.app V b`. -/
@[simp]
theorem relativeDifferentialsPullbackIsoOfFormallyEtale_hom_app_pullbackSections_d
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (X : Scheme.{u}) [X.Over (Spec (.of R))] (chart : Spec (.of B) ⟶ X)
    [TauCeti.AlgebraicGeometry.FormallyEtale chart]
    (hchart : chart ≫ (X ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (V : X.Opens) (b : Γ(X, V)) :
    (relativeDifferentialsPullbackIsoOfFormallyEtale X chart hchart).hom.app (chart ⁻¹ᵁ V)
        (chart.pullbackSections (X ↘ Spec (.of R)).relativeDifferentials V
          ((X ↘ Spec (.of R)).universalDerivation.d (X := .op V) b)) =
      (Spec (.of B) ↘ Spec (.of R)).universalDerivation.d
        (X := .op (chart ⁻¹ᵁ V)) (chart.app V b) := by
  let := (⟨hchart⟩ : chart.IsOver (Spec (.of R)))
  unfold relativeDifferentialsPullbackIsoOfFormallyEtale
  exact CommSq.relativeDifferentialsPullbackHom_app_pullbackSections_d
    (chart.commSq_specMap_algebraMap_self R) V b

end TauCeti.AlgebraicGeometry
