/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.SpecIntegralClosure
public import TauCeti.AlgebraicGeometry.Normalization.Basic
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.IntegralClosure.GenericRank

/-! # Comparison of a finite normal algebra with the normalization via generic rank -/

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct nonZeroDivisors

namespace TauCeti.AlgebraicGeometry

universe u

private theorem exists_normalizationIso_of_isFractionRing (A B : Type u)
    [CommRing A] [IsDomain A] [CommRing B] [IsIntegrallyClosed B]
    [Algebra A B] [Algebra.IsIntegral A B] [IsFractionRing A (FractionRing B)]
    (F : Type u) [CommRing F] [Algebra A F] [IsFractionRing A F]
    (g : Spec (.of F) ⟶ Spec (.of A)) [QuasiCompact g] [QuasiSeparated g]
    (hg : g = Spec.algebraMap A F) :
    ∃ e : Spec (.of B) ≅ g.normalization, e.hom ≫ g.fromNormalization = Spec.algebraMap A B := by
  let e : FractionRing B ≃ₐ[A] F := IsLocalization.algEquiv A⁰ _ _
  let _ : Algebra B F := (e.toRingHom.comp (algebraMap B (FractionRing B))).toAlgebra
  have : IsScalarTower A B F := .of_algebraMap_eq fun a ↦ by
    change algebraMap A F a = e (algebraMap B (FractionRing B) (algebraMap A B a))
    rw [← IsScalarTower.algebraMap_apply, e.commutes]
  have : IsIntegralClosure B A F := IsIntegralClosure.of_algEquiv B e fun _ ↦ rfl
  let i := overNormalizationSpecIso A F B hg
  exact ⟨(Over.forget _).mapIso i.symm, Over.w i.inv⟩

/-- A morphism `f : Spec B ⟶ Spec A` over `Spec R`, with `A` a domain and `B` normal and finite
over `R`, is the normalization of `Spec A` in its function field when `B` embeds into its generic
fibre over `R` and its generic rank is at most that of `A`. -/
theorem exists_normalizationIso_of_genericFiber_finrank_le
    {R K A B : Type u} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing A] [IsDomain A] [Algebra R A]
    [CommRing B] [Nontrivial B] [Algebra R B] [Module.Finite R B] [IsNormalScheme (Spec (.of B))]
    (f : Spec (.of B) ⟶ Spec (.of A)) (hf : f ≫ Spec.algebraMap R A = Spec.algebraMap R B)
    (hB : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B))
    (hd : Module.finrank K (K ⊗[R] B) ≤ Module.finrank K (K ⊗[R] A)) :
    let g := (Spec (.of A)).fromSpecStalk (genericPoint (Spec (.of A)))
    ∃ e : Spec (.of B) ≅ g.normalization, e.hom ≫ g.fromNormalization = f := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  have hφ : CommRingCat.ofHom (algebraMap R A) ≫ φ = CommRingCat.ofHom (algebraMap R B) :=
    Spec.map_injective ((Spec.map_comp _ _).trans hf)
  let _ : Algebra A B := φ.hom.toAlgebra
  have : IsScalarTower R A B :=
    .of_algebraMap_eq fun r ↦ (ConcreteCategory.congr_hom hφ r).symm
  have : Module.Finite A B := Module.Finite.of_restrictScalars_finite R A B
  have : IsDomain B := isDomain_of_genericFiber_finrank_le K (IsScalarTower.toAlgHom R A B) hB hd
  have : IsIntegrallyClosed B := (isNormalScheme_Spec_iff (.of B)).mp inferInstance
  have := isFractionRing_of_genericFiber_finrank_le (A := A) K hB hd
  let F := (Spec (.of A)).functionField
  have H := exists_normalizationIso_of_isFractionRing A B F
  exact H
    ((Spec (.of A)).fromSpecStalk (genericPoint (Spec (.of A))))
    ((Spec.fromSpecStalk_eq' _ _).trans rfl)

end TauCeti.AlgebraicGeometry
