/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.SpecIntegralClosure
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.Localization.GenericRank

/-!
# Recognizing a normalization by generic rank

Let `A` be a domain over `R` and `B` a nonzero finite normal `R`-algebra embedded in its
generic fibre. A map `Spec B ⟶ Spec A` over `Spec R` identifies `Spec B` with the normalization
of `Spec A` if the generic rank of `B` is at most that of `A`. The comparison proves both
that `B` is a domain and that the map is birational.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Let `K` be the fraction field of `R`, `A` a domain and `B` nonzero, normal and finite over
`R`. A morphism `f : Spec B ⟶ Spec A` over `Spec R` exhibits the normalization of `Spec A` in
its function field if `B` embeds in `K ⊗[R] B` and the generic rank of `B` is at most that of
`A`. -/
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
    -- At the generic point the stalk map defines the algebra map into the function field.
    ((Spec.fromSpecStalk_eq' _ _).trans rfl)

end AlgebraicGeometry.Scheme.Hom
