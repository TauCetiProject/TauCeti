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

import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Recognizing a normalization by generic rank

Let `A` be a domain over `R` and `B` a nonzero normal `R`-algebra embedded in its finite
generic fibre. An integral morphism `Spec B ⟶ Spec A` over `Spec R` identifies `Spec B` with
the normalization of `Spec A` if the generic rank of `B` is at most that of `A`. The comparison
proves both that `B` is a domain and that the map is birational.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Let `K` be the fraction field of `R`, `A` a domain and `B` a nonzero normal algebra over
`R` embedded in its finite-dimensional generic fibre `K ⊗[R] B`. An integral morphism
`f : Spec B ⟶ Spec A` over `Spec R` exhibits the normalization of `Spec A` in its function
field if the generic rank of `B` is at most that of `A`. -/
theorem exists_normalizationIso_of_genericFiber_finrank_le
    {R K A B : Type u} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing A] [IsDomain A] [Algebra R A]
    [CommRing B] [Nontrivial B] [Algebra R B] [Module.Finite K (K ⊗[R] B)]
    [IsNormalScheme (Spec (.of B))]
    (f : Spec (.of B) ⟶ Spec (.of A)) [IsIntegralHom f]
    (hf : f ≫ Spec.algebraMap R A = Spec.algebraMap R B)
    (hB : Function.Injective (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B))
    (hd : Module.finrank K (K ⊗[R] B) ≤ Module.finrank K (K ⊗[R] A)) :
    let g := (Spec (.of A)).fromSpecStalk (genericPoint (Spec (.of A)))
    ∃ e : Spec (.of B) ≅ g.normalization, e.hom ≫ g.fromNormalization = f := by
  obtain ⟨φ, rfl⟩ := exists_algHom_SpecMap_eq f hf
  let _ := φ.toRingHom.toAlgebra
  have := IsScalarTower.of_algHom φ
  have : Algebra.IsIntegral A B := algebraMap_isIntegral_iff.mp
    ((IsIntegralHom.SpecMap_iff (φ := CommRingCat.ofHom φ.toRingHom)).mp inferInstance)
  have : IsDomain B := isDomain_of_genericFiber_finrank_le K φ hB hd
  have : IsIntegrallyClosed B := (isNormalScheme_Spec_iff (.of B)).mp inferInstance
  have := isFractionRing_of_genericFiber_finrank_le (A := A) K hB hd (FractionRing B)
  let F := (Spec (.of A)).functionField
  have H := exists_normalizationIso_of_isFractionRing A B (FractionRing B) F
  exact H
    ((Spec (.of A)).fromSpecStalk (genericPoint (Spec (.of A))))
    -- At the generic point the stalk map defines the algebra map into the function field.
    ((Spec.fromSpecStalk_eq' _ _).trans rfl)

end AlgebraicGeometry.Scheme.Hom
