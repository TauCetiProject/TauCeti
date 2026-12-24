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

private noncomputable def normalizationIsoOfIsoSource {X Y Z : Scheme.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g]
    [QuasiSeparated g] (e : X ≅ Y) (he : e.hom ≫ g = f) : f.normalization ≅ g.normalization where
  hom := f.normalizationMap g e.hom he
  inv := g.normalizationMap f e.inv (by rw [← he, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    rw [Scheme.Hom.normalizationMap_comp]
    simp only [Iso.hom_inv_id, Scheme.Hom.normalizationMap_id]
  inv_hom_id := by
    rw [Scheme.Hom.normalizationMap_comp]
    simp only [Iso.inv_hom_id, Scheme.Hom.normalizationMap_id]

private theorem exists_normalizationIso_of_isFractionRing (A B : Type u)
    [CommRing A] [IsDomain A] [CommRing B] [IsIntegrallyClosed B]
    [Algebra A B] [Algebra.IsIntegral A B] [IsFractionRing A (FractionRing B)] :
    let g := (Spec (.of A)).fromSpecStalk (genericPoint (Spec (.of A)))
    ∃ e : Spec (.of B) ≅ g.normalization, e.hom ≫ g.fromNormalization = Spec.algebraMap A B := by
  let L := FractionRing B
  let f := Spec.algebraMap A L
  let g := (Spec (.of A)).fromSpecStalk (genericPoint (Spec (.of A)))
  let i := normalizationSpecIso A L B
  let e := specFractionRingIsoFunctionField A L
  let j := normalizationIsoOfIsoSource f g e
    (specFractionRingIsoFunctionField_hom_fromSpecStalk A L)
  refine ⟨i.symm ≪≫ j, ?_⟩
  change (i.inv ≫ j.hom) ≫ g.fromNormalization = _
  rw [Category.assoc, show j.hom ≫ g.fromNormalization = f.fromNormalization from
    Scheme.Hom.normalizationMap_fromNormalization ..]
  change i.inv ≫ (Spec.algebraMap A L).fromNormalization = _
  rw [← normalizationSpecIso_hom_algebraMap (A := A) (B := L) (C := B)]
  exact i.inv_hom_id_assoc _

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
  exact exists_normalizationIso_of_isFractionRing A B

end TauCeti.AlgebraicGeometry
