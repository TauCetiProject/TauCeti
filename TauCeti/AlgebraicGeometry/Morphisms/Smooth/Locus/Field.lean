/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.FieldTheory.TranscendentalSeparable

/-!
# Smooth points over a field

For a scheme over a field, smoothness at a point is formal smoothness of its local ring as an
algebra over the field. In particular an integral scheme whose function field is separably
generated is smooth at its generic point. This criterion applies over imperfect fields too;
it does not assert smoothness at the closed points. The generic-point criterion uses Mathlib’s
`Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- A point of a scheme locally of finite type over a field is smooth exactly when its local
ring is formally smooth over that field. -/
theorem mem_smoothLocus_iff_formallySmooth_stalk [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (x : X) :
    x ∈ (X ↘ Spec (.of k)).smoothLocus ↔ Algebra.FormallySmooth k (X.presheaf.stalk x) := by
  have : ((X ↘ Spec (.of k)) x).asIdeal.IsPrime := ((X ↘ Spec (.of k)) x).isPrime
  let _ := StructureSheaf.stalkAlgebra k ((X ↘ Spec (.of k)) x)
  have : IsLocalization.AtPrime ((Spec.structureSheaf k).presheaf.stalk ((X ↘ Spec (.of k)) x))
      ((X ↘ Spec (.of k)) x).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk k ((X ↘ Spec (.of k)) x)
  let e : k ≃ₐ[k] ((Spec.structureSheaf k).presheaf.stalk ((X ↘ Spec (.of k)) x)) :=
    IsLocalization.atUnits k (((X ↘ Spec (.of k)) x).asIdeal.primeCompl)
      (fun a ha ↦ isUnit_iff_ne_zero.mpr (fun h ↦ ha (h ▸ Ideal.zero_mem _)))
  have he : (e : k → ((Spec.structureSheaf k).presheaf.stalk ((X ↘ Spec (.of k)) x))) =
      (StructureSheaf.toStalk k ((X ↘ Spec (.of k)) x)) := by
    ext c
    exact e.commutes c
  have : IsIso (StructureSheaf.toStalk k ((X ↘ Spec (.of k)) x)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (he ▸ e.bijective)
  have h := RingHom.FormallySmooth.respectsIso.cancel_left_isIso
    (StructureSheaf.toStalk k ((X ↘ Spec (.of k)) x)) ((X ↘ Spec (.of k)).stalkMap x)
  have hmap : ((X ↘ Spec (.of k)).stalkMap x).hom.comp
      (StructureSheaf.toStalk k ((X ↘ Spec (.of k)) x)).hom =
      algebraMap k (X.presheaf.stalk x) := by
    have hw := Scheme.fromSpecStalk_comp_over k X x
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq'] at hw
    erw [← Spec.map_comp] at hw
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hw)
  erw [hmap, RingHom.formallySmooth_algebraMap] at h
  exact h.symm

/-- A separably generated function field makes the generic point smooth, with no perfectness
assumption on the base field. -/
theorem genericPoint_mem_smoothLocus_of_isSeparablyGenerated [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [Algebra.IsSeparablyGenerated k X.functionField] :
    genericPoint X ∈ (X ↘ Spec (.of k)).smoothLocus := by
  obtain ⟨s, hs, hsep⟩ := Algebra.IsSeparablyGenerated.isSeparable (k := k) (K := X.functionField)
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ((↑) : s → X.functionField)))
      X.functionField := by
    have hrange : Set.range ((↑) : s → X.functionField) = s := Subtype.range_coe
    erw [hrange]
    exact hsep
  have := Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  rw [mem_smoothLocus_iff_formallySmooth_stalk]
  -- The function field is the generic stalk, with its base algebra defined through generic germs.
  convert this using 1
  apply Algebra.algebra_ext
  intro c
  rw [Scheme.algebraMap_stalk_eq_baseRingToStalk,
    Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToStalk_apply, Scheme.baseRingToFunctionField_apply]

end AlgebraicGeometry.Scheme
