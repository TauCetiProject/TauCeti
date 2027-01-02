/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Restriction
import TauCeti.Analysis.Normed.Field.Dense
import TauCeti.NumberTheory.LocalField.NormedField

/-!
# The absolute Galois group of a local field and of a dense subfield

Let `F` be a nonarchimedean local field and `K` a dense subfield, for instance a global field in its
completion at a finite place. Restriction along an embedding of a separably closed normal extension
of `K` into an algebraic closure of `F` is injective on the absolute Galois group of `F`. This is
the consequence of Krasner's lemma in `TauCeti/Analysis/Normed/Field/Dense.lean`, stated for the
valuative relation and the topology of a local field.

## Main results

* `AlgHom.injective_restrictAbsoluteGaloisGroup_of_denseRange`: restriction along an embedding of a
  separably closed normal extension of a dense subfield is injective.
* `TauCeti.injective_absoluteGaloisGroup_mapOfAlgebra_of_denseRange`: Mathlib's homomorphism
  `Field.absoluteGaloisGroup.mapOfAlgebra K F` is injective for `K` dense in `F`.
* `AlgHom.absoluteGaloisGroupMap_injective_of_denseRange`: for an embedding of separable closures,
  the homomorphism `TauCeti.absoluteGaloisGroupMap` of absolute Galois groups is injective for `K`
  dense in `F`.
-/

public section

variable {K F E : Type*} [Field K] [Field F] [Algebra K F] [Field E] [Algebra K E] [Normal K E]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open TauCeti in
/-- **The absolute Galois group of a local field embeds into that of a dense subfield.** Let `K` be
a dense subfield of a nonarchimedean local field `F`, and `j` an embedding over `K` of a separably
closed normal extension `E` of `K` into an algebraic closure of `F`. Restriction along `j` is an
injective homomorphism `G_F → Gal(E/K)`. -/
theorem AlgHom.injective_restrictAbsoluteGaloisGroup_of_denseRange [IsSepClosed E]
    (j : E →ₐ[K] AlgebraicClosure F) (hK : DenseRange (algebraMap K F)) :
    Function.Injective j.restrictAbsoluteGaloisGroup := by
  -- The normalized absolute value of `F` induces the given topology.
  let := normalizedNormedField F
  have := normalizedNormedField_isUltrametricDist F
  have := normalizedNormedField_completeSpace F
  have hK' : @DenseRange F (normalizedNormedFieldTopology F) K (algebraMap K F) := by
    rwa [normalizedNormedField_topology_eq]
  intro σ τ h
  rw [j.restrictAbsoluteGaloisGroup_apply, j.restrictAbsoluteGaloisGroup_apply] at h
  exact j.injective_restrictNormalHom_comp_restrictScalarsHom_of_denseRange (L := F) hK' h

/-- Mathlib's homomorphism `Field.absoluteGaloisGroup.mapOfAlgebra K F : G_F → G_K` is injective for
a dense subfield `K` of a nonarchimedean local field `F`. -/
theorem TauCeti.injective_absoluteGaloisGroup_mapOfAlgebra_of_denseRange
    [Algebra (AlgebraicClosure K) (AlgebraicClosure F)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)]
    (hK : DenseRange (algebraMap K F)) :
    Function.Injective (Field.absoluteGaloisGroup.mapOfAlgebra K F) := fun σ τ h ↦
  (IsScalarTower.toAlgHom K (AlgebraicClosure K)
    (AlgebraicClosure F)).injective_restrictAbsoluteGaloisGroup_of_denseRange hK <| by
      rwa [AlgHom.restrictAbsoluteGaloisGroup_toAlgHom, AlgHom.restrictAbsoluteGaloisGroup_toAlgHom]

open TauCeti in
/-- For a dense subfield `K` of a nonarchimedean local field `F` and an embedding `j` over `K` of
separable closures, the homomorphism `G_F → G_K` given by restriction along `j` is injective. -/
theorem AlgHom.absoluteGaloisGroupMap_injective_of_denseRange
    (j : SeparableClosure K →ₐ[K] SeparableClosure F) (hK : DenseRange (algebraMap K F)) :
    Function.Injective (absoluteGaloisGroupMap j) := by
  -- The embedding of `Kˢ` in the algebraic closure of `F` given by `j`.
  let i : SeparableClosure K →ₐ[K] AlgebraicClosure F :=
    ((separableClosure F (AlgebraicClosure F)).val.restrictScalars K).comp j
  have h : absoluteGaloisGroupMap j ∘ absoluteGaloisGroupRestrictEquiv F =
      i.restrictAbsoluteGaloisGroup := by
    refine funext fun τ ↦ (i.restrictAbsoluteGaloisGroup_eq_iff.2 fun x ↦ ?_).symm
    simp only [i, Function.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      IntermediateField.coe_val, absoluteGaloisGroupMap_commutes,
      Field.absoluteGaloisGroup.toRingEquiv_apply]
    -- `toAlgEquiv` is the identity, between two definitionally equal types.
    exact coe_absoluteGaloisGroupRestrictEquiv_apply _ _ _
  refine Function.Injective.of_comp_right ?_ (absoluteGaloisGroupRestrictEquiv F).surjective
  rw [h]
  exact i.injective_restrictAbsoluteGaloisGroup_of_denseRange hK
