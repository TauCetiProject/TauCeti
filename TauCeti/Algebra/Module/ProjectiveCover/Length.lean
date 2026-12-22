/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RingTheory.Artinian.FiniteLength
public import TauCeti.RingTheory.CompositionSeries.Additivity
import TauCeti.Algebra.Module.LinearMap.HomLength
import TauCeti.Algebra.Module.Projective.LinearMap
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Counting composition factors by Hom length out of a projective cover

The length formula over a commutative base ring specializes to the dimension
formula over a field in `ProjectiveCover/Multiplicity.lean`. Length in `ℕ∞` records
infinite weights. Only the module being counted needs finite length over the algebra.
In particular, the projective need not carry a separate scalar action. For finite
endomorphism weight, division recovers the multiplicity.

For the field case see P. Webb, *A Course in Finite Group Representation Theory*,
§7.4, Proposition 7.4.1 and Corollary 7.4.2.
-/

public section

namespace TauCeti

universe w

variable {R A P S : Type*} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup P] [Module A P] [AddCommGroup S] [Module R S] [Module A S]
  [IsScalarTower R A S] [IsSimpleModule A S] {f : P →ₗ[A] S}

private theorem length_from_cover_simple (hf : IsProjectiveCover f)
    {T : Type*} [AddCommGroup T] [Module R T] [Module A T] [IsScalarTower R A T]
    [IsSimpleModule A T] :
    Module.length R (P →ₗ[A] T) =
      jordanHolderMultiplicity A T S * Module.length R (Module.End A S) := by
  rw [← (hf.homEquivOfIsSemisimpleModule R (T := T)).length_eq]
  by_cases h : Nonempty (T ≃ₗ[A] S)
  · rw [jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv S h.some,
      Nat.cast_one, one_mul]
    exact (LinearEquiv.homCongrRight R h.some).length_eq
  · have he := not_nonempty_iff.mp h
    have := subsingleton_linearMap_of_isEmpty_linearEquiv
      (show IsEmpty (S ≃ₗ[A] T) from ⟨fun e ↦ he.elim e.symm⟩)
    rw [jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule S he,
      Nat.cast_zero, zero_mul, Module.length_eq_zero]

/-- Every factor isomorphic to `S` contributes the length of its endomorphism ring
to the Hom length out of a projective cover of `S`. All other simple factors contribute zero. -/
theorem IsProjectiveCover.length_linearMap_eq_jordanHolderMultiplicity_mul_length_end
    (hf : IsProjectiveCover f) (M : Type w) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [IsNoetherian A M] [IsArtinian A M] :
    Module.length R (P →ₗ[A] M) =
      jordanHolderMultiplicity A M S * Module.length R (Module.End A S) := by
  have := hf.projective
  have hM : IsFiniteLength A M :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  refine IsFiniteLength.rec (motive := fun (M : Type w) _ _ _ ↦
    ∀ [Module R M] [IsScalarTower R A M] [IsNoetherian A M] [IsArtinian A M],
      Module.length R (P →ₗ[A] M) =
        jordanHolderMultiplicity A M S * Module.length R (Module.End A S)) ?_ ?_ hM
  · intro M _ _ _ _ _ _ _
    rw [jordanHolderMultiplicity_eq_zero_of_subsingleton S, Nat.cast_zero, zero_mul,
      Module.length_eq_zero]
  · intro M _ _ N _ _ ih _ _ _ _
    rw [length_linearMap_eq_add_of_lift R P N.injective_subtype
      (LinearMap.exact_subtype_mkQ N) (compRight_mkQ_surjective R P N), ih,
      length_from_cover_simple hf, jordanHolderMultiplicity_eq_submodule_add_quotient (S := S) N,
      Nat.cast_add, add_mul]

variable (R)

/-- Recover the multiplicity from the Hom length out of a projective cover
when the endomorphism weight is finite. -/
theorem IsProjectiveCover.jordanHolderMultiplicity_eq_length_linearMap_div
    (hf : IsProjectiveCover f) (M : Type*) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [IsNoetherian A M] [IsArtinian A M]
    (hw : 0 < (Module.length R (Module.End A S)).toNat := by
      apply TauCeti.length_end_toNat_pos_of_isSimpleModule) :
    jordanHolderMultiplicity A M S =
      (Module.length R (P →ₗ[A] M)).toNat / (Module.length R (Module.End A S)).toNat := by
  rw [hf.length_linearMap_eq_jordanHolderMultiplicity_mul_length_end M, ENat.toNat_mul,
    ENat.toNat_natCast, Nat.mul_div_cancel _ hw]

end TauCeti
