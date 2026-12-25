/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import TauCeti.RingTheory.Artinian.FiniteLength
public import TauCeti.RingTheory.CompositionSeries.Additivity
import TauCeti.Algebra.Module.LinearMap.HomLength
import TauCeti.RingTheory.Length.Free
import TauCeti.RingTheory.SimpleModule.Essential
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Counting composition factors by Hom length into an injective envelope

A map from a semisimple module into an essential extension lands in the distinguished
submodule. For the injective envelope of a simple module this computes the contribution
of each simple factor. Extension of maps along submodule inclusions gives additivity.

This is the injective counterpart of `TauCeti.IsProjectiveCover`'s multiplicity formula
in `ProjectiveCover/Multiplicity.lean`. Compare the commutative cogenerator calculation
in `Injective/Cogenerator/Basic.lean`. Here the module being counted carries no specified
action of the coefficient ring. Division by a finite endomorphism weight recovers
the multiplicity.

## Why the size bound matters

Mathlib's `Module.Injective` tests extensions only in the universe of the target.
Let `k` be a field in that universe and `K` a field extension too large for it.
Take the upper triangular ring with diagonal `k, K` and upper-right bimodule `K`.
Every small left module is supported at the first vertex, since a nonzero vector
at the second would give an embedding of `K`. Thus the first simple `S = (k, 0)`
is its own injective envelope in the small universe.

In a larger universe, take the length-two module `M = (k, K)` with off-diagonal
action `(b, y) ↦ φ(b * y)` for a nonzero `k`-linear functional `φ : K → k`.
Its first component is a copy of `S` and the quotient is the other simple.
Yet every map to `S` vanishes, since the off-diagonal action spans the first
component. Thus the injective counting formula fails for this `M`.
-/

public section

namespace TauCeti

universe v w

variable {A S : Type*} [Ring A] [AddCommGroup S] [Module A S]
  {I : Type v} [AddCommGroup I] [Module A I] {e : S →ₗ[A] I}

variable {R : Type*} [Ring R] [Module R S] [Module R I] [SMulCommClass A R S]
  [SMulCommClass A R I] [LinearMap.CompatibleSMul S I R A] [IsSimpleModule A S]

private theorem length_into_envelope_simple (he : IsInjectiveEnvelope e)
    {T : Type*} [AddCommGroup T] [Module A T] [IsSimpleModule A T] :
    Module.length R (T →ₗ[A] I) =
      jordanHolderMultiplicity A T S * Module.length R (Module.End A S) := by
  rw [← (he.isEssential_range.homEquivOfIsSemisimpleModule R he.injective (T := T)).length_eq]
  by_cases h : Nonempty (T ≃ₗ[A] S)
  · rw [jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv S h.some,
      Nat.cast_one, one_mul]
    exact (LinearEquiv.congrLeft S R h.some).length_eq
  · have h' := not_nonempty_iff.mp h
    have := subsingleton_linearMap_of_isEmpty_linearEquiv h'
    rw [jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule S h',
      Nat.cast_zero, zero_mul, Module.length_eq_zero]

/-- The length of Hom into the injective envelope of `S` is the multiplicity of `S`
times the length of its endomorphism ring. The size bound on the algebra permits
extension of maps from modules in arbitrary universes. -/
theorem IsInjectiveEnvelope.length_linearMap_eq_jordanHolderMultiplicity_mul_length_end
    [Small.{v} A] (he : IsInjectiveEnvelope e) (M : Type w) [AddCommGroup M] [Module A M]
    [IsNoetherian A M] [IsArtinian A M] :
    Module.length R (M →ₗ[A] I) =
      jordanHolderMultiplicity A M S * Module.length R (Module.End A S) := by
  have := he.moduleInjective
  have hM : IsFiniteLength A M :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  refine IsFiniteLength.rec (motive := fun (M : Type w) _ _ _ ↦
    ∀ [IsNoetherian A M] [IsArtinian A M], Module.length R (M →ₗ[A] I) =
      jordanHolderMultiplicity A M S * Module.length R (Module.End A S)) ?_ ?_ hM
  · intro M _ _ _ _ _
    rw [jordanHolderMultiplicity_eq_zero_of_subsingleton S, Nat.cast_zero, zero_mul,
      Module.length_eq_zero]
  · intro M _ _ N _ _ ih _ _
    rw [length_linearMap_eq_add_of_extension R I N.mkQ_surjective
        (LinearMap.exact_subtype_mkQ N)
        (Module.Injective.extension_property A I N M N.subtype N.injective_subtype),
      length_into_envelope_simple he, ih,
      jordanHolderMultiplicity_eq_submodule_add_quotient (S := S) N,
      Nat.cast_add, add_mul, add_comm]

variable (R)

/-- Recover the multiplicity from the Hom length into an injective envelope
when the endomorphism weight is finite. The algebra action on the source suffices. -/
theorem IsInjectiveEnvelope.jordanHolderMultiplicity_eq_length_linearMap_div
    [Small.{v} A] (he : IsInjectiveEnvelope e)
    (M : Type*) [AddCommGroup M] [Module A M] [IsNoetherian A M] [IsArtinian A M]
    (hw : 0 < (Module.length R (Module.End A S)).toNat := by
      apply TauCeti.length_end_toNat_pos_of_isSimpleModule) :
    jordanHolderMultiplicity A M S =
      (Module.length R (M →ₗ[A] I)).toNat / (Module.length R (Module.End A S)).toNat := by
  rw [he.length_linearMap_eq_jordanHolderMultiplicity_mul_length_end M, ENat.toNat_mul,
    ENat.toNat_natCast, Nat.mul_div_cancel _ hw]

/-- Over a division ring the injective multiplicity formula computes the dimension of Hom.
It requires finite length over the algebra only. As usual, `finrank` returns zero for
infinite-dimensional spaces, in which case the length formula retains more information. -/
theorem IsInjectiveEnvelope.finrank_linearMap_eq_jordanHolderMultiplicity_mul_finrank_end
    {k : Type*} [DivisionRing k] [Module k S] [Module k I]
    [SMulCommClass A k S] [SMulCommClass A k I] [LinearMap.CompatibleSMul S I k A]
    [Small.{v} A] (he : IsInjectiveEnvelope e)
    (M : Type*) [AddCommGroup M] [Module A M] [IsNoetherian A M] [IsArtinian A M] :
    Module.finrank k (M →ₗ[A] I) =
      jordanHolderMultiplicity A M S * Module.finrank k (Module.End A S) := by
  rw [← Module.toNat_length_eq_finrank,
    he.length_linearMap_eq_jordanHolderMultiplicity_mul_length_end,
    ENat.toNat_mul, ENat.toNat_natCast, Module.toNat_length_eq_finrank]

end TauCeti
