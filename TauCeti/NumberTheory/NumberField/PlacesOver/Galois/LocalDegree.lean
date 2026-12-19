/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Basic
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.NumberField.PlacesOver.InfinitePlace.Basic
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction

import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.InfinitePlace.Tower

/-!
# Galois equivariance of places and local degrees over a normal subfield

Let `F ⊆ K ⊆ L` be fields with `K / F` normal. An automorphism `σ : L ≃ₐ[F] L` need not fix `K`, but
it maps `K` to `K`. So it moves a place `w` of `L` to `σ • w`, and it moves the place of `K` below
`w` to the place below `σ • w`. The local degree over `K` is the same at `w` and at `σ • w`.

At a finite place the local degree is the product of the relative ramification index and the
relative residue degree, and each factor is invariant. At an infinite place the local degree only
depends on whether the place is ramified over `K`, and this property is invariant. A sum over the
places of `L` with local degrees as weights can therefore be reindexed by `σ`.

## Main results

* `AlgEquiv.under_smul`: the restriction of finite places to `K` is equivariant. The statement for
  infinite places is `AlgEquiv.restrictNormal_smul_comap`.
* `AlgEquiv.ramificationIdx_smul`, `AlgEquiv.inertiaDeg_smul`: the relative ramification index and
  the relative residue degree are invariant.
* `AlgEquiv.isUnramified_smul_iff`, `AlgEquiv.localDegree_smul`: ramification and the local degree
  at an infinite place are invariant.
-/

public section

open NumberField IsDedekindDomain
open scoped NumberField Pointwise

namespace AlgEquiv

section InfinitePlace

variable {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L] [Normal F K]

/-- An automorphism of `L` over `F` preserves ramification over the normal subextension `K`. -/
@[simp]
theorem isUnramified_smul_iff (σ : L ≃ₐ[F] L) (w : InfinitePlace L) :
    (σ • w).IsUnramified K ↔ w.IsUnramified K := by
  rw [InfinitePlace.isUnramified_iff, InfinitePlace.isUnramified_iff,
    ← restrictNormal_smul_comap F (F := K), InfinitePlace.isReal_smul_iff,
    InfinitePlace.isComplex_smul_iff]

/-- An automorphism of `L` over `F` preserves the local degree of an infinite place over the normal
subextension `K`. -/
@[simp]
theorem localDegree_smul (σ : L ≃ₐ[F] L) (w : InfinitePlace L) :
    (σ • w).localDegree K = w.localDegree K := by
  by_cases h : w.IsUnramified K
  · rw [InfinitePlace.localDegree_of_isUnramified h,
      InfinitePlace.localDegree_of_isUnramified ((isUnramified_smul_iff σ w).mpr h)]
  · rw [InfinitePlace.localDegree_of_isRamified h,
      InfinitePlace.localDegree_of_isRamified (mt (isUnramified_smul_iff σ w).mp h)]

end InfinitePlace

section FinitePlace

variable {F K L : Type*} [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L] [Normal F K]

/-- Restriction of finite places to a normal subextension commutes with automorphisms. -/
@[simp]
theorem under_smul (σ : L ≃ₐ[F] L) (w : HeightOneSpectrum (𝓞 L)) :
    (σ • w).under (𝓞 K) = σ.restrictNormal K • w.under (𝓞 K) :=
  HeightOneSpectrum.ext <| by
    rw [HeightOneSpectrum.under_asIdeal, HeightOneSpectrum.asIdeal_smul,
      HeightOneSpectrum.asIdeal_smul, HeightOneSpectrum.under_asIdeal,
      NumberField.restrictNormal_smul_under]

end FinitePlace

section LocalDegree

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Normal ℚ K]

/-- The relative ramification index over a normal number field `K` is invariant under the
automorphisms of `L`, which need not fix `K`. -/
@[simp]
theorem ramificationIdx_smul (σ : L ≃ₐ[ℚ] L) (P : Ideal (𝓞 L)) [P.IsPrime] :
    (σ • P).ramificationIdx (𝓞 K) = P.ramificationIdx (𝓞 K) := by
  -- Compare the two towers over `ℤ`, where the ramification indices are invariant.
  have : SMulCommClass (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
    ⟨fun τ n x ↦ map_zsmul (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ) n x⟩
  have : SMulCommClass (K ≃ₐ[ℚ] K) ℤ (𝓞 K) :=
    ⟨fun τ n x ↦ map_zsmul (MulSemiringAction.toRingHom (K ≃ₐ[ℚ] K) (𝓞 K) τ) n x⟩
  have h := Ideal.ramificationIdx_tower (R := ℤ) ((σ • P).under (𝓞 K)) (σ • P)
  rw [← NumberField.restrictNormal_smul_under, Ideal.ramificationIdx_smul,
    Ideal.ramificationIdx_smul, Ideal.ramificationIdx_tower (P.under (𝓞 K)) P] at h
  exact (Nat.eq_of_mul_eq_mul_left ((P.under (𝓞 K)).ramificationIdx_pos ℤ) h).symm

/-- The relative residue degree over a normal number field `K` is invariant under the
automorphisms of `L`, which need not fix `K`. -/
@[simp]
theorem inertiaDeg_smul (σ : L ≃ₐ[ℚ] L) (P : Ideal (𝓞 L)) [P.IsPrime] :
    (σ • P).inertiaDeg (𝓞 K) = P.inertiaDeg (𝓞 K) := by
  -- Compare the two towers over `ℤ`, where the residue degrees are invariant.
  have : SMulCommClass (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
    ⟨fun τ n x ↦ map_zsmul (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ) n x⟩
  have : SMulCommClass (K ≃ₐ[ℚ] K) ℤ (𝓞 K) :=
    ⟨fun τ n x ↦ map_zsmul (MulSemiringAction.toRingHom (K ≃ₐ[ℚ] K) (𝓞 K) τ) n x⟩
  have h := Ideal.inertiaDeg_tower (R := ℤ) ((σ • P).under (𝓞 K)) (σ • P)
  rw [← NumberField.restrictNormal_smul_under, Ideal.inertiaDeg_smul, Ideal.inertiaDeg_smul,
    Ideal.inertiaDeg_tower (P.under (𝓞 K)) P] at h
  exact (Nat.eq_of_mul_eq_mul_left ((P.under (𝓞 K)).inertiaDeg_pos ℤ) h).symm

end LocalDegree

end AlgEquiv
