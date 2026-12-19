/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.RamificationInertia.Basic
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Tower
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction

/-!
# Galois equivariance of places over a normal subfield

Let `K` and `L` be number fields with `K ⊆ L` and `K/ℚ` normal. Let `σ : L ≃ₐ[ℚ] L`
move a place `w` of `L` to `σ • w`. The restriction of `σ • w` to `K` is the restriction
of `w`, moved by the restriction of `σ` to `K`. The local degree over `K` does not change
under this move.

At a finite place, the local degree is the product of the relative ramification index and
the relative residue degree. Each factor is invariant. At an infinite place, the local
degree is `2` when the place is ramified over `K`, and `1` otherwise.

## Main definitions

* `TauCeti.infiniteLocalDegree`: the local degree of an infinite place of `L` over `K`.

## Main results

* `AlgEquiv.under_smul_eq_restrictNormalHom_smul`: the restriction of a finite place is
  equivariant.
* `AlgEquiv.ramificationIdx_smul_eq`: the relative ramification index is invariant under `σ`.
* `AlgEquiv.inertiaDeg_smul_eq`: the relative residue degree is invariant under `σ`.
* `AlgEquiv.infiniteLocalDegree_smul_eq`: the local degree at an infinite place is invariant.

The restriction of an infinite place is equivariant by the existing
`AlgEquiv.restrictNormal_smul_comap`.
-/

public section

open NumberField IsDedekindDomain
open scoped NumberField Pointwise

namespace TauCeti

section LocalDegree

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

open scoped Classical in
variable (K) in
/-- The local degree at an infinite place `w` of `L` over `K`: it is `1` when `w` is unramified
over `K`, and `2` when `w` is ramified over `K`. -/
@[expose] noncomputable def infiniteLocalDegree (w : InfinitePlace L) : ℕ :=
  if w.IsUnramified K then 1 else 2

open scoped Classical in
variable (K) in
/-- The local degree at an infinite place, unfolded: it is `1` when the place is unramified over
`K`, and `2` otherwise. -/
theorem infiniteLocalDegree_apply (w : InfinitePlace L) :
    infiniteLocalDegree K w = if w.IsUnramified K then 1 else 2 :=
  rfl

end LocalDegree

section Galois

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsScalarTower ℚ K L] [IsGalois ℚ K]

/-- Restriction of finite places commutes with automorphisms of `L` over `ℚ`. -/
theorem _root_.AlgEquiv.under_smul_eq_restrictNormalHom_smul (σ : L ≃ₐ[ℚ] L)
    (w : HeightOneSpectrum (𝓞 L)) :
    (σ • w).under (𝓞 K) = AlgEquiv.restrictNormalHom K σ • w.under (𝓞 K) := by
  apply HeightOneSpectrum.ext
  simp only [HeightOneSpectrum.under_asIdeal, HeightOneSpectrum.asIdeal_smul]
  exact (NumberField.restrictNormal_smul_under (K := ℚ) (M := K) σ w.asIdeal).symm

/-- The relative ramification index at a finite place is invariant under `σ`. -/
theorem _root_.AlgEquiv.ramificationIdx_smul_eq (σ : L ≃ₐ[ℚ] L)
    (w : HeightOneSpectrum (𝓞 L)) :
    (σ • w).asIdeal.ramificationIdx (𝓞 K) = w.asIdeal.ramificationIdx (𝓞 K) := by
  -- The lying-over instances hold by unfolding `HeightOneSpectrum.under` to its ideal.
  have : (σ • w).asIdeal.LiesOver ((σ • w).under (𝓞 K)).asIdeal :=
    ⟨by simp only [HeightOneSpectrum.under_asIdeal]⟩
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal :=
    ⟨by simp only [HeightOneSpectrum.under_asIdeal]⟩
  -- The integer action commutes with `σ`, because `σ` acts by a ring homomorphism.
  have hsc : SMulCommClass (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
    ⟨fun τ n x ↦ map_zsmul (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ) n x⟩
  have hscK : SMulCommClass (K ≃ₐ[ℚ] K) ℤ (𝓞 K) :=
    ⟨fun τ n x ↦ map_zsmul (MulSemiringAction.toRingHom (K ≃ₐ[ℚ] K) (𝓞 K) τ) n x⟩
  have h1 := Ideal.ramificationIdx_tower (R := ℤ) ((σ • w).under (𝓞 K)).asIdeal
    (σ • w).asIdeal
  have h2 := Ideal.ramificationIdx_tower (R := ℤ) (w.under (𝓞 K)).asIdeal w.asIdeal
  rw [AlgEquiv.under_smul_eq_restrictNormalHom_smul, HeightOneSpectrum.asIdeal_smul,
    HeightOneSpectrum.asIdeal_smul,
    Ideal.ramificationIdx_smul (q := w.asIdeal) (R := ℤ) (g := σ),
    Ideal.ramificationIdx_smul (q := (w.under (𝓞 K)).asIdeal) (R := ℤ)] at h1
  have hpos : 0 < (w.under (𝓞 K)).asIdeal.ramificationIdx ℤ :=
    Ideal.ramificationIdx_pos (q := (w.under (𝓞 K)).asIdeal) (R := ℤ)
  rw [HeightOneSpectrum.asIdeal_smul]
  exact Nat.eq_of_mul_eq_mul_left hpos (h1.symm.trans h2)

/-- The relative residue degree at a finite place is invariant under `σ`. -/
theorem _root_.AlgEquiv.inertiaDeg_smul_eq (σ : L ≃ₐ[ℚ] L)
    (w : HeightOneSpectrum (𝓞 L)) :
    (σ • w).asIdeal.inertiaDeg (𝓞 K) = w.asIdeal.inertiaDeg (𝓞 K) := by
  -- The lying-over instances hold by unfolding `HeightOneSpectrum.under` to its ideal.
  have : (σ • w).asIdeal.LiesOver ((σ • w).under (𝓞 K)).asIdeal :=
    ⟨by simp only [HeightOneSpectrum.under_asIdeal]⟩
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal :=
    ⟨by simp only [HeightOneSpectrum.under_asIdeal]⟩
  -- The integer action commutes with `σ`, because `σ` acts by a ring homomorphism.
  have hsc : SMulCommClass (L ≃ₐ[ℚ] L) ℤ (𝓞 L) :=
    ⟨fun τ n x ↦ map_zsmul (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ) n x⟩
  have hscK : SMulCommClass (K ≃ₐ[ℚ] K) ℤ (𝓞 K) :=
    ⟨fun τ n x ↦ map_zsmul (MulSemiringAction.toRingHom (K ≃ₐ[ℚ] K) (𝓞 K) τ) n x⟩
  have h1 := Ideal.inertiaDeg_tower (R := ℤ) ((σ • w).under (𝓞 K)).asIdeal
    (σ • w).asIdeal
  have h2 := Ideal.inertiaDeg_tower (R := ℤ) (w.under (𝓞 K)).asIdeal w.asIdeal
  rw [AlgEquiv.under_smul_eq_restrictNormalHom_smul, HeightOneSpectrum.asIdeal_smul,
    HeightOneSpectrum.asIdeal_smul,
    Ideal.inertiaDeg_smul (q := w.asIdeal) (R := ℤ) (g := σ),
    Ideal.inertiaDeg_smul (q := (w.under (𝓞 K)).asIdeal) (R := ℤ)] at h1
  have hpos : 0 < (w.under (𝓞 K)).asIdeal.inertiaDeg ℤ :=
    Ideal.inertiaDeg_pos (q := (w.under (𝓞 K)).asIdeal) (R := ℤ)
  rw [HeightOneSpectrum.asIdeal_smul]
  exact Nat.eq_of_mul_eq_mul_left hpos (h1.symm.trans h2)

/-- The local degree at an infinite place is invariant under `σ : L ≃ₐ[ℚ] L`. -/
theorem _root_.AlgEquiv.infiniteLocalDegree_smul_eq (σ : L ≃ₐ[ℚ] L) (w : InfinitePlace L) :
    infiniteLocalDegree K (σ • w) = infiniteLocalDegree K w := by
  have hc : (σ • w).IsComplex ↔ w.IsComplex := InfinitePlace.isComplex_smul_iff
  have hr : ((σ • w).comap (algebraMap K L)).IsReal ↔
      (w.comap (algebraMap K L)).IsReal := by
    rw [← AlgEquiv.restrictNormal_smul_comap ℚ (F := K) σ w, InfinitePlace.isReal_smul_iff]
  have hu : (σ • w).IsUnramified K ↔ w.IsUnramified K := by
    rw [← not_iff_not, InfinitePlace.not_isUnramified_iff, InfinitePlace.not_isUnramified_iff,
      hc, hr]
  unfold infiniteLocalDegree
  by_cases h : w.IsUnramified K
  · simp only [h, hu.mpr h, ↓reduceIte]
  · simp only [h, mt hu.mp h, ↓reduceIte]

end Galois

end TauCeti
