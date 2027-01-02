/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.RingTheory.RootsOfUnity.ZMod

/-!
# Cyclotomic exponents of embeddings

Given primitive roots in a field and in a target domain, label each embedding by the
unit exponent carrying the target root to the image of the source root. For a cyclotomic
field over the rationals this indexes the embeddings by all units, by
`IsPrimitiveRoot.existsUnique_algHom_apply_eq`. Postcomposition acts on the labels by
Mathlib's `modularCyclotomicCharacter`. This describes the characters on the individual
complex coordinates of a CM type.
-/

public noncomputable section

namespace IsPrimitiveRoot

variable {q : ℕ} [NeZero q] {K L : Type*} [Field K] [CommRing L] [IsDomain L]
  {ζ : K} {ξ : L} (hζ : IsPrimitiveRoot ζ q) (hξ : IsPrimitiveRoot ξ q)

/-- The unit exponent of the image of `ζ` under `τ`, relative to `ξ`. -/
def embeddingExponent (τ : K →+* L) : (ZMod q)ˣ :=
  let h := hξ.isPrimitiveRoot_iff.mp (hζ.map_of_injective τ.injective)
  ZMod.unitOfCoprime h.choose h.choose_spec.2.1

/-- Raising the reference root to the label of an embedding recovers the image root. -/
@[simp]
theorem pow_embeddingExponent (τ : K →+* L) :
    ξ ^ (hζ.embeddingExponent hξ τ : ZMod q).val = τ ζ := by
  have h := hξ.isPrimitiveRoot_iff.mp (hζ.map_of_injective τ.injective)
  rw [embeddingExponent, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt h.choose_spec.1]
  exact h.choose_spec.2.2

/-- An embedding has label `a` precisely when it takes `ζ` to `ξ ^ a`. -/
theorem embeddingExponent_eq_iff (τ : K →+* L) (a : (ZMod q)ˣ) :
    hζ.embeddingExponent hξ τ = a ↔ τ ζ = ξ ^ (a : ZMod q).val := by
  rw [← hζ.pow_embeddingExponent hξ τ, hξ.pow_eq_pow_iff_natCast_eq (NeZero.ne q),
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Units.ext_iff]

/-- An embedding has label `1` precisely when it takes `ζ` to `ξ`. -/
@[simp]
theorem embeddingExponent_eq_one_iff (τ : K →+* L) :
    hζ.embeddingExponent hξ τ = 1 ↔ τ ζ = ξ := by
  have h : ξ ^ (1 : ZMod q).val = ξ ^ 1 :=
    (hξ.pow_eq_pow_iff_natCast_eq (NeZero.ne q) _ _).2 (by simp)
  rw [embeddingExponent_eq_iff, Units.val_one, h, pow_one]

/-- Inserting an automorphism `σ` of an intermediate domain multiplies the exponent by the
cyclotomic character of `σ`. -/
theorem embeddingExponent_comp_comp {L' : Type*} [CommRing L'] [IsDomain L'] (ι : L' →+* L)
    (σ : L' ≃+* L') (τ : K →+* L') :
    hζ.embeddingExponent hξ (ι.comp ((σ : L' →+* L').comp τ)) =
      modularCyclotomicCharacter L' (hζ.map_of_injective τ.injective).card_rootsOfUnity σ *
        hζ.embeddingExponent hξ (ι.comp τ) := by
  have hτ := hζ.map_of_injective τ.injective
  set χ := modularCyclotomicCharacter L' hτ.card_rootsOfUnity σ
  have hσ : σ (τ ζ) = τ ζ ^ (χ : ZMod q).val := by
    simpa using modularCyclotomicCharacter.spec L' hτ.card_rootsOfUnity σ hτ.toRootsOfUnity.property
  rw [embeddingExponent_eq_iff]
  calc ι (σ (τ ζ)) = (ι.comp τ ζ) ^ (χ : ZMod q).val := by simp [hσ]
    _ = ξ ^ ((hζ.embeddingExponent hξ (ι.comp τ) : ZMod q).val * (χ : ZMod q).val) := by
      rw [pow_mul, pow_embeddingExponent]
    _ = ξ ^ ((χ * hζ.embeddingExponent hξ (ι.comp τ) : (ZMod q)ˣ) : ZMod q).val :=
      (hξ.pow_eq_pow_iff_natCast_eq (NeZero.ne q) _ _).2 (by simp [mul_comm])

/-- Postcomposing by an automorphism multiplies the exponent by its cyclotomic character. -/
@[simp]
theorem embeddingExponent_comp (σ : L ≃+* L) (τ : K →+* L) :
    hζ.embeddingExponent hξ ((σ : L →+* L).comp τ) =
      modularCyclotomicCharacter L hξ.card_rootsOfUnity σ * hζ.embeddingExponent hξ τ := by
  simpa using hζ.embeddingExponent_comp_comp hξ (RingHom.id L) σ τ

/-- For a cyclotomic field over `ℚ`, the labels run through all units without repetition. -/
theorem embeddingExponent_bijective [CharZero K] [Algebra ℚ L] [IsCyclotomicExtension {q} ℚ K] :
    Function.Bijective (hζ.embeddingExponent hξ) := by
  refine (Function.bijective_iff_existsUnique _).2 fun a ↦ ?_
  simp only [embeddingExponent_eq_iff]
  obtain ⟨f, hf, huniq⟩ := hζ.existsUnique_algHom_apply_eq ℚ
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos q))
    (hξ.pow_of_coprime _ (ZMod.val_coe_unit_coprime a))
  refine ⟨f.toRingHom, by simpa using hf, fun τ hτ ↦ ?_⟩
  simpa using congrArg AlgHom.toRingHom (huniq τ.toRatAlgHom (by simpa using hτ))

variable {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q)

/-- Conjugate embeddings have opposite cyclotomic exponents. -/
@[simp]
theorem embeddingExponent_star (τ : K →+* ℂ) :
    hζ.embeddingExponent hξ (star τ) = -hζ.embeddingExponent hξ τ := by
  rw [Units.ext_iff, Units.val_neg, eq_neg_iff_add_eq_zero]
  have hτ : IsPrimitiveRoot (τ ζ) q := hζ.map_of_injective τ.injective
  have h : star (τ ζ) * τ ζ = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj',
      Complex.norm_eq_one_of_pow_eq_one hτ.pow_eq_one (NeZero.ne q), Complex.ofReal_one, one_pow]
  rw [← RingHom.star_apply, ← hζ.pow_embeddingExponent hξ (star τ),
    ← hζ.pow_embeddingExponent hξ τ, ← pow_add, hξ.pow_eq_one_iff_dvd] at h
  simpa using (ZMod.natCast_eq_zero_iff _ q).mpr h

end IsPrimitiveRoot
