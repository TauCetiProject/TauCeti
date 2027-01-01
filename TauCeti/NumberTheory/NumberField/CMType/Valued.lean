/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TotallySplit
public import TauCeti.NumberTheory.NumberField.CMField.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.Data.Set.Card
import TauCeti.RingTheory.TotallySplit

/-!
# CM types with values in a field

Let `F` be a CM field with complex conjugation `conj`, and let `Ω` be a field of characteristic
zero. A *CM type with values in `Ω`* is a set `Φ` of embeddings `F → Ω` which contains exactly one
of `φ` and its conjugate `φ ∘ conj` (`AlgHom.conjEmbedding`) for every `φ`. For `Ω = ℂ` these are
the CM types `TauCeti.CMType F` (`TauCeti.isValuedCMType_complex_iff`). For `Ω = ℚ_[q]` they index
the factors of a unitary group over `ℚ_[q]` at a prime `q` which splits completely in `F`.

If `F` contains an imaginary quadratic field `E`, then an embedding `τ : E → Ω` defines such a
type, the set of the embeddings of `F` extending `τ`. For `Ω = ℚ_[q]`, the embedding `τ` is a prime
of `E` above `q`, and the embeddings extending `τ` correspond to primes of `F` above it.

## Main definitions

* `TauCeti.IsValuedCMType`: the predicate that a set of embeddings is a CM type with values in `Ω`.

## Main results

* `TauCeti.isValuedCMType_complex_iff`: for `Ω = ℂ`, this is the notion of `TauCeti.CMType`.
* `TauCeti.isValuedCMType_setOf_comp_eq`: the embeddings extending a given embedding of an imaginary
  quadratic subfield.
* `TauCeti.IsValuedCMType.two_mul_natCard`: a CM type contains half of the embeddings.
* `TauCeti.IsValuedCMType.natCard_eq_finrank_maximalRealSubfield`: if `Ω` splits `F`, a CM type has
  `[F⁺ : ℚ]` elements, for `F⁺` the maximal totally real subfield of `F`.

## References

* J. S. Milne, *Complex Multiplication*, §1, Definition 1.8, for `Ω = ℂ`.
-/

public section

open Module NumberField NumberField.IsCMField
open scoped TensorProduct

namespace TauCeti

variable {F : Type*} [Field F] [NumberField F] [IsCMField F] {Ω : Type*} [Field Ω] [Algebra ℚ Ω]

/-- A set of embeddings of a CM field `F` into a field `Ω` is a **CM type with values in `Ω`** if
it contains exactly one of `φ` and `φ ∘ conj` for every embedding `φ`. -/
def IsValuedCMType (Φ : Set (F →ₐ[ℚ] Ω)) : Prop :=
  ∀ φ : F →ₐ[ℚ] Ω, φ.conjEmbedding ∈ Φ ↔ φ ∉ Φ

theorem isValuedCMType_def {Φ : Set (F →ₐ[ℚ] Ω)} :
    IsValuedCMType Φ ↔ ∀ φ : F →ₐ[ℚ] Ω, φ.conjEmbedding ∈ Φ ↔ φ ∉ Φ :=
  Iff.rfl

/-- **CM types with values in `ℂ`** are the CM types in the sense of `TauCeti.CMType`. -/
theorem isValuedCMType_complex_iff {Φ : Set (F →ₐ[ℚ] ℂ)} :
    IsValuedCMType Φ ↔ ∃ Ψ : CMType F, Φ = {φ : F →ₐ[ℚ] ℂ | (φ : F →+* ℂ) ∈ Ψ} := by
  have hstar (φ : F →ₐ[ℚ] ℂ) : (φ.conjEmbedding : F →+* ℂ) = star (φ : F →+* ℂ) :=
    RingHom.ext fun x ↦ (φ.conjEmbedding_apply x).trans <|
      complexEmbedding_complexConj F (φ : F →+* ℂ) x
  constructor
  · intro hΦ
    have h (φ : F →+* ℂ) : (star φ).toRatAlgHom = φ.toRatAlgHom.conjEmbedding := by
      rw [← AlgHom.toRingHom_toRatAlgHom φ.toRatAlgHom.conjEmbedding, hstar,
        RingHom.toRatAlgHom_toRingHom]
    let Ψ : CMType F := ⟨{φ | φ.toRatAlgHom ∈ Φ}, fun φ ↦ by
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h]
      exact hΦ φ.toRatAlgHom⟩
    have hΨ (φ : F →+* ℂ) : φ ∈ Ψ ↔ φ.toRatAlgHom ∈ Φ := Iff.rfl
    exact ⟨Ψ, Set.ext fun φ ↦ by simp only [Set.mem_ofPred_eq, hΨ, AlgHom.toRingHom_toRatAlgHom]⟩
  · rintro ⟨Ψ, rfl⟩ φ
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hstar]
    exact Ψ.star_mem_iff _

namespace IsValuedCMType

variable {Φ : Set (F →ₐ[ℚ] Ω)} (hΦ : IsValuedCMType Φ)

include hΦ

/-- The conjugate of an embedding lies in a CM type exactly when the embedding does not. -/
@[simp]
theorem conjEmbedding_mem_iff {φ : F →ₐ[ℚ] Ω} : φ.conjEmbedding ∈ Φ ↔ φ ∉ Φ :=
  hΦ φ

/-- The complement of a CM type is a CM type, the conjugate one. -/
theorem compl : IsValuedCMType Φᶜ := fun φ ↦ not_congr (hΦ φ)

/-- **A CM type contains half of the embeddings.** -/
theorem two_mul_natCard : 2 * Nat.card Φ = Nat.card (F →ₐ[ℚ] Ω) :=
  (AlgHom.conjEmbedding_involutive.natCard_eq_two_mul_natCard hΦ).symm

/-- **A CM type has `[F⁺ : ℚ]` elements**, for `F⁺` the maximal totally real subfield of the CM
field `F`, if its field of values `Ω` splits `F`. -/
theorem natCard_eq_finrank_maximalRealSubfield [Algebra.IsFiniteSplit Ω (Ω ⊗[ℚ] F)] :
    Nat.card Φ = finrank ℚ (maximalRealSubfield F) := by
  have h := hΦ.two_mul_natCard
  rw [Algebra.IsFiniteSplit.natCard_algHom_eq_finrank,
    finrank_eq_two_mul_finrank_maximalRealSubfield] at h
  omega

end IsValuedCMType

/-- **The CM type of an embedding of an imaginary quadratic subfield.** Let the CM field `F` contain
a CM field `E` of degree two, and let `τ : E → Ω` be an embedding. The embeddings of `F` which
extend `τ` form a CM type with values in `Ω`. -/
theorem isValuedCMType_setOf_comp_eq {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [Algebra E F] (hE : finrank ℚ E = 2) (τ : E →ₐ[ℚ] Ω) :
    IsValuedCMType {φ : F →ₐ[ℚ] Ω | φ.comp (IsScalarTower.toAlgHom ℚ E F) = τ} := by
  intro φ
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, AlgHom.conjEmbedding_comp]
  set ψ := φ.comp (IsScalarTower.toAlgHom ℚ E F)
  refine ⟨fun h h' ↦ ψ.conjEmbedding_ne (h.trans h'.symm), fun h ↦ ?_⟩
  -- otherwise `ψ`, its conjugate and `τ` are three different embeddings of `E`
  classical
  by_contra h'
  have hcard := card_algHom_le_finrank ℚ E Ω
  rw [hE, ← Nat.card_univ] at hcard
  have h3 := Finset.card_eq_three.mpr ⟨_, _, _, ψ.conjEmbedding_ne, h', h, rfl⟩
  have := Set.ncard_le_ncard (Set.subset_univ
    ((({ψ.conjEmbedding, ψ, τ} : Finset _)) : Set (E →ₐ[ℚ] Ω)))
  rw [Set.ncard_coe_finset, h3, ← Nat.card_coe_set_eq] at this
  omega

end TauCeti
