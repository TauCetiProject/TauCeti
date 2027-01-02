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
import TauCeti.SetTheory.Cardinal.Finite

/-!
# CM types with values in a field

Let `F` be a CM field with complex conjugation `conj`, and let `Ω` be a field of characteristic
zero. A *CM type with values in `Ω`* is a set `Φ` of embeddings `F → Ω` which contains exactly one
of `φ` and its conjugate `φ ∘ conj` (`AlgHom.conjEmbedding`) for every `φ`. For `Ω = ℂ` these are
the CM types `TauCeti.CMType F` (`TauCeti.isCMType_complex_iff`). For `Ω = ℚ_[q]` they index
the factors of a unitary group over `ℚ_[q]` at a prime `q` which splits completely in `F`.

A CM type of a CM subfield `E` of `F` induces one of `F`, the set of the embeddings of `F` whose
restriction to `E` lies in it. If `E` is an imaginary quadratic field, then an embedding `τ : E → Ω`
is such a type by itself, so the embeddings of `F` extending `τ` form a CM type. For `Ω = ℚ_[q]`,
the embedding `τ` corresponds to a prime of `E` above `q`, and the embeddings extending `τ`
correspond to the primes of `F` above it with ramification index and residue degree one
(`NumberField.ringHomPadicEquivPrimesOver`). These are all the primes of `F` above it when `q`
splits completely in `F`.

## Main definitions

* `TauCeti.IsCMType`: the predicate that a set of embeddings is a CM type with values in `Ω`.

## Main results

* `TauCeti.isCMType_complex_iff`: for `Ω = ℂ`, this is the notion of `TauCeti.CMType`.
* `TauCeti.IsCMType.induced`: the CM type induced from a CM subfield.
* `TauCeti.isCMType_singleton`: an embedding of an imaginary quadratic field is a CM type.
* `TauCeti.isCMType_setOf_comp_eq`: the embeddings extending a given embedding of an imaginary
  quadratic subfield.
* `TauCeti.IsCMType.natCard_algHom_eq_two_mul`: a CM type contains half of the embeddings.
* `TauCeti.IsCMType.natCard_eq_finrank_maximalRealSubfield`: if `Ω` splits `F`, a CM type has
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
def IsCMType (Φ : Set (F →ₐ[ℚ] Ω)) : Prop :=
  ∀ φ : F →ₐ[ℚ] Ω, φ.conjEmbedding ∈ Φ ↔ φ ∉ Φ

theorem isCMType_def {Φ : Set (F →ₐ[ℚ] Ω)} :
    IsCMType Φ ↔ ∀ φ : F →ₐ[ℚ] Ω, φ.conjEmbedding ∈ Φ ↔ φ ∉ Φ :=
  Iff.rfl

/-- **CM types with values in `ℂ`** are the CM types in the sense of `TauCeti.CMType`. -/
theorem isCMType_complex_iff {Φ : Set (F →ₐ[ℚ] ℂ)} :
    IsCMType Φ ↔ ∃ Ψ : CMType F, Φ = {φ : F →ₐ[ℚ] ℂ | (φ : F →+* ℂ) ∈ Ψ} := by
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

namespace IsCMType

variable {Φ : Set (F →ₐ[ℚ] Ω)} (hΦ : IsCMType Φ)

include hΦ

/-- The conjugate of an embedding lies in a CM type exactly when the embedding does not. -/
@[simp]
theorem conjEmbedding_mem_iff {φ : F →ₐ[ℚ] Ω} : φ.conjEmbedding ∈ Φ ↔ φ ∉ Φ :=
  hΦ φ

/-- The complement of a CM type is a CM type, the conjugate one. -/
theorem compl : IsCMType Φᶜ := fun φ ↦ not_congr (hΦ φ)

/-- **A CM type contains half of the embeddings.** -/
theorem natCard_algHom_eq_two_mul : Nat.card (F →ₐ[ℚ] Ω) = 2 * Nat.card Φ :=
  AlgHom.conjEmbedding_involutive.natCard_eq_two_mul_natCard hΦ

/-- **A CM type has `[F⁺ : ℚ]` elements**, for `F⁺` the maximal totally real subfield of the CM
field `F`, if its field of values `Ω` splits `F`. -/
theorem natCard_eq_finrank_maximalRealSubfield [Algebra.IsFiniteSplit Ω (Ω ⊗[ℚ] F)] :
    Nat.card Φ = finrank ℚ (maximalRealSubfield F) := by
  have h := hΦ.natCard_algHom_eq_two_mul
  rw [Algebra.IsFiniteSplit.natCard_algHom_eq_finrank,
    finrank_eq_two_mul_finrank_maximalRealSubfield] at h
  omega

end IsCMType

/-- **Induced CM types.** Let `E` and `F` be CM fields and let `i : E → F` be an embedding. If `Φ`
is a CM type of `E` with values in `Ω`, the embeddings of `F` whose restriction to `E` lies in `Φ`
form a CM type of `F` with values in `Ω`. -/
theorem IsCMType.induced {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {Φ : Set (E →ₐ[ℚ] Ω)} (hΦ : IsCMType Φ) (i : E →ₐ[ℚ] F) :
    IsCMType {φ : F →ₐ[ℚ] Ω | φ.comp i ∈ Φ} := fun φ ↦ by
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, AlgHom.conjEmbedding_comp]
  exact hΦ (φ.comp i)

/-- **The CM types of an imaginary quadratic field**: a CM field of degree two has at most two
embeddings into `Ω`, which are conjugate, so each of them is a CM type with values in `Ω`. -/
theorem isCMType_singleton (hF : finrank ℚ F = 2) (τ : F →ₐ[ℚ] Ω) :
    IsCMType {τ} := fun φ ↦ by
  rw [Set.mem_singleton_iff, Set.mem_singleton_iff]
  refine ⟨fun h h' ↦ φ.conjEmbedding_ne (h.trans h'.symm), fun h ↦ ?_⟩
  exact ((Finite.eq_or_eq_of_card_le_two ((card_algHom_le_finrank ℚ F Ω).trans_eq hF)
    φ.conjEmbedding_ne τ).resolve_right (Ne.symm h)).symm

/-- **The CM type of an embedding of an imaginary quadratic subfield.** Let the CM field `F` contain
a CM field `E` of degree two, and let `τ : E → Ω` be an embedding. The embeddings of `F` which
extend `τ` form a CM type with values in `Ω`, the one induced by `{τ}`. -/
theorem isCMType_setOf_comp_eq {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [Algebra E F] (hE : finrank ℚ E = 2) (τ : E →ₐ[ℚ] Ω) :
    IsCMType {φ : F →ₐ[ℚ] Ω | φ.comp (IsScalarTower.toAlgHom ℚ E F) = τ} :=
  (isCMType_singleton hE τ).induced _

end TauCeti
