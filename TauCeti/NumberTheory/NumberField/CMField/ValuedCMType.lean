/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.CMType.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# CM types with values in a field

Let `F` be a CM field with complex conjugation `conj`, and let `Ω` be a field of characteristic
zero. A *CM type with values in `Ω`* is a set `Φ` of embeddings `F → Ω` which contains exactly one
of `φ` and `φ ∘ conj` for every `φ`. For `Ω = ℂ` these are the CM types `TauCeti.CMType F`
(`TauCeti.isValuedCMType_complex_iff`). For `Ω = ℚ_[q]` they index the factors of a unitary group
over `ℚ_[q]` at a prime `q` which splits completely in `F`.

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

## References

* J. S. Milne, *Complex Multiplication*, §1, Definition 1.8, for `Ω = ℂ`.
-/

public section

open Module NumberField NumberField.IsCMField

namespace TauCeti

variable {F : Type*} [Field F] [NumberField F] [IsCMField F] {Ω : Type*} [Field Ω] [Algebra ℚ Ω]

/-- A set of embeddings of a CM field `F` into a field `Ω` is a **CM type with values in `Ω`** if
it contains exactly one of `φ` and `φ ∘ conj` for every embedding `φ`. -/
def IsValuedCMType (Φ : Set (F →ₐ[ℚ] Ω)) : Prop :=
  ∀ φ, φ.comp ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F) ∈ Φ ↔ φ ∉ Φ

theorem isValuedCMType_def {Φ : Set (F →ₐ[ℚ] Ω)} : IsValuedCMType Φ ↔
    ∀ φ, φ.comp ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F) ∈ Φ ↔ φ ∉ Φ :=
  Iff.rfl

/-- Conjugating an embedding twice gives the embedding back. -/
theorem comp_complexConj_comp_complexConj (φ : F →ₐ[ℚ] Ω) :
    (φ.comp ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F)).comp
      ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F) = φ :=
  AlgHom.ext fun x ↦ by simp

/-- An embedding of a CM field is different from its conjugate. -/
theorem comp_complexConj_ne (φ : F →ₐ[ℚ] Ω) :
    φ.comp ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F) ≠ φ := fun h ↦
  complexConj_ne_one F <| AlgEquiv.ext fun x ↦ φ.toRingHom.injective (AlgHom.congr_fun h x)

/-- **CM types with values in `ℂ`** are the CM types in the sense of `TauCeti.CMType`. -/
theorem isValuedCMType_complex_iff {Φ : Set (F →ₐ[ℚ] ℂ)} :
    IsValuedCMType Φ ↔ ∃ Ψ : CMType F, Φ = {φ : F →ₐ[ℚ] ℂ | (φ : F →+* ℂ) ∈ Ψ} := by
  have hstar (φ : F →ₐ[ℚ] ℂ) : ((φ.comp ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F) :
      F →ₐ[ℚ] ℂ) : F →+* ℂ) = star (φ : F →+* ℂ) :=
    RingHom.ext fun x ↦ complexEmbedding_complexConj F (φ : F →+* ℂ) x
  constructor
  · intro hΦ
    refine ⟨⟨{φ | φ.toRatAlgHom ∈ Φ}, fun φ ↦ ?_⟩, rfl⟩
    have h : (star φ).toRatAlgHom = φ.toRatAlgHom.comp
        ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F) :=
      AlgHom.toRingHom_injective (hstar φ.toRatAlgHom).symm
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h]
    exact hΦ φ.toRatAlgHom
  · rintro ⟨Ψ, rfl⟩ φ
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hstar]
    exact Ψ.star_mem_iff _

namespace IsValuedCMType

variable {Φ : Set (F →ₐ[ℚ] Ω)} (hΦ : IsValuedCMType Φ)

include hΦ

/-- The conjugate of an embedding lies in a CM type exactly when the embedding does not. -/
theorem comp_mem_iff {φ : F →ₐ[ℚ] Ω} :
    φ.comp ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F) ∈ Φ ↔ φ ∉ Φ :=
  hΦ φ

/-- The complement of a CM type is a CM type, the conjugate one. -/
theorem compl : IsValuedCMType Φᶜ := fun φ ↦ not_congr (hΦ φ)

/-- **A CM type contains half of the embeddings.** -/
theorem two_mul_natCard : 2 * Nat.card Φ = Nat.card (F →ₐ[ℚ] Ω) := by
  let e : Φ ≃ (Φᶜ : Set (F →ₐ[ℚ] Ω)) :=
    { toFun φ := ⟨φ.val.comp ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F),
        fun h ↦ hΦ.comp_mem_iff.mp h φ.property⟩
      invFun φ := ⟨φ.val.comp ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F),
        hΦ.comp_mem_iff.mpr φ.property⟩
      left_inv φ := Subtype.ext (comp_complexConj_comp_complexConj _)
      right_inv φ := Subtype.ext (comp_complexConj_comp_complexConj _) }
  rw [two_mul]
  nth_rewrite 2 [Nat.card_congr e]
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl]

end IsValuedCMType

/-- **The CM type of an embedding of an imaginary quadratic subfield.** Let the CM field `F` contain
a CM field `E` of degree two, and let `τ : E → Ω` be an embedding. The embeddings of `F` which
extend `τ` form a CM type with values in `Ω`. -/
theorem isValuedCMType_setOf_comp_eq {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [Algebra E F] (hE : finrank ℚ E = 2) (τ : E →ₐ[ℚ] Ω) :
    IsValuedCMType {φ : F →ₐ[ℚ] Ω | φ.comp (IsScalarTower.toAlgHom ℚ E F) = τ} := by
  intro φ
  have hφ : (φ.comp ((complexConj F).restrictScalars ℚ : F →ₐ[ℚ] F)).comp
      (IsScalarTower.toAlgHom ℚ E F) = (φ.comp (IsScalarTower.toAlgHom ℚ E F)).comp
        ((complexConj E).restrictScalars ℚ : E →ₐ[ℚ] E) :=
    AlgHom.ext fun x ↦ by simp [complexConj_algebraMap]
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hφ]
  set ψ := φ.comp (IsScalarTower.toAlgHom ℚ E F)
  refine ⟨fun h h' ↦ comp_complexConj_ne ψ (h.trans h'.symm), fun h ↦ ?_⟩
  -- otherwise `ψ`, its conjugate and `τ` are three different embeddings of `E`
  classical
  by_contra h'
  have hcard := card_algHom_le_finrank ℚ E Ω
  rw [hE, ← Nat.card_univ] at hcard
  have h3 := Finset.card_eq_three.mpr ⟨_, _, _, comp_complexConj_ne ψ, h', h, rfl⟩
  have := Set.ncard_le_ncard (Set.subset_univ
    ((({ψ.comp ((complexConj E).restrictScalars ℚ : E →ₐ[ℚ] E), ψ, τ} : Finset _)) :
      Set (E →ₐ[ℚ] Ω)))
  rw [Set.ncard_coe_finset, h3, ← Nat.card_coe_set_eq] at this
  omega

end TauCeti
