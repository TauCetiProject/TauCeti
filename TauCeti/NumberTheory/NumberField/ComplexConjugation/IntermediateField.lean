/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding

/-!
# Complex conjugation restricted to a subfield of ℂ

For a conjugation-stable subfield algebraic over ℚ, the restricted conjugation induces ordinary
complex conjugation at every embedding if automorphisms of ℂ commute with it on the subfield.
Commutation can be checked on a generating set.
-/

public section

open NumberField.ComplexEmbedding
open scoped ComplexConjugate

namespace IntermediateField

variable (K : IntermediateField ℚ ℂ)
    (hK : K.map (Complex.conjAe.restrictScalars ℚ : ℂ →ₐ[ℚ] ℂ) = K)

/-- Complex conjugation as an automorphism of a conjugation-stable subfield of ℂ. -/
noncomputable def restrictConj : Gal(K/ℚ) :=
  (intermediateFieldMap (Complex.conjAe.restrictScalars ℚ) K).trans (equivOfEq hK)

/-- The restriction acts by ordinary complex conjugation on elements of the subfield. -/
@[simp]
theorem coe_restrictConj_apply (x : K) : (K.restrictConj hK x : ℂ) = conj (x : ℂ) := by
  rw [restrictConj, AlgEquiv.trans_apply]
  -- Transport along the equality of intermediate fields preserves the underlying complex number.
  exact intermediateFieldMap_apply_coe (Complex.conjAe.restrictScalars ℚ) K x

/-- Restricted conjugation is an involution. -/
@[simp]
theorem restrictConj_apply_apply (x : K) : K.restrictConj hK (K.restrictConj hK x) = x :=
  Subtype.ext (by simp)

/-- Restricted conjugation is its own inverse. -/
@[simp]
theorem restrictConj_symm : (K.restrictConj hK).symm = K.restrictConj hK :=
  AlgEquiv.ext fun x ↦ (K.restrictConj hK).symm_apply_eq.mpr (by simp)

/-- A ring endomorphism commuting with conjugation on generators commutes on their field. -/
theorem apply_conj_eq_conj_apply_of_mem_adjoin (σ : ℂ →+* ℂ) {S : Set ℂ}
    (hS : ∀ s ∈ S, σ (conj s) = conj (σ s)) {x : ℂ} (hx : x ∈ adjoin ℚ S) :
    σ (conj x) = conj (σ x) := by
  let s := σ.toRatAlgHom
  let c := (starRingEnd ℂ).toRatAlgHom
  have h : (s.comp c).comp (adjoin ℚ S).val = (c.comp s).comp (adjoin ℚ S).val :=
    adjoin_algHom_ext ℚ fun z hz ↦ by
      simpa [s, c] using hS z hz
  simpa [s, c] using DFunLike.congr_fun h ⟨x, hx⟩

/-- An automorphism acting as conjugation in the given embedding of an algebraic subfield acts
as conjugation at every embedding if all automorphisms of ℂ commute with conjugation there. -/
theorem isConj_of_forall_map_conj [Algebra.IsAlgebraic ℚ K] {c : Gal(K/ℚ)}
    (hc : ∀ x : K, (c x : ℂ) = conj (x : ℂ))
    (h : ∀ (σ : ℂ ≃+* ℂ) {x : ℂ}, x ∈ K → σ (conj x) = conj (σ x))
    (φ : K →+* ℂ) : IsConj φ c := by
  obtain ⟨σ, hσ⟩ := K.exists_ringEquiv_apply_eq_of_isAlgebraic φ
  refine RingHom.ext fun x ↦ ?_
  simpa [conjugate_coe_eq, ← hσ, hc] using (h σ x.property).symm

end IntermediateField
