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

/-- A ring endomorphism commuting with conjugation on generators commutes on their field. -/
theorem map_conj_of_mem_adjoin (σ : ℂ →+* ℂ) {S : Set ℂ}
    (hS : ∀ s ∈ S, σ (conj s) = conj (σ s)) {x : ℂ} (hx : x ∈ adjoin ℚ S) :
    σ (conj x) = conj (σ x) := by
  let s := σ.toRatAlgHom
  let c := (starRingEnd ℂ).toRatAlgHom
  have h : (s.comp c).comp (adjoin ℚ S).val = (c.comp s).comp (adjoin ℚ S).val :=
    adjoin_algHom_ext ℚ hS
  exact DFunLike.congr_fun h ⟨x, hx⟩

/-- If every automorphism of ℂ commutes with complex conjugation on an algebraic subfield,
then its restricted conjugation induces complex conjugation at every embedding. -/
theorem isConj_restrictConj [Algebra.IsAlgebraic ℚ K]
    (h : ∀ (σ : ℂ ≃+* ℂ) {x : ℂ}, x ∈ K → σ (conj x) = conj (σ x))
    (φ : K →+* ℂ) : IsConj φ (K.restrictConj hK) := by
  obtain ⟨σ, hσ⟩ := K.exists_ringEquiv_apply_eq_of_isAlgebraic φ
  refine RingHom.ext fun x ↦ ?_
  simpa [conjugate_coe_eq, ← hσ] using (h σ x.property).symm

end IntermediateField
