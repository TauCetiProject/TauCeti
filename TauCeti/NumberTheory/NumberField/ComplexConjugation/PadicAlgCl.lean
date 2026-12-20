/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.AlgebraicClosure
import TauCeti.NumberTheory.Padics.Cardinality

/-!
# Extension of complex conjugations to p-adic algebraic closures

A complex conjugation of a countable characteristic-zero field extends along an embedding
into an algebraically closed algebraic extension of `ℚ_p`: extend the complex embedding
realizing the conjugation to a field isomorphism and conjugate the complex involution
through that isomorphism. This applies in particular to `PadicAlgCl p`.
-/

public section

open NumberField.ComplexEmbedding

namespace TauCeti.NumberField

variable {p : ℕ} [Fact p.Prime]

/-- Every complex conjugation on a countable field of characteristic zero extends along
an embedding into an algebraically closed algebraic extension of `ℚ_p` to a
complex conjugation of that extension. -/
theorem exists_mem_complexConjugations_forall_apply_eq
    (E : Type*) [Field E] [IsAlgClosed E] [Algebra ℚ_[p] E] [Algebra.IsAlgebraic ℚ_[p] E]
    {L : Type*} [Field L] [CharZero L] [Countable L] (ιp : L →+* E)
    {c : Gal(L/ℚ)} (hc : c ∈ complexConjugations L) :
    letI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
    ∃ c' ∈ complexConjugations E, ∀ x, c' (ιp x) = ιp (c x) := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  obtain ⟨j, hj⟩ := mem_complexConjugations_iff.mp hc
  let : Algebra L E := ιp.toAlgebra
  obtain ⟨e, he⟩ := TauCeti.Padic.exists_ringEquiv_complex_apply_algebraMap p E j
  have he' (x : L) : e (ιp x) = j x := by
    simpa [RingHom.algebraMap_toAlgebra] using he x
  let c' : Gal(E/ℚ) :=
    ((e.trans Complex.conjAe.toRingEquiv).trans e.symm).toRatAlgEquiv
  have hc' : IsConj e.toRingHom c' := by
    ext x
    simp [c', conjugate_coe_eq]
  refine ⟨c', mem_complexConjugations_iff.mpr ⟨e.toRingHom, hc'⟩, fun x ↦ e.injective ?_⟩
  rw [← RingEquiv.coe_toRingHom, hc'.eq]
  simp only [RingEquiv.coe_toRingHom, he', hj.eq]

end TauCeti.NumberField
