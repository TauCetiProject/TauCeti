/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Basic.Complex.Basic
public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauCeti.RingTheory.AdjoinRoot.Roots
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.CMField

/-!
# Adjoining to a CM field a root on a circle

Adjoining a root of an irreducible polynomial whose complex roots have one rational squared
norm preserves the CM property, even over an algebraic CM base. The conjugate of the root is
`ν / X`. The compatibility of this conjugation with the finite-adele quotient presentation is in
`CMField.AdeleStar.AdjoinRoot`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), `src/Lib/General/NumberTheory/CMFields.lean`:
`New.isCMField_adjoinRoot_of_forall_root_mul_star_eq`.

-/

public section

open Polynomial NumberField NumberField.IsCMField
open scoped ComplexConjugate

namespace AdjoinRoot

variable {E : Type*} [Field E] {P : E[X]} [Fact (Irreducible P)]

/-- **Adjoining a root on a circle keeps a field CM.** Let `E` be a CM field and `P` an
irreducible polynomial over `E` all of whose complex roots `r`, under every complex embedding of
`E`, satisfy `conj r * r = ν` for one rational `ν`. Then `E[X]/(P)` is a CM field: the conjugate of
`q(X)` in every complex embedding is the image of `(conj q)(ν / X)`. -/
theorem isCMField [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] {ν : ℚ}
    (hν : ∀ φ : E →+* ℂ, ∀ r ∈ (P.map φ).roots, star r * r = ν) : IsCMField (AdjoinRoot P) := by
  have : IsTotallyComplex (AdjoinRoot P) := isTotallyComplex_of_algebra E _
  refine TauCeti.NumberField.isCMField_of_forall_exists_conj fun x ↦ ?_
  induction x using AdjoinRoot.induction_on with | ih q => ?_
  refine ⟨aeval ((ν : AdjoinRoot P) / root P) (q.map (complexConj E : E →+* E)), fun φ ↦ ?_⟩
  -- Restricted to `E`, `φ ∘ conj = conj ∘ φ`; at the root, `φ (ν / X) = conj (φ X)`.
  have hE : (φ.comp (algebraMap E (AdjoinRoot P))).comp (complexConj E : E →+* E) =
      (starRingEnd ℂ).comp (φ.comp (algebraMap E (AdjoinRoot P))) :=
    RingHom.ext fun a ↦ complexEmbedding_complexConj E (φ.comp (algebraMap E (AdjoinRoot P))) a
  have hroot : φ ((ν : AdjoinRoot P) / root P) = conj (φ (root P)) := by
    rw [map_div₀, map_ratCast, Complex.conj_eq_div_of_star_mul_self_eq (hν _ _
      (apply_root_mem_roots_map φ (Polynomial.map_ne_zero (Fact.out : Irreducible P).ne_zero)))]
  rw [← aeval_eq]
  simp only [aeval_def, hom_eval₂, eval₂_map, hroot, ← RingHom.comp_assoc, hE]

end AdjoinRoot
