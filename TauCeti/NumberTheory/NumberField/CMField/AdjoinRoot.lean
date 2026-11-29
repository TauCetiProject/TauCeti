/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Roots
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdjoinRoot
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.CMField

/-!
# Adjoining to a CM field a root on a circle

Adjoining a root of an irreducible polynomial whose complex roots have one rational squared
norm preserves the CM property, even over an algebraic CM base. The conjugate of the root is
`ν / X`. The finite-adele quotient presentation from `Global.Adeles.AdjoinRoot` respects this
conjugation.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), `src/Lib/General/NumberTheory/CMFields.lean`:
`New.isCMField_adjoinRoot_of_forall_root_mul_star_eq`, `New.adjoinRoot_root_mul_star`,
`New.aeval_root_finAdele_map_conj_comp`.

-/

public section

open Polynomial NumberField NumberField.IsCMField IsDedekindDomain
open scoped NumberField.AdeleRing FiniteAdeleExtension ComplexConjugate

namespace AdjoinRoot

variable {E : Type*} [Field E] {P : E[X]}

/-- If the image of the adjoined root under `φ` has squared norm `ν`, its conjugate is `ν`
divided by that image. No irreducibility assumption is required. -/
theorem conj_apply_root {ν : ℚ} (φ : AdjoinRoot P →+* ℂ)
    (h : star (φ (root P)) * φ (root P) = ν) :
    conj (φ (root P)) = ν / φ (root P) := by
  rcases eq_or_ne (φ (root P)) 0 with h0 | h0
  · rw [h0, map_zero, div_zero]
  · rw [eq_div_iff h0, ← h, Complex.star_def]

variable [Fact (Irreducible P)]

local instance [CharZero E] [Algebra.IsIntegral ℚ E] : Algebra.IsIntegral ℚ (AdjoinRoot P) := by
  have : Module.Finite E (AdjoinRoot P) :=
    (powerBasis (Fact.out : Irreducible P).ne_zero).finite
  exact Algebra.IsIntegral.trans E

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
    rw [map_div₀, map_ratCast, conj_apply_root φ (hν _ _ (apply_root_mem_roots_map
      (Fact.out : Irreducible P).ne_zero φ))]
  rw [← aeval_eq]
  simp only [aeval_def, hom_eval₂, eval₂_map, hroot, ← RingHom.comp_assoc, hE]

/-- In the CM field `E[X]/(P)`, the root `X` of `P` satisfies `conj X * X = ν` when every complex
root `r` of `P`, under every complex embedding of `E`, satisfies `conj r * r = ν`. -/
theorem star_root_mul_root [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField (AdjoinRoot P)] {ν : ℚ}
    (hν : ∀ φ : E →+* ℂ, ∀ r ∈ (P.map φ).roots, star r * r = ν) :
    star (root P) * root P = ν := by
  let φ : AdjoinRoot P →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  apply φ.injective
  rw [map_mul, map_ratCast, star_eq_complexConj, complexEmbedding_complexConj]
  exact hν _ _ (apply_root_mem_roots_map (Fact.out : Irreducible P).ne_zero φ)

variable [NumberField E]

/-- **The presentation of the finite adeles of `E[X]/(P)` is compatible with conjugation.** Let
`E[X]/(P)` be CM and let `c` represent the conjugate of the root of `P`. Conjugating the
coefficients of a polynomial `q` over the finite adeles of `E` and substituting `c` for `X`
conjugates the value of `q` at the diagonal image of the root. -/
theorem aeval_finiteAdele_map_star_comp [IsCMField E] [IsCMField (AdjoinRoot P)] {c : E[X]}
    (hc : mk P c = star (root P)) (q : 𝔸ᶠ[E][X]) :
    aeval (algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] (root P))
        ((q.map (starRingEnd 𝔸ᶠ[E])).comp (c.map (algebraMap E 𝔸ᶠ[E]))) =
      star (aeval (algebraMap (AdjoinRoot P) 𝔸ᶠ[AdjoinRoot P] (root P)) q) := by
  rw [aeval_comp, aeval_finiteAdele_map, hc, star_eq_complexConj,
    FiniteAdeleRing.algebraMap_complexConj]
  have h : (algebraMap 𝔸ᶠ[E] 𝔸ᶠ[AdjoinRoot P]).comp (starRingEnd 𝔸ᶠ[E]) =
      (starRingEnd 𝔸ᶠ[AdjoinRoot P]).comp (algebraMap 𝔸ᶠ[E] 𝔸ᶠ[AdjoinRoot P]) := by
    apply RingHom.ext
    intro a
    simpa only [RingHom.comp_apply, starRingEnd_apply,
      algebraMap_finiteAdeleExtensionAlgebra] using finiteAdeleExtension_star E (AdjoinRoot P) a
  exact (Polynomial.map_aeval_eq_aeval_map h q _).symm

end AdjoinRoot
