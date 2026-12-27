/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Abelian.Maximal

/-!
# Classes in the abelianized Galois group are detected on finite abelian subextensions

For a normal extension `Ω/K`, the topological abelianization of `Gal(Ω/K)` is the Galois group of
the maximal abelian extension `K^{ab}` of `K` in `Ω`
(`TauCeti.topologicalAbelianizationEquivMaximalAbelianExtension`). Every element `y` of `K^{ab}`
generates a finite abelian extension `K(y)/K`, so an element of `Gal(K^{ab}/K)` is determined by
its restrictions to the finite abelian subextensions of `Ω/K`. This file records the consequence
for the abelianization: two of its elements agree exactly when their abelianized restrictions
`IntermediateField.abelianizationRestrictNormal E` agree for every finite abelian Galois
subextension `E/K`.

This is the form in which a homomorphism into `G_K^ab`, such as a local reciprocity map, is
compared with another one level by level, through finite abelian extensions only.

## Main results

* `TopologicalAbelianization.eq_iff_forall_abelianizationRestrictNormal_eq`: two classes in the
  topological abelianization of `Gal(Ω/K)` are equal exactly when their restrictions to every
  finite abelian Galois subextension agree.
-/

public section

noncomputable section

open IntermediateField TauCeti

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω]

/-- **Classes in `Gal(Ω/K)^ab` are detected on finite abelian subextensions.** For `Ω/K` normal,
two elements of the topological abelianization of `Gal(Ω/K)` are equal exactly when their
abelianized restrictions to every finite abelian Galois subextension `E/K` of `Ω/K` agree. -/
theorem TopologicalAbelianization.eq_iff_forall_abelianizationRestrictNormal_eq
    (a b : TopologicalAbelianization Gal(Ω/K)) :
    a = b ↔ ∀ (E : IntermediateField K Ω) [FiniteDimensional K E] [IsAbelianGalois K E],
      E.abelianizationRestrictNormal a = E.abelianizationRestrictNormal b := by
  refine ⟨fun h E _ _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective b
  -- Compare the restrictions of `σ` and `τ` to `K^{ab}` at each of its elements `y`.
  refine (topologicalAbelianizationEquivMaximalAbelianExtension K Ω).injective ?_
  rw [AlgEquiv.topologicalAbelianizationEquivMaximalAbelianExtension_mk,
    AlgEquiv.topologicalAbelianizationEquivMaximalAbelianExtension_mk]
  refine AlgEquiv.ext fun y ↦ Subtype.ext ?_
  rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
  -- `K(y)` is finite, and abelian as a subextension of an abelian extension containing `y`.
  obtain ⟨E, hE, hyE⟩ := mem_maximalAbelianExtension_iff.1 y.property
  have : IsAbelianGalois K K⟮(y : Ω)⟯ := .of_algHom (inclusion (adjoin_simple_le_iff.2 hyE))
  have : FiniteDimensional K K⟮(y : Ω)⟯ :=
    adjoin.finiteDimensional (Normal.isIntegral inferInstance (y : Ω))
  have hy := congrArg (fun g : Gal(K⟮(y : Ω)⟯/K) ↦ (g (AdjoinSimple.gen K (y : Ω)) : Ω))
    (h K⟮(y : Ω)⟯)
  simpa only [abelianizationRestrictNormal_mk, AlgEquiv.restrictNormalHom_apply,
    AdjoinSimple.coe_gen] using hy
