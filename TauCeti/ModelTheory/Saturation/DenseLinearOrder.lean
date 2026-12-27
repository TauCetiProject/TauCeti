/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Order
public import TauCeti.ModelTheory.Saturation.Basic
import TauCeti.ModelTheory.BackAndForth.LinearOrder
import TauCeti.ModelTheory.Saturation.BackAndForth
import TauCeti.ModelTheory.Saturation.Existence

/-!
# Saturation of dense linear orders without endpoints

A dense linear order without endpoints realizes every complete one-type over finitely many
parameters. For a nonempty order, compare it with an `ℵ₀`-saturated elementary extension.
The finite partial order isomorphisms form a back-and-forth family, so saturation over finite
sets transfers back to the original order.
-/

public section

open scoped Cardinal

namespace FirstOrder.Language

universe w

/-- Every model of the theory of dense linear orders without endpoints in the pure order
language is `ℵ₀`-saturated. This includes the empty model, whose complete theory has no types. -/
theorem isSaturated_aleph0_of_dlo (M : Type*) [Language.order.Structure M]
    [M ⊨ Language.order.dlo] : Language.order.IsSaturated (ℵ₀ : Cardinal.{w}) M := by
  refine ⟨fun {ι} a ha => ?_⟩
  let : (constantsOn ι).Structure M := constantsOn.structure a
  intro p
  -- The existence of the type supplies the nonemptiness needed for the extension.
  obtain ⟨K⟩ := Theory.CompleteType.nonempty_iff.mp ⟨p⟩
  have hKM : K ≅[Language.order[[ι]]] M :=
    elementarilyEquivalent_iff.2 (realize_iff_of_model_completeTheory M K)
  have : Nonempty M := hKM.nonempty
  obtain ⟨N, _, hN, ⟨e⟩⟩ :=
    exists_elementaryEmbedding_isSaturated_aleph0 (L := Language.order) M
  have : Nonempty N := e.elementarilyEquivalent.nonempty
  have : N ⊨ Language.order.dlo := e.elementarilyEquivalent.theory_model
  exact ((TauCeti.isBackAndForth_setOf_fg_of_dlo M N).isSaturated_aleph0 hN).realize a ha p

end FirstOrder.Language
