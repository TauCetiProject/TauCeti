/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.ModelTheory.BackAndForth.Family
import TauCeti.ModelTheory.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Regression examples for back-and-forth families

These downstream examples use the public API on dense linear orders. The finitely generated
partial isomorphisms between `(ℚ, ≤)` and `(ℝ, ≤)`, that is, the finite order-preserving partial
bijections, form a back-and-forth family, so the two orders are elementarily equivalent although
they are not isomorphic.
-/

namespace TauCeti

open FirstOrder FirstOrder.Language

attribute [local instance] Language.orderStructure

-- The finite order-preserving partial bijections between `ℚ` and `ℝ` form a back-and-forth
-- family, hence `(ℚ, ≤)` and `(ℝ, ≤)` are elementarily equivalent.
example : IsBackAndForth {f : ℚ ≃ₚ[Language.order] ℝ | f.dom.FG} ∧
    (ℚ ≅[Language.order] ℝ) := by
  -- Each dense linear order is an extension pair for the other, and the inclusion `ℚ ↪ ℝ`
  -- restricted to the empty substructure gives a first member.
  let e : ℚ ↪[Language.order] ℝ := StrongHomClass.toEmbedding (Rat.castOrderEmbedding (K := ℝ))
  have hbot : (⊥ : Language.order.Substructure ℚ) ≤ e.toPartialEquiv.dom := bot_le
  have h := (dlo_isExtensionPair ℚ ℝ).isBackAndForth (dlo_isExtensionPair ℝ ℚ)
    ⟨⟨e.toPartialEquiv.domRestrict hbot, Substructure.fg_bot⟩⟩
  exact ⟨h, h.elementarilyEquivalent⟩

end TauCeti
