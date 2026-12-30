/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Order
public import TauCeti.ModelTheory.ElementaryExtensionPair
import TauCeti.ModelTheory.Order
import TauCeti.ModelTheory.QuantifierElimination.DenseLinearOrder
import TauCeti.ModelTheory.QuantifierElimination.ExtensionPair

/-!
# Elementary extension pairs on the rational order

Examples exercising `FirstOrder.Language.IsElementaryExtensionPair` and its variants on `(ℚ, ≤)`
and confirming that the `[Nonempty N]` hypothesis in
`FirstOrder.Language.Theory.HasQuantifierElimination.isElementaryExtensionPair` cannot be dropped:
`PEmpty` models `Language.order.dlo`, yet `(ℚ, PEmpty)` is not an elementary extension pair.
-/

public section

open FirstOrder FirstOrder.Language
open scoped Cardinal

namespace TauCeti

/-- `(ℚ, ≤)` is an elementary extension pair with itself, exercising
`Theory.dlo_hasQuantifierElimination` and
`Theory.HasQuantifierElimination.isElementaryExtensionPair`. -/
example :
    letI : Language.order.Structure ℚ := orderStructure ℚ
    Language.order.IsElementaryExtensionPair ℚ ℚ := by
  let : Language.order.Structure ℚ := orderStructure ℚ
  exact Theory.dlo_hasQuantifierElimination.{0}.isElementaryExtensionPair ℚ ℚ

/-- `(ℚ, ≤)` is a finitely generated elementary extension pair with itself. -/
example :
    letI : Language.order.Structure ℚ := orderStructure ℚ
    Language.order.IsElementaryExtensionPairFG ℚ ℚ := by
  let : Language.order.Structure ℚ := orderStructure ℚ
  exact (Language.dlo_isExtensionPair ℚ ℚ).isElementaryExtensionPairFG

/-- `(ℚ, ≤)` is an `< ℵ₀`-generated elementary extension pair with itself. -/
example :
    letI : Language.order.Structure ℚ := orderStructure ℚ
    Language.order.IsElementaryExtensionPairCardinalLTGenerated (ℵ₀ : Cardinal.{0}) ℚ ℚ := by
  let : Language.order.Structure ℚ := orderStructure ℚ
  exact isElementaryExtensionPairCardinalLTGenerated_aleph0_iff.2
    (Language.dlo_isExtensionPair ℚ ℚ).isElementaryExtensionPairFG

/-- The empty order models `Language.order.dlo`, yet `(ℚ, PEmpty)` is not an elementary extension
pair: any elementary extension of `PEmpty` is empty, so no partial equivalence extends to cover
`0 : ℚ`. This shows `[Nonempty N]` cannot be dropped in
`Theory.HasQuantifierElimination.isElementaryExtensionPair`. -/
theorem model_dlo_and_not_isElementaryExtensionPair_rat_pempty :
    letI : Language.order.Structure ℚ := orderStructure ℚ
    letI : Language.order.Structure PEmpty.{1} := orderStructure PEmpty.{1}
    PEmpty.{1} ⊨ Language.order.dlo ∧ ¬ Language.order.IsElementaryExtensionPair ℚ PEmpty.{1} := by
  let : Language.order.Structure ℚ := orderStructure ℚ
  let : Language.order.Structure PEmpty.{1} := orderStructure PEmpty.{1}
  have : DenselyOrdered PEmpty.{1} := ⟨fun x => PEmpty.elim x⟩
  have : NoTopOrder PEmpty.{1} := ⟨fun x => PEmpty.elim x⟩
  have : NoBotOrder PEmpty.{1} := ⟨fun x => PEmpty.elim x⟩
  refine ⟨inferInstance, fun h => ?_⟩
  obtain ⟨N', _, e, g, h0, _⟩ := isElementaryExtensionPair_iff.1 h
    (default : Language.order.FGEquiv ℚ PEmpty.{1}).val (0 : ℚ)
  have : Nonempty N' := ⟨(g.toEquiv ⟨0, h0⟩ : N')⟩
  have hne : Nonempty PEmpty.{1} := e.elementarilyEquivalent.symm.nonempty
  exact IsEmpty.false hne.some

end TauCeti
