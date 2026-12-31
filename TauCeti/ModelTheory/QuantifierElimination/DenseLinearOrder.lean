/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Order
public import TauCeti.ModelTheory.QuantifierElimination
import TauCeti.ModelTheory.QuantifierElimination.ExtensionPair

/-!
# Quantifier elimination for dense linear orders

The theory `FirstOrder.Language.order.dlo` of dense linear orders without endpoints eliminates
quantifiers (`FirstOrder.Language.Theory.dlo_hasQuantifierElimination`). By Cantor's
back-and-forth argument (Mathlib's `FirstOrder.Language.dlo_isExtensionPair`), every pair of
nonempty models of `dlo` is an extension pair, hence a finitely generated elementary extension
pair, so the extension-pair criterion applies directly.

This proof follows leanprover-community/mathlib4#41116 (Yagiz Kaan Aydogdu, Yusuf Demir, Salih
Erdem Kocak; advised by Ayhan Günaydın and Metin Ersin Arıcan).
-/

public section

universe w

namespace FirstOrder.Language.Theory

/-- The theory of dense linear orders without endpoints eliminates quantifiers. -/
theorem dlo_hasQuantifierElimination : HasQuantifierElimination.{w} Language.order.dlo :=
  hasQuantifierElimination_of_isElementaryExtensionPairFG fun ⦃M N⦄ _ _ _ _ _ _ =>
    (Language.dlo_isExtensionPair M N).isElementaryExtensionPairFG

end FirstOrder.Language.Theory
