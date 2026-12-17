/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Core

/-!
# Marking precisely the equivalences
-/

public section

open Simplicial SSet

universe u

namespace TauCeti.MarkedSSet

/-- A marking consists precisely of the equivalences of the underlying simplicial set. -/
def MarkedAtEquivalences (Y : MarkedSSet.{u}) : Prop :=
  ∀ ⦃y y' : Y.toSSet _⦋0⦌⦄ (e : Edge y y'), e.edge ∈ Y.marked ↔ e.IsEquivalence

/-- In a marking at equivalences, membership detects equivalences. -/
lemma MarkedAtEquivalences.mem_iff {Y : MarkedSSet.{u}} (h : Y.MarkedAtEquivalences)
    {x y : Y.toSSet _⦋0⦌} (e : Edge x y) : e.edge ∈ Y.marked ↔ e.IsEquivalence :=
  h e

end TauCeti.MarkedSSet
