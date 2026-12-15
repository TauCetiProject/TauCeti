/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import Mathlib.RingTheory.TotallySplit
import TauCeti.Algebra.AlgebraicGroup.Tangent.Etale

/-!
# Splitting a finite reduced subgroup after base change

Over a separably closed extension, the coordinate algebra of a finite reduced closed subgroup
splits as a product of copies of the extension field.
-/

public section

namespace TauCeti

/-- After extension to a separably closed field, the coordinate algebra of any finite
reduced closed subgroup is a finite product of copies of that field. -/
theorem CommHopfAlgCat.isFiniteSplit_quotient_baseChangeHopfIdeal
    {k : Type*} [Field k] (S : Type*) [Field S] [IsSepClosed S] [Algebra k S]
    {H : _root_.CommHopfAlgCat k} (I : HopfIdeal k H)
    [Module.Finite k (_root_.CommHopfAlgCat.quotient H I)]
    [IsReduced (_root_.CommHopfAlgCat.quotient H I)] :
    Algebra.IsFiniteSplit S (_root_.CommHopfAlgCat.quotient (baseChange (K := S) H)
      (baseChangeHopfIdeal (K := S) I)) := by
  let Q := _root_.CommHopfAlgCat.quotient H I
  have := HopfAlgebra.algebraEtale_of_finite_of_isReduced k Q
  let e := _root_.CommHopfAlgCat.ofIso (quotientBaseChangeIso (K := S) I)
  exact Algebra.IsFiniteSplit.of_algEquiv e.symm.toAlgEquiv

end TauCeti
