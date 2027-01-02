/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.SimplyConnected.Basic
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.AbsoluteRootData
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.SimplyConnected
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Semisimple.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SimplyConnected.Descent

/-!
# Reductive groups with trivial algebraic fundamental group

Let `G` be a reductive group over a field `k` of characteristic zero, not necessarily split, with
algebraic fundamental group `π₁(G) = X_*(T) / ℤΦ^∨`. This file proves that `π₁(G)` is trivial if and
only if `G` is semisimple and simply connected over an algebraic closure of `k`.

Over the algebraic closure, an absolute root datum of `G` is the root datum of a pinning
(`TauCeti.AbsoluteRootData.exists_pinning_rootModel_baseChange`). So the criterion for split groups
applies (`TauCeti.SplitMaximalTorus.RootModel.simplyConnected_iff_corootSpan_eq_top`). If `π₁(G)` is
trivial, then `G` is also simply connected over `k`: a central isogeny onto `G` is an isomorphism if
it is one over the algebraic closure.

## Main results

* `TauCeti.AbsoluteRootData.subsingleton_fundamentalGroup_iff`: `π₁(G)` is trivial exactly when `G`
  is semisimple and simply connected over the algebraic closure.
* `TauCeti.AbsoluteRootData.semisimple_of_subsingleton_fundamentalGroup` and
  `TauCeti.AbsoluteRootData.simplyConnected_of_subsingleton_fundamentalGroup`: if `π₁(G)` is
  trivial, then `G` is semisimple and simply connected over `k`.

## References

* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §1.
* J. S. Milne, *Algebraic Groups* (2017), §21.4.
-/

public section

open CategoryTheory

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y)

/-- **A reductive group with trivial algebraic fundamental group is semisimple**, in every
characteristic. -/
theorem semisimple_of_subsingleton_fundamentalGroup [Subsingleton D.fundamentalGroup] :
    semisimpleCommHopfAlgProperty k H :=
  D.semisimple_iff_finite_fundamentalGroup.mpr inferInstance

section CharZero

variable [CharZero k]

/-- **The algebraic fundamental group of a reductive group is trivial exactly when the group is
semisimple and simply connected over the algebraic closure**, for a reductive group over a field of
characteristic zero. -/
theorem subsingleton_fundamentalGroup_iff : Subsingleton D.fundamentalGroup ↔
    ∃ h : semisimpleCommHopfAlgProperty (AlgebraicClosure k)
        (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H),
      simplyConnectedSemisimpleCommHopfAlgProperty (AlgebraicClosure k)
        ⟨FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H, h⟩ := by
  have := (D.reductive.baseChange (K := AlgebraicClosure k)).smooth
  obtain ⟨p, -, ⟨M⟩⟩ := D.exists_pinning_rootModel_baseChange
  rw [Submodule.Quotient.subsingleton_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h, hs⟩ ↦ (M.simplyConnected_iff_corootSpan_eq_top h).mp hs⟩
  have : Subsingleton D.fundamentalGroup := Submodule.Quotient.subsingleton_iff.mpr h
  exact ⟨D.semisimple_of_subsingleton_fundamentalGroup.baseChange,
    (M.simplyConnected_iff_corootSpan_eq_top _).mpr h⟩

/-- **A reductive group with trivial algebraic fundamental group is simply connected**, over a field
of characteristic zero. -/
theorem simplyConnected_of_subsingleton_fundamentalGroup [Subsingleton D.fundamentalGroup] :
    simplyConnectedSemisimpleCommHopfAlgProperty k
      ⟨H, D.semisimple_of_subsingleton_fundamentalGroup⟩ :=
  have ⟨_, h⟩ := D.subsingleton_fundamentalGroup_iff.mp ‹_›
  .of_baseChange (L := AlgebraicClosure k) h

end CharZero

end TauCeti.AbsoluteRootData
