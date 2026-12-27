/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Restriction along monic weak homotopy equivalences

Restriction of maps into a Kan complex along a monomorphism which is an intrinsic weak homotopy
equivalence is a trivial fibration. In particular cobase change of such a monomorphism is a weak
homotopy equivalence, since mapping out of a pushout gives a pullback of mapping spaces.
The restriction theorem combines `SSet.anodyneExtensions_iff_isWeakHomotopyEquivalence`,
`SSet.rlp_monomorphisms_pre_app` and the criterion for trivial Kan fibrations
`SSet.rlp_monomorphisms_iff_isWeakHomotopyEquivalence` after embedding the target in a Kan
complex.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Limits MorphismProperty HomotopicalAlgebra

namespace SSet

open modelCategoryQuillen

/-- Restriction along a monic weak homotopy equivalence is a trivial fibration of mapping
spaces into any Kan complex. The target of the monomorphism need not be fibrant. -/
lemma rlp_monomorphisms_pre_app_of_isWeakHomotopyEquivalence {A B : SSet.{u}} (i : A ⟶ B)
    [Mono i] [IsWeakHomotopyEquivalence i] (K : SSet.{u}) [KanComplex K] :
    (monomorphisms SSet.{u}).rlp ((pre i).app K) := by
  -- Embed B in a Kan complex so both the embedding and its composite with i are anodyne.
  let h := factorizationData anodyneExtensions (fibrations SSet.{u})
    (stdSimplex.isTerminalObj₀.from B)
  have : Fibration h.p := (fibration_iff _).2 h.hp
  have : KanComplex h.Z :=
    (isFibrant_iff_of_isTerminal h.p stdSimplex.isTerminalObj₀).2 inferInstance
  have : Mono h.i := anodyneExtensions_le_monomorphisms _ h.hi
  have := h.hi.isWeakHomotopyEquivalence
  have hi : anodyneExtensions (i ≫ h.i) :=
    (anodyneExtensions_iff_isWeakHomotopyEquivalence (i ≫ h.i)).2 inferInstance
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms (rlp_monomorphisms_pre_app h.hi K)
  have : IsWeakHomotopyEquivalence ((pre h.i).app K ≫ (pre i).app K) := by
    rw [← NatTrans.comp_app, ← pre_map]
    exact isWeakHomotopyEquivalence_of_rlp_monomorphisms (rlp_monomorphisms_pre_app hi K)
  exact (rlp_monomorphisms_iff_isWeakHomotopyEquivalence _).2
    (IsWeakHomotopyEquivalence.of_precomp ((pre h.i).app K) ((pre i).app K))

/-- A cobase change of a monic weak homotopy equivalence is a weak homotopy equivalence. -/
lemma isWeakHomotopyEquivalence_of_isPushout {A B C D : SSet.{u}} {i : A ⟶ B} {g : A ⟶ C}
    {j : C ⟶ D} {f : B ⟶ D} [Mono i] [IsWeakHomotopyEquivalence i]
    (sq : IsPushout i g f j) : IsWeakHomotopyEquivalence j := by
  constructor
  intro K _
  have pb : IsPullback ((pre j).app K) ((pre f).app K) ((pre g).app K) ((pre i).app K) :=
    sq.op.map (internalHom.flip.obj K)
  exact bijective_mapπ₀_of_rlp_monomorphisms ((monomorphisms SSet.{u}).rlp.of_isPullback
    pb.flip (rlp_monomorphisms_pre_app_of_isWeakHomotopyEquivalence i K))

end SSet
