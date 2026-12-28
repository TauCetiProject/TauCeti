/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import TauCeti.Algebra.Category.ModuleCat.Replete
public import TauCeti.CategoryTheory.Abelian.Tower.Boardman

/-!
# Checks: Boardman's double-tower sequence for modules

Countable products of modules are exact, so Boardman's sequence
`0 ⟶ lim¹_s Q^s ⟶ lim¹_s A^s ⟶ lim_s RQ^s ⟶ 0` is short exact for every tower `A` of modules.
When one outer term vanishes, the map from or to the other is an isomorphism. In particular, when
the transitions of `A` are surjective, `lim_s RQ^s = 0` and the inclusion `Q ⟶ A` induces an
isomorphism `lim¹_s Q^s ≅ lim¹_s A^s`, as `CategoryTheory.Functor.boardmanQTowerLimOneIsoOfEpi`
also shows.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti

namespace BoardmanSequenceExamples

universe v u

variable {R : Type u} [Ring R] (A : ℕᵒᵖ ⥤ ModuleCat.{v} R)

/-- Boardman's sequence is short exact for every tower of modules. -/
example : A.boardmanShortComplex.ShortExact :=
  A.boardmanShortComplex_shortExact

/-- If `lim¹_s Q^s = 0`, the second map `lim¹_s A^s ⟶ lim_s RQ^s` is an isomorphism. -/
example (h : IsZero A.boardmanQ.towerLimOne) : IsIso A.towerLimOneToTowerLimBoardmanRQ :=
  A.boardmanShortComplex_shortExact.isIso_g_iff.2 h

/-- If the transitions of `A` are surjective, the first map `lim¹_s Q^s ⟶ lim¹_s A^s` is an
isomorphism. -/
example (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) :
    IsIso (Functor.towerLimOneMap A.boardmanQι) :=
  A.boardmanShortComplex_shortExact.isIso_f_iff.2 (Functor.isZero_towerLim_boardmanRQ_of_epi hA)

end BoardmanSequenceExamples

end TauCeti
