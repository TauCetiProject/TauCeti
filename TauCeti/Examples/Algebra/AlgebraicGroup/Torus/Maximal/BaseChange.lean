/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange

/-!
# Checks: maximal tori after an extension of an algebraically closed field

Two checks of `TauCeti.HopfIdeal.IsMaximalTorus.baseChange` and
`TauCeti.HopfIdeal.IsMaximalTorus.exists_splitMaximalTorus` over an algebraically closed field `k`:

* for a torus, the whole group is its maximal torus, over `k` and over every extension `K`;
* for `GL_n`, the base change of the diagonal torus is a maximal torus over every extension `K`,
  and the diagonal torus over `k` is the torus of a chosen split maximal torus.
-/

public section

open CategoryTheory

namespace TauCeti.Examples.MaximalTorusBaseChange

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] (K : Type u) [Field K] [Algebra k K]

/-- For a torus `H` over an algebraically closed field `k`, the whole group is a maximal torus
after every field extension `K`. -/
theorem isMaximalTorus_bot_baseChange_of_torus (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (hH : torusCommHopfAlgProperty k H) :
    HopfIdeal.IsMaximalTorus K (CommHopfAlgCat.baseChange (K := K) H.obj) ⊥ := by
  have hbot : HopfIdeal.IsMaximalTorus k H.obj ⊥ :=
    (HopfIdeal.isMaximalTorus_iff _ _ _).mpr
      ⟨(torusCommHopfAlgProperty k).prop_of_iso
        (FiniteTypeCommHopfAlgCat.quotientBotIso H).symm hH, fun _ _ _ ↦ bot_le⟩
  simpa using hbot.baseChange K

/-- For `GL_n` over an algebraically closed field `k`, the base change of the diagonal torus is
a maximal torus over every field extension `K`. -/
theorem isMaximalTorus_baseChange_diagonalTorusDefiningIdeal (n : ℕ) :
    HopfIdeal.IsMaximalTorus K
      (CommHopfAlgCat.baseChange (K := K) (GeneralLinear.coordinateHopfAlgebra k n))
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K)
        (GeneralLinear.diagonalTorusDefiningIdeal k n)) :=
  (GeneralLinear.isMaximalTorus_diagonalTorusDefiningIdeal k n).baseChange K

/-- The diagonal torus of `GL_n` over an algebraically closed field is the torus of a chosen
split maximal torus. -/
theorem exists_splitMaximalTorus_diagonalTorusDefiningIdeal (n : ℕ) :
    ∃ r, ∃ T : SplitMaximalTorus k (GeneralLinear.coordinateHopfAlgebra k n) r,
      T.definingIdeal = GeneralLinear.diagonalTorusDefiningIdeal k n :=
  ⟨_, (GeneralLinear.isMaximalTorus_diagonalTorusDefiningIdeal k n).exists_splitMaximalTorus⟩

end TauCeti.Examples.MaximalTorusBaseChange
