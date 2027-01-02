/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
import TauCeti.Algebra.AlgebraicGroup.Pinning.Existence
import TauCeti.Algebra.AlgebraicGroup.Pinning.PositiveRoot
import TauCeti.LinearAlgebra.RootSystem.EquivComp

/-!
# The pinnings of a split maximal torus with a root model

Let `T` be a split maximal torus of a reductive group over a field of characteristic zero. The
definition of a root model of `T` (`TauCeti.SplitMaximalTorus.RootModel`) does not ask that the
subgroup which selects the simple roots is a Borel subgroup. But every base of the root datum
consists of the simple roots of a Borel subgroup containing `T`
(`TauCeti.SplitMaximalTorus.exists_isBorelOver_forall_isSimpleRoot_iff_mem_support`). So if `T` has
a root model, then it is the torus of a pinning which has a root model for the same root datum, with
the same identification of the weights with the characters, and for any prescribed base.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.exists_pinning_torus_eq`: the pinning of a root model and a
  base.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.16.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.SplitMaximalTorus

variable {k : Type u} [Field k] [CharZero k] {r : ℕ} {ι : Type*}

/-- **A split maximal torus with a root model is the torus of a pinning.** For every base `c` of the
root datum the pinning can be chosen to have a root model for `c` with the same identification of
the weights with the characters. -/
theorem RootModel.exists_pinning_torus_eq {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} {b : P.Base} {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    [Algebra.Smooth k H] {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (M : T.RootModel B b)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (c : P.Base) :
    ∃ (p : Pinning k H r) (N : p.torus.RootModel p.borel c),
      p.torus = T ∧ N.characterEquiv = M.characterEquiv := by
  classical
  obtain ⟨B', hB', hT, hs⟩ := T.exists_isBorelOver_forall_isSimpleRoot_iff_mem_support hH
    (c.map (P.equivMapDual (.refl ι) M.characterEquiv))
    (by simpa only [RootPairing.mapDual_root_apply, _root_.Equiv.refl_symm,
      _root_.Equiv.refl_apply] using M.range_root_eq.symm)
  obtain ⟨p, rfl, rfl⟩ := T.exists_pinning hH hB' hT
  exact ⟨p, { M with isSimpleRoot_root_iff := fun i ↦ by simpa using hs i }, rfl, rfl⟩

end TauCeti.SplitMaximalTorus
