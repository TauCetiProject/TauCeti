/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
import TauCeti.Algebra.AlgebraicGroup.Pinning.Existence
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Borel
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Chevalley
import TauCeti.Algebra.Lie.Chevalley.Existence
import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.CartanMatrix
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The existence theorem for pinned reductive groups

Let `(P, b)` be a based root datum of finite type, that is, with finitely many roots and a finitely
generated character lattice, and let `k` be a field of characteristic zero. This file proves that
there is a split reductive group over `k` with a pinning whose based root datum is `(P, b)`. By the
isomorphism theorem (`TauCeti.SplitMaximalTorus.RootModel.existsUnique_isPinnedIso`) it is unique up
to a unique isomorphism which matches the pinnings and the based root data.

The datum does not have to be semisimple or simply connected: the centre of the group and the
isogeny type are given by the character lattice.

## Outline of the proof

The Chevalley Lie algebra of `P` over `k` is the Lie algebra of a reductive group `G` with a split
maximal torus `T`, whose roots are those of `P`, and every reflection of `P` is induced by a
rational point that normalizes `T`
(`RootPairing.ChevalleyLieAlgebra.exists_splitMaximalTorus_lieEquiv`). So the Weyl group of `T` is
that of `P` (`BialgHom.weylGroup_eq_map_weylGroup`). Twice the half sum of the positive coroots
pairs positively with the positive roots, so its dynamic parabolic subgroup is a Borel subgroup
containing `T`, and its simple roots are the simple roots of `b`
(`TauCeti.SplitMaximalTorus.exists_isBorelOver_forall_isSimpleRoot_iff_mem_support`). A
choice of simple root vectors completes the pinning.

## Main results

* `RootPairing.Base.exists_pinning_rootModel`: the existence theorem.
* `Matrix.IsFiniteCartan.exists_pinning_rootModel`: every Cartan matrix of finite type and every
  rank which is at least the number of nodes occur.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.16.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 23.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), Theorem 10.1.1.
-/

public section

open CategoryTheory Module TauCeti TensorProduct WithConv
open RootPairing.ChevalleyLieAlgebra

universe u v

namespace TauCeti.SplitMaximalTorus.RootModel

variable {k : Type u} [Field k] [CharZero k] {r : ℕ} {ι Y : Type*} [Finite ι] [AddCommGroup Y]
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- A based root datum on the lattice `ℤ^r` is realized by a pinned reductive group. -/
private theorem exists_pinning_rootModel_aux (b : P.Base) :
    ∃ (H : CommHopfAlgCat.{u} k) (_ : Algebra.FiniteType k H) (_ : Algebra.Smooth k H)
      (p : Pinning k H r),
      Nonempty (p.torus.RootModel p.borel b) := by
  have := b.isReduced
  have := Module.IsReflexive.of_isPerfPair P.toLinearMap.flip
  have : Module.Finite ℤ Y := .equiv P.toLinearMap.flip.toPerfPair.symm
  have : Module.Free ℤ Y := inferInstance
  obtain ⟨H, _, T, -, hH, -, -, hroots, hrefl⟩ :=
    exists_splitMaximalTorus_lieEquiv k b.chevalleyConstants
  have : Algebra.Smooth k H := hH.smooth
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  obtain ⟨B, hB, hBT, hs⟩ := T.exists_isBorelOver_forall_isSimpleRoot_iff_mem_support hH b hroots
  obtain ⟨p, hpT, hpB⟩ := T.exists_pinning hH hB hBT
  have M : T.RootModel B b := .ofWeylGroupEq hroots hs
    (BialgHom.weylGroup_eq_map_weylGroup (M := ULift.{u} (Fin r) →₀ ℤ) hroots hrefl)
  exact ⟨H, inferInstance, inferInstance, p, ⟨M.copy hpT hpB⟩⟩

end TauCeti.SplitMaximalTorus.RootModel

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}

/-- **The existence theorem for pinned reductive groups.** Every based root datum with finitely many
roots and a finitely generated character lattice is the based root datum of a pinned reductive group
over any field `k` of characteristic zero. The group is given by its coordinate Hopf algebra `H`,
and the root model identifies its based root datum with the given one. -/
theorem exists_pinning_rootModel (k : Type u) [Field k] [CharZero k] [Finite ι]
    [Module.Finite ℤ X] (b : P.Base) :
    ∃ (H : CommHopfAlgCat.{u} k) (_ : Algebra.FiniteType k H) (_ : Algebra.Smooth k H)
      (p : Pinning k H (finrank ℤ X)), Nonempty (p.torus.RootModel p.borel b) := by
  have := Module.IsReflexive.of_isPerfPair P.toLinearMap
  have : Module.Free ℤ X := inferInstance
  let f : X ≃ₗ[ℤ] (ULift.{u} (Fin (finrank ℤ X)) →₀ ℤ) :=
    ((finBasis ℤ X).reindex Equiv.ulift.symm).repr
  let e := P.equivMapDual (.refl ι) f
  obtain ⟨H, _, _, p, ⟨M⟩⟩ :=
    SplitMaximalTorus.RootModel.exists_pinning_rootModel_aux (k := k) (b.map e)
  exact ⟨H, inferInstance, inferInstance, p, ⟨M.map e.symm (Base.ext (by classical ext; simp))⟩⟩

end RootPairing.Base

/-- **Every Cartan matrix of finite type is that of a split reductive group**, over any field `k` of
characteristic zero, and the rank can be any number which is at least the number of nodes. The group
is given with a pinning and with a root model of its based root datum. By
`TauCeti.SplitMaximalTorus.RootModel.semisimple_iff_card_support_eq` it is semisimple exactly when
`s = 0`. -/
theorem Matrix.IsFiniteCartan.exists_pinning_rootModel (k : Type u) [Field k] [CharZero k]
    {n : Type v} [Fintype n] [DecidableEq n] {A : Matrix n n ℤ} (hA : A.IsFiniteCartan) (s : ℕ) :
    ∃ (ι : Type v) (P : RootDatum ι (Dual ℤ (n → ℤ) × Dual ℤ (Fin s → ℤ))
        ((n → ℤ) × (Fin s → ℤ))) (b : P.Base)
      (H : _root_.CommHopfAlgCat.{u} k) (_ : Algebra.FiniteType k H) (_ : Algebra.Smooth k H)
      (p : Pinning k H (Fintype.card n + s)), Nonempty (p.torus.RootModel p.borel b) ∧
        ∃ σ : n ≃ b.support, ∀ i j, b.cartanMatrix (σ i) (σ j) = A i j := by
  obtain ⟨ι, _, P, b, σ, hσ⟩ := hA.exists_base_cartanMatrix_eq s
  have hr : finrank ℤ (Dual ℤ (n → ℤ) × Dual ℤ (Fin s → ℤ)) = Fintype.card n + s := by simp
  obtain ⟨H, h₁, h₂, p, hp⟩ := hr ▸ b.exists_pinning_rootModel k
  exact ⟨ι, P, b, H, h₁, h₂, p, hp, σ, hσ⟩
