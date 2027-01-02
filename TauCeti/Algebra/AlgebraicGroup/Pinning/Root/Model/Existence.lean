/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Pinning.Existence
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Chevalley
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter
import TauCeti.Algebra.Lie.Chevalley.Existence
import TauCeti.LinearAlgebra.RootSystem.EquivComp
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
(`TauCeti.SplitMaximalTorus.isBorel_parabolicDefiningHopfIdeal_cocharacter`). A choice of simple
root vectors completes the pinning.

## Main results

* `RootPairing.Base.exists_pinning_rootModel`: the existence theorem.
* `TauCeti.SplitMaximalTorus.RootModel.exists_isBorelOver_rootModel`: a root model on a split
  maximal torus of a reductive group can be taken relative to a Borel subgroup containing the torus.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.16.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 23.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), Theorem 10.1.1.
-/

public section

open CategoryTheory Module TauCeti TensorProduct WithConv
open RootPairing.ChevalleyLieAlgebra

universe u

namespace TauCeti.SplitMaximalTorus.RootModel

variable {k : Type u} [Field k] [CharZero k] {r : ℕ} {ι Y : Type*} [Finite ι] [AddCommGroup Y]
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- **Every base comes from a Borel subgroup.** Let `T` be a split maximal torus of a reductive group
whose roots are those of a root datum on the lattice `ℤ^r`. For every base `b` of the root datum
there is a Borel subgroup containing `T` whose simple roots are those of `b`. -/
private theorem exists_isBorelOver_isSimpleRoot_iff {H : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] {T : SplitMaximalTorus k H r}
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (b : P.Base)
    (hroots : Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i)) :
    ∃ B : HopfIdeal k H, B.IsBorelOver k H ∧ B ≤ T.definingIdeal ∧
      ∀ i, T.IsSimpleRoot B (P.root i) ↔ i ∈ b.support := by
  have := b.isReduced
  have : Algebra.Smooth k H := hH.smooth
  let ψ := P.twoWeylCocharacter b
  let B := Cocharacter.parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)
  have hB : B.IsBorel k H := T.isBorel_parabolicDefiningHopfIdeal_cocharacter hH <| by
    rw [hroots]
    rintro _ ⟨i, rfl⟩
    exact P.pairing_ofAdd_root_twoWeylCocharacter_ne_zero b i
  have hBT : B ≤ T.definingIdeal :=
    (Cocharacter.parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans
      (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ)
  have hψ (i : ι) : 0 ≤ DiagonalizableGroup.pairing (.ofAdd (P.root i)) ψ ↔ b.IsPos i :=
    (P.pairing_ofAdd_root_twoWeylCocharacter_nonneg_iff b i).trans (mem_posRoots P b i)
  refine ⟨B, hB.isBorelOver, hBT, isSimpleRoot_root_iff_mem_support fun α ↦ ?_⟩
  rw [T.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff ψ, hroots]
  constructor
  · rintro ⟨⟨i, hi⟩, hα⟩
    obtain rfl := Multiplicative.ofAdd.injective hi
    exact ⟨i, (hψ i).mp hα, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, (hψ i).mpr hi⟩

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
  obtain ⟨B, hB, hBT, hs⟩ := exists_isBorelOver_isSimpleRoot_iff hH b hroots
  obtain ⟨p, hpT, hpB⟩ := T.exists_pinning hH hB hBT
  have M : T.RootModel B b := .ofWeylGroupEq hroots hs
    (BialgHom.weylGroup_eq_map_weylGroup (M := ULift.{u} (Fin r) →₀ ℤ) hroots hrefl)
  exact ⟨H, inferInstance, inferInstance, p, ⟨M.copy hpT hpB⟩⟩

omit [Finite ι] in
/-- **The subgroup of a root model can be chosen to be a Borel subgroup containing the torus.** The
definition of a root model on a split maximal torus `T` does not ask for this. If the group is
reductive, then `T` has a root model for the same based root datum relative to a Borel subgroup that
contains `T`. -/
theorem exists_isBorelOver_rootModel {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} {b : P.Base} {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} (M : T.RootModel B b)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) :
    ∃ B' : HopfIdeal k H, B'.IsBorelOver k H ∧ B' ≤ T.definingIdeal ∧
      Nonempty (T.RootModel B' b) := by
  classical
  have := M.finite_index
  obtain ⟨B', hB', hT, hs⟩ := exists_isBorelOver_isSimpleRoot_iff hH
    (b.map (P.equivMapDual (.refl ι) M.characterEquiv))
    (by simpa only [RootPairing.mapDual_root_apply, _root_.Equiv.refl_symm,
      _root_.Equiv.refl_apply] using M.range_root_eq.symm)
  exact ⟨B', hB', hT, ⟨{ M with isSimpleRoot_root_iff := fun i ↦ by simpa using hs i }⟩⟩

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
