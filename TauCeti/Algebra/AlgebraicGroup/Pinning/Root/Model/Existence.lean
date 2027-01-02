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

* `TauCeti.SplitMaximalTorus.exists_pinning_rootModel`: a based root datum of a given split maximal
  torus is the based root datum of a pinning with this torus.
* `RootPairing.Base.exists_pinning_rootModel`: the existence theorem.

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

/-- A based root datum on the character lattice `ℤ^r` of a split maximal torus `T` is realized by a
pinning with torus `T`. -/
private theorem exists_pinning_rootModel_of_range_root_eq (b : P.Base) {H : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] [Algebra.Smooth k H]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    (hroots : Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (P.root i))
    (hrefl : ∀ i, MulDistribMulAction.toMulAut P.Aut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
      (RootPairing.Equiv.reflection P i) ∈
        BialgHom.weylGroup T.coordinateMap.hom T.surjective) :
    ∃ p : Pinning k H r, p.torus = T ∧ Nonempty (p.torus.RootModel p.borel b) := by
  have := b.isReduced
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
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
  have hpos (α : ULift.{u} (Fin r) →₀ ℤ) :
      T.IsPositiveRoot B α ↔ ∃ i, b.IsPos i ∧ P.root i = α := by
    rw [T.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff ψ, hroots]
    constructor
    · rintro ⟨⟨i, hi⟩, hα⟩
      obtain rfl := Multiplicative.ofAdd.injective hi
      exact ⟨i, (hψ i).mp hα, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, (hψ i).mpr hi⟩
  obtain ⟨p, hpT, hpB⟩ := T.exists_pinning hH hB.isBorelOver hBT
  have M : T.RootModel B b := .ofWeylGroupEq hroots (isSimpleRoot_root_iff_mem_support hpos)
    (BialgHom.weylGroup_eq_map_weylGroup (M := ULift.{u} (Fin r) →₀ ℤ) hroots hrefl)
  exact ⟨p, hpT, ⟨M.copy hpT hpB⟩⟩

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
  obtain ⟨p, -, hp⟩ := exists_pinning_rootModel_of_range_root_eq b hH T hroots hrefl
  exact ⟨H, inferInstance, inferInstance, p, hp⟩

end TauCeti.SplitMaximalTorus.RootModel

/-- **A based root datum of a split maximal torus comes from a pinning.** Let `T` be a split maximal
torus of a reductive group over a field of characteristic zero, and let `P` be a root datum with a
base `b`, whose weight lattice is identified with the characters of `T` by `e`. If the roots are the
nontrivial adjoint weights of `T`, and the simple reflections are induced by rational points
normalizing `T`, then `(P, b)` is the based root datum of a pinning with torus `T`. -/
theorem TauCeti.SplitMaximalTorus.exists_pinning_rootModel {k : Type u} [Field k] [CharZero k]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
    {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} (b : P.Base)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (e : X ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ))
    (hroot : Set.range (fun i ↦ Multiplicative.ofAdd (e (P.root i))) =
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
    (hrefl : ∀ i ∈ b.support, ∃ w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective,
      ∀ x, w (.ofAdd (e x)) = .ofAdd (e (P.reflection i x))) :
    ∃ p : Pinning k H r, p.torus = T ∧ Nonempty (p.torus.RootModel p.borel b) := by
  let f := P.equivMapDual (.refl ι) e
  have hroot' : Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd ((P.mapDual (.refl ι) e).root i) := by
    simpa only [RootPairing.mapDual_root_apply, Equiv.refl_symm, Equiv.refl_apply] using hroot.symm
  have : Finite ι :=
    BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights hroot'.ge
  have hsimple : ∀ i ∈ (b.map f).support, ∃ w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective,
      ∀ x, w (.ofAdd x) = .ofAdd ((P.mapDual (.refl ι) e).reflection i x) := fun i hi ↦ by
    obtain ⟨w, hw, h⟩ := hrefl i (by classical simpa [f, RootPairing.Base.support_map_eq] using hi)
    refine ⟨w, hw, fun x ↦ ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    have hx := RootPairing.Equiv.weightEquiv_reflection f i x
    rw [RootPairing.equivMapDual_weightEquiv, RootPairing.equivMapDual_indexEquiv,
      Equiv.refl_apply] at hx
    rw [h, hx]
  obtain ⟨p, hp, ⟨M⟩⟩ := SplitMaximalTorus.RootModel.exists_pinning_rootModel_of_range_root_eq
    (b.map f) hH T hroot' fun i ↦ by
      -- The simple reflections generate the Weyl group, which contains the reflection in `i`.
      obtain ⟨w, hw, h⟩ := BialgHom.exists_mem_weylGroup_forall_ofAdd_smul
        (M := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom T.surjective (b.map f) hsimple
        (RootPairing.weylGroup.ofIdx _ i)
      convert hw
      ext1 χ
      rw [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply, ← ofAdd_toAdd χ,
        h, ← Multiplicative.ofAdd_smul, RootPairing.weylGroup.ofIdx_smul]
  exact ⟨p, hp, ⟨M.map f.symm (RootPairing.Base.ext (by classical ext; simp [f]))⟩⟩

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
