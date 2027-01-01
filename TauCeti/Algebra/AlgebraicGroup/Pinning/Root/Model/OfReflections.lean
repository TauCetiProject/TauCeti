/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.Pinning.Existence
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Constructing root models and pinnings

Let `T` be a split maximal torus of an affine group `G` and let `B` be a closed subgroup. A root
model of `(G, B, T)` over a based root datum `(P, b)` contains an isomorphism of the Weyl group of
`T` with that of `P`. This file constructs a root model from an isomorphism `e` of the weight
lattice with the characters of `T`, without an isomorphism of Weyl groups. Assume that `G` is smooth
and connected. It is enough that `e` carries the roots of `P` to the nontrivial weights of `T` on
`Lie G` and the positive roots to those of `B`, and that each reflection of `P` is the conjugation
by a rational point of `G`.

If `G` is reductive over a field of characteristic zero and `B` is a Borel subgroup containing `T`,
then a root model and a nonzero vector in each simple root space give a pinning of `G`, and the root
model is one of the pinned group.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.ofReflections`: the root model given by `e`.
* `TauCeti.SplitMaximalTorus.RootModel.pinningOfSimpleRootVector`: the pinning given by a root model
  and vectors in the simple root spaces.
* `TauCeti.SplitMaximalTorus.RootModel.toPinningOfSimpleRootVector`: the root model on that pinning.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.simpleRootVector_toPinningOfSimpleRootVector`: the simple
  root vectors of the pinning are the given vectors.

## References

* B. Conrad, *Reductive group schemes*, Panoramas et Synthèses 42–43, SMF, 2014, §§5.1 and 6.1.
-/

public section

noncomputable section

open RootPairing

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.Smooth k H] {r : ℕ}
  {T : SplitMaximalTorus k H r} {B : HopfIdeal k H} {P : RootDatum ι X Y} {b : P.Base}

section OfReflections

variable [ConnectedSpace (PrimeSpectrum H)]
  (e : X ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ))
  (hroots : Set.range (fun i ↦ Multiplicative.ofAdd (e (P.root i))) =
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
  (hB : ∀ i, T.IsPositiveRoot B (e (P.root i)) ↔ b.IsPos i)
  (hrefl : ∀ i, ∃ n : WithConv (H →ₐ[k] k),
    BialgHom.ConjugatesBy (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) T.coordinateMap.hom n
      (AddMonoidHom.toMultiplicative
        (e.symm.trans ((P.reflection i).trans e)).toAddMonoidHom))

/-- **A root model from an isomorphism of character lattices.** Let `e` be an isomorphism from the
weight lattice of `P` to the characters of the split maximal torus `T` of a smooth connected group.
It gives a root model if it carries the roots of `P` to the nontrivial weights of `T` on the Lie
algebra, the positive roots to the positive roots of `B`, and if the reflection in each root is the
conjugation by a rational point of the group that normalizes `T`. -/
def ofReflections : T.RootModel B b := by
  let P' := P.mapDual (.refl ι) e
  have hroots' : Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (P'.root i) := by
    rw [← hroots]; simp [P']
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    (P := P') hroots'.ge
  have hred : P'.IsReduced := (b.map (P.equivMapDual (.refl ι) e)).isReduced
  have h : BialgHom.weylGroup T.coordinateMap.hom T.surjective =
      P'.weylGroup.map (MulDistribMulAction.toMulAut P'.Aut
        (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :=
    BialgHom.weylGroup_eq_map_weylGroup (M := ULift.{u} (Fin r) →₀ ℤ) hroots' fun i ↦ by
      obtain ⟨n, hn⟩ := hrefl i
      refine (BialgHom.mem_weylGroup_iff_exists_conjugatesBy _ T.surjective).mpr ⟨n, ?_⟩
      convert hn using 1
      refine MonoidHom.ext fun (x : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) ↦
        Multiplicative.toAdd.injective ?_
      -- On `X` transported by `e`, the reflection of `P'` is the conjugate of that of `P`.
      have hx : Equiv.reflection P' i • Multiplicative.toAdd x =
          e (P.reflection i (e.symm (Multiplicative.toAdd x))) := by
        rw [Equiv.reflection_smul, RootPairing.reflection_apply, RootPairing.reflection_apply]
        simp [P', RootPairing.coroot']
      exact hx
  exact {
    characterEquiv := e
    range_root_eq := hroots
    isSimpleRoot_root_iff := fun i ↦ by
      have hex (α) (hα : T.IsPositiveRoot B α) : ∃ i, b.IsPos i ∧ e (P.root i) = α := by
        obtain ⟨i, hi⟩ := hroots.ge ((T.isPositiveRoot_iff B α).mp hα).1
        obtain rfl := Multiplicative.ofAdd.injective hi
        exact ⟨i, (hB i).mp hα, rfl⟩
      rw [T.isSimpleRoot_iff, mem_support_iff_isPos_and_forall_ne_add, hB]
      refine and_congr_right fun _ ↦ ⟨fun h j k hj hk hijk ↦
        h _ _ ((hB j).mpr hj) ((hB k).mpr hk) (by rw [hijk, map_add]), fun h β γ hβ hγ hs ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := hex β hβ
      obtain ⟨k, hk, rfl⟩ := hex γ hγ
      exact h j k hj hk (e.injective (by rw [hs, map_add]))
    weylGroupEquiv := (BialgHom.weylGroupEquiv (M := ULift.{u} (Fin r) →₀ ℤ) h).trans
      (P.equivMapDual (.refl ι) e).weylGroupEquiv.symm
    weylGroupEquiv_apply := fun w x ↦ by
      have := (P.equivMapDual (.refl ι) e).weylGroupEquiv_smul
        ((P.equivMapDual (.refl ι) e).weylGroupEquiv.symm
          (BialgHom.weylGroupEquiv (M := ULift.{u} (Fin r) →₀ ℤ) h w)) x
      rw [MulEquiv.apply_symm_apply, equivMapDual_weightEquiv,
        BialgHom.weylGroupEquiv_smul] at this
      exact this.symm }

/-- The character isomorphism of `ofReflections` is the given one. -/
@[simp]
theorem ofReflections_characterEquiv : (ofReflections e hroots hB hrefl).characterEquiv = e :=
  (rfl)

end OfReflections

section Pinning

variable (M : T.RootModel B b)

private theorem exists_eq_root {α : ULift.{u} (Fin r) →₀ ℤ} (hα : T.IsSimpleRoot B α) :
    ∃ i : b.support, M.characterEquiv (P.root i) = α :=
  let ⟨i, hi, h⟩ := (M.isSimpleRoot_iff α).mp hα
  ⟨⟨i, hi⟩, h⟩

private theorem injective_characterEquiv_root :
    Function.Injective fun i : b.support ↦ M.characterEquiv (P.root i) :=
  M.characterEquiv.injective.comp (P.root.injective.comp Subtype.val_injective)

variable [CharZero k]
  (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (hB : B.IsBorelOver k H)
  (hBT : B ≤ T.definingIdeal) (x : b.support → Module.Dual k (Bialgebra.CotangentSpace k H))
  (hx : ∀ i : b.support, x i ∈ Derivation.adjointWeightSpace T.coordinateMap.hom
    (Multiplicative.ofAdd (M.characterEquiv (P.root i))))
  (hx₀ : ∀ i, x i ≠ 0)

/-- **The pinning given by a root model and simple root vectors.** The torus and the Borel subgroup
are those of the root model, and the vector of the simple root `i` is `x i`, a nonzero element of
the root space of `i`. -/
def pinningOfSimpleRootVector : Pinning k H r :=
  T.pinningOfRootVector hH hB hBT
    (Function.extend (fun i : b.support ↦ M.characterEquiv (P.root i)) x 0)
    (fun _ hα ↦ by
      obtain ⟨i, rfl⟩ := M.exists_eq_root hα
      rw [M.injective_characterEquiv_root.extend_apply]
      exact hx i)
    fun _ hα ↦ by
      obtain ⟨i, rfl⟩ := M.exists_eq_root hα
      rw [M.injective_characterEquiv_root.extend_apply]
      exact hx₀ i

/-- The torus of the pinning is the torus of the root model. -/
@[simp]
theorem pinningOfSimpleRootVector_torus :
    (M.pinningOfSimpleRootVector hH hB hBT x hx hx₀).torus = T :=
  T.pinningOfRootVector_torus ..

/-- The Borel subgroup of the pinning is that of the root model. -/
@[simp]
theorem pinningOfSimpleRootVector_borel :
    (M.pinningOfSimpleRootVector hH hB hBT x hx hx₀).borel = B :=
  T.pinningOfRootVector_borel ..

/-- A root model, as a root model of the pinning given by simple root vectors. -/
def toPinningOfSimpleRootVector :
    (M.pinningOfSimpleRootVector hH hB hBT x hx hx₀).torus.RootModel
      (M.pinningOfSimpleRootVector hH hB hBT x hx hx₀).borel b :=
  M.copy (M.pinningOfSimpleRootVector_torus hH hB hBT x hx hx₀)
    (M.pinningOfSimpleRootVector_borel hH hB hBT x hx hx₀)

/-- The character isomorphism is unchanged. -/
@[simp]
theorem toPinningOfSimpleRootVector_characterEquiv :
    (M.toPinningOfSimpleRootVector hH hB hBT x hx hx₀).characterEquiv = M.characterEquiv :=
  M.copy_characterEquiv ..

/-- **The simple root vectors of the pinning are the given ones.** -/
@[simp]
theorem simpleRootVector_toPinningOfSimpleRootVector (i : b.support) :
    (M.toPinningOfSimpleRootVector hH hB hBT x hx hx₀).simpleRootVector i = x i := by
  rw [simpleRootVector_eq_rootVector]
  refine (T.pinningOfRootVector_rootVector hH hB hBT _ _ _ _).trans ?_
  simp only [toPinningOfSimpleRootVector_characterEquiv]
  exact M.injective_characterEquiv_root.extend_apply _ _ _

end Pinning

end TauCeti.SplitMaximalTorus.RootModel
