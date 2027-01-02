/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.AlgebraicGroup.Isogeny.Tangent
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Borel
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Existence
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsogenyTheorem
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Reductive
import TauCeti.Algebra.Lie.Reductive.CartanMatrix
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.CartanMatrix

/-!
# The classification of split reductive groups up to central isogeny

Let `k` be a field of characteristic zero, and let `G` and `G'` be reductive groups over `k` with
split maximal tori. Let `(P, b)` and `(Q, c)` be their based root data, realized on the tori by root
models (`TauCeti.SplitMaximalTorus.RootModel`). The root models are a hypothesis: that every split
maximal torus of a reductive group has one is not proved here. This file proves that the following
are equivalent:

1. some affine group over `k` has central isogenies to `G` and to `G'`;
2. the Lie algebras of `G` and `G'` are isomorphic;
3. `G` and `G'` have the same rank, and a bijection of the simple roots matches their Cartan
   matrices.

By the third condition these are equivalence relations. In the first condition the group can be
chosen to be reductive. Semisimple groups have as many simple roots as their rank, so those with
root models are classified up to central isogeny by their Cartan matrices alone, that is, by their
Dynkin diagrams. Every Cartan matrix of finite type with `n` nodes and every rank `n + s` occur
(`Matrix.IsFiniteCartan.exists_pinning_rootModel`), and the group is semisimple exactly when
`s = 0`.

The condition on the rank is necessary: a torus has no simple roots. Two groups which satisfy these
conditions need not be related by an isogeny in either direction. For example, `SO₁₂` and the
half-spin group in the same dimension are both quotients of `Spin₁₂` by subgroups of order two, and
they are not isomorphic.

As elsewhere in this directory, groups are given by their coordinate Hopf algebras, so that a
homomorphism `H ⟶ K` of Hopf algebras is a homomorphism of groups from `Spec K` to `Spec H`.

## Outline of the proof

The differential of an isogeny is an isomorphism of Lie algebras in characteristic zero. The Lie
algebra of `G` is split reductive, and it determines its rank and its Cartan matrix, because Cartan
subalgebras are conjugate over an algebraic closure
(`TauCeti.KacMoody.IsPinning.finrank_eq_and_exists_equiv_of_lieEquiv`). Conversely, if the ranks and
the Cartan matrices agree, then both root data have a morphism to the simply connected cover times a
torus of `(Q, c)` (`RootPairing.Base.exists_hom_simplyConnectedProdTorus_of_cartanMatrix_eq`). The
existence theorem realizes this root datum by a reductive group, and the isogeny theorem lifts the
two morphisms to central isogenies.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.tfae_exists_isCentralIsogeny`: the classification of
  reductive groups with root models.
* `TauCeti.SplitMaximalTorus.RootModel.exists_isCentralIsogeny_iff_of_semisimple`: the
  classification of semisimple groups with root models by their Cartan matrices.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.16 and Theorem 6.1.17.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §9.6 and §10.1.
-/

public section

open CategoryTheory Function Module

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {P : RootDatum ι X Y} {b : P.Base} {Q : RootDatum ι' X' Y'} {c : Q.Base}
  {k : Type u} [Field k] {H L : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.FiniteType k L] {r r' : ℕ} {T : SplitMaximalTorus k H r}
  {B : HopfIdeal k H} {B' : HopfIdeal k L} {T' : SplitMaximalTorus k L r'}

variable [CharZero k] (M : T.RootModel B b) (N : T'.RootModel B' c)
  (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
  (hL : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k L))
include M N hH hL

/-- **Split reductive groups with the same rank and the same Cartan matrix have a common central
cover**, over a field of characteristic zero, if their split maximal tori have root models. The
cover `Spec K` can be chosen to be reductive. -/
theorem exists_isCentralIsogeny_of_cartanMatrix_eq (hr : r = r') (σ : b.support ≃ c.support)
    (hσ : ∀ i j, c.cartanMatrix (σ i) (σ j) = b.cartanMatrix i j) :
    ∃ (K : _root_.CommHopfAlgCat.{u} k) (_ : Algebra.FiniteType k K) (φ : H ⟶ K) (ψ : L ⟶ K),
      reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k K) ∧
        CommHopfAlgCat.IsCentralIsogeny φ ∧ CommHopfAlgCat.IsCentralIsogeny ψ := by
  classical
  have := hH.smooth
  have := hL.smooth
  have := M.finite_index
  have := N.finite_index
  have := N.isReduced
  have : IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have : IsReflexive ℤ X' := .of_isPerfPair Q.toLinearMap
  have : Module.Finite ℤ X := .equiv M.characterEquiv.symm
  have : Module.Finite ℤ X' := .equiv N.characterEquiv.symm
  have : Module.Finite ℤ Y := .equiv P.flip.toPerfPair.symm
  have : Module.Finite ℤ Y' := .equiv Q.flip.toPerfPair.symm
  have hY : finrank ℤ Y = finrank ℤ Y' := by
    rw [← finrank_of_isPerfPair P.toLinearMap, ← finrank_of_isPerfPair Q.toLinearMap,
      M.finrank_eq, N.finrank_eq, hr]
  let := Fintype.ofFinite Q.Component
  obtain ⟨p, M₁, rfl, -⟩ := M.exists_pinning_torus_eq hH b
  obtain ⟨q, N₁, rfl, -⟩ := N.exists_pinning_torus_eq hL c
  obtain ⟨K, _, _, s, ⟨S⟩⟩ := c.simplyConnectedProdTorusBase.exists_pinning_rootModel k
  obtain ⟨f, hf, hw, hc⟩ :=
    b.exists_hom_simplyConnectedProdTorus_of_cartanMatrix_eq c hY σ hσ
  obtain ⟨φ, hφ, -⟩ := M₁.exists_isCentralIsogeny_of_rootPairingHom S f
    (fun i hi ↦ by simp [hf ⟨i, hi⟩]) hw hc
  obtain ⟨ψ, hψ, -⟩ := N₁.exists_isCentralIsogeny_of_rootPairingHom S c.simplyConnectedProdTorusHom
    (by simp) c.simplyConnectedProdTorusHom_weightMap_injective
    c.simplyConnectedProdTorusHom_coweightMap_injective
  exact ⟨K, inferInstance, φ, ψ, s.reductive.reductiveCommHopfAlgProperty, hφ, hψ⟩

/-- **The Lie algebra determines the rank and the Cartan matrix** of a split reductive group over a
field of characteristic zero whose split maximal torus has a root model. The isomorphism of Lie
algebras need not match the tori. -/
theorem rank_eq_and_exists_equiv_of_lieEquiv
    (θ : Module.Dual k (Bialgebra.CotangentSpace k H) ≃ₗ⁅k⁆
      Module.Dual k (Bialgebra.CotangentSpace k L)) :
    r = r' ∧ ∃ σ : b.support ≃ c.support,
      ∀ i j, c.cartanMatrix (σ i) (σ j) = b.cartanMatrix i j := by
  have := hH.smooth
  have := hL.smooth
  have : IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have : IsReflexive ℤ X' := .of_isPerfPair Q.toLinearMap
  have : Module.Finite ℤ X := .equiv M.characterEquiv.symm
  have : Module.Finite ℤ X' := .equiv N.characterEquiv.symm
  obtain ⟨p, M₁, rfl, -⟩ := M.exists_pinning_torus_eq hH b
  obtain ⟨q, N₁, rfl, -⟩ := N.exists_pinning_torus_eq hL c
  obtain ⟨F, hF⟩ := M₁.exists_isPinning
  obtain ⟨F', hF'⟩ := N₁.exists_isPinning
  obtain ⟨h, σ, hσ⟩ := hF.finrank_eq_and_exists_equiv_of_lieEquiv hF' (by simp) (by simp) θ
  rw [finrank_linearMap_self, finrank_linearMap_self, M.finrank_eq, N.finrank_eq] at h
  exact ⟨h, σ, fun i j ↦ by simpa using hσ j i⟩

/-- **The classification of split reductive groups up to central isogeny**, over a field of
characteristic zero. For two reductive groups with split maximal tori which have root models, it is
equivalent that the groups have a common central cover, that their Lie algebras are isomorphic, and
that they have the same rank and, up to a bijection of the simple roots, the same Cartan matrix. -/
theorem tfae_exists_isCentralIsogeny : List.TFAE [
    ∃ (K : _root_.CommHopfAlgCat.{u} k) (φ : H ⟶ K) (ψ : L ⟶ K),
      CommHopfAlgCat.IsCentralIsogeny φ ∧ CommHopfAlgCat.IsCentralIsogeny ψ,
    Nonempty (Module.Dual k (Bialgebra.CotangentSpace k H) ≃ₗ⁅k⁆
      Module.Dual k (Bialgebra.CotangentSpace k L)),
    r = r' ∧ ∃ σ : b.support ≃ c.support,
      ∀ i j, c.cartanMatrix (σ i) (σ j) = b.cartanMatrix i j] := by
  tfae_have 1 → 2 := fun ⟨_, _, _, hφ, hψ⟩ ↦
    ⟨hφ.isIsogeny.cotangentDualLieEquivOfCharZero.symm.trans
      hψ.isIsogeny.cotangentDualLieEquivOfCharZero⟩
  tfae_have 2 → 3 := fun ⟨θ⟩ ↦ M.rank_eq_and_exists_equiv_of_lieEquiv N hH hL θ
  tfae_have 3 → 1 := fun ⟨hr, σ, hσ⟩ ↦
    have ⟨K, _, φ, ψ, _, hφ, hψ⟩ :=
      M.exists_isCentralIsogeny_of_cartanMatrix_eq N hH hL hr σ hσ
    ⟨K, φ, ψ, hφ, hψ⟩
  tfae_finish

omit hH hL in
/-- **Split semisimple groups are classified up to central isogeny by their Dynkin diagrams**, over
a field of characteristic zero: two semisimple groups with split maximal tori which have root models
have a common central cover exactly when a bijection of the simple roots matches their Cartan
matrices. -/
theorem exists_isCentralIsogeny_iff_of_semisimple
    (hH : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hL : semisimpleCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k L)) :
    (∃ (K : _root_.CommHopfAlgCat.{u} k) (φ : H ⟶ K) (ψ : L ⟶ K),
      CommHopfAlgCat.IsCentralIsogeny φ ∧ CommHopfAlgCat.IsCentralIsogeny ψ) ↔
        ∃ σ : b.support ≃ c.support,
          ∀ i j, c.cartanMatrix (σ i) (σ j) = b.cartanMatrix i j := by
  refine ((M.tfae_exists_isCentralIsogeny N hH.reductive hL.reductive).out 1 3).trans
    (and_iff_right_of_imp fun ⟨σ, _⟩ ↦ ?_)
  rw [← (M.semisimple_iff_card_support_eq hH.reductive).1 hH,
    ← (N.semisimple_iff_card_support_eq hL.reductive).1 hL]
  simpa using Fintype.card_congr σ

end TauCeti.SplitMaximalTorus.RootModel
