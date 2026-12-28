/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Excision
public import TauCeti.AlgebraicTopology.Singular.Triple
import TauCeti.Algebra.Homology.ComplexShape.Basic

/-!
# The connecting morphism of a triple on representing cubical chains

Let `(X, A, B)` be a triple of spaces. If a normalized cubical chain `e` of `X` represents a class
`γ ∈ Hₙ₊₁(X, A)`, and its boundary is the image of a chain `w` of `A` which represents
`β ∈ Hₙ(A, B)`, then the connecting morphism `Hₙ₊₁(X, A) ⟶ Hₙ(A, B)` of the triple sends `γ` to `β`
(`TauCeti.TopTriple.singularHomologyδ_eq_of_isCubicalRepresentative`). Only the boundary of `e` in
`X` is computed: chains of `B` in it do not matter, since `w` represents a class relative to `B`.

This is the version for triples of `TopPair.IsCubicalRepresentative.cubicalHomologyδ_eq`.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.TopTriple

open TopPair

variable {k : Type u} [Ring k] (T : TopTriple.{u})

/-- **The connecting morphism of a triple on a representative.** If a chain `e` of `X` represents a
class `γ` of `Hₙ₊₁(X, A)` and its boundary is the image of a chain `w` of `A` representing a class
`β` of `Hₙ(A, B)`, then the connecting morphism of the triple `(X, A, B)` sends `γ` to `β`. -/
theorem singularHomologyδ_eq_of_isCubicalRepresentative {n : ℕ}
    {e : NormalizedCubicalChain T.fst k (n + 1)}
    {γ : ((outerPair.obj T).singularHomology (ModuleCat.of k k) (n + 1) : ModuleCat.{u} k)}
    (he : (outerPair.obj T).IsCubicalRepresentative k e
      ((TopPair.singularCubicalHomologyIso k (outerPair.obj T) (n + 1)).hom γ))
    {w : NormalizedCubicalChain T.snd k n}
    {β : ((innerPair.obj T).singularHomology (ModuleCat.of k k) n : ModuleCat.{u} k)}
    (hw : (innerPair.obj T).IsCubicalRepresentative k w
      ((TopPair.singularCubicalHomologyIso k (innerPair.obj T) n).hom β))
    (h : NormalizedCubicalChain.map k T.outerMap.hom n w =
      NormalizedCubicalChain.boundary T.fst k n e) :
    T.singularHomologyδ (ModuleCat.of k k) (n + 1) n rfl γ = β := by
  let K := (normalizedCubicalChainComplex k).obj T.snd
  -- The chain `w` is a cycle, since its image in `X` is a boundary.
  have hd : K.d n (n - 1) w = 0 := by
    cases n with
    | zero => rw [K.shape _ _ (by simp)]; rfl
    | succ m =>
      refine (normalizedCubicalChainComplex_obj_d_apply T.snd m w).trans
        (NormalizedCubicalChain.map_injective k _ T.isEmbedding_outerMap.injective m ?_)
      refine (NormalizedCubicalChain.map_boundary_apply k _ w).trans
        (((congrArg _ h).trans ?_).trans (map_zero _).symm)
      exact LinearMap.congr_fun (NormalizedCubicalChain.boundary_boundary k m) e
  let z : K.cycles n := K.moduleCatCyclesMk w (n - 1) (ChainComplex.next_nat n) hd
  have hz : (K.iCycles n).hom z = w :=
    K.iCycles_moduleCatCyclesMk n w _ _ hd
  -- The connecting morphism of the pair `(X, A)` sends `γ` to the class of this cycle, whose image
  -- in the homology of `(A, B)` is the class represented by `w`.
  have hδ := IsCubicalRepresentative.cubicalHomologyδ_eq he z (by rw [hz]; exact h)
  have hπ := homologyMap_homologyπ_eq_of_isCubicalRepresentative k (innerPair.obj T) z hw
    (by rw [hz]; exact (sub_self w).symm ▸ zero_mem _)
  have hδ' := ConcreteCategory.congr_hom
    ((outerPair.obj T).singularCubicalHomologyIso_inv_singularHomologyδ k (n + 1) n)
    ((TopPair.singularCubicalHomologyIso k (outerPair.obj T) (n + 1)).hom γ)
  have hπ' := ConcreteCategory.congr_hom
    (homologyMap_π_comp_singularCubicalHomologyIso_inv k (innerPair.obj T) n)
    ((K.homologyπ n).hom z)
  simp only [ConcreteCategory.comp_apply, Iso.hom_inv_id_apply] at hδ' hπ'
  -- The composites pass through the homology of `A`, which is that of the subspace of the outer
  -- pair and of the ambient space of the inner pair, equal by definition, so they are chained as
  -- terms.
  refine (ConcreteCategory.congr_hom
    (T.singularHomologyδ_eq_comp_singularHomologyπ (ModuleCat.of k k) (n + 1) n rfl) γ).trans ?_
  refine (congrArg ((innerPair.obj T).singularHomologyπ (ModuleCat.of k k) n).hom
    (hδ'.trans (congrArg (singularCubicalHomologyIso k T.snd n).inv.hom hδ))).trans
      (hπ'.symm.trans ?_)
  exact (congrArg (TopPair.singularCubicalHomologyIso k (innerPair.obj T) n).inv.hom hπ).trans
    (Iso.hom_inv_id_apply _ β)

end TauCeti.TopTriple
