/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.CellChainSystem
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Pairing.Augmentation

/-!
# Cell chains evaluated along maps that only see the last cell

A cell chain system (`TauCeti.CellChainSystem`) consists of chains `σ x` of cells `U x` with
`∂ σ x = Σ_y κ_* (s x y × σ y)`, where `κ x y : M x y × U y → U x` are the faces of the cells and
`s x y` are the chains of a twisting chain system on the spaces `M x y`. Let `e x : U x → Z` be maps
which on each face only depend on the point of the smaller cell, `e x (κ x y (u, v)) = e y v`. For
the compactified unstable manifolds of a Morse function, whose faces are the products of the spaces
of broken trajectories with the smaller unstable manifolds, the end point maps to the manifold have
this property.

The part of `s x y` of positive dimension then contributes degenerate cubes, and
`∂ e_* (σ x) = Σ_y ε(s x y) e_* (σ y)` with scalar coefficients, the augmentations of the parts of
dimension zero. So the chains `e_* (σ x)` span a quotient of the complex of free modules on the
cells with the differential `x ↦ Σ_y ε(s x y) y`, as in the cellular chain complex.

## Main results

* `TauCeti.CellChainSystem.cubicalChainModuleDifferential_evaluatedChain`: the boundary of the cell
  chains evaluated along such maps.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, §2.
-/

public section

namespace TauCeti

variable {P : Type*} [Fintype P] {ind : P → ℤ} {M : P → P → Type*}
  [∀ x y, TopologicalSpace (M x y)] {ι : ∀ x y z, C(M x y × M y z, M x z)} {U : P → Type*}
  [∀ x, TopologicalSpace (U x)] {κ : ∀ x y, C(M x y × U y, U x)} {R : Type*} [CommRing R]
  {S : TwistingChainSystem ind ι R} {Z K : Type*} [TopologicalSpace Z] {e : ∀ x, C(U x, Z)}

/-- **The boundary of a cell chain pushed forward along evaluations that only see the last cell.**
Let `C` be a cell chain system over `S`, and let the evaluations `e x : U x → Z` of the cells
satisfy `e x (κ x y (u, v)) = e y v`, such as the end point of a broken half-trajectory. Then
`∂ e_* (σ x) = Σ_y ε(s x y) e_* (σ y)`, where `ε(s x y)` is the augmentation of the part of
dimension zero of the chain `s x y` of `S`. The faces `M x y × U y` with `M x y` of positive
dimension go to degenerate chains. -/
theorem CellChainSystem.cubicalChainModuleDifferential_evaluatedChain (C : CellChainSystem κ S)
    (he : ∀ x y (u : M x y) (v : U y), e x (κ x y (u, v)) = e y v) (x : P) :
    cubicalChainModuleDifferential Z K R (C.evaluatedChain e K x) =
      ∑ y, NormalizedCubicalChain.augment (M x y) R (S.chain x y 0) •
        C.evaluatedChain e K y := by
  refine (cubicalChainModuleEquiv Z K R).injective ?_
  rw [cubicalChainModuleEquiv_differential, cubicalChainModuleEquiv_evaluatedChain,
    TauCeti.cubicalChainDifferential_cubicalChainSumMap, C.differential_chain,
    cubicalChainSumMap_cellChainSum (G := Unit) (q := fun _ _ ↦ .const _ ())
      (a := ContinuousMap.snd) (he x), map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [cubicalChainSumPairing_apply, ← ContinuousMap.id_comp ContinuousMap.snd,
    cubicalChainPairing_comp_snd, cubicalChainModuleLinearMap_id, LinearMap.id_apply,
    cubicalChainModuleAugmentation_symm_cubicalChainModuleEquiv_eq_augment, map_smul, map_smul,
    LinearEquiv.apply_symm_apply, cubicalChainModuleEquiv_evaluatedChain, cubicalChainSumMap_apply,
    ← LinearMap.comp_apply, NormalizedCubicalChain.augment_map]

end TauCeti
