/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem

/-!
# The standard Tits system of `GL₂(𝔽₂)`: examples

The standard Tits system `TauCeti.glTitsSystem` of `GLₙ₊₁(k)` takes for `N` the monomial
subgroup, the group of rational points of the scheme-theoretic normalizer of the diagonal torus,
and not the normalizer of the group `T(k)` of diagonal matrices. The two differ in `GL₂(𝔽₂)`:
there `T(𝔽₂)` is trivial, so its normalizer is the whole group, in which the upper-triangular
subgroup `B` is not normal, and `B` with that normalizer is not a Tits system.

The examples check, for the standard Tits system of `GL₂(𝔽₂)`:

* the subgroup `N` consists of the two permutation matrices, and it is not the normalizer of
  `T(𝔽₂)`;
* the intersection `B ∩ N` is trivial, and the Weyl group `N / (B ∩ N)` has order `2`.
-/

public section

open TauCeti Matrix

namespace TauCeti.Examples.GLTitsSystem

/-- Over `𝔽₂`, the subgroup `N` of the standard Tits system of `GL₂` is the group of permutation
matrices. -/
example : (glTitsSystem (ZMod 2) 1).subgroupN = (permutationGL (k := ZMod 2)).range := by
  ext g
  rw [glTitsSystem_subgroupN, mem_monomialGL_iff, MonoidHom.mem_range]
  constructor
  · rintro ⟨d, σ, rfl⟩
    exact ⟨σ, by rw [Subsingleton.elim d 1, map_one, one_mul]⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨1, σ, by rw [map_one, one_mul]⟩

/-- Over `𝔽₂`, the subgroup `N` of the standard Tits system of `GL₂` has two elements. -/
example : Nat.card (glTitsSystem (ZMod 2) 1).subgroupN = 2 := by
  rw [glTitsSystem_subgroupN, natCard_monomialGL, Nat.card_zmod]
  rfl

/-- Over `𝔽₂`, the subgroup `N` of the standard Tits system of `GL₂` is not the normalizer of the
group of diagonal matrices: that group is trivial, so its normalizer is all of `GL₂(𝔽₂)`. -/
example : (glTitsSystem (ZMod 2) 1).subgroupN ≠
    Subgroup.normalizer (diagonalTorus (ZMod 2) 2 : Set (GL (Fin 2) (ZMod 2))) := by
  rw [glTitsSystem_subgroupN, diagonalTorus_eq_bot,
    Subgroup.normalizer_eq_top_iff.2 Subgroup.normal_bot]
  exact monomialGL_ne_top le_rfl

/-- Over `𝔽₂`, the intersection `B ∩ N` of the standard Tits system of `GL₂` is trivial. -/
example : (glTitsSystem (ZMod 2) 1).subgroupB ⊓ (glTitsSystem (ZMod 2) 1).subgroupN = ⊥ := by
  rw [glTitsSystem_subgroupB_inf_subgroupN, diagonalTorus_eq_bot]

/-- Over `𝔽₂`, the Weyl group of the standard Tits system of `GL₂` has order `2`. -/
example : Nat.card (glTitsSystem (ZMod 2) 1).WeylGroup = 2 := by
  rw [Nat.card_congr (glTitsSystemWeylGroupMulEquivPerm (ZMod 2) 1).toEquiv, Nat.card_perm,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

end TauCeti.Examples.GLTitsSystem
