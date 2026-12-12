/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Retract

/-!
# Fixed points of path-connected group actions on spaces of nonzero Euler characteristic

Let a path-connected topological group `G` act continuously on a compact Euclidean neighbourhood
retract `X` of finite CW type, such as a compact boundaryless smooth manifold. A path from `1` to
`g` in `G` gives a homotopy `(t, x) ↦ γ(t) • x` from the identity of `X` to the translation
`x ↦ g • x`. So the translation has the Lefschetz number of the identity, the Euler characteristic
`χ(X)`, and when `χ(X) ≠ 0` the Lefschetz fixed point theorem gives it a fixed point
(`TauCeti.exists_smul_eq_self_of_eulerChar_ne_zero`).

For a homogeneous space `X = G ⧸ K` a fixed point of `g` is a coset `a K` with `g a K = a K`, that
is `a⁻¹ g a ∈ K`. Hence if `G ⧸ K` has nonzero Euler characteristic, every element of `G` is
conjugate into `K` (`Subgroup.exists_inv_mul_mul_mem_of_eulerChar_ne_zero`). For a maximal torus
`T` of a compact connected Lie group, `χ(G ⧸ T)` is positive, and this is the topological proof
that the conjugates of `T` cover `G`.

## Main results

* `TauCeti.exists_smul_eq_self_of_eulerChar_ne_zero`: every element of a path-connected group
  acting on a compact Euclidean neighbourhood retract of finite CW type and nonzero Euler
  characteristic has a fixed point.
* `Subgroup.exists_inv_mul_mul_mem_of_eulerChar_ne_zero`: if `G ⧸ K` is such a space, every
  element of `G` is conjugate into `K`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press 2002, Section 2.C (the Lefschetz
  fixed point theorem).
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter IV, § 1 (conjugacy of maximal tori via the Lefschetz fixed point theorem).
-/

public section

noncomputable section

open TauCeti

universe u

namespace TauCeti

variable {G : Type*} [TopologicalSpace G] [Group G] [PathConnectedSpace G]
  {X : Type u} [TopologicalSpace X] [CompactSpace X] [IsEuclideanNeighborhoodRetract X]
  [FiniteCWType X] [MulAction G X] [ContinuousSMul G X]

/-- **Fixed points of connected group actions.** Let a path-connected topological group `G` act
continuously on a compact Euclidean neighbourhood retract `X` of finite CW type, such as a compact
boundaryless smooth manifold. If the Euler characteristic of `X` is nonzero, every element of `G`
has a fixed point in `X`. -/
theorem exists_smul_eq_self_of_eulerChar_ne_zero (hχ : eulerChar X ≠ 0) (g : G) :
    ∃ x : X, g • x = x := by
  -- A path from `1` to `g` deforms the identity of `X` into the translation by `g`.
  let γ := PathConnectedSpace.somePath (1 : G) g
  have h : (ContinuousMap.id X).Homotopic ⟨(g • ·), continuous_const_smul g⟩ :=
    ⟨{ toFun := fun p ↦ γ p.1 • p.2
       continuous_toFun := (γ.continuous.comp continuous_fst).smul continuous_snd
       map_zero_left := fun x ↦ by simp
       map_one_left := fun x ↦ by simp }⟩
  exact ContinuousMap.exists_apply_eq_of_homotopic_id_of_isEuclideanNeighborhoodRetract h.symm hχ

end TauCeti

namespace Subgroup

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [PathConnectedSpace G]

/-- **Conjugacy into a subgroup of nonzero Euler characteristic.** Let `K` be a subgroup of a
path-connected topological group `G` whose coset space `G ⧸ K` is a compact Euclidean neighbourhood
retract of finite CW type, as it is when `G` is a compact Lie group and `K` is closed. If
`χ(G ⧸ K) ≠ 0`, every element of `G` is conjugate into `K`. -/
theorem exists_inv_mul_mul_mem_of_eulerChar_ne_zero (K : Subgroup G) [CompactSpace (G ⧸ K)]
    [IsEuclideanNeighborhoodRetract (G ⧸ K)] [FiniteCWType (G ⧸ K)] (hχ : eulerChar (G ⧸ K) ≠ 0)
    (g : G) : ∃ a : G, a⁻¹ * g * a ∈ K := by
  -- A fixed coset `a K` of the translation by `g` is one with `a⁻¹ g a ∈ K`.
  obtain ⟨x, hx⟩ := exists_smul_eq_self_of_eulerChar_ne_zero hχ g
  induction x using QuotientGroup.induction_on with | H a => ?_
  refine ⟨a, ?_⟩
  rw [MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq] at hx
  rwa [mul_assoc]

end Subgroup
