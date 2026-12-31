/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Stabilizers of finite-dimensional subspaces

Let a group `α` act on a vector space `V` over a division ring `K` by `K`-linear maps. Under
Mathlib's pointwise action of `α` on `Submodule K V`, the stabilizer of a subspace `S` consists of
the `g` with `g • S = S`. When `S` is finite-dimensional, the inclusion `g • S ≤ S` already forces
equality, since `g` acts by a linear automorphism and so `g • S` has the same dimension as `S`.
Thus `g` stabilizes `S` exactly when it maps every vector of `S` into `S`.

This is the criterion that makes the normalizer `{g | g S g⁻¹ ⊆ S}` of a finite-dimensional
subspace `S` of an algebra a subgroup of its units, through the conjugation action
`ConjAct Aˣ`; an infinite-dimensional subspace can be mapped strictly into itself, as the shift
`eᵢ ↦ eᵢ₊₁` maps the span of `{eᵢ : i ≥ 0}` in a space with basis `(eᵢ)_{i ∈ ℤ}`.

## Main results

* `LinearEquiv.map_eq_self_of_map_le`: a linear automorphism mapping a finite-dimensional subspace
  into itself maps it onto itself.
* `Submodule.pointwise_smul_eq_of_le`: if `g • S ≤ S` for finite-dimensional `S`, then
  `g • S = S`.
* `Submodule.mem_stabilizer_iff_pointwise_smul_le`,
  `Submodule.mem_stabilizer_iff_forall_smul_mem`: `g` stabilizes a finite-dimensional `S` exactly
  when `g • S ≤ S`, that is, when `g • x ∈ S` for every `x ∈ S`.
-/

public section

open Pointwise

namespace Submodule

variable {α K V : Type*} [Group α] [DivisionRing K] [AddCommGroup V] [Module K V]
  [DistribMulAction α V] [SMulCommClass α K V] {S : Submodule K V} {g : α}

/-- A linear automorphism mapping a finite-dimensional subspace into itself maps it onto itself: the
image has the same dimension. -/
theorem _root_.LinearEquiv.map_eq_self_of_map_le (e : V ≃ₗ[K] V) [FiniteDimensional K S]
    (h : S.map (e : V →ₗ[K] V) ≤ S) : S.map (e : V →ₗ[K] V) = S :=
  eq_of_le_of_finrank_eq h (e.finrank_map_eq S)

/-- A group element mapping a finite-dimensional subspace into itself maps it onto itself. -/
theorem pointwise_smul_eq_of_le [FiniteDimensional K S] (h : g • S ≤ S) : g • S = S := by
  have he : (DistribMulAction.toLinearEquiv K V g : V →ₗ[K] V) = DistribSMul.toLinearMap K V g :=
    LinearMap.ext fun x ↦ by
      rw [LinearEquiv.coe_toLinearMap, DistribMulAction.toLinearEquiv_apply,
        DistribSMul.toLinearMap_apply]
  rw [pointwise_smul_def, ← he] at h ⊢
  exact (DistribMulAction.toLinearEquiv K V g).map_eq_self_of_map_le h

/-- A group element stabilizes a finite-dimensional subspace exactly when it maps the subspace
into itself. -/
theorem mem_stabilizer_iff_pointwise_smul_le [FiniteDimensional K S] :
    g ∈ MulAction.stabilizer α S ↔ g • S ≤ S := by
  rw [MulAction.mem_stabilizer_iff]
  exact ⟨le_of_eq, pointwise_smul_eq_of_le⟩

/-- A group element stabilizes a finite-dimensional subspace exactly when it maps every vector of
the subspace into the subspace. -/
theorem mem_stabilizer_iff_forall_smul_mem [FiniteDimensional K S] :
    g ∈ MulAction.stabilizer α S ↔ ∀ x ∈ S, g • x ∈ S := by
  rw [mem_stabilizer_iff_pointwise_smul_le, ← SetLike.coe_subset_coe, coe_pointwise_smul,
    Set.smul_set_subset_iff]
  simp only [SetLike.mem_coe]

end Submodule
