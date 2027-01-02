/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing

/-!
# The Cartan decomposition of a standard Levi subgroup of `GL`

Let `R` be a discrete valuation ring with fraction field `K`, and let `π ∈ Kˣ` be the image of a
uniformizer. Let `b : m → α` label the indices of a square matrix; the block diagonal matrices for
the partition of `m` into the fibres of `b` form the Levi subgroup `M = TauCeti.leviSubgroup b K` of
`GL m K`. Every element of `M` is a product `k · diag(π ^ a i) · k'`, where `k` and `k'` are block
diagonal with entries in `R` and `a` is antitone on each block. This is the Cartan decomposition of
`GL_n(K)` in each block (`TauCeti.exists_antitone_eq_map_mul_diagGL_zpow_mul_map`).

## Main results

* `TauCeti.exists_eq_map_mul_diagGL_zpow_mul_map_of_mem_leviSubgroup`: existence in the Cartan
  decomposition of a standard Levi subgroup.

## References

* I. G. Macdonald, *Spherical Functions on a Group of p-adic Type*, Ramanujan Institute (1971),
  Chapter II, §2.6.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} {π : Kˣ}

/-- **The Cartan decomposition of a standard Levi subgroup.** Let `R` be a discrete valuation ring
with fraction field `K` and `π` the image in `Kˣ` of a uniformizer. An element of `GL m K` that is
block diagonal for the labels `b` is `k · diag(π ^ a i) · k'` for matrices `k`, `k'` in `GL m R`
that are block diagonal for `b`, and exponents `a` that are antitone on each block. -/
theorem exists_eq_map_mul_diagGL_zpow_mul_map_of_mem_leviSubgroup {m α : Type*} [Fintype m]
    [LinearOrder m] [DecidableEq m] {b : m → α} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {g : GL m K} (hg : g ∈ leviSubgroup b K) :
    ∃ a : m → ℤ, (∀ i j, b i = b j → i ≤ j → a j ≤ a i) ∧
      ∃ k ∈ leviSubgroup b R, ∃ k' ∈ leviSubgroup b R,
        g = GeneralLinearGroup.map (algebraMap R K) k *
          GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) *
            GeneralLinearGroup.map (algebraMap R K) k' := by
  classical
  obtain ⟨x, hx⟩ := (leviSubgroupMulEquiv K b).symm.surjective ⟨g, hg⟩
  obtain rfl : ((leviSubgroupMulEquiv K b).symm x : GL m K) = g := congrArg Subtype.val hx
  choose a ha k k' h using fun c ↦ exists_antitone_eq_map_mul_diagGL_zpow_mul_map hϖ hπ (x c)
  have hcast (i : m) (c : α) (hi : b i = c) : a (b i) ⟨i, rfl⟩ = a c ⟨i, hi⟩ := by
    subst hi; rfl
  refine ⟨fun i ↦ a (b i) ⟨i, rfl⟩, fun i j hij h ↦ (hcast j (b i) hij.symm).trans_le (ha (b i) h),
    _, ((leviSubgroupMulEquiv R b).symm k).property,
    _, ((leviSubgroupMulEquiv R b).symm k').property, ?_⟩
  rw [← coe_leviSubgroupMulEquiv_symm_diagonal (b := b), RingHom.map_leviSubgroupMulEquiv_symm,
    RingHom.map_leviSubgroupMulEquiv_symm, ← Subgroup.coe_mul, ← Subgroup.coe_mul, ← map_mul,
    ← map_mul]
  refine congrArg (fun y ↦ ((leviSubgroupMulEquiv K b).symm y : GL m K)) <| funext fun c ↦ ?_
  simp only [Pi.mul_apply, h c, fun i : {i // b i = c} ↦ hcast i c i.property]

end TauCeti
