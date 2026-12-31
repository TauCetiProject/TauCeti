/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LeviProjection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Compactness of the partial flag varieties of `GL m` over a nonarchimedean local field

Let `F` be a nonarchimedean local field and `P` a standard parabolic subgroup of `GL m F`: the block
upper triangular subgroup of a ranking `b` of the index type `m`. The Iwasawa decomposition says
that every element of `GL m F` is the product of an element of the compact group `GL m 𝒪[F]` and an
element of `P`. Hence the quotient `GL m F ⧸ P` is compact. This is the hypothesis under which
parabolic induction from `P` is exact.

The Levi projection of `P` maps `P ∩ GL m 𝒪[F]` to `GL m 𝒪[F]`.

## Main results

* `TauCeti.exists_mem_integralGL_mul_mem_blockTriangularGroup`: the Iwasawa decomposition.
* `TauCeti.leviProjection_mem_integralGL_integer`: the Levi projection preserves integrality.
* `TauCeti.compactSpace_quotient_blockTriangularGroup`: `GL m F ⧸ P` is compact.
* `TauCeti.compactSpace_quotient_glTitsSystem_subgroupB`: the full flag variety, described by the
  standard Tits system of `GLₙ₊₁(F)`, is compact.
-/

public section

open HeckeRing.GLn Matrix ValuativeRel

namespace TauCeti

/-- **The Iwasawa decomposition** for a standard parabolic subgroup of `GL m F`: every `g` is
`k * p` with `k ∈ GL m 𝒪[F]` and `p` block upper triangular. -/
theorem exists_mem_integralGL_mul_mem_blockTriangularGroup {F : Type*} [Field F] [ValuativeRel F]
    {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] (b : m → α) (g : GL m F) :
    ∃ k ∈ integralGL 𝒪[F] F m, ∃ p ∈ blockTriangularGroup F b, g = k * p := by
  -- Row reduction over the valuation subring makes `W * g` block triangular.
  obtain ⟨W, hW⟩ := (valuation F).valuationSubring.isValuationPair_toSubring
    |>.exists_blockTriangular_mul b g.val
  let k : GL m F := GeneralLinearGroup.map (valuation F).valuationSubring.toSubring.subtype W
  have hk : k ∈ integralGL 𝒪[F] F m := by
    rw [(valuation F).integralGL_integer_eq]
    exact ⟨W, rfl⟩
  exact ⟨k⁻¹, inv_mem hk, k * g, mem_blockTriangularGroup_iff.2 hW, (inv_mul_cancel_left k g).symm⟩

/-- **The Levi projection preserves integrality**: over the ring of integers `𝒪` of a valuation, the
block diagonal part of a block upper triangular matrix in `GL m 𝒪` is in `GL m 𝒪`. -/
theorem leviProjection_mem_integralGL_integer {F Γ₀ m α : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} [Fintype m] [DecidableEq m]
    [LinearOrder α] {b : m → α} {p : blockTriangularGroup F b}
    (hp : (p : GL m F) ∈ integralGL v.integer F m) :
    (leviProjection b F p : GL m F) ∈ integralGL v.integer F m := by
  rw [mem_integralGL_integer_iff] at hp ⊢
  have h (q : blockTriangularGroup F b) (hq : ∀ i j, (q : GL m F).val i j ∈ v.integer) (i j : m) :
      (leviProjection b F q : GL m F).val i j ∈ v.integer := by
    rw [coe_leviProjection, blockDiagonalPart_apply]
    split_ifs
    exacts [hq i j, zero_mem _]
  exact ⟨h p hp.1, by simpa using h p⁻¹ (by simpa using hp.2)⟩

/-- **The partial flag varieties of `GL m F` are compact** for a nonarchimedean local field `F`:
the quotient by a standard parabolic subgroup is compact. -/
instance compactSpace_quotient_blockTriangularGroup {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α]
    (b : m → α) : CompactSpace (GL m F ⧸ blockTriangularGroup F b) := by
  refine QuotientGroup.compactSpace_of_isCompact_mul_eq_univ
    (isCompact_iff_compactSpace.2 (compactSpace_integralGL_integer F m)) ?_
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨k, hk, p, hp, rfl⟩ := exists_mem_integralGL_mul_mem_blockTriangularGroup b g
  exact Set.mul_mem_mul hk hp

/-- The full flag variety `GLₙ₊₁(F) ⧸ B`, in its description by the Tits system, is compact. -/
instance compactSpace_quotient_glTitsSystem_subgroupB {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    CompactSpace (GL (Fin (n + 1)) F ⧸ (glTitsSystem F n).subgroupB) := by
  rw [glTitsSystem_subgroupB, ← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono
    strictMono_id]
  infer_instance

end TauCeti
