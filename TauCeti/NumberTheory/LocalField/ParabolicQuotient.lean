/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.Topology.Algebra.Group.Quotient.SubgroupOf
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

/-!
# Compactness of the partial flag varieties of `GL m` over a nonarchimedean local field

Let `F` be a nonarchimedean local field and `P` a standard parabolic subgroup of `GL m F`: the block
upper triangular subgroup of a ranking `b` of the index type `m`. The Iwasawa decomposition says
that every element of `GL m F` is the product of an element of the compact group `GL m 𝒪[F]` and an
element of `P`. Hence the quotient `GL m F ⧸ P` is compact. This is the hypothesis under which
parabolic induction from `P` is exact.

## Main results

* `TauCeti.exists_mem_blockTriangularGroup_mul_mem_integralGL`: the Iwasawa decomposition with the
  parabolic subgroup on the left.
* `TauCeti.exists_mem_upperTriangularGroup_mul_mem_integralGL`: the case of the upper triangular
  Borel subgroup.
* `TauCeti.exists_mem_integralGL_mk_eq`: `GL m 𝒪[F]` is transitive on `GL m F ⧸ P`.
* `TauCeti.compactSpace_quotient_blockTriangularGroup`: `GL m F ⧸ P` is compact.
* `TauCeti.compactSpace_quotient_blockTriangularGroup_subgroupOf`: `P ⧸ P'` is compact for standard
  parabolic subgroups `P' ≤ P`.
* `TauCeti.compactSpace_quotient_glTitsSystem_subgroupB`: the full flag variety, described by the
  standard Tits system of `GLₙ₊₁(F)`, is compact.
-/

public section

open HeckeRing.GLn Matrix ValuativeRel

namespace TauCeti

/-- **The Iwasawa decomposition**, with the parabolic subgroup on the left: every `g` in `GL m F` is
`p * k` with `p` block upper triangular and `k ∈ GL m 𝒪[F]`. -/
theorem exists_mem_blockTriangularGroup_mul_mem_integralGL {F : Type*} [Field F] [ValuativeRel F]
    {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] (b : m → α) (g : GL m F) :
    ∃ p ∈ blockTriangularGroup F b, ∃ k ∈ integralGL 𝒪[F] F m, g = p * k := by
  obtain ⟨k, hk, p, hp, h⟩ := exists_mem_integralGL_mul_mem_blockTriangularGroup 𝒪[F] b g⁻¹
  exact ⟨p⁻¹, inv_mem hp, k⁻¹, inv_mem hk, by
    rw [← _root_.mul_inv_rev, ← h, inv_inv]⟩

/-- **The Iwasawa decomposition** for the upper triangular Borel subgroup: every `g` in `GL m F` is
`p * k` with `p` upper triangular and `k ∈ GL m 𝒪[F]`. -/
theorem exists_mem_upperTriangularGroup_mul_mem_integralGL {F : Type*} [Field F] [ValuativeRel F]
    {m : Type*} [Fintype m] [LinearOrder m] (g : GL m F) :
    ∃ p ∈ upperTriangularGroup m F, ∃ k ∈ integralGL 𝒪[F] F m, g = p * k := by
  rw [← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id]
  exact exists_mem_blockTriangularGroup_mul_mem_integralGL id g

/-- The group `GL m 𝒪[F]` is transitive on the partial flag variety `GL m F ⧸ P`. -/
theorem exists_mem_integralGL_mk_eq {F : Type*} [Field F] [ValuativeRel F] {m α : Type*}
    [Fintype m] [DecidableEq m] [LinearOrder α] (b : m → α)
    (x : GL m F ⧸ blockTriangularGroup F b) :
    ∃ k ∈ integralGL 𝒪[F] F m, (k : GL m F ⧸ blockTriangularGroup F b) = x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨k, hk, p, hp, rfl⟩ := exists_mem_integralGL_mul_mem_blockTriangularGroup 𝒪[F] b g
    exact ⟨k, hk, (QuotientGroup.mk_mul_of_mem k hp).symm⟩

/-- **The partial flag varieties of `GL m F` are compact** for a nonarchimedean local field `F`:
the quotient by a standard parabolic subgroup is compact. -/
instance compactSpace_quotient_blockTriangularGroup {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α]
    (b : m → α) : CompactSpace (GL m F ⧸ blockTriangularGroup F b) := by
  refine QuotientGroup.compactSpace_of_isCompact_mul_eq_univ
    (isCompact_iff_compactSpace.2 (compactSpace_integralGL_integer F m)) ?_
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨k, hk, p, hp, rfl⟩ := exists_mem_integralGL_mul_mem_blockTriangularGroup 𝒪[F] b g
  exact Set.mul_mem_mul hk hp

/-- For standard parabolic subgroups `P' ≤ P` of `GL m F`, where `F` is a nonarchimedean local
field, the quotient `P ⧸ P'` is compact. -/
theorem compactSpace_quotient_blockTriangularGroup_subgroupOf {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {m α β : Type*} [Fintype m]
    [DecidableEq m] [LinearOrder α] [LinearOrder β] {b : m → α} {b' : m → β}
    (h : blockTriangularGroup F b' ≤ blockTriangularGroup F b) :
    CompactSpace (blockTriangularGroup F b ⧸
      (blockTriangularGroup F b').subgroupOf (blockTriangularGroup F b)) :=
  Subgroup.compactSpace_quotient_subgroupOf_of_subset_mul h isClosed_blockTriangularGroup
    (isCompact_integralGL_integer F m) fun g _ ↦
      let ⟨p, hp, k, hk, hg⟩ := exists_mem_blockTriangularGroup_mul_mem_integralGL b' g
      Set.mem_mul.2 ⟨p, hp, k, hk, hg.symm⟩

/-- The full flag variety `GLₙ₊₁(F) ⧸ B`, in its description by the Tits system, is compact. -/
instance compactSpace_quotient_glTitsSystem_subgroupB {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    CompactSpace (GL (Fin (n + 1)) F ⧸ (glTitsSystem F n).subgroupB) := by
  rw [glTitsSystem_subgroupB, ← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono
    strictMono_id]
  infer_instance

end TauCeti
