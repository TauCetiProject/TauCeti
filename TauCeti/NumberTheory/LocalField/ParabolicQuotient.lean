/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat

/-!
# Compactness of the partial flag varieties of `GL m` over a nonarchimedean local field

Let `F` be a nonarchimedean local field and `P` a standard parabolic subgroup of `GL m F`: the block
upper triangular subgroup of a ranking `b` of the index type `m`. The Iwasawa decomposition says
that every element of `GL m F` is the product of an element of the compact group `GL m 𝒪[F]` and an
element of `P`. Hence the quotient `GL m F ⧸ P` is compact. This is the hypothesis under which
parabolic induction from `P` is exact.

## Main results

* `TauCeti.exists_mem_integralGL_mul_mem_blockTriangularGroup`: the Iwasawa decomposition.
* `TauCeti.compactSpace_quotient_blockTriangularGroup`: `GL m F ⧸ P` is compact.
-/

public section

open HeckeRing.GLn Matrix ValuativeRel

namespace TauCeti

variable {F : Type*} [Field F] [ValuativeRel F]

/-- The image in `GL m F` of an invertible matrix over the valuation subring of `F` is integral. -/
private theorem map_mem_integralGL {m : Type*} [Fintype m] [DecidableEq m]
    (k : GL m (valuation F).valuationSubring) :
    GeneralLinearGroup.map (algebraMap (valuation F).valuationSubring F) k ∈
      integralGL 𝒪[F] F m :=
  ⟨GeneralLinearGroup.map (Subring.inclusion (fun _ hx ↦ hx) :
      (valuation F).valuationSubring.toSubring →+* 𝒪[F]) k, by
    ext i j
    rfl⟩

/-- The Iwasawa decomposition for the upper triangular subgroup of a linearly ordered index type. -/
private theorem exists_mem_integralGL_mul_mem_upperTriangularGroup {m : Type*} [Fintype m]
    [LinearOrder m] (g : GL m F) :
    ∃ k ∈ integralGL 𝒪[F] F m, ∃ p ∈ upperTriangularGroup m F, g = k * p := by
  -- Invert the Iwasawa–Bruhat decomposition of `g⁻¹`.
  obtain ⟨u, hu, t, σ, _, ⟨k, -, rfl⟩, hg⟩ :=
    exists_eq_mul_diagGL_mul_permutationGL_mul (valuation F).valuationSubring g⁻¹
  refine ⟨(permutationGL σ * GeneralLinearGroup.map (algebraMap _ F) k)⁻¹,
    inv_mem (mul_mem ?_ (map_mem_integralGL k)), (u * GeneralLinearGroup.diagonal t)⁻¹,
    inv_mem (mul_mem (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu)
      (diagGL_mem_upperTriangularGroup t)), ?_⟩
  · rw [← map_permutationGL (algebraMap (valuation F).valuationSubring F) σ]
    exact map_mem_integralGL _
  · rw [← _root_.mul_inv_rev, ← mul_assoc, ← hg, inv_inv]

/-- **The Iwasawa decomposition** for a standard parabolic subgroup of `GL m F`: every `g` is
`k * p` with `k ∈ GL m 𝒪[F]` and `p` block upper triangular. -/
theorem exists_mem_integralGL_mul_mem_blockTriangularGroup {m α : Type*} [Fintype m]
    [inst : DecidableEq m] [LinearOrder α] (b : m → α) (g : GL m F) :
    ∃ k ∈ integralGL 𝒪[F] F m, ∃ p ∈ blockTriangularGroup F b, g = k * p := by
  -- Refine the ranking `b` to a linear order on `m`.
  let e : m → α ×ₗ Fin (Fintype.card m) := fun i ↦ toLex (b i, Fintype.equivFin m i)
  have he : Function.Injective e := fun i j h ↦
    (Fintype.equivFin m).injective (congrArg (fun x ↦ (ofLex x).2) h)
  let l : LinearOrder m := LinearOrder.lift' e he
  have hinst : inst = l.toDecidableEq := Subsingleton.elim _ _
  subst hinst
  have hb : Monotone b := fun i j h ↦ by
    have h' : e i ≤ e j := h
    exact Prod.Lex.monotone_fst_ofLex h'
  obtain ⟨k, hk, p, hp, h⟩ := exists_mem_integralGL_mul_mem_upperTriangularGroup g
  exact ⟨k, hk, p, upperTriangularGroup_le_blockTriangularGroup hb hp, h⟩

/-- **The partial flag varieties of `GL m F` are compact** for a nonarchimedean local field `F`:
the quotient by a standard parabolic subgroup is compact. -/
instance compactSpace_quotient_blockTriangularGroup [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α]
    (b : m → α) : CompactSpace (GL m F ⧸ blockTriangularGroup F b) := by
  let f : integralGL 𝒪[F] F m → GL m F ⧸ blockTriangularGroup F b := fun k ↦ (k : GL m F)
  have hf : Continuous f := QuotientGroup.continuous_mk.comp continuous_subtypeVal
  have hs : Function.Surjective f := fun x ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, hk, p, hp, h⟩ := exists_mem_integralGL_mul_mem_blockTriangularGroup b g
    exact ⟨⟨k, hk⟩, QuotientGroup.eq.2 (by rw [h, inv_mul_cancel_left]; exact hp)⟩
  exact hs.compactSpace hf

end TauCeti
