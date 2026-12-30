/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.NumberTheory.HeckeRing.GLn.Topology

/-!
# `GL_n` over the ring of integers of a nonarchimedean local field

Let `F` be a nonarchimedean local field with ring of integers `𝒪[F]`. This file records that
`GL_n(𝒪[F])`, as the subgroup `HeckeRing.GLn.integralGL 𝒪[F] F n` of `GL_n(F)`, is open and
compact. These are hypotheses on a level in the theory of smooth representations and their Hecke
algebras. The remaining ones need no further statement here. A compact group has invertible
pro-order in every `ℚ`-algebra (`TauCeti.hasUnitProOrder_of_algebra`). As `𝒪[F]` is a discrete
valuation ring with finite residue field, `GL_n(𝒪[F])` is commensurated by `GL_n(F)`
(`HeckeRing.GLn.instIsHeckeTripleTopIntegralGL`), and its Hecke algebra is commutative
(`Valuation.isMulCommutative_heckeAlgebraLevel_integralGL_integer`).

## Main results

* `HeckeRing.GLn.isOpen_integralGL_integer`: `GL_n(𝒪[F])` is open in `GL_n(F)`.
* `HeckeRing.GLn.compactSpace_integralGL_integer`, `HeckeRing.GLn.isCompact_integralGL_integer`:
  `GL_n(𝒪[F])` is compact.
* `HeckeRing.GLn.mem_integralGL_integer_iff`, `HeckeRing.GLn.diagonal_mem_integralGL_integer_iff`:
  membership in `GL_n(𝒪[F])` in terms of the entries.
* `HeckeRing.GLn.exists_eq_mul_diagonal_mul_mem_integralGL`: the Iwasawa decomposition.
-/

public section

open Matrix TauCeti ValuativeRel

universe u

namespace HeckeRing.GLn

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : Type u) [Fintype n] [DecidableEq n]

/-- `GL_n(𝒪[F])` is open in `GL_n(F)` for a nonarchimedean local field `F`. -/
theorem isOpen_integralGL_integer : IsOpen (integralGL 𝒪[F] F n : Set (GL n F)) :=
  isOpen_integralGL n (valuation F).isOpen_integer.isOpenEmbedding_subtypeVal

/-- `GL_n(𝒪[F])` is compact for a nonarchimedean local field `F`. -/
instance compactSpace_integralGL_integer : CompactSpace (integralGL 𝒪[F] F n) :=
  compactSpace_integralGL n continuous_subtypeVal

/-- `GL_n(𝒪[F])` is a compact subset of `GL_n(F)`. -/
theorem isCompact_integralGL_integer : IsCompact (integralGL 𝒪[F] F n : Set (GL n F)) :=
  isCompact_iff_compactSpace.2 (compactSpace_integralGL_integer F n)

/-- Over a field with a valuative relation, `GL_m(𝒪[F])` consists of the matrices `g ∈ GL_m(F)` such
that the entries of `g` and of `g⁻¹` are integral. -/
theorem mem_integralGL_integer_iff {m F : Type*} [Fintype m] [DecidableEq m] [Field F]
    [ValuativeRel F] {g : GL m F} :
    g ∈ integralGL 𝒪[F] F m ↔
      (∀ i j, (g : Matrix m m F) i j ∈ 𝒪[F]) ∧ ∀ i j, (g⁻¹ : GL m F) i j ∈ 𝒪[F] := by
  rw [integralGL, Algebra.algebraMap_ofSubring]
  exact GeneralLinearGroup.mem_range_map_subtype_iff _

/-- A diagonal matrix lies in `GL_m(𝒪[F])` exactly when its diagonal entries have valuation `1`. -/
theorem diagonal_mem_integralGL_integer_iff {m F : Type*} [Fintype m] [DecidableEq m] [Field F]
    [ValuativeRel F] {t : m → Fˣ} :
    GeneralLinearGroup.diagonal t ∈ integralGL 𝒪[F] F m ↔ ∀ i, valuation F (t i : F) = 1 := by
  have hent (r : m → Fˣ) : (∀ i j, (GeneralLinearGroup.diagonal r : Matrix m m F) i j ∈ 𝒪[F]) ↔
      ∀ i, valuation F (r i : F) ≤ 1 := by
    refine ⟨fun h i ↦ by simpa [Valuation.mem_integer_iff] using h i i, fun h i j ↦ ?_⟩
    rw [GeneralLinearGroup.coe_diagonal_apply, diagonal_apply]
    split_ifs
    · exact h i
    · exact zero_mem _
  rw [mem_integralGL_integer_iff, ← map_inv, hent, hent, ← forall_and]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.inv_apply, Units.val_inv_eq_inv_val, map_inv₀,
    inv_le_one₀ (pos_iff_ne_zero.2 ((valuation F).ne_zero_iff.2 (t i).ne_zero)), ← le_antisymm_iff]

/-- **The Iwasawa decomposition** `GL_m(F) = N T GL_m(𝒪[F])` over a field with a valuative relation:
every `g` is `u * t * k` with `u` upper unitriangular, `t` diagonal and `k ∈ GL_m(𝒪[F])`. -/
theorem exists_eq_mul_diagonal_mul_mem_integralGL {m F : Type*} [Fintype m] [LinearOrder m]
    [Field F] [ValuativeRel F] (g : GL m F) :
    ∃ u ∈ upperUnitriangularGroup m F, ∃ t : m → Fˣ, ∃ k ∈ integralGL 𝒪[F] F m,
      g = u * GeneralLinearGroup.diagonal t * k := by
  obtain ⟨u, hu, t, σ, k, ⟨k, -, rfl⟩, h⟩ :=
    exists_eq_mul_diagGL_mul_permutationGL_mul (valuation F).valuationSubring g
  refine ⟨u, hu, t, permutationGL σ * _, mul_mem (⟨permutationGL σ, map_permutationGL _ σ⟩) ?_,
    by rw [h, mul_assoc _ (permutationGL σ)]⟩
  refine mem_integralGL_integer_iff.2 ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [GeneralLinearGroup.map_apply]
    exact (k i j).property
  · rw [← map_inv, GeneralLinearGroup.map_apply]
    exact ((k⁻¹ : GL m _) i j).property

end HeckeRing.GLn
