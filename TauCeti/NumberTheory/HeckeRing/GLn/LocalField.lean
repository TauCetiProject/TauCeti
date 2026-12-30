/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.NumberTheory.HeckeRing.GLn.Topology
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.Uniformizer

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
* `HeckeRing.GLn.mem_integralGL_integer_iff`, `HeckeRing.GLn.diagGL_mem_integralGL_integer_iff`:
  membership in `GL_n(𝒪)` in terms of the entries, for the ring of integers `𝒪` of a valuation.
* `HeckeRing.GLn.exists_forall_le_toAdd_normalizedValuation_of_row_mem`: a row of `diag(t) k`, for
  `k ∈ GL_n(𝒪[F])`, lies in a compact set only if the order of the entry of `t` is bounded below.
* `HeckeRing.GLn.exists_eq_mul_diagGL_mul_mem_integralGL`: the Iwasawa decomposition, for the ring
  of integers of a valuation.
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

/-- For a valuation `v` of a field `F` with ring of integers `𝒪`, the group `GL_m(𝒪)` consists of
the matrices `g ∈ GL_m(F)` such that the entries of `g` and of `g⁻¹` are integral. -/
theorem mem_integralGL_integer_iff {m F : Type*} [Fintype m] [DecidableEq m] [Field F]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} {g : GL m F} :
    g ∈ integralGL v.integer F m ↔
      (∀ i j, (g : Matrix m m F) i j ∈ v.integer) ∧ ∀ i j, (g⁻¹ : GL m F) i j ∈ v.integer := by
  rw [integralGL, Algebra.algebraMap_ofSubring]
  exact GeneralLinearGroup.mem_range_map_subtype_iff _

/-- A diagonal matrix lies in `GL_m(𝒪)`, for the ring of integers `𝒪` of a valuation, exactly when
its diagonal entries have valuation `1`. -/
theorem diagGL_mem_integralGL_integer_iff {m F : Type*} [Fintype m] [DecidableEq m] [Field F]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation F Γ₀} {t : m → Fˣ} :
    GeneralLinearGroup.diagonal t ∈ integralGL v.integer F m ↔ ∀ i, v (t i : F) = 1 := by
  have hent (r : m → Fˣ) : (∀ i j, (GeneralLinearGroup.diagonal r : Matrix m m F) i j ∈ v.integer) ↔
      ∀ i, v (r i : F) ≤ 1 := by
    refine ⟨fun h i ↦ by simpa [Valuation.mem_integer_iff] using h i i, fun h i j ↦ ?_⟩
    rw [GeneralLinearGroup.coe_diagonal_apply, diagonal_apply]
    split_ifs
    · exact h i
    · exact zero_mem _
  rw [mem_integralGL_integer_iff, ← map_inv, hent, hent, ← forall_and]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.inv_apply, Units.val_inv_eq_inv_val, map_inv₀,
    inv_le_one₀ (pos_iff_ne_zero.2 (v.ne_zero_iff.2 (t i).ne_zero)), ← le_antisymm_iff]

variable {F n} in
/-- Let `F` be a nonarchimedean local field, `i` an index and `E` a compact set of vectors. For
`k ∈ GL_n(𝒪[F])`, the row `i` of `diag(t) k` lies in `E` only if the order of `tᵢ` is bounded below
by a constant that does not depend on `t` and `k`. -/
theorem exists_forall_le_toAdd_normalizedValuation_of_row_mem (i : n) {E : Set (n → F)}
    (hE : IsCompact E) :
    ∃ c : ℤ, ∀ (t : n → Fˣ), ∀ k ∈ integralGL 𝒪[F] F n,
      ((GeneralLinearGroup.diagonal t * k : GL n F) : Matrix n n F).row i ∈ E →
        c ≤ (normalizedValuation F (t i)).toAdd := by
  -- The entry `tᵢ` is the coordinate `i` of `x k⁻¹`, for `x` the row `i` of `diag(t) k`.
  have hcont : Continuous fun p : (n → F) × GL n F ↦
      (p.1 ᵥ* ((p.2⁻¹ : GL n F) : Matrix n n F)) i :=
    (continuous_apply i).comp
      (continuous_fst.matrix_vecMul (Units.continuous_coe_inv.comp continuous_snd))
  obtain ⟨c, hc⟩ := ((hE.prod (isCompact_integralGL_integer F n)).image
    hcont).exists_subset_setOf_valuation_le_uniformizer_zpow
  refine ⟨c, fun t k hk hmem ↦
    (valuation_le_uniformizer_zpow_iff _ _).1 (hc ⟨(_, k), ⟨hmem, hk⟩, ?_⟩)⟩
  have h : ((GeneralLinearGroup.diagonal t * k : GL n F) : Matrix n n F).row i ᵥ*
      (k⁻¹ : GL n F) =
        ((GeneralLinearGroup.diagonal t * k * k⁻¹ : GL n F) : Matrix n n F).row i := by
    rw [Units.val_mul (_ * k), Matrix.row_mul_eq_vecMul_row]
  rw [mul_inv_cancel_right] at h
  exact (congr_fun h i).trans (by simp [GeneralLinearGroup.coe_diagonal_apply])

/-- **The Iwasawa decomposition** `GL_m(F) = N T GL_m(𝒪)` for the ring of integers `𝒪` of a
valuation of a field `F`: every `g` is `u * t * k` with `u` upper unitriangular, `t` diagonal and
`k ∈ GL_m(𝒪)`. -/
theorem exists_eq_mul_diagGL_mul_mem_integralGL {m F : Type*} [Fintype m] [LinearOrder m]
    [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (g : GL m F) :
    ∃ u ∈ upperUnitriangularGroup m F, ∃ t : m → Fˣ, ∃ k ∈ integralGL v.integer F m,
      g = u * GeneralLinearGroup.diagonal t * k := by
  obtain ⟨u, hu, t, σ, k, ⟨k, -, rfl⟩, h⟩ :=
    exists_eq_mul_diagGL_mul_permutationGL_mul v.valuationSubring g
  refine ⟨u, hu, t, permutationGL σ * _, mul_mem (⟨permutationGL σ, map_permutationGL _ σ⟩) ?_,
    by rw [h, mul_assoc _ (permutationGL σ)]⟩
  refine mem_integralGL_integer_iff.2 ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [GeneralLinearGroup.map_apply]
    exact (k i j).property
  · rw [← map_inv, GeneralLinearGroup.map_apply]
    exact ((k⁻¹ : GL m _) i j).property

end HeckeRing.GLn
