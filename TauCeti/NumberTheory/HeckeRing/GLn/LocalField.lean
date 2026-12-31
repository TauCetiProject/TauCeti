/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.HeckeRing.GLn.Topology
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
* `HeckeRing.GLn.normalizedValuation_det_eq_one_of_mem_integralGL`: the determinant of an element
  of `GL_n(𝒪[F])` has valuation zero.
* `HeckeRing.GLn.exists_forall_le_toAdd_normalizedValuation_of_row_mem`: a row of `diag(t) k`, for
  `k ∈ GL_n(𝒪[F])`, lies in a compact set only if the order of the entry of `t` is bounded below.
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

variable {F n} in
/-- The determinant of an element of `GL_n(𝒪[F])` has valuation zero. -/
theorem normalizedValuation_det_eq_one_of_mem_integralGL {k : GL n F}
    (hk : k ∈ integralGL 𝒪[F] F n) :
    normalizedValuation F (GeneralLinearGroup.det k) = 1 := by
  obtain ⟨k, rfl⟩ := hk
  rw [normalizedValuation_eq_one_iff, GeneralLinearGroup.map_det, Units.coe_map,
    MonoidHom.coe_ofClass]
  exact (Valuation.integer.integers (valuation F)).valuation_unit _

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

end HeckeRing.GLn
