/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.HeckeRing.GLn.Topology
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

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

The group `Z GL_n(𝒪[F])`, for the centre `Z` of `GL_n(F)`, is open, and compact modulo `Z`. The
Iwahori subgroup of `GL_n(F)`, the matrices in `GL_n(𝒪[F])` that are upper triangular modulo the
maximal ideal, is open.

## Main results

* `HeckeRing.GLn.isOpen_integralGL_integer`: `GL_n(𝒪[F])` is open in `GL_n(F)`.
* `HeckeRing.GLn.compactSpace_integralGL_integer`, `HeckeRing.GLn.isCompact_integralGL_integer`:
  `GL_n(𝒪[F])` is compact.
* `HeckeRing.GLn.isOpen_center_sup_integralGL_integer`,
  `HeckeRing.GLn.isCompact_image_center_sup_integralGL_integer`: `Z GL_n(𝒪[F])` is open, and compact
  modulo `Z`, where it has the same image as `GL_n(𝒪[F])`
  (`HeckeRing.GLn.image_center_sup_integralGL_integer`).
* `HeckeRing.GLn.isOpen_map_iwahori_integer`: the Iwahori subgroup of `GL_n(F)` is open.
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

/-- The group `Z GL_n(𝒪[F])`, for the centre `Z` of `GL_n(F)`, is open in `GL_n(F)`. -/
theorem isOpen_center_sup_integralGL_integer :
    IsOpen ((Subgroup.center (GL n F) ⊔ integralGL 𝒪[F] F n : Subgroup (GL n F)) : Set (GL n F)) :=
  Subgroup.isOpen_mono le_sup_right (isOpen_integralGL_integer F n)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For the centre `Z` of `GL_n(F)`, the groups `Z GL_n(𝒪[F])` and `GL_n(𝒪[F])` have the same image
modulo `Z`. -/
theorem image_center_sup_integralGL_integer :
    ((↑) '' ((Subgroup.center (GL n F) ⊔ integralGL 𝒪[F] F n : Subgroup (GL n F)) :
      Set (GL n F)) : Set (GL n F ⧸ Subgroup.center (GL n F))) =
        (↑) '' (integralGL 𝒪[F] F n : Set (GL n F)) := by
  simp only [← QuotientGroup.coe_mk', ← Subgroup.coe_map]
  rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]

/-- The group `Z GL_n(𝒪[F])`, for the centre `Z` of `GL_n(F)`, is compact modulo `Z`. -/
theorem isCompact_image_center_sup_integralGL_integer :
    IsCompact ((↑) '' ((Subgroup.center (GL n F) ⊔ integralGL 𝒪[F] F n : Subgroup (GL n F)) :
      Set (GL n F)) : Set (GL n F ⧸ Subgroup.center (GL n F))) := by
  rw [image_center_sup_integralGL_integer]
  exact (isCompact_integralGL_integer F n).image QuotientGroup.continuous_mk

/-- The Iwahori subgroup of `GL_m(F)` is open for a nonarchimedean local field `F`. -/
theorem isOpen_map_iwahori_integer (m : Type*) [Fintype m] [LinearOrder m] :
    IsOpen ((iwahori m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) :
      Set (GL m F)) := by
  -- For the uniform structure of `F` as a topological group, `Valued.v` is by definition the
  -- canonical valuation of `F`, and its valuation subring has the elements of `𝒪[F]`.
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  exact isOpen_map_iwahori (K := F) (m := m)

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
