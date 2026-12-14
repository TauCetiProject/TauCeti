/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSchmidt
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Length
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.OperatorBounds
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Gram–Schmidt residual norm bounds for Bessel frames

This file proves two-sided Gram–Schmidt residual bounds for an element `y` of the normalized
graded unitary group `unitaryGroupOf (gradedGram X s 1)`:

* `TauCeti.norm_gramSchmidt_gradedBesselFrameVector_mem_Icc` and
  `TauCeti.norm_gramSchmidt_gradedBesselFrameVector_mem_Icc_of_besselLength_le`: every
  unnormalized Gram–Schmidt residual of `TauCeti.gradedBesselFrameVector y` has Euclidean length
  in `[(besselLength y)⁻¹, besselLength y]`, and therefore in `[M⁻¹, M]` whenever
  `besselLength y ≤ M`.

## Provenance

The statements correspond to `New.norm_orthoFrame_mem_Icc` in
`grh/src/New/Spanning/Bessel/Basic.lean` of [grh-lean][sp] (revision `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from `ℂ` and odd string length to any `RCLike` field
and any string length `s`.

[sp]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Spanning/Bessel/Basic.lean
-/

public section

open InnerProductSpace Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {𝕜 X : Type*} [RCLike 𝕜] [Fintype X] [DecidableEq X]

/-- Every Gram–Schmidt residual of the Bessel frame of `y` has Euclidean length in
`[(besselLength y)⁻¹, besselLength y]`. -/
theorem norm_gramSchmidt_gradedBesselFrameVector_mem_Icc {s : ℕ}
    (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) (i : Fin ((s + 1) / 2)) :
    ‖gramSchmidt 𝕜 (gradedBesselFrameVector y) i‖ ∈
      Set.Icc (besselLength y)⁻¹ (besselLength y) := by
  obtain ⟨h, hh⟩ := (besselLength_le_iff y).mp le_rfl
  let z : unitaryGroupOf (gradedGram X s (1 : 𝕜)) := h.val * y
  let Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜 := ((z : GL (X ⊕ Fin s) 𝕜) : Matrix _ _ 𝕜)
  let e := gradedBesselFrameIndex X s
  let A := Matrix.GeneralLinearGroup.ofEuclideanCLE.symm (z⁻¹ : GL (X ⊕ Fin s) 𝕜)
  have hz_le : ‖Z‖ ≤ besselLength y := by
    have h1 : ‖Z‖ + 1 ≤ besselLength y := by
      simpa [Z, z, Subgroup.coe_mul] using hh
    linarith
  have hv : Orthonormal 𝕜 fun j : Fin ((s + 1) / 2) ↦
      EuclideanSpace.single (𝕜 := 𝕜) (e j) (1 : 𝕜) :=
    (EuclideanSpace.orthonormal_single (𝕜 := 𝕜)).comp e e.injective
  have hcomp : (A : EuclideanSpace 𝕜 (X ⊕ Fin s) → EuclideanSpace 𝕜 (X ⊕ Fin s)) ∘
      (fun j ↦ EuclideanSpace.single (𝕜 := 𝕜) (e j) (1 : 𝕜)) = gradedBesselFrameVector z := by
    funext j
    rw [Function.comp_apply, ← ContinuousLinearEquiv.coe_coe]
    dsimp only [A]
    rw [Matrix.GeneralLinearGroup.ofEuclideanCLE_symm_apply, Matrix.coe_toEuclideanCLE,
      Matrix.toEuclideanCLM_apply_single]
    ext k
    simp [gradedBesselFrameVector_apply, e]
  have hA_norm : ‖(A : EuclideanSpace 𝕜 (X ⊕ Fin s) →L[𝕜] EuclideanSpace 𝕜 (X ⊕ Fin s))‖ = ‖Z‖ := by
    dsimp only [A]
    rw [Matrix.GeneralLinearGroup.ofEuclideanCLE_symm_apply, Matrix.coe_toEuclideanCLE,
      Matrix.l2_opNorm_toEuclideanCLM,
      norm_val_inv_of_mem_unitaryGroupOf gradedGram_one_mem_unitary z.property]
  have hAsymm_norm :
      ‖(A.symm : EuclideanSpace 𝕜 (X ⊕ Fin s) →L[𝕜] EuclideanSpace 𝕜 (X ⊕ Fin s))‖ = ‖Z‖ := by
    have hsymm : A.symm = Matrix.GeneralLinearGroup.ofEuclideanCLE.symm (z : GL (X ⊕ Fin s) 𝕜) := by
      refine ContinuousLinearEquiv.ext (funext fun x ↦ ?_)
      dsimp only [A]
      rw [Matrix.GeneralLinearGroup.ofEuclideanCLE_symm_apply,
        Matrix.GeneralLinearGroup.ofEuclideanCLE_symm_apply, Matrix.toEuclideanCLE_symm_apply,
        Matrix.toEuclideanCLE_apply, Matrix.coe_units_inv,
        Matrix.nonsing_inv_nonsing_inv _ (z : GL (X ⊕ Fin s) 𝕜).det_ne_zero.isUnit]
    rw [hsymm, Matrix.GeneralLinearGroup.ofEuclideanCLE_symm_apply, Matrix.coe_toEuclideanCLE,
      Matrix.l2_opNorm_toEuclideanCLM]
  have hmem := hv.norm_gramSchmidt_comp_mem_Icc A i
  rw [hcomp, hA_norm, hAsymm_norm] at hmem
  rw [← gramSchmidt_gradedBesselFrameVector_mul_left y h]
  have : Nonempty (X ⊕ Fin s) := ⟨e i⟩
  have hz_pos : 0 < ‖Z‖ :=
    zero_lt_one.trans_le
      (one_le_norm_val_of_mem_unitaryGroupOf gradedGram_one_mem_unitary z.property)
  exact ⟨(inv_anti₀ hz_pos hz_le).trans hmem.1, hmem.2.trans hz_le⟩

/-- If `besselLength y ≤ M`, then every Gram–Schmidt residual of the Bessel frame of `y` has
Euclidean length in `[M⁻¹, M]`. -/
theorem norm_gramSchmidt_gradedBesselFrameVector_mem_Icc_of_besselLength_le {s : ℕ}
    (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) {M : ℝ} (hM : besselLength y ≤ M)
    (i : Fin ((s + 1) / 2)) :
    ‖gramSchmidt 𝕜 (gradedBesselFrameVector y) i‖ ∈ Set.Icc M⁻¹ M := by
  have : Nonempty (X ⊕ Fin s) := ⟨gradedBesselFrameIndex X s i⟩
  have hlen_pos : 0 < besselLength y := by linarith [two_le_besselLength y]
  obtain ⟨hlo, hhi⟩ := norm_gramSchmidt_gradedBesselFrameVector_mem_Icc y i
  exact ⟨(inv_anti₀ hlen_pos hM).trans hlo, hhi.trans hM⟩

end TauCeti
