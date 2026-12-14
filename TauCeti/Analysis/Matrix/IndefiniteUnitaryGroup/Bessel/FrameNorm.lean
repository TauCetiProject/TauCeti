/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSchmidt
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Length
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Operator-norm and Gram–Schmidt bounds for Bessel frames

This file proves two norm bounds for an element `y` of the normalized graded unitary group
`unitaryGroupOf (gradedGram X s 1)`:

* `TauCeti.norm_le_one_add_of_norm_col_inv_le` and `TauCeti.norm_add_one_le_of_norm_col_inv_le`:
  if every string column of `y⁻¹` has Euclidean norm at most `M`, then `‖y‖ ≤ 1 + 2 * s * M`
  (and hence `‖y‖ + 1 ≤ (2 * s + 2) * M` when `1 ≤ M`).
* `TauCeti.norm_gramSchmidt_gradedBesselFrameVector_mem_Icc` and
  `TauCeti.norm_gramSchmidt_gradedBesselFrameVector_mem_Icc_of_besselLength_le`: every
  unnormalized Gram–Schmidt residual of `TauCeti.gradedBesselFrameVector y` has Euclidean length
  in `[(besselLength y)⁻¹, besselLength y]`, and therefore in `[M⁻¹, M]` whenever
  `besselLength y ≤ M`.

## Provenance

The statements correspond to `New.norm_add_one_le_of_mem_frameBox` and
`New.norm_orthoFrame_mem_Icc` in `grh/src/New/Spanning/Bessel/Basic.lean` of
[grh-lean][sp] (revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from
`ℂ` and odd string length to any `RCLike` field and any string length `s`, with the sharper
constants `1 + 2 * s * M` and `(2 * s + 2) * M`.

[sp]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Spanning/Bessel/Basic.lean
-/

public section

open Finset InnerProductSpace Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TauCeti

variable {𝕜 X : Type*} [RCLike 𝕜] [Fintype X] [DecidableEq X]

/-! ### Operator-norm bound from inverse string columns -/

private theorem norm_col_mul_one_sub_gradedGram_le {s : ℕ}
    (A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜) {M : ℝ} {a : Fin s}
    (ha : ‖WithLp.toLp 2 (A.col (.inr a))‖ ≤ M)
    (harev : ‖WithLp.toLp 2 (A.col (.inr a.rev))‖ ≤ M) :
    ‖WithLp.toLp 2 ((A * (1 - gradedGram X s (1 : 𝕜))).col (.inr a))‖ ≤ 2 * M := by
  let J := gradedGram X s (1 : 𝕜)
  have hcol_eq : WithLp.toLp 2 ((A * (1 - J)).col (.inr a)) =
      WithLp.toLp 2 (A.col (.inr a)) -
        J (.inr a.rev) (.inr a) • WithLp.toLp 2 (A.col (.inr a.rev)) := by
    ext i
    simp only [Matrix.col_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero (fun x _ ↦ by simp [J]), zero_add,
      Finset.sum_eq_single a.rev (fun b _ hb ↦ by
        have hba : b.rev ≠ a := fun h ↦ hb (by rw [← h, Fin.rev_rev])
        simp [J, hba]) (by simp), mul_comm]
  have hJnorm : ‖J (.inr a.rev) (.inr a)‖ = 1 := by
    simp only [J, gradedGram_inr_inr, Fin.rev_rev, ↓reduceIte]
    split_ifs <;> simp
  rw [hcol_eq]
  calc ‖WithLp.toLp 2 (A.col (.inr a)) -
          J (.inr a.rev) (.inr a) • WithLp.toLp 2 (A.col (.inr a.rev))‖
      ≤ ‖WithLp.toLp 2 (A.col (.inr a))‖ +
          ‖J (.inr a.rev) (.inr a) • WithLp.toLp 2 (A.col (.inr a.rev))‖ := norm_sub_le _ _
    _ = ‖WithLp.toLp 2 (A.col (.inr a))‖ + ‖WithLp.toLp 2 (A.col (.inr a.rev))‖ := by
          rw [norm_smul, hJnorm, one_mul]
    _ ≤ 2 * M := by linarith

private theorem norm_mul_one_sub_gradedGram_le {s : ℕ}
    (A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜) {M : ℝ}
    (hcol : ∀ a : Fin s, ‖WithLp.toLp 2 (A.col (.inr a))‖ ≤ M) :
    ‖A * (1 - gradedGram X s (1 : 𝕜))‖ ≤ 2 * (s : ℝ) * M := by
  let J := gradedGram X s (1 : 𝕜)
  have hcol_inl (i : X ⊕ Fin s) (x : X) : (A * (1 - J)) i (.inl x) = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases k with x' | b
    · simp [J, Matrix.one_apply]
    · simp [J]
  have hsq : ‖A * (1 - J)‖ ^ 2 ≤ (2 * (s : ℝ) * M) ^ 2 := by
    calc ‖A * (1 - J)‖ ^ 2
        ≤ ∑ i, ∑ j, ‖(A * (1 - J)) i j‖ ^ 2 := Matrix.l2_opNorm_sq_le_sum_sum_norm_sq _
      _ = ∑ j, ∑ i, ‖(A * (1 - J)) i j‖ ^ 2 := Finset.sum_comm
      _ = ∑ a : Fin s, ‖WithLp.toLp 2 ((A * (1 - J)).col (.inr a))‖ ^ 2 := by
          rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun x _ ↦ by simp [hcol_inl]), zero_add]
          exact Finset.sum_congr rfl fun a _ ↦
            (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ((A * (1 - J)).col (.inr a)))).symm
      _ ≤ ∑ _a : Fin s, (2 * M) ^ 2 := Finset.sum_le_sum fun a _ ↦
          pow_le_pow_left₀ (norm_nonneg _)
            (norm_col_mul_one_sub_gradedGram_le A (hcol a) (hcol a.rev)) 2
      _ = (s : ℝ) * (2 * M) ^ 2 := by simp
      _ ≤ (s : ℝ) ^ 2 * (2 * M) ^ 2 := by
          have hs : (s : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : s ≤ s ^ 2)
          exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ = (2 * (s : ℝ) * M) ^ 2 := by ring
  have hrhs : 0 ≤ 2 * (s : ℝ) * M := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · exact mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg s))
        ((norm_nonneg _).trans (hcol ⟨0, hs⟩))
  nlinarith [norm_nonneg (A * (1 - J))]

/-- If every string column of `y⁻¹` has Euclidean norm at most `M`, then
`‖y‖ ≤ 1 + 2 * s * M`. -/
theorem norm_le_one_add_of_norm_col_inv_le {s : ℕ}
    (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) {M : ℝ}
    (hcol : ∀ a : Fin s,
      ‖WithLp.toLp 2 (((y⁻¹ : GL (X ⊕ Fin s) 𝕜) :
        Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜).col (.inr a))‖ ≤ M) :
    ‖((y : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜)‖ ≤ 1 + 2 * (s : ℝ) * M := by
  rcases isEmpty_or_nonempty (X ⊕ Fin s) with hempty | hne
  · have hzero : ((y : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜) = 0 :=
      Subsingleton.elim _ _
    have hs : s = 0 := by
      by_contra h
      exact hempty.false (.inr ⟨0, Nat.pos_of_ne_zero h⟩)
    simp [hzero, hs]
  let J := gradedGram X s (1 : 𝕜)
  let A : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜 := ((y⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix _ _ 𝕜)
  have hnorm_eq : ‖((y : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜)‖ = ‖A‖ :=
    (norm_val_inv_of_mem_unitaryGroupOf gradedGram_one_mem_unitary y.property).symm
  have h1A : 1 ≤ ‖A‖ :=
    one_le_norm_val_of_mem_unitaryGroupOf gradedGram_one_mem_unitary (inv_mem y.property)
  have hAJ : A * J * Aᴴ = J := by
    have hinv := (mem_unitaryGroupOf_iff' (isUnit_gradedGram isUnit_one)).mp (inv_mem y.property)
    rwa [inv_gradedGram (one_mul (1 : 𝕜)), Matrix.star_eq_conjTranspose] at hinv
  have hcols : ‖A * (1 - J)‖ ≤ 2 * (s : ℝ) * M := norm_mul_one_sub_gradedGram_le A hcol
  have hJnorm : ‖J‖ ≤ 1 :=
    (CStarRing.norm_coe_unitary
      (⟨J, gradedGram_one_mem_unitary⟩ : unitary (Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜))).le
  have hsq : ‖A‖ * ‖A‖ ≤ (1 + 2 * (s : ℝ) * M) * ‖A‖ := by
    calc ‖A‖ * ‖A‖ = ‖A * Aᴴ‖ := (Matrix.l2_opNorm_mul_conjTranspose_self A).symm
      _ = ‖J + A * (1 - J) * Aᴴ‖ := by
          congr 1
          calc A * Aᴴ = A * J * Aᴴ + (A * Aᴴ - A * J * Aᴴ) := (add_sub_cancel _ _).symm
            _ = J + A * (1 - J) * Aᴴ := by
                rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
                exact congrArg (· + (A * Aᴴ - A * J * Aᴴ)) hAJ
      _ ≤ ‖J‖ + ‖A * (1 - J) * Aᴴ‖ := norm_add_le _ _
      _ ≤ 1 + ‖A * (1 - J)‖ * ‖Aᴴ‖ := by
          gcongr
          exact Matrix.l2_opNorm_mul _ _
      _ = 1 + ‖A * (1 - J)‖ * ‖A‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ ≤ 1 + (2 * (s : ℝ) * M) * ‖A‖ := by gcongr
      _ ≤ (1 + 2 * (s : ℝ) * M) * ‖A‖ := by nlinarith
  rw [hnorm_eq]
  exact le_of_mul_le_mul_right hsq (by linarith)

/-- If `1 ≤ M` and every string column of `y⁻¹` has Euclidean norm at most `M`, then
`‖y‖ + 1 ≤ (2 * s + 2) * M`. -/
theorem norm_add_one_le_of_norm_col_inv_le {s : ℕ}
    (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) {M : ℝ} (hM : 1 ≤ M)
    (hcol : ∀ a : Fin s,
      ‖WithLp.toLp 2 (((y⁻¹ : GL (X ⊕ Fin s) 𝕜) :
        Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜).col (.inr a))‖ ≤ M) :
    ‖((y : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜)‖ + 1 ≤
      (2 * (s : ℝ) + 2) * M := by
  have h := norm_le_one_add_of_norm_col_inv_le y hcol
  nlinarith

/-! ### Two-sided Gram–Schmidt residual bounds from Bessel length -/

private theorem one_le_norm_mul_norm_gramSchmidt_gradedBesselFrameVector {s : ℕ}
    (z : unitaryGroupOf (gradedGram X s (1 : 𝕜))) (i : Fin ((s + 1) / 2)) :
    1 ≤ ‖((z : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜)‖ *
      ‖gramSchmidt 𝕜 (gradedBesselFrameVector z) i‖ := by
  let e := gradedBesselFrameIndex X s
  let Z : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜 := ((z : GL (X ⊕ Fin s) 𝕜) : Matrix _ _ 𝕜)
  let L : EuclideanSpace 𝕜 (X ⊕ Fin s) →ₗ[𝕜] 𝕜 :=
    { toFun v := (Z *ᵥ v.ofLp) (e i)
      map_add' u v := by simp [Matrix.mulVec_add]
      map_smul' c v := by simp [Matrix.mulVec_smul] }
  have hL_frame (j : Fin ((s + 1) / 2)) :
      L (gradedBesselFrameVector z j) = if i = j then 1 else 0 := by
    let Zinv : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜 := ((z⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix _ _ 𝕜)
    have hmul : Z * Zinv = 1 := by simp [Z, Zinv]
    have hEntry : (Z *ᵥ (gradedBesselFrameVector z j).ofLp) (e i) = (Z * Zinv) (e i) (e j) := by
      simp only [Matrix.mulVec, Matrix.mul_apply, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [gradedBesselFrameVector_apply]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hEntry, hmul]
    simp only [Matrix.one_apply, e.injective.eq_iff]
  have hL_span : Submodule.span 𝕜 (gradedBesselFrameVector z '' Set.Iio i) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    simp [LinearMap.mem_ker, hL_frame, ne_of_gt (Set.mem_Iio.mp hj)]
  have hL_gs : L (gramSchmidt 𝕜 (gradedBesselFrameVector z) i) = 1 := by
    have hdiff := hL_span (sub_gramSchmidt_mem_span_Iio (𝕜 := 𝕜) (gradedBesselFrameVector z) i)
    rw [LinearMap.mem_ker, map_sub, hL_frame, sub_eq_zero] at hdiff
    simpa using hdiff.symm
  calc (1 : ℝ) = ‖L (gramSchmidt 𝕜 (gradedBesselFrameVector z) i)‖ := by rw [hL_gs, norm_one]
    _ ≤ ‖WithLp.toLp 2 (Z *ᵥ (gramSchmidt 𝕜 (gradedBesselFrameVector z) i).ofLp)‖ :=
        PiLp.norm_apply_le
          (WithLp.toLp 2 (Z *ᵥ (gramSchmidt 𝕜 (gradedBesselFrameVector z) i).ofLp)) (e i)
    _ ≤ ‖Z‖ * ‖gramSchmidt 𝕜 (gradedBesselFrameVector z) i‖ := Matrix.l2_opNorm_mulVec _ _

/-- Every Gram–Schmidt residual of the Bessel frame of `y` has Euclidean length in
`[(besselLength y)⁻¹, besselLength y]`. -/
theorem norm_gramSchmidt_gradedBesselFrameVector_mem_Icc {s : ℕ}
    (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) (i : Fin ((s + 1) / 2)) :
    ‖gramSchmidt 𝕜 (gradedBesselFrameVector y) i‖ ∈
      Set.Icc (besselLength y)⁻¹ (besselLength y) := by
  obtain ⟨h, hh⟩ := (besselLength_le_iff y).mp le_rfl
  let z : unitaryGroupOf (gradedGram X s (1 : 𝕜)) := h.val * y
  have hs : 0 < s := by have := i.isLt; omega
  have : Nonempty (X ⊕ Fin s) := ⟨.inr ⟨0, hs⟩⟩
  have hlen_pos : 0 < besselLength y := by linarith [two_le_besselLength y]
  have hz_le : ‖((z : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜)‖ ≤ besselLength y := by
    have h1 : ‖((z : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜)‖ + 1 ≤
        besselLength y := by
      simpa [z, Subgroup.coe_mul] using hh
    linarith
  rw [← gramSchmidt_gradedBesselFrameVector_mul_left y h]
  constructor
  · have h1 := (one_le_norm_mul_norm_gramSchmidt_gradedBesselFrameVector z i).trans
      (mul_le_mul_of_nonneg_right hz_le (norm_nonneg _))
    exact (inv_le_iff_one_le_mul₀' hlen_pos).mpr h1
  · have hcol : ‖gradedBesselFrameVector z i‖ ≤
        ‖((z⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜)‖ := by
      have hvec : gradedBesselFrameVector z i =
          WithLp.toLp 2 ((((z⁻¹ : GL (X ⊕ Fin s) 𝕜) :
            Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜) *ᵥ
            Pi.single (gradedBesselFrameIndex X s i) (1 : 𝕜))) := by
        ext a
        simp [gradedBesselFrameVector_apply, Matrix.mulVec_single]
      rw [hvec]
      simpa using Matrix.l2_opNorm_mulVec
        (((z⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜))
        (WithLp.toLp 2 (Pi.single (gradedBesselFrameIndex X s i) (1 : 𝕜)))
    calc ‖gramSchmidt 𝕜 (gradedBesselFrameVector z) i‖
        ≤ ‖gradedBesselFrameVector z i‖ := norm_gramSchmidt_le_norm
      _ ≤ ‖((z⁻¹ : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜)‖ := hcol
      _ = ‖((z : GL (X ⊕ Fin s) 𝕜) : Matrix (X ⊕ Fin s) (X ⊕ Fin s) 𝕜)‖ :=
          norm_val_inv_of_mem_unitaryGroupOf gradedGram_one_mem_unitary z.property
      _ ≤ besselLength y := hz_le

/-- If `besselLength y ≤ M`, then every Gram–Schmidt residual of the Bessel frame of `y` has
Euclidean length in `[M⁻¹, M]`. -/
theorem norm_gramSchmidt_gradedBesselFrameVector_mem_Icc_of_besselLength_le {s : ℕ}
    (y : unitaryGroupOf (gradedGram X s (1 : 𝕜))) {M : ℝ} (hM : besselLength y ≤ M)
    (i : Fin ((s + 1) / 2)) :
    ‖gramSchmidt 𝕜 (gradedBesselFrameVector y) i‖ ∈ Set.Icc M⁻¹ M := by
  have hs : 0 < s := by have := i.isLt; omega
  have : Nonempty (X ⊕ Fin s) := ⟨.inr ⟨0, hs⟩⟩
  have hlen_pos : 0 < besselLength y := by linarith [two_le_besselLength y]
  obtain ⟨hlo, hhi⟩ := norm_gramSchmidt_gradedBesselFrameVector_mem_Icc y i
  exact ⟨(inv_anti₀ hlen_pos hM).trans hlo, hhi.trans hM⟩

end TauCeti
