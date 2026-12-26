/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Split
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSchmidt
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Length
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.OperatorBounds
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Hermitian.IsotropicFrame
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Bounds
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Graded
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Data.Fin.Rev
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Grading

/-!
# Gram–Schmidt residual norm bounds for Bessel frames

This file gives the two-sided comparison between `TauCeti.besselLength` of an element `y` of the
normalized graded unitary group `unitaryGroupOf (gradedGram X s 1)` and the Euclidean lengths of
the unnormalized Gram–Schmidt residuals of its Bessel frame `TauCeti.gradedBesselFrameVector y`:

* `TauCeti.norm_gramSchmidt_gradedBesselFrameVector_mem_Icc` and
  `TauCeti.norm_gramSchmidt_gradedBesselFrameVector_mem_Icc_of_besselLength_le`: every
  unnormalized Gram–Schmidt residual of `TauCeti.gradedBesselFrameVector y` has Euclidean length
  in `[(besselLength y)⁻¹, besselLength y]`, and therefore in `[M⁻¹, M]` whenever
  `besselLength y ≤ M`.
* `TauCeti.besselLength_le_of_norm_gramSchmidt`: conversely, for an odd string of length
  `2 * ϱ + 1`, if every Gram–Schmidt residual has Euclidean length in `[M⁻¹, M]`, then
  `besselLength y ≤ (4 * ϱ + 4) * M`.
* `TauCeti.besselLength_le_of_antidiagonal_pairing`: if the Bessel frame of `y` extends to a
  family `V 0, …, V (2 * ϱ)` of vectors of norm at most `M` with triangular antidiagonal
  `gradedGram`-pairings of modulus at least `1`, then `besselLength y ≤ (4 * ϱ + 4) * M`.
* `TauCeti.norm_add_one_le_of_norm_col_inv_le_of_frame`: an isometry `z` of the split form of
  `diag(1_X, -1)` whose moved frame vectors, and whose columns of `z⁻¹` at the dual vectors, have
  norm at most `M ≥ 1` has operator norm at most `(4 * ϱ + 4) * M - 1`.

## Provenance

The statements correspond to `New.norm_orthoFrame_mem_Icc`,
`New.besselLength_le_of_norm_orthoFrame`, and `New.besselLength_le_of_dual` in
`grh/src/New/Spanning/Bessel/Basic.lean` of [grh-lean][sp] (revision `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from `ℂ` to any `RCLike` field (and to arbitrary
string length `s` for the forward direction), with the sharper linear constant `(4 * ϱ + 4) * M`.

[sp]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Spanning/Bessel/Basic.lean
-/

public section

open Finset InnerProductSpace Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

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
    rw [Matrix.GeneralLinearGroup.norm_ofEuclideanCLE_symm,
      norm_val_inv_of_mem_unitaryGroupOf gradedGram_one_mem_unitary z.property]
  have hAsymm_norm :
      ‖(A.symm : EuclideanSpace 𝕜 (X ⊕ Fin s) →L[𝕜] EuclideanSpace 𝕜 (X ⊕ Fin s))‖ = ‖Z‖ := by
    have hsymm : A.symm = Matrix.GeneralLinearGroup.ofEuclideanCLE.symm (z : GL (X ⊕ Fin s) 𝕜) := by
      -- On the automorphism group `E ≃L[𝕜] E`, group inverse is definitionally `symm`.
      calc A.symm = A⁻¹ := rfl
        _ = Matrix.GeneralLinearGroup.ofEuclideanCLE.symm (z : GL (X ⊕ Fin s) 𝕜) := by
            dsimp only [A]
            rw [← map_inv, inv_inv]
    rw [hsymm, Matrix.GeneralLinearGroup.norm_ofEuclideanCLE_symm]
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

/-! ### Converse bounds: Gram–Schmidt residuals and antidiagonal pairings bound Bessel length -/

private theorem exists_isotropic_dual_of_ortho_frame {ϱ : ℕ}
    (z : unitaryGroupOf (gradedGram X (2 * ϱ + 1) (1 : 𝕜)))
    {v : Fin ((2 * ϱ + 1 + 1) / 2) → EuclideanSpace 𝕜 (X ⊕ Fin (2 * ϱ + 1))}
    (hframe : gradedBesselFrameVector z = v)
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0) (hne : ∀ i, v i ≠ 0) :
    ∃ W : Matrix (X ⊕ Fin (2 * ϱ + 1)) (Fin ϱ) 𝕜,
      let A := (z⁻¹ : GL (X ⊕ Fin (2 * ϱ + 1)) 𝕜).val
      let V := A.submatrix id (fun a : Fin ϱ ↦ .inr ⟨a, by omega⟩)
      let Z := A.submatrix id (fun _ : Unit ↦ .inr ⟨ϱ, by omega⟩)
      Vᴴ * gradedGram X (2 * ϱ + 1) (1 : 𝕜) * W = 1 ∧
      Wᴴ * gradedGram X (2 * ϱ + 1) (1 : 𝕜) * W = 0 ∧
      Zᴴ * gradedGram X (2 * ϱ + 1) (1 : 𝕜) * W = 0 ∧
      ∀ a : Fin ϱ, ‖WithLp.toLp 2 (W.col a)‖ = ‖v ⟨a, by omega⟩‖⁻¹ := by
  let A := (z⁻¹ : GL (X ⊕ Fin (2 * ϱ + 1)) 𝕜).val
  let V := A.submatrix id (fun a : Fin ϱ ↦ .inr ⟨a, by omega⟩)
  let Z := A.submatrix id (fun _ : Unit ↦ .inr ⟨ϱ, by omega⟩)
  have hAcol (a : Fin (2 * ϱ + 1)) (ha : (a : ℕ) ≤ ϱ) :
      WithLp.toLp 2 (A.col (.inr a)) = v ⟨a, by omega⟩ := by
    rw [← hframe, gradedBesselFrameVector_mk]
  have hVcol (a : Fin ϱ) : V.col a = A.col (.inr ⟨a, by omega⟩) := by ext k; simp [V]
  have hZcol : Z.col () = A.col (.inr ⟨ϱ, by omega⟩) := by ext k; simp [Z]
  have hVorth : Pairwise fun a b : Fin ϱ ↦
      ⟪WithLp.toLp 2 (V.col a), WithLp.toLp 2 (V.col b)⟫_𝕜 = 0 := fun a b hab ↦ by
    dsimp only; rw [hVcol, hVcol, hAcol _ a.isLt.le, hAcol _ b.isLt.le]
    exact horth fun h ↦ hab (Fin.ext (by simpa using congrArg Fin.val h))
  have hZV : Zᴴ * V = 0 := by
    ext ⟨⟩ b; rw [← Matrix.inner_toLp_col_col, hZcol, hVcol, hAcol _ le_rfl, hAcol _ b.isLt.le]
    exact horth fun h ↦ by
      have := b.isLt; have h' := congrArg Fin.val h; dsimp at h'; omega
  have hViso : Vᴴ * gradedGram X (2 * ϱ + 1) (1 : 𝕜) * V = 0 := by
    dsimp only [V, A]
    rw [← Subgroup.coe_inv]
    exact conjTranspose_submatrix_mul_gradedGram_mul_submatrix_eq_zero (k := ϱ) (by omega) z⁻¹
  obtain ⟨W, hVJW, hWJW, hZJW, hWnorm⟩ :=
    (isHermitian_gradedGram (X := X) (s := 2 * ϱ + 1)
      (star_one (R := 𝕜))).exists_isotropic_dual_with_norm_eq_inv
      (gradedGram_mul_gradedGram (one_mul (1 : 𝕜))) V Z hVorth
      (fun a h ↦ hne ⟨a, by omega⟩
        (by rw [← hAcol ⟨a, by omega⟩ a.isLt.le, ← hVcol a, h, WithLp.toLp_zero]))
      hViso hZV
  exact ⟨W, hVJW, hWJW, hZJW, fun a ↦ by rw [hWnorm a, hVcol a, hAcol _ a.isLt.le]⟩

/-- For an odd string of length `2 * ϱ + 1`, if every Gram–Schmidt residual of the Bessel frame
of `y` has Euclidean length in `[M⁻¹, M]`, then `besselLength y ≤ (4 * ϱ + 4) * M`. -/
theorem besselLength_le_of_norm_gramSchmidt {ϱ : ℕ}
    (y : unitaryGroupOf (gradedGram X (2 * ϱ + 1) (1 : 𝕜))) {M : ℝ}
    (hlen : ∀ i : Fin ((2 * ϱ + 1 + 1) / 2),
      ‖gramSchmidt 𝕜 (gradedBesselFrameVector y) i‖ ∈ Set.Icc M⁻¹ M) :
    besselLength y ≤ (4 * (ϱ : ℝ) + 4) * M := by
  have hne_gs (i : Fin ((2 * ϱ + 1 + 1) / 2)) :=
    gramSchmidt_ne_zero i (linearIndependent_gradedBesselFrameVector y)
  have hMpos : 0 < M :=
    (norm_pos_iff.mpr (hne_gs ⟨0, by omega⟩)).trans_le (hlen ⟨0, by omega⟩).2
  have hM1 : 1 ≤ M := by
    have hinv := (hlen ⟨0, by omega⟩).1.trans (hlen ⟨0, by omega⟩).2
    nlinarith [mul_le_mul_of_nonneg_right hinv hMpos.le, inv_mul_cancel₀ hMpos.ne']
  obtain ⟨u, hframe⟩ := exists_gradedBesselFrameVector_mul_eq_gramSchmidt (one_ne_zero (α := 𝕜)) y
  let z : unitaryGroupOf (gradedGram X (2 * ϱ + 1) (1 : 𝕜)) := u.val * y
  obtain ⟨W, hVJW, hWJW, hZJW, hWnorm⟩ :=
    exists_isotropic_dual_of_ortho_frame z hframe (fun _ _ ↦ gramSchmidt_orthogonal 𝕜 _) hne_gs
  obtain ⟨q, hq_frame, hq_dual⟩ :=
    exists_gradedUnipotent_fixing_frame_dual_eq isRegular_one.left z hVJW hZJW hWJW
  have hcol : ∀ a : Fin (2 * ϱ + 1),
      ‖WithLp.toLp 2 (((q.val⁻¹ * z)⁻¹ : GL (X ⊕ Fin (2 * ϱ + 1)) 𝕜).val.col (.inr a))‖ ≤ M := by
    intro a; by_cases ha : (a : ℕ) ≤ ϱ
    · rw [hq_frame a ha, ← gradedBesselFrameVector_mk z a (by omega), hframe]
      exact (hlen ⟨a, by omega⟩).2
    · let b : Fin ϱ := ⟨2 * ϱ - a, by omega⟩
      have hab : (⟨2 * ϱ - b, by omega⟩ : Fin (2 * ϱ + 1)) = a := by ext; dsimp [b]; omega
      rw [← hab, hq_dual b, hWnorm b]
      exact inv_le_of_inv_le₀ hMpos (hlen ⟨b, by omega⟩).1
  have hlen_le : besselLength y ≤ (2 * ((2 * ϱ + 1 : ℕ) : ℝ) + 2) * M :=
    (besselLength_le_iff y).mpr ⟨⟨q.val⁻¹ * u.val,
        gradedUnipotent_le_gradedBesselGroup (mul_mem (inv_mem q.property) u.property)⟩,
      by simpa [z, mul_assoc] using norm_add_one_le_of_norm_col_inv_le (q.val⁻¹ * z) hM1 hcol⟩
  push_cast at hlen_le; linarith

/-- If the Bessel frame of `y` extends to a family `V 0, …, V (2 * ϱ)` of vectors of norm at most
`M` whose Hermitian pairings vanish for `ϱ < a`, `a + b < 2 * ϱ` and have modulus at least `1`
for `ϱ < a`, `a + b = 2 * ϱ` (the `a = ϱ` pairings follow automatically from `y` preserving
`gradedGram`), then `besselLength y ≤ (4 * ϱ + 4) * M`. -/
theorem besselLength_le_of_antidiagonal_pairing {ϱ : ℕ}
    (y : unitaryGroupOf (gradedGram X (2 * ϱ + 1) (1 : 𝕜))) {M : ℝ}
    {V : ℕ → EuclideanSpace 𝕜 (X ⊕ Fin (2 * ϱ + 1))}
    (hV : ∀ i : Fin ((2 * ϱ + 1 + 1) / 2), gradedBesselFrameVector y i = V i)
    (hM : ∀ a ≤ 2 * ϱ, ‖V a‖ ≤ M)
    (hzero : ∀ (a : ℕ) (b : Fin (ϱ + 1)), ϱ < a → a + b < 2 * ϱ →
      ⟪V a, (gradedGram X (2 * ϱ + 1) (1 : 𝕜)).toEuclideanLin (V b)⟫_𝕜 = 0)
    (hdiag : ∀ (a : ℕ) (b : Fin (ϱ + 1)), ϱ < a → a + b = 2 * ϱ →
      1 ≤ ‖⟪V a, (gradedGram X (2 * ϱ + 1) (1 : 𝕜)).toEuclideanLin (V b)⟫_𝕜‖) :
    besselLength y ≤ (4 * (ϱ : ℝ) + 4) * M := by
  let J := gradedGram X (2 * ϱ + 1) (1 : 𝕜)
  let Jequiv := Matrix.UnitaryGroup.toLinearIsometryEquiv
    (⟨J, gradedGram_one_mem_unitary⟩ : Matrix.unitaryGroup (X ⊕ Fin (2 * ϱ + 1)) 𝕜)
  have hJ (v : EuclideanSpace 𝕜 (X ⊕ Fin (2 * ϱ + 1))) : Jequiv v = J.toEuclideanLin v := by
    simp only [Jequiv, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply]
  have hϱ : ϱ < 2 * ϱ + 1 := by omega
  have hle : ϱ + 1 ≤ 2 * ϱ + 1 := by omega
  have hmid (b : Fin (ϱ + 1)) :
      ⟪V ϱ, J.toEuclideanLin (V b.val)⟫_𝕜 = J (.inr ⟨ϱ, hϱ⟩) (.inr (Fin.castLE hle b)) := by
    rw [← hV ⟨ϱ, by omega⟩, ← hV ⟨b.val, by omega⟩,
      inner_gradedBesselFrameVector_toEuclideanLin_gradedGram]
    simp only [J, gradedBesselFrameIndex_apply, Fin.castLE]
  refine besselLength_le_of_norm_gramSchmidt y fun i ↦ ?_
  have hcast : (2 * ϱ + 1 + 1) / 2 = ϱ + 1 := by omega
  have hfun : gradedBesselFrameVector y =
      (fun j : Fin (ϱ + 1) ↦ V j) ∘ Fin.castOrderIso hcast := funext fun j ↦ hV j
  rw [hfun, InnerProductSpace.gramSchmidt_comp_orderIso]
  refine Jequiv.norm_gramSchmidt_mem_Icc_of_antidiagonal_pairing hM (fun a b ha hab ↦ ?_)
    (fun a b hab ↦ ?_) (Fin.castOrderIso hcast i)
  · rw [hJ]
    rcases ha.eq_or_lt with rfl | hlt
    · rw [hmid b]
      exact gradedGram_apply_eq_zero_of_add_ne_zero (1 : 𝕜)
        (by simp only [gradedGrade_inr, Fin.val_castLE]; omega)
    · exact hzero a b hlt hab
  · rw [hJ]
    by_cases ha : a = ϱ
    · rw [ha, hmid b]
      have hb : Fin.castLE hle b = ⟨ϱ, hϱ⟩ := by ext; dsimp; omega
      simp [J, hb, gradedGram_inr_inr, Fin.rev_mid]
    · exact hdiag a b (by omega) hab

/-! ### Norm bounds in the split form -/

local notation "⌜" g "⌝" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex _ X) (BesselIndex _ X) 𝕜)

/-- **A norm bound from the columns of the inverse.** For an isometry `z` of the split form of
`diag(1_X, -1)`, if the moved frame vectors of `z` and the columns of `z⁻¹` at the dual vectors
`e*_m` have norm at most `M ≥ 1`, then `‖z‖ + 1 ≤ (4 ϱ + 4) M`. -/
theorem norm_add_one_le_of_norm_col_inv_le_of_frame {ϱ : ℕ}
    {z : unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (1 : 𝕜)))} {M : ℝ} (hM : 1 ≤ M)
    (hframe : ∀ a, ‖besselFrameVector z a‖ ≤ M)
    (hdual : ∀ m : Fin ϱ, ‖WithLp.toLp 2 (⌜z⁻¹⌝.col (Sum.inr (Sum.inr m)))‖ ≤ M) :
    ‖⌜z⌝‖ + 1 ≤ (4 * ϱ + 4) * M := by
  simp only [besselFrameVector_eq_toLp_col] at hframe
  set g := gradedSplitEquiv X ϱ
  let y := (splitGramGrading X ϱ (1 : 𝕜)).unitaryGroupEquiv z
  have hy (w : unitaryGroupOf (splitGram ϱ (middleGram (κ := X) (1 : 𝕜)))) :
      (((splitGramGrading X ϱ (1 : 𝕜)).unitaryGroupEquiv w : GL (X ⊕ Fin (2 * ϱ + 1)) 𝕜) :
        Matrix (X ⊕ Fin (2 * ϱ + 1)) (X ⊕ Fin (2 * ϱ + 1)) 𝕜) = ⌜w⌝.submatrix g g := by
    rw [Matrix.Grading.coe_unitaryGroupEquiv, splitGramGrading_indexEquiv, Equiv.symm_symm]
  have hstring (i : BesselIndex ϱ X) (hi : ∀ x : X, i ≠ Sum.inr (Sum.inl (Sum.inl x))) :
      ‖WithLp.toLp 2 (⌜z⁻¹⌝.col i)‖ ≤ M := by
    rcases i with b | ((x | u) | b)
    · simpa using hframe b.castSucc
    · exact absurd rfl (hi x)
    · simpa [BesselIndex.z] using hframe (Fin.last ϱ)
    · exact hdual b
  have hcol (a : Fin (2 * ϱ + 1)) : ‖WithLp.toLp 2 (((y⁻¹ : GL (X ⊕ Fin (2 * ϱ + 1)) 𝕜) :
      Matrix (X ⊕ Fin (2 * ϱ + 1)) (X ⊕ Fin (2 * ϱ + 1)) 𝕜).col (.inr a))‖ ≤ M := by
    have hinv : ((y⁻¹ : GL (X ⊕ Fin (2 * ϱ + 1)) 𝕜) :
        Matrix (X ⊕ Fin (2 * ϱ + 1)) (X ⊕ Fin (2 * ϱ + 1)) 𝕜) = ⌜z⁻¹⌝.submatrix g g := by
      rw [← hy, map_inv, Subgroup.coe_inv]
    rw [hinv, Matrix.col_submatrix_eq_comp, PiLp.norm_toLp_comp_equiv]
    refine hstring _ fun x hx ↦ ?_
    have := congrArg g.symm hx
    simp [g] at this
  have h := norm_add_one_le_of_norm_col_inv_le y hM hcol
  rw [hy, l2_opNorm_submatrix_equiv] at h
  push_cast at h
  linarith

end TauCeti
