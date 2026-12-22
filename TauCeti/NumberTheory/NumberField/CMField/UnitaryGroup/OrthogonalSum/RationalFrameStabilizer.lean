/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RationalFramePeriod
import TauCeti.LinearAlgebra.Matrix.Block.Congruence
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.OrthogonalSum
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.QuasiReflection

/-!
# Complementary unitary groups as rational frame stabilizers

In an orthogonal sum, the last columns of a rational unitary matrix give a frame
isometric to the second summand. Conjugation by the matrix identifies the rational
points of the first summand with the stabilizer used in the unfolded Gram period.
Witt extension supplies such a matrix for every frame with the prescribed Gram matrix.
No conjugation is needed for the standard frames of the summands: the stabilizer of the first
columns `(1; 0)` of the identity is the group of rational points of the second summand, and that
of the last columns `(0; 1)` is the group of rational points of the first summand.

## Attribution

`TauCeti.FramedHermitianSpace.rationalFrameStabilizer_fromRows_one_zero` follows
`New.Exchange.mem_map_sum_iff_fixes_cols` in `src/New/Determinant/Exchange/LargeTriple.lean`, and
`TauCeti.FramedHermitianSpace.rationalFrameStabilizer_fromRows_zero_one` is adapted from
`New.SiegelWeil.mem_map_Gamma_secondBlock` in `src/Lib/Weil/Periods/DescentVanishing.lean`, of
the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix NumberField MulAction
open scoped MatrixGroups

namespace TauCeti.FramedHermitianSpace

variable {E ι κ : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s : ι → ℤˣ} {t : κ → ℤˣ} (V : FramedHermitianSpace E s) (W : FramedHermitianSpace E t)

/-- The stabilizer of the last columns of a rational unitary matrix is the conjugate
of the complementary block of rational points. -/
theorem mem_rationalFrameStabilizer_toCols₂_iff
    (γ : unitaryGroupOf (V.sum W).gram) (h : adelicUnitaryGroup E (Sum.elim s t)) :
    h ∈ (V.sum W).rationalFrameStabilizer
        ((γ : GL (ι ⊕ κ) E) : Matrix (ι ⊕ κ) (ι ⊕ κ) E).toCols₂ ↔
      ∃ u : unitaryGroupOf V.gram,
        ((V.sum W).rationalEmbedding γ)⁻¹ * h * (V.sum W).rationalEmbedding γ =
          adelicUnitaryGroup.sumHom E s t (V.rationalEmbedding u, 1) := by
  have key (δ : unitaryGroupOf (V.sum W).gram) :=
    V.toCols₂_eq_iff_exists_rationalEmbedding_inv_mul_eq_sumHom W γ (δ * γ)
  simp only [Subgroup.coe_mul, Units.val_mul, toCols₂_mul, map_mul, ← mul_assoc] at key
  simp only [mem_rationalFrameStabilizer_iff, MulAction.subgroup_smul_def,
    GeneralLinearGroup.smul_def]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    exact (key δ).mp hδ.symm
  · rintro ⟨u, hu⟩
    have huV : V.rationalEmbedding u ∈ V.rationalPoints := by
      rw [rationalPoints_def, MonoidHom.mem_range]
      exact ⟨u, rfl⟩
    have hmem : adelicUnitaryGroup.sumHom E s t (V.rationalEmbedding u, 1) ∈
        (V.sum W).rationalPoints :=
      V.map_sumHom_prod_rationalPoints_le W
        ⟨(V.rationalEmbedding u, 1), ⟨huV, W.rationalPoints.one_mem⟩, rfl⟩
    rw [rationalPoints_def, MonoidHom.mem_range] at hmem
    obtain ⟨v, hv⟩ := hmem
    have he : (V.sum W).rationalEmbedding (γ * v * γ⁻¹) = h := by
      rw [map_mul, map_mul, map_inv, hv, ← hu]
      group
    refine ⟨_, ?_, he⟩
    exact ((key _).mpr ⟨u, by rw [he, hu]⟩).symm

/-- The rational stabilizer of the standard frame of the second summand is the group of rational
points of the first summand. -/
theorem rationalFrameStabilizer_fromRows_zero_one :
    (V.sum W).rationalFrameStabilizer (fromRows 0 1 : Matrix (ι ⊕ κ) κ E) =
      V.rationalPoints.map ((adelicUnitaryGroup.sumHom E s t).comp (MonoidHom.inl _ _)) := by
  have h1 : ((1 : GL (ι ⊕ κ) E) : Matrix (ι ⊕ κ) (ι ⊕ κ) E).toCols₂ = fromRows 0 1 := by
    rw [toCols₂_eq_fromRows_iff]
    simp
  ext h
  have key := V.mem_rationalFrameStabilizer_toCols₂_iff W 1 h
  rw [OneMemClass.coe_one, h1, map_one, inv_one, one_mul, mul_one] at key
  rw [key, rationalPoints_def]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨_, ⟨u, rfl⟩, hu.symm⟩
  · rintro ⟨_, ⟨u, rfl⟩, hu⟩
    exact ⟨u, hu.symm⟩

/-- Every frame with Gram matrix that of the second summand admits a single rational
unitary completion identifying its whole stabilizer with the first block. -/
theorem exists_conj_rationalFrameStabilizer_of_gram_eq
    (X : Matrix (ι ⊕ κ) κ E) (hX : Xᴴ * (V.sum W).gram * X = W.gram) :
    ∃ γ : unitaryGroupOf (V.sum W).gram,
      ((γ : GL (ι ⊕ κ) E) : Matrix (ι ⊕ κ) (ι ⊕ κ) E).toCols₂ = X ∧ ∀ h,
      h ∈ (V.sum W).rationalFrameStabilizer X ↔
        ∃ u : unitaryGroupOf V.gram,
          ((V.sum W).rationalEmbedding γ)⁻¹ * h * (V.sum W).rationalEmbedding γ =
            adelicUnitaryGroup.sumHom E s t (V.rationalEmbedding u, 1) := by
  let Y : Matrix (ι ⊕ κ) κ E := fromRows 0 1
  have hY : Yᴴ * (V.sum W).gram * Y = W.gram := by
    simp [Y, gram_sum, conjTranspose_fromRows_mul_fromBlocks_mul_fromRows]
  have horb : X ∈ orbit (unitaryGroupOf (V.sum W).gram) Y := by
    rw [unitaryGroupOf.orbit_eq_gramFiber_of_isUnit
      (TauCeti.NumberField.IsCMField.exists_star_ne_self E) (V.sum W).isHermitian_gram
      (Nondegenerate.of_det_ne_zero
        ((isUnit_iff_isUnit_det _).mp (V.sum W).isUnit_gram).ne_zero).separatingLeft Y
      (hY.symm ▸ W.isUnit_gram)]
    exact hX.trans hY.symm
  obtain ⟨γ, rfl⟩ := mem_orbit_iff.mp horb
  have h1 : (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) E).toCols₂ = Y := by
    unfold Y
    rw [toCols₂_eq_fromRows_iff]
    simp
  refine ⟨γ, ?_⟩
  rw [MulAction.subgroup_smul_def, GeneralLinearGroup.smul_def, ← h1,
    ← toCols₂_mul, Matrix.mul_one]
  exact ⟨rfl, V.mem_rationalFrameStabilizer_toCols₂_iff W γ⟩

/-- The rational stabilizer of the first columns `(1; 0)` in an orthogonal sum `V ⊕ W` consists of
the rational points of the second summand `W`. -/
theorem rationalFrameStabilizer_fromRows_one_zero :
    (V.sum W).rationalFrameStabilizer (fromRows 1 0 : Matrix (ι ⊕ κ) ι E) =
      W.rationalPoints.map ((adelicUnitaryGroup.sumHom E s t).comp (MonoidHom.inr _ _)) := by
  have h_cols (γ : GL (ι ⊕ κ) E) : (γ : Matrix (ι ⊕ κ) (ι ⊕ κ) E) *
      (fromRows 1 0 : Matrix (ι ⊕ κ) ι E) = (γ : Matrix (ι ⊕ κ) (ι ⊕ κ) E).toCols₁ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hA : IsLeftRegular V.gram := V.isUnit_gram.isRegular.left
  ext g
  rw [mem_rationalFrameStabilizer_iff, rationalPoints_def]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [MulAction.subgroup_smul_def, GeneralLinearGroup.smul_def, h_cols] at hγ
    obtain ⟨u, hu⟩ := (unitaryGroupOf.mem_range_fromBlocksInr_iff hA
      (g := ⟨γ, by rw [← gram_sum V W]; exact γ.property⟩)).2 hγ
    refine ⟨_, ⟨u, rfl⟩, ?_⟩
    have h := rationalEmbedding_sum V W (δ := γ) (γ := 1) (γ' := u)
      ((congrArg Subtype.val hu).symm.trans (unitaryGroupOf.coe_fromBlocksInr u))
    rw [h, map_one]
    rfl
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨⟨fromBlocksGL (1, u), by
      rw [gram_sum]; exact fromBlocksGL_mem_unitaryGroupOf_iff.2 ⟨one_mem _, u.property⟩⟩, ?_, ?_⟩
    · rw [MulAction.subgroup_smul_def, GeneralLinearGroup.smul_def]
      simp [fromBlocks_mul_fromRows]
    · rw [rationalEmbedding_sum V W (γ := 1) (γ' := u) rfl, map_one]
      rfl

end TauCeti.FramedHermitianSpace
