/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RationalFramePeriod
import TauCeti.LinearAlgebra.Matrix.Block.Congruence
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.QuasiReflection

/-!
# Complementary unitary groups as rational frame stabilizers

In an orthogonal sum, the last columns of a rational unitary matrix give a frame
isometric to the second summand. Conjugation by the matrix identifies the rational
points of the first summand with the stabilizer used in the unfolded Gram period.
Witt extension supplies such a matrix for every frame with the prescribed Gram matrix.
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
  let e := (V.sum W).rationalEmbedding
  have key (δ : unitaryGroupOf (V.sum W).gram) :=
    V.toCols₂_eq_iff_exists_rationalEmbedding_inv_mul_eq_sumHom W γ (δ * γ)
  simp only [Subgroup.coe_mul, Units.val_mul, toCols₂_mul, map_mul, ← mul_assoc] at key
  rw [mem_rationalFrameStabilizer_iff]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    exact (key δ).mp hδ.symm
  · rintro ⟨u, hu⟩
    let v : unitaryGroupOf (V.sum W).gram :=
      ⟨fromBlocksGL ((u : GL ι E), (1 : GL κ E)), by
        rw [gram_sum]
        exact fromBlocksGL_mem_unitaryGroupOf_iff.mpr ⟨u.property, Subgroup.one_mem _⟩⟩
    have hv : e v = adelicUnitaryGroup.sumHom E s t (V.rationalEmbedding u, 1) := by
      rw [← map_one W.rationalEmbedding]
      exact V.rationalEmbedding_sum W (γ := u) (γ' := 1) rfl
    have he : e (γ * v * γ⁻¹) = h := by
      rw [map_mul, map_mul, map_inv, hv, ← hu]
      change e γ * ((e γ)⁻¹ * h * e γ) * (e γ)⁻¹ = h
      group
    refine ⟨_, ?_, he⟩
    apply Eq.symm
    apply (key _).mpr
    exact ⟨u, by rw [show (V.sum W).rationalEmbedding _ = h from he, hu]⟩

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
    rw [show Y = fromRows 0 1 from rfl, toCols₂_eq_fromRows_iff]
    simp
  refine ⟨γ, ?_⟩
  rw [MulAction.subgroup_smul_def, GeneralLinearGroup.smul_def, ← h1,
    ← toCols₂_mul, Matrix.mul_one]
  exact ⟨rfl, V.mem_rationalFrameStabilizer_toCols₂_iff W γ⟩

end TauCeti.FramedHermitianSpace
