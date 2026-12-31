/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import TauCeti.NumberTheory.NumberField.CMField.QuasiSplitLattice.SymmetricSpace

/-!
# The symmetric space of the quasi-split unitary similitude group: checks

For `n = 1` the half `X⁰` of the symmetric space is a product of upper half planes, one for every
element of the CM type, that is for every real embedding of the maximal totally real subfield: the
point `z` of the upper half plane corresponds to the line spanned by `(z, 1)`. In particular `X⁰`
is the upper half plane for an imaginary quadratic field, in accordance with the dimension
`d = [F⁺ : ℚ] n² = 1`.

The scalar similitude `r ∈ ℝˣ` acts trivially on the symmetric space, so the action is not
faithful.
-/

public section

noncomputable section

open Matrix NumberField
open scoped UpperHalfPlane TensorProduct

namespace TauCeti.QuasiSplitSymmetricSpace

variable {F : Type*} [Field F] {Φ : CMType F}

/-- For `n = 1` the hermitian form is `2 Im (x₀ star x₁)`. -/
private theorem quasiSplitHermitianForm_one (x : Fin (1 + 1) → ℂ) :
    quasiSplitHermitianForm 1 x = 2 * (x 0 * star (x 1)).im := by
  rw [quasiSplitHermitianForm_apply_eq_sum]
  simp

/-- A vector spanning a positive line has a nonzero second coordinate. -/
private theorem apply_one_ne_zero {x : Fin (1 + 1) → ℂ} (h : 0 < quasiSplitHermitianForm 1 x) :
    x 1 ≠ 0 := fun h₁ ↦ by simp [quasiSplitHermitianForm_one, h₁] at h

/-- The line spanned by `(z, 1)` is positive for `z` in the upper half plane. -/
private theorem pos_of_mem_span {z : ℍ} {x : Fin (1 + 1) → ℂ} (hx : x ∈ ℂ ∙ ![(z : ℂ), 1])
    (hx₀ : x ≠ 0) : 0 < quasiSplitHermitianForm 1 x := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have ha : a ≠ 0 := by rintro rfl; simp at hx₀
  have : a * z * star a = (Complex.normSq a : ℂ) * z := by
    rw [Complex.normSq_eq_conj_mul_self, RCLike.star_def]
    ring
  simp only [quasiSplitHermitianForm_one, Pi.smul_apply, cons_val_zero, cons_val_one, smul_eq_mul,
    mul_one, this, Complex.im_ofReal_mul]
  exact mul_pos two_pos (mul_pos (Complex.normSq_pos.mpr ha) z.im_pos)

/-- For `n = 1`, the point of `X⁰` given by a point of the upper half plane for every element of
the CM type. -/
def ofUpperHalfPlane (z : Φ → ℍ) : QuasiSplitSymmetricSpace Φ 1 where
  subspace φ := ℂ ∙ ![(z φ : ℂ), 1]
  finrank_subspace _ := finrank_span_singleton fun h ↦ one_ne_zero (congrFun h 1)
  definite := .inl fun _ _ ↦ pos_of_mem_span

@[simp]
theorem subspace_ofUpperHalfPlane (z : Φ → ℍ) (φ : Φ) :
    (ofUpperHalfPlane z).subspace φ = ℂ ∙ ![(z φ : ℂ), 1] :=
  (rfl)

/-- **For `n = 1`, the half `X⁰` is a product of upper half planes.** -/
theorem bijOn_ofUpperHalfPlane :
    Set.BijOn (ofUpperHalfPlane (Φ := Φ)) Set.univ (positive Φ 1) := by
  refine ⟨fun z _ ↦ ?_, fun z _ w _ h ↦ funext fun φ ↦ UpperHalfPlane.ext ?_, fun W hW ↦ ?_⟩
  · exact mem_positive_iff.mpr fun _ _ ↦ pos_of_mem_span
  · have hz : ![(z φ : ℂ), 1] ∈ (ofUpperHalfPlane w).subspace φ := by
      rw [← h, subspace_ofUpperHalfPlane]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hz
    have h₁ : a = 1 := by simpa using congrFun ha 1
    simpa [h₁] using (congrFun ha 0).symm
  · -- a positive line is spanned by a vector `v` with `v₁ ≠ 0`, hence by `(v₀ / v₁, 1)`
    have key (φ : Φ) : ∃ z : ℍ, W.subspace φ = ℂ ∙ ![(z : ℂ), 1] := by
      have hW₀ : W.subspace φ ≠ ⊥ := Submodule.one_le_finrank_iff.mp (W.finrank_subspace φ).ge
      obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₀
      have h₁ := apply_one_ne_zero (mem_positive_iff.mp hW φ v hv hv₀)
      have hv' : (v 1)⁻¹ • v = ![v 0 / v 1, 1] := by
        ext i
        fin_cases i <;> simp [h₁, div_eq_inv_mul]
      have hmem : ![v 0 / v 1, 1] ∈ W.subspace φ := hv' ▸ Submodule.smul_mem _ _ hv
      have hne : ![v 0 / v 1, 1] ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
      have hpos := mem_positive_iff.mp hW φ _ hmem hne
      refine ⟨⟨v 0 / v 1, by simpa [quasiSplitHermitianForm_one] using hpos⟩, ?_⟩
      exact eq_span_singleton_of_mem_of_finrank_eq_one (W.finrank_subspace φ) hmem hne
    choose z hz using key
    exact ⟨z, Set.mem_univ z, QuasiSplitSymmetricSpace.ext (funext fun φ ↦ (hz φ).symm)⟩

/-- Scalar similitudes act trivially: the action of `G(ℝ)` is not faithful. -/
example [NumberField F] [IsCMField F] {n : ℕ} [NeZero n] (D : UnitarySimilitudeDatum F n) (r : ℝˣ)
    (W : QuasiSplitSymmetricSpace Φ n) : D.scalarSimilitude r • W = W := by
  ext φ x
  have hr (y : Fin (n + n) → ℂ) : (GeneralLinearGroup.map
      (AlgHom.liftEquiv ℚ ℝ F ℂ φ.val.toRatAlgHom : ℝ ⊗[ℚ] F →+* ℂ)
      (GeneralLinearGroup.scalar (Fin (n + n)) (Units.map (algebraMap ℝ (ℝ ⊗[ℚ] F)) r))).val *ᵥ y =
        ((r : ℝ) : ℂ) • y := by
    ext i
    simp [mulVec_diagonal, scalar_apply, diagonal_map]
  simp only [similitudePoints_smul_def, subspace_smul, coe_quasiSplitUnitarySimilitudeMatricesAt,
    D.similitudePointsEquivUnitarySimilitudeMatrices_scalarSimilitude, Submodule.mem_map,
    mulVecLin_apply, hr]
  refine ⟨?_, fun hx ↦ ⟨((r : ℝ) : ℂ)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact Submodule.smul_mem _ _ hy
  · exact smul_inv_smul₀ (by simp) x

end TauCeti.QuasiSplitSymmetricSpace
