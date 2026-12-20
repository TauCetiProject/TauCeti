/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.PluckerPath
public import TauCeti.Analysis.Normed.Module.Plucker
import TauCeti.Analysis.Normed.Group.Pi
public import TauCeti.MeasureTheory.Polynomial.Norm
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.NumberTheory.GeometryOfNumbers.BoundedFrame
import TauCeti.NumberTheory.GeometryOfNumbers.LinearForms

/-!
# Maximal minors and short lattice frames

Projection to the rows of a maximal minor distorts the max norm
by at most the number of columns. Apply the box estimates in these coordinates.
-/

public section

open Set Module Matrix TauCeti.Polynomial
open TauCeti (plucker plucker_ne_zero_iff plucker_apply IsIntegralVector)
open Set.powersetCard
open scoped Matrix.Norms.Elementwise

namespace Polynomial

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}

/-- A selection of coordinates can repeat or reorder columns. In either case
the determinant is bounded by the maximum over increasing selections. -/
theorem norm_selected_det_le (v : Fin k → ι → ℝ) (r : Fin k → ι) :
    ‖(Matrix.of fun i j ↦ v j (r i)).det‖ ≤ ‖plucker v‖ := by
  rw [← Matrix.det_transpose]
  by_cases hr : Function.Injective r
  · let e : Fin k ↪ ι := ⟨r, hr⟩
    obtain ⟨σ, hσ⟩ := (Matrix.of v).exists_det_submatrix_eq_sign_mul_plucker e
    change ‖((Matrix.of v).submatrix id e).det‖ ≤ _
    rw [hσ, norm_mul]
    have hu : ‖(σ.sign : ℝ)‖ = 1 := by
      rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
    rw [hu, one_mul]
    exact norm_le_pi_norm (plucker v) _
  obtain ⟨i, j, he, hn⟩ := Function.not_injective_iff.mp hr
  rw [Matrix.det_zero_of_column_eq hn (by intro l; simp [he]), norm_zero]
  exact norm_nonneg _

/-- A maximal minor gives coordinates with bounded inverse on the span. -/
theorem exists_minor_coordinates {v : Fin k → ι → ℝ} (hv : LinearIndependent ℝ v) :
    ∃ A : Matrix (Fin k) (Fin k) ℝ, A.det ≠ 0 ∧ |A.det| = ‖plucker v‖ ∧
      ∀ x : Fin k → ℝ, ‖Fintype.linearCombination ℝ v x‖ ≤ (k : ℝ) * ‖A *ᵥ x‖ := by
  have hnz := (plucker_ne_zero_iff v).mpr hv
  have : Nonempty (Set.powersetCard ι k) := ⟨(Function.ne_iff.mp hnz).choose⟩
  obtain ⟨s, hs⟩ := Pi.exists_norm_apply_eq_norm (plucker v)
  let r : Fin k → ι := ofFinEmbEquiv.symm s
  let A := Matrix.of fun i j ↦ v j (r i)
  have ha : |A.det| = ‖plucker v‖ := by
    rw [← Real.norm_eq_abs, ← Matrix.det_transpose]
    rw [plucker_apply] at hs
    exact hs
  have hp := norm_pos_iff.mpr hnz
  have hn : 0 < |A.det| := ha.symm ▸ hp
  refine ⟨A, abs_pos.mp hn, ha, ?_⟩
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let y (j : Fin k) := v j i
  have hc (j) : ‖Aᵀ.cramer y j‖ ≤ |A.det| := by
    have he : A.updateRow j y = Matrix.of fun p q ↦ v q (Function.update r j i p) := by
      ext p q
      by_cases h : p = j <;> simp [h, A, y, Function.update_apply]
    rw [Matrix.cramer_apply, Matrix.updateCol_transpose, det_transpose, he, ha]
    exact norm_selected_det_le v (Function.update r j i)
  have he : (Fintype.linearCombination ℝ v x) i = x ⬝ᵥ y := by
    simp [Fintype.linearCombination_apply, dotProduct, y]
  rw [he]
  apply le_of_mul_le_mul_left _ hn
  have he' : A.det * (x ⬝ᵥ y) = (A *ᵥ x) ⬝ᵥ Aᵀ.cramer y := by
    rw [← Matrix.vecMul_transpose A x, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_cramer, det_transpose, dotProduct_smul, smul_eq_mul]
  rw [← Real.norm_eq_abs, ← norm_mul, he', dotProduct]
  apply (norm_sum_le _ _).trans
  rw [show ‖A.det‖ * (k * ‖A *ᵥ x‖) =
    ∑ _ : Fin k, ‖A *ᵥ x‖ * |A.det| by simp [Real.norm_eq_abs]; ring]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_mul (norm_le_pi_norm _ _) (hc j) (norm_nonneg _) (norm_nonneg _)

omit [Fintype ι] [LinearOrder ι] in
/-- A nonzero coordinate vector gives a nonzero linear combination. -/
theorem combination_ne_zero {v : Fin k → ι → ℝ} (hv : LinearIndependent ℝ v)
    {x : Fin k → ℝ} (hx : x ≠ 0) : Fintype.linearCombination ℝ v x ≠ 0 := by
  rw [Fintype.linearCombination_apply]
  exact fun he ↦ hx (_root_.funext (Fintype.linearIndependent_iff.mp hv x he))

omit [Fintype ι] [LinearOrder ι] in
/-- An integral linear combination belongs to the additive group of the columns. -/
theorem combination_mem {v : Fin k → ι → ℝ} {L : Submodule ℤ (ι → ℝ)}
    (hv : ∀ i, v i ∈ L) {x : Fin k → ℝ} (hx : IsIntegralVector x) :
    Fintype.linearCombination ℝ v x ∈ L := by
  rw [Fintype.linearCombination_apply]
  apply L.sum_mem
  intro i _
  rw [TauCeti.isIntegralVector_iff] at hx
  obtain ⟨z, hz⟩ := hx i
  rw [← hz, Int.cast_smul_eq_zsmul]
  exact L.smul_mem _ (hv i)

private theorem intCast_ne_zero {z : Fin k → ℤ} (hz : z ≠ 0) :
    (fun i ↦ (z i : ℝ)) ≠ 0 :=
  fun e ↦ hz (_root_.funext fun i ↦ Int.cast_eq_zero.mp (congrFun e i))

/-- A sufficiently large lower bound on lengths forces a large minor. -/
theorem one_le_norm_plucker_of_lower_bound {v : Fin k → ι → ℝ} (hv : LinearIndependent ℝ v)
    (h : ∀ x : Fin k → ℝ, IsIntegralVector x → x ≠ 0 →
      (k : ℝ) + 1 ≤ ‖Fintype.linearCombination ℝ v x‖) : 1 ≤ ‖plucker v‖ := by
  obtain ⟨A, ha, he, hc⟩ := exists_minor_coordinates hv
  by_contra! hsmall
  have : Nonempty (Fin k) := by
    by_contra! hk
    rw [← he, det_isEmpty, abs_one] at hsmall
    exact lt_irrefl _ hsmall
  obtain ⟨z, hz, hb⟩ := A.exists_ne_zero_int_abs_sum_mul_le ha
    (a := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (by simpa only [Finset.prod_const_one, he] using hsmall.le)
  let x := fun i ↦ (z i : ℝ)
  have hx : IsIntegralVector x := by
    rw [TauCeti.isIntegralVector_iff]
    exact fun i ↦ ⟨z i, rfl⟩
  have hne : x ≠ 0 := intCast_ne_zero hz
  have hn : ‖A *ᵥ x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hb
  have hh := (h x hx hne).trans ((hc x).trans
    (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)))
  linarith

private theorem span_intMatrix_col_eq_top {B : Matrix (Fin k) (Fin k) ℤ} (hB : B.det ≠ 0) :
    Submodule.span ℝ (range (B.map (Int.cast : ℤ → ℝ)).col) = ⊤ := by
  let C := B.map (Int.cast : ℤ → ℝ)
  have hi : LinearIndependent ℝ C.col := by
    rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change ((Int.castRingHom ℝ).mapMatrix B).det ≠ 0
    rw [← RingHom.map_det]
    change (B.det : ℝ) ≠ 0
    exact_mod_cast hB
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hi, finrank_pi]

/-- For frames of fixed size, a bounded minor norm and a lower bound on lengths
give uniformly short integral combinations whose coefficients span the domain. -/
theorem exists_short_spanning_bound (ι : Type*) [Fintype ι] [LinearOrder ι] (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ v : Fin k → ι → ℝ, LinearIndependent ℝ v → ‖plucker v‖ ≤ 1 →
      (∀ x : Fin k → ℝ, IsIntegralVector x → x ≠ 0 →
        δ ≤ ‖Fintype.linearCombination ℝ v x‖) →
      Submodule.span ℝ {x | IsIntegralVector x ∧ ‖Fintype.linearCombination ℝ v x‖ ≤ M} = ⊤ := by
  let n := max 1 (Fintype.card (Fin k) - 1)
  let r := δ / (k + 1 : ℝ) / (n + 1)
  have hr : 0 < r := by unfold r; positivity
  let M := max (1 / r ^ (Fintype.card (Fin k) - 1)) r
  have hM : 0 ≤ M := hr.le.trans (le_max_right _ _)
  refine ⟨k * M + 1, by positivity, ?_⟩
  intro v hv hdet h
  obtain ⟨A, _, he, hc⟩ := exists_minor_coordinates hv
  have hs (x : Fin k → ℝ) (hx : IsIntegralVector x) (hne : x ≠ 0) :
      δ / (k + 1 : ℝ) ≤ ‖A *ᵥ x‖ := by
    apply (div_le_iff₀ (by positivity : 0 < (k + 1 : ℝ))).mpr
    have h' := (h x hx hne).trans (hc x)
    nlinarith [norm_nonneg (A *ᵥ x)]
  have ht (z : Fin k → ℤ) (hz : z ≠ 0) :
      n * r < ‖A *ᵥ (fun i ↦ (z i : ℝ))‖ := by
    have hi : IsIntegralVector (fun i ↦ (z i : ℝ)) := by
      rw [TauCeti.isIntegralVector_iff]
      exact fun i ↦ ⟨z i, rfl⟩
    refine lt_of_lt_of_le ?_ (hs _ hi (intCast_ne_zero hz))
    have hmul : (n + 1 : ℝ) * r = δ / (k + 1 : ℝ) :=
      mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨B, hB, hb⟩ := A.exists_intMatrix_det_ne_zero_of_forall_lt_norm_mulVec hr ht
  let C := B.map (Int.cast : ℤ → ℝ)
  have ht := span_intMatrix_col_eq_top hB
  apply top_unique
  rw [← ht]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  refine ⟨?_, (hc _).trans ?_⟩
  · rw [TauCeti.isIntegralVector_iff]
    exact fun i ↦ ⟨B i j, rfl⟩
  have hl : ‖A *ᵥ C.col j‖ ≤ M :=
    (pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ by
      rw [Real.norm_eq_abs]
      refine (hb i j).trans ?_
      split
      · exact (div_le_div_of_nonneg_right (he.trans_le hdet) (by positivity)).trans
          (le_max_left _ _)
      · exact le_max_right ..
  exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans (by linarith)

/-- A single bound works for every frame in a fixed ambient space. -/
theorem exists_uniform_spanning_bound (ι : Type*) [Fintype ι] [LinearOrder ι] {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {k : ℕ} (v : Fin k → ι → ℝ), LinearIndependent ℝ v →
      ‖plucker v‖ ≤ 1 →
      (∀ x : Fin k → ℝ, IsIntegralVector x → x ≠ 0 →
        δ ≤ ‖Fintype.linearCombination ℝ v x‖) →
      Submodule.span ℝ {x | IsIntegralVector x ∧ ‖Fintype.linearCombination ℝ v x‖ ≤ M} = ⊤ := by
  choose M hm hh using fun k ↦ exists_short_spanning_bound ι k hδ
  obtain ⟨R, hR⟩ := ((finite_Iic (Fintype.card ι)).image M).bddAbove
  refine ⟨R, (hm 0).trans_le (hR ⟨0, Nat.zero_le _, rfl⟩), ?_⟩
  intro k v hv hdet h
  have hk := hv.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_pi] at hk
  apply top_unique
  rw [← hh k v hv hdet h]
  exact Submodule.span_mono fun _ hx ↦ ⟨hx.1, hx.2.trans (hR ⟨k, hk, rfl⟩)⟩

end Polynomial
