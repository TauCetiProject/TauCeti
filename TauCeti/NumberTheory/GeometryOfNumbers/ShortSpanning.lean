/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.MinorCoordinates
import TauCeti.NumberTheory.GeometryOfNumbers.BoundedFrame
import TauCeti.NumberTheory.GeometryOfNumbers.LinearForms
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Spanning bounds for short combinations

A lower bound on lengths controls the Plücker norm. An upper bound on that norm then
gives a uniform length bound for a spanning set of integral combinations.

## References

These bounds control the sizes of frames in a commuting family.
This is an auxiliary step for the nondivergence argument in N. A. Shah's thesis,
Theorem 1.12, pp. 8–9, and S. G. Dani and G. A. Margulis (1993), Theorem 6.1.
-/

public section

open Set Module Matrix
open TauCeti (plucker IsIntegralVector)
open scoped Matrix.Norms.Elementwise

namespace TauCeti.Polynomial

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}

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
  have hne : x ≠ 0 := by
    intro he
    apply hz
    funext i
    simpa [x] using congrFun he i
  have hn : ‖A *ᵥ x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hb
  have hh := (h x hx hne).trans ((hc x).trans
    (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)))
  linarith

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
    refine lt_of_lt_of_le ?_ (hs _ hi (by
      intro he
      apply hz
      funext i
      simpa using congrFun he i))
    have hmul : (n + 1 : ℝ) * r = δ / (k + 1 : ℝ) :=
      mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨B, hB, hb⟩ := A.exists_intMatrix_det_ne_zero_of_forall_lt_norm_mulVec hr ht
  let C := B.map (Int.cast : ℤ → ℝ)
  have ht : Submodule.span ℝ (range C.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    apply Matrix.mulVec_surjective_iff_isUnit.mpr
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have he : C.det = (B.det : ℝ) := ((Int.castRingHom ℝ).map_det B).symm
    rw [he]
    exact_mod_cast hB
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

end TauCeti.Polynomial
