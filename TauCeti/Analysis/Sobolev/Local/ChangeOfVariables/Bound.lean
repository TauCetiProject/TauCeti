/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Wkp.Norm
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables

/-!
# Bounds for the recursive Sobolev norm under change of variables

For open planar domains and `1 ≤ p ≤ ∞`, a change of variables satisfying
`TauCeti.Wkp.IsChangeOfVariables` bounds the recursive `W^{k,p}` norm of precomposition,
uniformly in the reading and the coordinate map. The scalar estimate uses the canonical
`TauCeti.Wkp.compL` and the comparison of the two Sobolev norms. For finite-dimensional
real targets, a fixed basis reconstructs the original target-valued reading.

## Main declarations

* `TauCeti.eLpNormWkp_comp_le_of_real_changeOfVariables`: the scalar estimate with
  multiplier `(k + 1) * Wkp.compLBound p k L c`.
* `TauCeti.eLpNormWkp_comp_le_of_changeOfVariables`: the finite-dimensional estimate with
  an additional factor from a fixed basis of the target.
-/

public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

/-- A change of variables of order `k` bounds the recursive Sobolev norm of a scalar reading
pulled back from its target. The estimate includes `p = 1` and `p = ∞`. -/
theorem eLpNormWkp_comp_le_of_real_changeOfVariables
    {U V : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {L c : ℝ}
    {e : ℂ → ℂ} (he : Wkp.IsChangeOfVariables k U V e L c) (u : ℂ → ℝ) :
    eLpNormWkp p U k (u ∘ e) ≤
      (k + 1 : ℝ≥0∞) * ENNReal.ofReal (Wkp.compLBound p k L c) * eLpNormWkp p V k u := by
  by_cases hu : eLpNormWkp p V k u = ⊤
  · rw [hu, ENNReal.mul_top (mul_ne_zero (by positivity)
      (ENNReal.ofReal_ne_zero_iff.2 (Wkp.compLBound_pos p k L he.pos)))]
    exact le_top
  obtain ⟨f, hf, hNorm⟩ := exists_wkp_norm_le_eLpNormWkp hu
  let g := Wkp.compL (mu := volume) he f
  have hg : Wkp.value k g =ᵐ[volume.restrict U] u ∘ e :=
    (Wkp.value_compL_ae he f).trans (he.ae_comp hf)
  rw [← eLpNormWkp_congr_ae hg]
  apply (Wkp.eLpNormWkp_value_le g).trans
  rw [mul_assoc]
  gcongr
  have h := ENNReal.ofReal_le_ofReal (Wkp.norm_compL_le he f)
  rw [ENNReal.ofReal_mul (Wkp.compLBound_nonneg p k L he.pos)] at h
  exact h.trans (by gcongr)

/-- A change of variables of order `k` bounds the recursive Sobolev norm of a reading with
finite-dimensional target. The extra factor uses a basis of the target and is independent
of the reading, the domains and the coordinate map. -/
theorem eLpNormWkp_comp_le_of_changeOfVariables
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U V : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {L c : ℝ}
    {e : ℂ → ℂ} (he : Wkp.IsChangeOfVariables k U V e L c) (u : ℂ → F) :
    let b := Module.finBasis ℝ F
    let coord := fun j ↦ LinearMap.toContinuousLinearMap (b.coord j)
    let axis := fun j ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b j)
    eLpNormWkp p U k (u ∘ e) ≤
      (∑ j, ‖axis j‖ₑ * ‖coord j‖ₑ) *
        ((k + 1 : ℝ≥0∞) * ENNReal.ofReal (Wkp.compLBound p k L c)) *
        eLpNormWkp p V k u := by
  intro b coord axis
  let _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let C : ℝ≥0∞ := (k + 1 : ℝ≥0∞) * ENNReal.ofReal (Wkp.compLBound p k L c)
  have hsum : u ∘ e = ∑ j, fun x ↦ axis j (coord j (u (e x))) := by
    funext x
    simp [axis, coord, Finset.sum_apply, Module.Basis.coord_apply, b.sum_repr]
  have hCoord (j : Fin (Module.finrank ℝ F)) :
      eLpNormWkp p U k ((coord j ∘ u) ∘ e) ≤ C * (‖coord j‖ₑ * eLpNormWkp p V k u) := by
    have hCLM : eLpNormWkp p V k (coord j ∘ u) ≤ ‖coord j‖ₑ * eLpNormWkp p V k u :=
      eLpNormWkp_clm_comp_le (coord j)
    exact (eLpNormWkp_comp_le_of_real_changeOfVariables he _).trans (by gcongr)
  calc
    _ = eLpNormWkp p U k (∑ j, fun x ↦ axis j (coord j (u (e x)))) := by rw [← hsum]
    _ ≤ ∑ j, eLpNormWkp p U k (fun x ↦ axis j (coord j (u (e x)))) :=
        eLpNormWkp_sum_le (Fact.out : 1 ≤ p)
    _ ≤ ∑ j, ‖axis j‖ₑ * (C * (‖coord j‖ₑ * eLpNormWkp p V k u)) :=
        Finset.sum_le_sum fun j _ ↦
          (eLpNormWkp_clm_comp_le (axis j)).trans (by gcongr; exact hCoord j)
    _ = (∑ j, ‖axis j‖ₑ * ‖coord j‖ₑ) * C * eLpNormWkp p V k u := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

end TauCeti
