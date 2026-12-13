/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Frequency.Cutoff
public import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Normed.Module.Multilinear.Basic
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.IteratedFDeriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds

/-!
# Cut-off homogeneous symbols and their symbol estimates

A homogeneous symbol `a : HomogeneousSymbol X E V W m` need not be smooth at the zero frequency.
Multiplying by a frequency cutoff `χ : FrequencyCutoff E`, which vanishes near `ξ = 0` and equals
`1` for `‖ξ‖ ≥ 2`, produces a smooth function `χ(ξ) • a(x, ξ)` on the whole space `X × E` that
satisfies the symbol estimates of order `m` on a proper frequency space.

## Main results

* `TauCeti.HomogeneousSymbol.contDiff_comp_inv_smul_snd_smul_coefficient`: for any scale `R`, the
  rescaled cut-off term `χ(ξ / R) • a(x, ξ)` is smooth on all of `X × E`.
* `TauCeti.HomogeneousSymbol.contDiff_smul_coefficient`: the cut-off term `χ(ξ) • a(x, ξ)` is
  smooth on all of `X × E`.
* `TauCeti.HomogeneousSymbol.exists_norm_iteratedFDeriv_smul_coefficient_le`: on a proper
  frequency space, `χ(ξ) • a(x, ξ)` satisfies the symbol estimates of order `m` with weight
  `⟨ξ⟩ ^ (m - l) = (1 + ‖ξ‖ ^ 2) ^ ((m - l) / 2)`.
* `TauCeti.HomogeneousSymbol.exists_norm_iteratedFDeriv_sub_smul_coefficient_le`: changing the
  cutoff changes the cut-off term by a smoothing function, whose derivatives are bounded by every
  power of `⟨ξ⟩`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (1.17).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* R. B. Melrose, *Introduction to Microlocal Analysis*, Chapter 2.
-/

public section

open scoped ContDiff Topology

namespace TauCeti

namespace HomogeneousSymbol

variable {X E V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ} (a : HomogeneousSymbol X E V W m)

/-- For a frequency cutoff `χ` and a scale `R`, the cut-off term `χ(ξ / R) • a(x, ξ)` is smooth on
the whole space, including the zero frequency. -/
theorem contDiff_comp_inv_smul_snd_smul_coefficient (χ : FrequencyCutoff E) (R : ℝ) :
    ContDiff ℝ ∞ fun p : X × E ↦ χ (R⁻¹ • p.2) • a.coefficient p := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases eq_or_ne p.2 0 with h | h
  · -- Near the zero frequency the cutoff, hence the product, vanishes identically.
    exact (contDiffAt_const (c := (0 : V →L[ℂ] W))).congr_of_eventuallyEq
      (χ.comp_inv_smul_snd_smul_eventuallyEq_zero R a.coefficient (by simp [h]))
  · exact (χ.contDiff_comp_inv_smul_snd R).contDiffAt.smul (a.contDiffAt_coefficient h)

/-- For a frequency cutoff `χ`, the cut-off term `χ(ξ) • a(x, ξ)` is smooth on the whole space,
including the zero frequency. -/
theorem contDiff_smul_coefficient (χ : FrequencyCutoff E) :
    ContDiff ℝ ∞ fun p : X × E ↦ χ p.2 • a.coefficient p := by
  simpa using a.contDiff_comp_inv_smul_snd_smul_coefficient χ 1

/-- On a proper frequency space, the cut-off term `χ(ξ) a(x, ξ)` of a homogeneous symbol of
degree `m` satisfies the symbol estimates of order `m`: its derivatives in `j` position
directions and `l` frequency directions are bounded by `C ⟨ξ⟩ ^ (m - l)` for positions in a
compact set and every frequency. -/
theorem exists_norm_iteratedFDeriv_smul_coefficient_le [ProperSpace E] (χ : FrequencyCutoff E)
    {K : Set X} (hK : IsCompact K) (j l : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ (ξ : E) (u : Fin j → X) (w : Fin l → E),
      ‖iteratedFDeriv ℝ (j + l) (fun p : X × E ↦ χ p.2 • a.coefficient p) (x, ξ)
          (Fin.append (fun i ↦ (u i, 0)) (fun i ↦ (0, w i)))‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - l) / 2) * (∏ i, ‖u i‖) * ∏ i, ‖w i‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := ((a.contDiff_smul_coefficient χ).of_le (mod_cast le_top) :
    ContDiff ℝ (j + l) _).exists_norm_iteratedFDeriv_le_one_add_norm_sq_rpow_of_norm_le hK 2 (m - l)
  obtain ⟨C₂, hC₂, h₂⟩ := a.exists_norm_iteratedFDeriv_le hK j l
  refine ⟨max C₁ (C₂ * 2 ^ (|m - l| / 2)), le_max_of_le_left hC₁, fun x hx ξ u w ↦ ?_⟩
  have hprod : 0 ≤ (∏ i, ‖u i‖) * ∏ i, ‖w i‖ := by positivity
  rw [mul_assoc _ (∏ i, ‖u i‖)]
  rcases le_or_gt ‖ξ‖ 2 with hξ | hξ
  · -- Near the zero frequency the cut-off term is smooth, so compactness bounds it.
    refine ((iteratedFDeriv ℝ (j + l) (fun p : X × E ↦ χ p.2 • a.coefficient p)
      (x, ξ)).norm_apply_append_prod_le u w).trans ?_
    refine mul_le_mul_of_nonneg_right ((h₁ x hx ξ hξ).trans ?_) hprod
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- At large frequencies the cut-off term agrees with the homogeneous symbol.
    have hξ0 : ξ ≠ 0 := norm_pos_iff.mp (two_pos.trans hξ)
    have heq : (fun p : X × E ↦ χ p.2 • a.coefficient p) =ᶠ[𝓝 (x, ξ)] a.coefficient := by
      filter_upwards [continuous_snd.continuousAt.eventually
        (χ.eventuallyEq_one_of_two_lt_norm hξ)] with q hq
      simp [hq]
    rw [heq.iteratedFDeriv ℝ (j + l) |>.eq_of_nhds]
    refine (h₂ x hx ξ hξ0 u w).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hprod
    calc C₂ * ‖ξ‖ ^ (m - l) ≤ C₂ * (2 ^ (|m - l| / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m - l) / 2)) :=
          mul_le_mul_of_nonneg_left (by
            simpa only [abs_norm] using Real.abs_rpow_le_two_rpow_mul_one_add_sq_rpow (t := ‖ξ‖)
              (by rw [abs_norm]; linarith) (m - l)) hC₂
      _ = C₂ * 2 ^ (|m - l| / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m - l) / 2) := by ring
      _ ≤ max C₁ (C₂ * 2 ^ (|m - l| / 2)) * (1 + ‖ξ‖ ^ 2) ^ ((m - l) / 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- On a proper frequency space, changing the frequency cutoff changes the cut-off term of a
homogeneous symbol by a smoothing term: for positions in a compact set, every derivative of the
difference is bounded by `C ⟨ξ⟩ ^ r`, for every real `r`. -/
theorem exists_norm_iteratedFDeriv_sub_smul_coefficient_le [ProperSpace E]
    (χ χ' : FrequencyCutoff E) {K : Set X} (hK : IsCompact K) (k : ℕ) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ : E,
      ‖iteratedFDeriv ℝ k
          (fun p : X × E ↦ χ p.2 • a.coefficient p - χ' p.2 • a.coefficient p) (x, ξ)‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (r / 2) := by
  obtain ⟨C, hC, h⟩ := (((a.contDiff_smul_coefficient χ).sub
    (a.contDiff_smul_coefficient χ')).of_le (mod_cast le_top) :
      ContDiff ℝ k _).exists_norm_iteratedFDeriv_le_one_add_norm_sq_rpow_of_norm_le hK 2 r
  refine ⟨C, hC, fun x hx ξ ↦ ?_⟩
  rcases le_or_gt ‖ξ‖ 2 with hξ | hξ
  · exact h x hx ξ hξ
  · -- Outside the ball of radius `2` both cutoffs equal `1`, so the difference vanishes nearby.
    have heq : (fun p : X × E ↦ χ p.2 • a.coefficient p - χ' p.2 • a.coefficient p)
        =ᶠ[𝓝 (x, ξ)] 0 := by
      filter_upwards [continuous_snd.continuousAt.eventually
          (χ.eventuallyEq_one_of_two_lt_norm hξ),
        continuous_snd.continuousAt.eventually (χ'.eventuallyEq_one_of_two_lt_norm hξ)]
        with q hq hq'
      simp [hq, hq']
    rw [heq.iteratedFDeriv ℝ k |>.eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    positivity

end HomogeneousSymbol

end TauCeti
