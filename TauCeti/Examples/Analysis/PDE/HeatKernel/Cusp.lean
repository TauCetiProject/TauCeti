/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Cusp
public import TauCeti.Analysis.PDE.HeatKernel.Zygmund

/-!
# The heat flow of the cusp in `𝒞^{1/2}(ℝ)`

On `ℝ`, the cusp `|x|^{1/2}` truncated at height `1`, `f(x) = min (|x|^{1/2}) 1`, is a bounded
`1/2`-Hölder function, so for every Littlewood–Paley bump `φ` it is an element of the
Hölder–Zygmund space `𝒞^{1/2} = B^{1/2}_{∞,∞}(ℝ)`. Its weighted blocks `2^{j/2} ‖Δⱼ f‖_∞` are
bounded but do not tend to zero. So there is a constant `c > 0` such that

* `‖e^{tΔ} f - f‖_{𝒞^{1/2}} ≥ c` for every `t > 0`, although each `e^{tΔ} f` lies in every `𝒞^s`;
* `‖f - v‖_{𝒞^{1/2}} ≥ c` for every `v` in the little Hölder–Zygmund space `c^{1/2}`, the closure
  of the Schwartz functions in `𝒞^{1/2}`.

In particular `e^{tΔ} f` does not tend to `f` in `𝒞^{1/2}` as `t → 0`: the heat semigroup, which is
strongly continuous on `c^{1/2}` (`TauCeti.BesovSpace.tendsto_heatSemigroup_of_mem_littleBesov`),
is not strongly continuous on `𝒞^{1/2}`, and it fails to be at `f` uniformly in time.

## Main declarations

* `TauCeti.Examples.HeatFlowCusp.cusp`: the truncated cusp `TauCeti.HolderSpace.truncatedCusp`, as
  an element of `𝒞^{1/2}`.
* `TauCeti.Examples.HeatFlowCusp.exists_pos_forall_le_norm_heatSemigroup_sub_cusp`: the heat flow
  of the cusp, and every element of `c^{1/2}`, stay at distance at least `c > 0` from it.
* `TauCeti.Examples.HeatFlowCusp.not_tendsto_heatSemigroup_cusp`: the heat flow of the cusp does
  not tend to it.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.7.
-/

public section

noncomputable section

open Filter Metric
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.HeatFlowCusp

/-- The truncated cusp `x ↦ min (|x| ^ (1/2)) 1` on `ℝ`, with complex values, as an element of the
Hölder–Zygmund space `𝒞^{1/2} = B^{1/2}_{∞,∞}(ℝ)`. -/
def cusp (φ : ContDiffBump (0 : ℝ)) : BesovSpace ℂ φ ((1 / 2 : ℝ≥0) : ℝ) ∞ ∞ :=
  BesovSpace.ofHolderSpace ℂ φ (1 / 2)
    (HolderSpace.truncatedCusp (E := ℝ) (by norm_num) 1)

/-- Near `0` the norm of the truncated cusp is the cusp. -/
private theorem eqOn_norm_truncatedCusp :
    Set.EqOn (fun x ↦ ‖(HolderSpace.truncatedCusp (E := ℝ) (α := 1 / 2) (by norm_num)
        (1 : ℂ)).toBoundedContinuousFunction x‖)
      (fun x ↦ ‖x‖ ^ ((1 / 2 : ℝ≥0) : ℝ)) (ball 0 1) := fun x hx ↦ by
  simpa only [HolderSpace.toBoundedContinuousFunction_apply] using
    HolderSpace.eqOn_norm_truncatedCusp _ norm_one hx

/-- **The heat flow of the cusp stays a fixed distance away from it.** For every Littlewood–Paley
bump `φ` there is `c > 0` such that `‖e^{tΔ} f - f‖_{𝒞^{1/2}} ≥ c` for every `t > 0`, and
`‖f - v‖_{𝒞^{1/2}} ≥ c` for every `v` in the little Hölder–Zygmund space `c^{1/2}`, where `f` is the
cusp `|x|^{1/2}` truncated at height `1`. -/
theorem exists_pos_forall_le_norm_heatSemigroup_sub_cusp (φ : ContDiffBump (0 : ℝ)) :
    ∃ c > 0, (∀ t : ℝ≥0, t ≠ 0 → c ≤ ‖BesovSpace.heatSemigroup ℂ φ _ ∞ ∞ t (cusp φ) - cusp φ‖) ∧
      ∀ v ∈ BesovSpace.littleBesov ℂ φ ((1 / 2 : ℝ≥0) : ℝ) ∞, c ≤ ‖cusp φ - v‖ := by
  obtain ⟨c, hc, ht, hv⟩ :=
    BesovSpace.exists_pos_forall_le_norm_heatSemigroup_sub_of_eqOn_norm_rpow (by norm_num)
      (by norm_num) (BesovSpace.toDistr_ofHolderSpace φ _).symm one_pos
      eqOn_norm_truncatedCusp
  exact ⟨c, hc, ht, fun v hv' ↦
    hv v (BesovSpace.tendsto_rpow_mul_norm_block_of_mem_littleBesov hv')⟩

/-- **The heat semigroup is not strongly continuous at the cusp:** `e^{tΔ} f` does not tend to `f`
in `𝒞^{1/2}` as `t → 0`, where `f` is the cusp `|x|^{1/2}` truncated at height `1`. -/
theorem not_tendsto_heatSemigroup_cusp (φ : ContDiffBump (0 : ℝ)) :
    ¬Tendsto (fun t ↦ BesovSpace.heatSemigroup ℂ φ _ ∞ ∞ t (cusp φ)) (𝓝 0) (𝓝 (cusp φ)) := by
  rw [BesovSpace.tendsto_heatSemigroup_iff]
  exact BesovSpace.not_tendsto_rpow_mul_norm_block_of_eqOn_norm_rpow φ (by norm_num) (by norm_num)
    (BesovSpace.toDistr_ofHolderSpace φ _).symm one_pos
    eqOn_norm_truncatedCusp

end TauCeti.Examples.HeatFlowCusp
