/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Topology.Algebra.Module.DilationExtension

/-!
# Solutions of a dilation equation which are analytic near zero are analytic everywhere

Let `a` be a scalar of norm greater than `1` and `Φ` an everywhere analytic map. A function `σ`
with `σ (a • z) = Φ (z, σ z)` for all `z` is, near `a • z`, the composition of `Φ` with `σ` near
`z`. So `σ` is analytic at `a • z` if it is analytic at `z`, and a solution which is analytic at the
points near `0` is analytic everywhere, by induction along the dilation
(`forall_of_eventually_nhds_zero_of_forall_smul`).

Together with `exists_forall_comp_smul_eq_of_eventually` this extends a solution of the equation
near `0` which is analytic near `0` to an everywhere analytic solution.

## Main results

* `analyticAt_of_forall_comp_smul_eq`: if `1 < ‖a‖`, `Φ` is analytic at every point,
  `σ (a • z) = Φ (z, σ z)` for all `z` and `σ` is analytic at the points near `0`, then `σ` is
  analytic at every point.

## References

* The extension itself, and the source of the method, are in
  `TauCeti.Topology.Algebra.Module.DilationExtension`.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Solutions of a dilation equation which are analytic near zero are analytic everywhere.**
Let `a` be a scalar of norm greater than `1`, let `Φ` be analytic at every point, and let `σ`
satisfy `σ (a • z) = Φ (z, σ z)` for all `z`. If `σ` is analytic at the points near `0`, it is
analytic at every point. When the values lie in a complete space, a function analytic at `0` is
analytic at the points near `0` (`AnalyticAt.eventually_analyticAt`). -/
theorem analyticAt_of_forall_comp_smul_eq {a : 𝕜} (ha : 1 < ‖a‖) {Φ : E × F → F}
    (hΦ : ∀ p, AnalyticAt 𝕜 Φ p) {σ : E → F} (h0 : ∀ᶠ z in 𝓝 0, AnalyticAt 𝕜 σ z)
    (h : ∀ z, σ (a • z) = Φ (z, σ z)) (z : E) : AnalyticAt 𝕜 σ z := by
  refine forall_of_eventually_nhds_zero_of_forall_smul ha h0 (fun z hz ↦ ?_) z
  have ha0 : a ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans ha)
  -- `σ` is the composition of `w ↦ Φ (w, σ w)` with the dilation by `a⁻¹`
  have hσ : σ = (fun w ↦ Φ (w, σ w)) ∘ fun x ↦ a⁻¹ • x := funext fun x ↦ by
    rw [Function.comp_apply, ← h, smul_inv_smul₀ ha0]
  rw [hσ]
  exact ((hΦ _).comp (analyticAt_id.prod hz)).comp_of_eq (analyticAt_const.smul analyticAt_id)
    (inv_smul_smul₀ ha0 z)

end TauCeti

end
