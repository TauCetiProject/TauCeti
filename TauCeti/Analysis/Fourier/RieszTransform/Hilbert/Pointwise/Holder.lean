/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Existence of the Hilbert transform at points of Hölder continuity

By `TauCeti.hasHilbertTransformAt_of_integrableOn_Ioi`, the principal value of the Hilbert
transform of `f` exists at `x` once the odd difference `f(x - t) - f(x + t)`, divided by `t`, is
integrable on `(0, ∞)`, and it is then `π⁻¹ ∫_0^∞ (f(x - t) - f(x + t)) / t dt`. This is the case
at a point near which `f ∈ Lᵖ`, `1 ≤ p < ∞`, is Hölder continuous of positive order: near `0` the
odd difference is `O(t^r)`, and away from `0` it is integrable against `1 / t` by the absolute
convergence of the truncations (`TauCeti.hasHilbertTransformAt_of_holderOnWith`). Schwartz
functions are Lipschitz, so their principal value exists at every point
(`SchwartzMap.hasHilbertTransformAt`).

## References

* L. Grafakos, *Classical Fourier Analysis*, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, §5.1.1.
* B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>, commit `33d8c89`), file
  `SFIT/Hilbert/Pointwise.lean`, which also proves the Hölder and Schwartz cases.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal SchwartzMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ}

/-- Near `0`, the odd difference of a function that is Hölder continuous of positive order on a
ball around `x`, divided by `t`, is dominated by an integrable power of `t`. -/
private theorem integrableOn_Ioo_inv_smul_sub_of_holderOnWith {δ : ℝ} (hδ : 0 < δ)
    {C r : ℝ≥0} (hr : 0 < r) (hH : HolderOnWith C r f (ball x δ)) :
    IntegrableOn (fun t ↦ t⁻¹ • (f (x - t) - f (x + t))) (Ioo 0 δ) := by
  have hmem : ∀ t ∈ Ioo 0 δ, x - t ∈ ball x δ ∧ x + t ∈ ball x δ := fun t ht ↦ by
    simp only [mem_ball, Real.dist_eq, sub_sub_cancel_left, add_sub_cancel_left, abs_neg,
      abs_of_pos ht.1]
    exact ⟨ht.2, ht.2⟩
  have hcont : ContinuousOn (fun t ↦ t⁻¹ • (f (x - t) - f (x + t))) (Ioo 0 δ) := by
    refine (continuousOn_inv₀.mono fun t (ht : t ∈ Ioo 0 δ) ↦ ht.1.ne').smul
      ((?_ : ContinuousOn _ _).sub ?_)
    · exact (hH.continuousOn hr).comp (by fun_prop) fun t ht ↦ (hmem t ht).1
    · exact (hH.continuousOn hr).comp (by fun_prop) fun t ht ↦ (hmem t ht).2
  have hpow : IntegrableOn (fun t : ℝ ↦ ((C : ℝ) * 2 ^ (r : ℝ)) * t ^ ((r : ℝ) - 1))
      (Ioo 0 δ) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).2 (by linarith [NNReal.coe_pos.2 hr])
      ).const_mul _
  refine hpow.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht ↦ ?_))
  have ht0 : 0 < t := ht.1
  have h2t : dist (x - t) (x + t) = 2 * t := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
    ring
  have hd : dist (f (x - t)) (f (x + t)) ≤ C * (2 ^ (r : ℝ) * t ^ (r : ℝ)) := by
    rw [← Real.mul_rpow zero_le_two ht0.le, ← h2t]
    exact hH.dist_le (hmem t ht).1 (hmem t ht).2
  rw [norm_smul, ← dist_eq_norm, Real.rpow_sub_one ht0.ne']
  calc ‖t⁻¹‖ * dist (f (x - t)) (f (x + t)) = t⁻¹ * dist (f (x - t)) (f (x + t)) := by
        rw [Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
    _ ≤ t⁻¹ * (C * (2 ^ (r : ℝ) * t ^ (r : ℝ))) := by gcongr
    _ = C * 2 ^ (r : ℝ) * (t ^ (r : ℝ) / t) := by ring

/-- **Existence at points of Hölder continuity.** If `f ∈ Lᵖ`, `1 ≤ p < ∞`, is Hölder continuous
of some positive order on a ball around `x`, then the principal value of its Hilbert transform
exists at `x` and equals `π⁻¹ ∫_0^∞ (f(x - t) - f(x + t)) / t dt`. -/
theorem hasHilbertTransformAt_of_holderOnWith {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) {δ : ℝ} (hδ : 0 < δ) {C r : ℝ≥0} (hr : 0 < r)
    (hH : HolderOnWith C r f (ball x δ)) :
    HasHilbertTransformAt f
      (Real.pi⁻¹ • ∫ t in Ioi 0, t⁻¹ • (f (x - t) - f (x + t))) x := by
  have hf' : ∀ ε > 0, IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|} :=
    fun ε hε ↦ integrableOn_inv_sub_smul_of_memLp hp hp' hf x hε
  refine hasHilbertTransformAt_of_integrableOn_Ioi
    (eventually_nhdsWithin_of_forall hf') ?_
  refine ((integrableOn_Ioo_inv_smul_sub_of_holderOnWith hδ hr hH).union
    (integrableOn_Ioi_inv_smul_sub (hf' _ (half_pos hδ)))).mono_set
    fun t (ht : 0 < t) ↦ ?_
  rcases lt_or_ge t δ with htδ | htδ
  · exact Or.inl ⟨ht, htδ⟩
  · exact Or.inr (show δ / 2 < t by linarith)

end TauCeti

/-- **The Hilbert transform of a Schwartz function.** The principal value of the Hilbert transform
of a Schwartz function exists at every point `x` and equals
`π⁻¹ ∫_0^∞ (φ(x - t) - φ(x + t)) / t dt`. -/
theorem SchwartzMap.hasHilbertTransformAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓢(ℝ, E)) (x : ℝ) :
    TauCeti.HasHilbertTransformAt φ
      (Real.pi⁻¹ • ∫ t in Ioi 0, t⁻¹ • (φ (x - t) - φ (x + t))) x := by
  have hL : LipschitzWith (SchwartzMap.seminorm ℝ 0 1 φ).toNNReal φ :=
    lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) φ.differentiable fun y ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (apply_nonneg _ _)]
      exact SchwartzMap.norm_fderiv_le_seminorm ℝ φ y
  exact TauCeti.hasHilbertTransformAt_of_holderOnWith le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 φ.integrable) one_pos one_pos
    (hL.holderWith.holderOnWith _)
