/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.MinimalGraph.Equation.Catenoid
import TauCeti.Topology.MetricSpace.Annulus

/-!
# The catenoid as two graphs, and lower half-catenoid barriers

For `a > 0`, the catenoid of waist radius `a` is `{(x, z) : ‖x‖ = a cosh (z / a)}` in `E × ℝ`.
It is the union of the graphs of the heights `± a arcosh (‖x‖ / a)` over `{a ≤ ‖x‖}`
(`TauCeti.MinimalGraph.setOf_norm_eq_mul_cosh`), the height `a arcosh (‖x‖ / a)` being
`TauCeti.MinimalGraph.scaledUpperCatenoidHeight a`.

The lower half translated upwards by `t ≥ 0`, the graph of `t - a arcosh (‖x‖ / a)`, lies in
the closed upper half-space `{z ≥ 0}` exactly over the annulus `{a ≤ ‖x‖ ≤ a cosh (t / a)}`
(`TauCeti.MinimalGraph.scaledUpperCatenoidHeight_le_iff`), so this part of the graph is compact
in a proper space (`TauCeti.MinimalGraph.isCompact_lowerCatenoidBarrier`). These lower
half-catenoids, which solve the two-dimensional minimal graph equation by
`TauCeti.MinimalGraph.nondivergenceOperator_scaledUpperCatenoidHeight_eq_zero`, are the barriers
of the half-space theorem.

## References

* Adapted from Giada Franz's formalization in `riccardobrasca/ColdingMinicozziTheory`,
  `ForTauCeti/Geometry/Euclidean/MinimalGraph/CatenoidBarrier/Basic.lean`,
  revision `1df2388605d179990d0ea3baf90030ba942f72d6`.
* T. H. Colding and W. P. Minicozzi II, *A course in minimal surfaces*, Section 1.2.
* O. Chodosh, *Introduction to minimal surfaces*, Section 14 and the proof of Theorem 20.1.
-/

public section

open Set

namespace TauCeti.MinimalGraph

variable {E : Type*} [NormedAddCommGroup E]

/-- For `a ≤ ‖x‖`, the upper height `a arcosh (‖x‖ / a)` is a right inverse of
`z ↦ a cosh (z / a)` on its nonnegative branch. -/
theorem mul_cosh_scaledUpperCatenoidHeight_div {a : ℝ} (ha : 0 < a) {x : E} (hx : a ≤ ‖x‖) :
    a * Real.cosh (scaledUpperCatenoidHeight a x / a) = ‖x‖ := by
  rw [scaledUpperCatenoidHeight_apply, mul_div_cancel_left₀ _ ha.ne',
    Real.cosh_arcosh ((one_le_div ha).2 hx), mul_div_cancel₀ _ ha.ne']

/-- The catenoid of waist radius `a > 0` is the union of the graphs of the two heights
`± a arcosh (‖x‖ / a)` over `{a ≤ ‖x‖}`. -/
theorem setOf_norm_eq_mul_cosh {a : ℝ} (ha : 0 < a) :
    {p : E × ℝ | ‖p.1‖ = a * Real.cosh (p.2 / a)} =
      {p : E × ℝ | a ≤ ‖p.1‖ ∧
        (p.2 = scaledUpperCatenoidHeight a p.1 ∨ p.2 = -scaledUpperCatenoidHeight a p.1)} := by
  ext ⟨x, z⟩
  simp only [mem_ofPred_eq]
  constructor
  · intro h
    have hx : a ≤ ‖x‖ := by
      rw [h]
      nlinarith [Real.one_le_cosh (z / a)]
    refine ⟨hx, ?_⟩
    have habs : scaledUpperCatenoidHeight a x = |z| := by
      rw [scaledUpperCatenoidHeight_apply, h, mul_div_cancel_left₀ _ ha.ne',
        ← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg _), abs_div, abs_of_pos ha,
        mul_div_cancel₀ _ ha.ne']
    exact eq_or_eq_neg_of_abs_eq habs.symm
  · rintro ⟨hx, hz | hz⟩
    · rw [hz, mul_cosh_scaledUpperCatenoidHeight_div ha hx]
    · rw [hz, neg_div, Real.cosh_neg, mul_cosh_scaledUpperCatenoidHeight_div ha hx]

/-- The height `a arcosh (‖x‖ / a)` is at most `t ≥ 0` exactly when `‖x‖ ≤ a cosh (t / a)`: the
lower half-catenoid translated upwards by `t` has nonnegative height exactly over the annulus
`{a ≤ ‖x‖ ≤ a cosh (t / a)}`. -/
theorem scaledUpperCatenoidHeight_le_iff {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) {x : E} :
    scaledUpperCatenoidHeight a x ≤ t ↔ ‖x‖ ≤ a * Real.cosh (t / a) := by
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · have h0 : Real.arcosh 0 = 0 := by simp [Real.arcosh, Real.sqrt_eq_zero']
    rw [scaledUpperCatenoidHeight_apply, ← hx, zero_div, h0, mul_zero]
    exact iff_of_true ht (mul_pos ha (Real.cosh_pos _)).le
  rw [scaledUpperCatenoidHeight_apply, ← le_div_iff₀' ha,
    ← Real.arcosh_cosh (div_nonneg ht ha.le),
    Real.arcosh_le_arcosh (div_pos hx ha) (Real.cosh_pos _), div_le_iff₀' ha,
    Real.arcosh_cosh (div_nonneg ht ha.le)]

/-- The height `a arcosh (‖x‖ / a)` is continuous on `{a ≤ ‖x‖}`. -/
theorem continuousOn_scaledUpperCatenoidHeight {a : ℝ} (ha : 0 ≤ a) :
    ContinuousOn (scaledUpperCatenoidHeight a) {x : E | a ≤ ‖x‖} := by
  rw [funext (scaledUpperCatenoidHeight_apply a)]
  rcases ha.eq_or_lt with rfl | ha
  · simp only [zero_mul]
    exact continuousOn_const
  refine continuousOn_const.mul (Real.continuousOn_arcosh.comp
    (continuous_norm.div_const a).continuousOn fun x hx ↦ ?_)
  exact (one_le_div ha).2 hx

/-- The part of the lower half-catenoid of waist radius `a > 0`, translated upwards by `t`, in
the closed upper half-space `{z ≥ 0}` is compact. -/
theorem isCompact_lowerCatenoidBarrier [ProperSpace E] {a : ℝ} (ha : 0 < a) (t : ℝ) :
    IsCompact {p : E × ℝ | a ≤ ‖p.1‖ ∧ p.2 = t - scaledUpperCatenoidHeight a p.1 ∧ 0 ≤ p.2} := by
  rcases lt_or_ge t 0 with ht | ht
  · convert isCompact_empty using 1
    refine eq_empty_of_forall_notMem fun p hp ↦ ?_
    obtain ⟨hp, hpt, hp0⟩ := hp
    have : 0 ≤ Real.arcosh (‖p.1‖ / a) := Real.arcosh_nonneg ((one_le_div ha).2 hp)
    have := mul_nonneg ha.le this
    rw [scaledUpperCatenoidHeight_apply] at hpt
    linarith
  set K : Set E := {x : E | a ≤ ‖x‖ ∧ ‖x‖ ≤ a * Real.cosh (t / a)}
  have hK : IsCompact K := by
    simpa only [K, sub_zero] using
      TauCeti.isCompact_setOf_le_norm_sub_le (0 : E) a (a * Real.cosh (t / a))
  have hcont : ContinuousOn (fun x : E ↦ (x, t - scaledUpperCatenoidHeight a x)) K :=
    continuousOn_id.prodMk (continuousOn_const.sub
      ((continuousOn_scaledUpperCatenoidHeight ha.le).mono fun x hx ↦ hx.1))
  have hgraph : IsCompact (K.graphOn fun x ↦ t - scaledUpperCatenoidHeight a x) :=
    hK.image_of_continuousOn hcont
  convert hgraph using 1
  ext ⟨x, z⟩
  rw [Set.mem_graphOn]
  simp only [mem_ofPred_eq, K]
  constructor
  · rintro ⟨hx, rfl, hz⟩
    exact ⟨⟨hx, (scaledUpperCatenoidHeight_le_iff ha ht).1 (sub_nonneg.1 hz)⟩, rfl⟩
  · rintro ⟨⟨hx, hxt⟩, rfl⟩
    exact ⟨hx, rfl, sub_nonneg.2 ((scaledUpperCatenoidHeight_le_iff ha ht).2 hxt)⟩

end TauCeti.MinimalGraph
