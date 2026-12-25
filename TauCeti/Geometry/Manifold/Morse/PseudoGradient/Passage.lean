/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Passage
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Local.Basic

/-!
# The passage of an adapted pseudo-gradient through a Morse box

Near a critical point `x` of `f`, an adapted pseudo-gradient `X` reads in a Morse chart `φ` as the
linear field `z ↦ (-wᵢ zᵢ)ᵢ` with weights `wᵢ = ±1`. Splitting the coordinates into those of
positive weight, on which the linear flow contracts, and those of negative weight, on which it
expands (`TauCeti.MorseChart.splitCoord`), turns the linear flow into the split hyperbolic flow
`φ t (u, v) = (e^{-t} u, e^t v)` (`TauCeti.splitQuadraticFlow`). Each factor carries the sup norm,
so the coordinate cube `‖z‖ ≤ ε` is the box `‖u‖ ≤ ε, ‖v‖ ≤ ε` of
`TauCeti.Analysis.Calculus.Morse.Passage`.

When the box lies in the chart, the flow of `X` is the split hyperbolic flow for as long as the
model orbit stays in the box. In particular, at the model exit time, the flow carries a point of
the entrance face `‖u‖ = ε` off the stable set to the point of the exit face `‖v‖ = ε` given by the
model passage map `TauCeti.splitPassage`. This identification is what lets
the local analysis of broken and glued trajectories in the split model (breaking, the linear
λ-lemma, and the gluing of transverse discs in `TauCeti.Analysis.Calculus.Morse.Gluing.Basic`) be
applied to the flow of an adapted pseudo-gradient on a compact manifold.

## Main declarations

* `TauCeti.MorseChart.splitCoord_linearFlow`: the split coordinates conjugate the linear flow to
  the split hyperbolic flow.
* `TauCeti.MorseChart.eq_of_splitEntryTime_eq`: a point of the chart is determined by the point
  where its model orbit enters the box and the norm of its contracting coordinate.
* `TauCeti.IsAdaptedPseudoGradient.flow_toChart_symm_splitCoord_symm`: while the model orbit stays
  in a box contained in the chart, the flow of `X` is the split hyperbolic flow. In particular
  (`TauCeti.IsAdaptedPseudoGradient.flow_toChart_symm_splitCoord_symm_of_abs_le`) it is so for
  times `|s| ≤ log 2` from a point of the box of half the radius.
* `TauCeti.IsAdaptedPseudoGradient.flow_toChart_symm_splitCoord_symm_of_nonneg`,
  `TauCeti.IsAdaptedPseudoGradient.flow_toChart_symm_splitCoord_symm_of_nonpos`: the same forward
  and backward in time, from norm bounds at the two ends of the model orbit.
* `TauCeti.IsAdaptedPseudoGradient.flow_neg_log_toChart_symm_splitCoord_symm`: the flow for the
  time `-log σ` carries the point `(x₀, σ v)` of the box to `(σ x₀, v)`.
* `TauCeti.IsAdaptedPseudoGradient.flow_splitExitTime`: the flow carries a point of the entrance
  face to its image under the passage map, at the exit time.
* `TauCeti.IsAdaptedPseudoGradient.flow_splitEntryTime`: backward in time, the flow carries a point
  of the exit face to its image under the inverse passage map, at the entry time.
* `TauCeti.IsAdaptedPseudoGradient.flow_splitEntryTime_of_norm_lt` and
  `TauCeti.IsAdaptedPseudoGradient.flow_splitExitTime_of_norm_lt`: near the entrance and exit
  faces, the flow at the model entry and exit times is the split hyperbolic flow; so two points
  near the entrance face on one level with the same entry point are equal
  (`TauCeti.IsAdaptedPseudoGradient.eq_of_splitEntryTime_eq_of_apply_eq`).
* `TauCeti.IsAdaptedPseudoGradient.contDiffAt_splitCoord_flow`: a time map of the flow, read
  between the split coordinates of two Morse charts, is smooth.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (compactness and gluing of trajectories, using a pseudo-gradient that is linear near
  the critical points).
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {x : M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace MorseChart

variable (φ : MorseChart E f x)

/-- **The split coordinates conjugate the linear flow to the split hyperbolic flow.** -/
theorem splitCoord_linearFlow (t : ℝ) (z : Fin (Module.finrank ℝ E) → ℝ) :
    φ.splitCoord (φ.linearFlow t z) = splitQuadraticFlow t (φ.splitCoord z) := by
  apply WithLp.ofLp_injective
  ext i
  · simp [splitQuadraticFlow_apply, i.property]
  · simp [splitQuadraticFlow_apply, (φ.weight_eq_neg_one_or_eq_one i).resolve_right i.property]

/-- **A point of a Morse chart is determined by its model entry point and the norm of its
contracting coordinate.** Two points `e`, `e'` of a Morse chart whose model orbits enter the box of
radius `ε` at the same point, with the same norm of contracting coordinate, are equal: both are the
image, at the same time, of that point. -/
theorem eq_of_splitEntryTime_eq {e e' : M} {ε : ℝ}
    (heφ : e ∈ φ.toChart.source) (he'φ : e' ∈ φ.toChart.source)
    (hE : splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart e))))
        (φ.splitCoord (φ.coord (φ.toChart e))) =
      splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart e'))))
        (φ.splitCoord (φ.coord (φ.toChart e'))))
    (hfst : ‖(φ.splitCoord (φ.coord (φ.toChart e))).fst‖ =
      ‖(φ.splitCoord (φ.coord (φ.toChart e'))).fst‖) :
    e = e' := by
  set z := φ.splitCoord (φ.coord (φ.toChart e))
  set z' := φ.splitCoord (φ.coord (φ.toChart e'))
  -- The entry times agree, so flowing the common entry point back gives the same coordinates.
  have hτ : splitEntryTime ε z = splitEntryTime ε z' := by
    rw [splitEntryTime_def, splitEntryTime_def, hfst]
  have hzz : z = z' := by
    rw [← Flow.map_neg_apply_map splitQuadraticFlow (splitEntryTime ε z) z, hE, hτ,
      Flow.map_neg_apply_map]
  rw [← φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart heφ,
    ← φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart he'φ]
  exact congrArg (fun z ↦ φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z))) hzz

end MorseChart

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

/-- **In a Morse box the flow is the split hyperbolic flow.** Let `X` be the linear field
`z ↦ (-wᵢ zᵢ)ᵢ` in the Morse chart `φ`, and let the coordinate cube of radius `ε` lie in the chart.
If the split hyperbolic orbit of `w` stays in the box `‖u‖ ≤ ε, ‖v‖ ≤ ε` for all times between `0`
and `t`, then at time `t` the flow of `X` from the point with split coordinates `w` is the point
with split coordinates `(e^{-t} u, e^t v)`. -/
theorem flow_toChart_symm_splitCoord_symm (hX : IsAdaptedPseudoGradient f X)
    (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target)
    {w : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))} {t : ℝ}
    (hw : ∀ s ∈ uIcc 0 t,
      ‖(splitQuadraticFlow s w).fst‖ ≤ ε ∧ ‖(splitQuadraticFlow s w).snd‖ ≤ ε) :
    hX.flow t (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm w))) =
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (splitQuadraticFlow t w))) := by
  have hlin (s : ℝ) :
      φ.linearFlow s (φ.splitCoord.symm w) = φ.splitCoord.symm (splitQuadraticFlow s w) := by
    rw [LinearEquiv.eq_symm_apply, φ.splitCoord_linearFlow, LinearEquiv.apply_symm_apply]
  rw [← hlin]
  refine hX.flow_toChart_symm_of_forall_mem_uIcc φ hφ fun s hs ↦ hε _ ?_
  rw [hlin, ← φ.max_norm_fst_norm_snd_splitCoord, LinearEquiv.apply_symm_apply, max_le_iff]
  exact hw s hs

/-- **In a Morse box the flow is the split hyperbolic flow, forward in time.** Let `X` be linear in
the Morse chart `φ`, whose coordinate cube of radius `ε` lies in the chart. If the split
coordinates `z` have contracting part of norm at most `ε`, and the split hyperbolic orbit of `z`
has expanding part of norm at most `ε` at a time `t ≥ 0`, then at time `t` the flow of `X` from the
point with split coordinates `z` is the point with split coordinates `splitQuadraticFlow t z`. -/
theorem flow_toChart_symm_splitCoord_symm_of_nonneg (hX : IsAdaptedPseudoGradient f X)
    (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target)
    {z : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))} {t : ℝ}
    (ht : 0 ≤ t) (hz : ‖z.fst‖ ≤ ε) (hzt : ‖(splitQuadraticFlow t z).snd‖ ≤ ε) :
    hX.flow t (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z))) =
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (splitQuadraticFlow t z))) :=
  hX.flow_toChart_symm_splitCoord_symm φ hφ hε fun s hs ↦
    norm_fst_le_and_norm_snd_le_splitQuadraticFlow hz hzt (by rwa [uIcc_of_le ht] at hs)

/-- **In a Morse box the flow is the split hyperbolic flow, backward in time.** Let `X` be linear
in the Morse chart `φ`, whose coordinate cube of radius `ε` lies in the chart. If the split
coordinates `z` have expanding part of norm at most `ε`, and the split hyperbolic orbit of `z` has
contracting part of norm at most `ε` at a time `t ≤ 0`, then at time `t` the flow of `X` from the
point with split coordinates `z` is the point with split coordinates `splitQuadraticFlow t z`. -/
theorem flow_toChart_symm_splitCoord_symm_of_nonpos (hX : IsAdaptedPseudoGradient f X)
    (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target)
    {z : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))} {t : ℝ}
    (ht : t ≤ 0) (hz : ‖z.snd‖ ≤ ε) (hzt : ‖(splitQuadraticFlow t z).fst‖ ≤ ε) :
    hX.flow t (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z))) =
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (splitQuadraticFlow t z))) := by
  refine hX.flow_toChart_symm_splitCoord_symm φ hφ hε fun s hs ↦ ?_
  rw [uIcc_of_ge ht] at hs
  rw [norm_fst_splitQuadraticFlow] at hzt ⊢
  rw [norm_snd_splitQuadraticFlow]
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hs.1)) (norm_nonneg _)).trans
    hzt, (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 hs.2)).trans hz⟩

/-- **Near a Morse box the flow is the model flow for short times.** If `X` is linear in the Morse
chart `φ`, whose cube of radius `2 ε` lies in the chart, then from a point of the box of radius `ε`
the flow of `X` for a time `|s| ≤ log 2` is the split hyperbolic flow. -/
theorem flow_toChart_symm_splitCoord_symm_of_abs_le (hX : IsAdaptedPseudoGradient f X)
    (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    {a : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))}
    (ha₁ : ‖a.fst‖ ≤ ε) (ha₂ : ‖a.snd‖ ≤ ε) {s : ℝ} (hs : |s| ≤ Real.log 2) :
    hX.flow s (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm a))) =
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (splitQuadraticFlow s a))) :=
  hX.flow_toChart_symm_splitCoord_symm φ hφ hε₂ fun s' hs' ↦
    norm_fst_le_and_norm_snd_le_splitQuadraticFlow_of_abs_le ha₁ ha₂ <| by
      simpa using (abs_sub_left_of_mem_uIcc hs').trans (by simpa using hs)

/-- **Flowing towards the centre.** Let `X` be linear in the Morse chart `φ` at `x`, whose
coordinate cube of radius `ε` lies in the chart. From the point `(x₀, σ v)` of the box, with
`‖x₀‖ ≤ ε`, `0 < σ ≤ 1` and `‖v‖ ≤ ε`, the flow for the time `-log σ` carries it to the point
`(σ x₀, v)`. In particular this applies on the entrance face `‖x₀‖ = ε`. -/
theorem flow_neg_log_toChart_symm_splitCoord_symm (hX : IsAdaptedPseudoGradient f X)
    (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε₁ : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target)
    {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) {x₀ : {i // φ.weight i = 1} → ℝ}
    {v : {i // ¬φ.weight i = 1} → ℝ} (hx₀ : ‖x₀‖ ≤ ε) (hv : ‖v‖ ≤ ε) :
    hX.flow (-Real.log σ) (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm
        (WithLp.toLp 2 (x₀, σ • v))))) =
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (σ • x₀, v)))) := by
  have hT : 0 ≤ -Real.log σ := neg_nonneg.2 (Real.log_nonpos hσ.le hσ₁)
  rw [hX.flow_toChart_symm_splitCoord_symm φ hφ hε₁ fun t ht ↦ ?_]
  · congr 3
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
      simp [Real.exp_neg, Real.exp_log hσ, smul_smul, inv_mul_cancel₀ hσ.ne']
  -- Along the way the contracting coordinate shrinks and the expanding one grows up to `v`.
  rw [uIcc_of_le hT] at ht
  rw [norm_fst_splitQuadraticFlow, norm_snd_splitQuadraticFlow]
  simp only [WithLp.fst, WithLp.snd]
  refine ⟨(mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.2 (by linarith [ht.1]))).trans hx₀, ?_⟩
  calc Real.exp t * ‖σ • v‖ ≤ Real.exp (-Real.log σ) * ‖σ • v‖ := by
        gcongr; exact ht.2
    _ = ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hσ.le, Real.exp_neg, Real.exp_log hσ, ← mul_assoc,
          inv_mul_cancel₀ hσ.ne', one_mul]
    _ ≤ ε := hv

/-- **Passage through a Morse box.** Let `X` be the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in the Morse chart
`φ`, and let the coordinate cube of radius `ε` lie in the chart. At the exit time
`TauCeti.splitExitTime`, the flow of `X` carries a point of the entrance face
`‖u‖ = ε, 0 < ‖v‖ ≤ ε` to its image under the passage map `TauCeti.splitPassage`, on the exit
face. -/
theorem flow_splitExitTime (hX : IsAdaptedPseudoGradient f X) (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target)
    {w : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))}
    (hw : w ∈ (splitPassage ε).source) :
    hX.flow (splitExitTime ε w) (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm w))) =
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (splitPassage ε w))) := by
  rw [splitPassage_apply]
  refine hX.flow_toChart_symm_splitCoord_symm φ hφ hε fun s hs ↦ ?_
  obtain ⟨-, hy, hyε⟩ := mem_splitPassage_source.1 hw
  rw [uIcc_of_le (splitExitTime_nonneg hyε)] at hs
  exact (norm_fst_le_and_norm_snd_le_iff_of_mem_splitPassage_source hw).2 hs

/-- **Backward passage through a Morse box.** Let `X` be the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in the
Morse chart `φ`, and let the coordinate cube of radius `ε` lie in the chart. At the nonpositive
entry time `TauCeti.splitEntryTime`, the flow of `X` carries a point of the exit face
`‖v‖ = ε, 0 < ‖u‖ ≤ ε` to its image under the inverse passage map, on the entrance face. -/
theorem flow_splitEntryTime (hX : IsAdaptedPseudoGradient f X) (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target)
    {w : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))}
    (hw : w ∈ (splitPassage ε).target) :
    hX.flow (splitEntryTime ε w) (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm w))) =
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm ((splitPassage ε).symm w))) := by
  rw [splitPassage_symm_apply]
  refine hX.flow_toChart_symm_splitCoord_symm φ hφ hε fun s hs ↦ ?_
  obtain ⟨-, -, hxε⟩ := mem_splitPassage_target.1 hw
  rw [uIcc_of_ge (splitEntryTime_nonpos hxε)] at hs
  exact (norm_fst_le_and_norm_snd_le_iff_of_mem_splitPassage_target hw).2 hs

/-- **Entering the Morse box.** Let `X` be linear in the Morse chart `φ`, whose coordinate cube of
radius `2 ε` lies in the chart. Near the entrance face, at a point `w` whose contracting split
coordinate has norm less than `2 ε` and whose expanding one has norm less than `ε`, the flow of `X`
at the model entry time is the split hyperbolic flow. -/
theorem flow_splitEntryTime_of_norm_lt (hX : IsAdaptedPseudoGradient f X) (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    {w : M} (hw : w ∈ φ.toChart.source)
    (hfst : ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < 2 * ε)
    (hsnd : ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < ε) :
    hX.flow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w)))) w =
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (splitQuadraticFlow
        (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w))))
        (φ.splitCoord (φ.coord (φ.toChart w)))))) := by
  set z := φ.splitCoord (φ.coord (φ.toChart w))
  have hwz : φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z)) = w :=
    φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hw
  conv_lhs => rw [← hwz]
  refine hX.flow_toChart_symm_splitCoord_symm φ hφ hε₂ fun s hs ↦ ?_
  -- Bound `exp s` and `exp (-s)` on the time interval between `0` and `t`.
  have hs₁ := (Real.exp_monotone.image_uIcc_subset (mem_image_of_mem _ hs)).2
  have hs₂ := ((Real.exp_monotone.comp_antitone fun _ _ h ↦ neg_le_neg h).image_uIcc_subset
    (mem_image_of_mem _ hs)).2
  simp only [Function.comp_apply, neg_zero, Real.exp_zero] at hs₁ hs₂
  rw [norm_fst_splitQuadraticFlow, norm_snd_splitQuadraticFlow]
  rcases (norm_nonneg z.fst).eq_or_lt with h0 | h0
  · have : s = 0 := by simpa [splitEntryTime_def, ← h0] using hs
    subst this
    simp only [neg_zero, Real.exp_zero, one_mul]
    constructor <;> linarith
  have hexp : Real.exp (splitEntryTime ε z) = ‖z.fst‖ / ε := by
    rw [splitEntryTime_def]; exact Real.exp_log (by positivity)
  rw [hexp] at hs₁
  rw [Real.exp_neg (splitEntryTime ε z), hexp, inv_div] at hs₂
  constructor
  · calc Real.exp (-s) * ‖z.fst‖ ≤ max 1 (ε / ‖z.fst‖) * ‖z.fst‖ := by gcongr
      _ ≤ 2 * ε := by
        rcases le_total 1 (ε / ‖z.fst‖) with h | h
        · rw [max_eq_right h, div_mul_cancel₀ _ h0.ne']; linarith
        · rw [max_eq_left h]; linarith
  · calc Real.exp s * ‖z.snd‖ ≤ max 1 (‖z.fst‖ / ε) * ‖z.snd‖ := by gcongr
      _ ≤ 2 * ε := by
        have : max 1 (‖z.fst‖ / ε) ≤ 2 :=
          max_le one_le_two ((div_le_iff₀ hε).2 (by linarith))
        nlinarith [norm_nonneg z.snd]



/-- **Two points near the entrance face of a Morse box on one level are determined by their entry
point.** Two points near the entrance face of the box of radius `ε` of a Morse chart at `x`, in
which `X` is linear, whose model orbits enter the box at the same point and which lie on the same
level, are equal: they lie on one orbit, which crosses the level once. -/
theorem eq_of_splitEntryTime_eq_of_apply_eq (hX : IsAdaptedPseudoGradient f X)
    (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    {q q' : M} (hq : q ∈ φ.toChart.source ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart q))).fst‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart q))).snd‖ < ε)
    (hq' : q' ∈ φ.toChart.source ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart q'))).fst‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart q'))).snd‖ < ε)
    (hE : splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart q))))
        (φ.splitCoord (φ.coord (φ.toChart q))) =
      splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart q'))))
        (φ.splitCoord (φ.coord (φ.toChart q'))))
    (hqf : f q = f q') : q = q' := by
  have h₁ := hX.flow_splitEntryTime_of_norm_lt φ hφ hε hε₂ hq.1 hq.2.1 hq.2.2
  have h₂ := hX.flow_splitEntryTime_of_norm_lt φ hφ hε hε₂ hq'.1 hq'.2.1 hq'.2.2
  rw [hE, ← h₂] at h₁
  -- `q'` is the image of `q` by the flow, at a time which does not change the level.
  have key : hX.flow (-splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart q'))) +
      splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart q)))) q = q' := by
    rw [Flow.map_add, h₁, Flow.map_neg_apply_map]
  exact (hX.flow_eq_self_of_apply_flow_eq (by rw [key, hqf])).symm.trans key

/-- **Leaving the Morse box.** Let `X` be linear in the Morse chart `φ`, whose coordinate cube of
radius `2 ε` lies in the chart. Near the exit face, at a point `w` whose expanding split
coordinate has norm less than `2 ε` and whose contracting one has norm less than `ε`, the flow of
`X` at the model exit time is the split hyperbolic flow. -/
theorem flow_splitExitTime_of_norm_lt (hX : IsAdaptedPseudoGradient f X) (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    {w : M} (hw : w ∈ φ.toChart.source)
    (hfst : ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < ε)
    (hsnd : ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < 2 * ε) :
    hX.flow (splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart w)))) w =
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (splitQuadraticFlow
        (splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart w))))
        (φ.splitCoord (φ.coord (φ.toChart w)))))) := by
  set z := φ.splitCoord (φ.coord (φ.toChart w))
  have hwz : φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z)) = w :=
    φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hw
  conv_lhs => rw [← hwz]
  refine hX.flow_toChart_symm_splitCoord_symm φ hφ hε₂ fun s hs ↦ ?_
  -- Bound `exp s` and `exp (-s)` on the time interval between `0` and `t`.
  have hs₁ := (Real.exp_monotone.image_uIcc_subset (mem_image_of_mem _ hs)).2
  have hs₂ := ((Real.exp_monotone.comp_antitone fun _ _ h ↦ neg_le_neg h).image_uIcc_subset
    (mem_image_of_mem _ hs)).2
  simp only [Function.comp_apply, neg_zero, Real.exp_zero] at hs₁ hs₂
  rw [norm_fst_splitQuadraticFlow, norm_snd_splitQuadraticFlow]
  rcases (norm_nonneg z.snd).eq_or_lt with h0 | h0
  · have : s = 0 := by simpa [splitExitTime_def, ← h0] using hs
    subst this
    simp only [neg_zero, Real.exp_zero, one_mul]
    constructor <;> linarith
  have hexp : Real.exp (splitExitTime ε z) = ε / ‖z.snd‖ := by
    rw [splitExitTime_def]; exact Real.exp_log (by positivity)
  rw [hexp] at hs₁
  rw [Real.exp_neg (splitExitTime ε z), hexp, inv_div] at hs₂
  constructor
  · calc Real.exp (-s) * ‖z.fst‖ ≤ max 1 (‖z.snd‖ / ε) * ‖z.fst‖ := by gcongr
      _ ≤ 2 * ε := by
        have : max 1 (‖z.snd‖ / ε) ≤ 2 :=
          max_le one_le_two ((div_le_iff₀ hε).2 (by linarith))
        nlinarith [norm_nonneg z.fst]
  · calc Real.exp s * ‖z.snd‖ ≤ max 1 (ε / ‖z.snd‖) * ‖z.snd‖ := by gcongr
      _ ≤ 2 * ε := by
        rcases le_total 1 (ε / ‖z.snd‖) with h | h
        · rw [max_eq_right h, div_mul_cancel₀ _ h0.ne']; linarith
        · rw [max_eq_left h]; linarith

/-- The time-`t` map of the flow, read from the split coordinates of one Morse chart to those of
another, is smooth at the coordinates of every point of the first chart sent into the second. -/
theorem contDiffAt_splitCoord_flow (hX : IsAdaptedPseudoGradient f X) {x x' : M}
    (φ : MorseChart E f x) (φ' : MorseChart E f x') {t : ℝ} {m : M} (hm : m ∈ φ.toChart.source)
    (htm : hX.flow t m ∈ φ'.toChart.source) :
    ContDiffAt ℝ ∞ (fun a ↦ φ'.splitCoord (φ'.coord (φ'.toChart
      (hX.flow t (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm a)))))))
      (φ.splitCoord (φ.coord (φ.toChart m))) := by
  have h := ((contMDiffAt_iff_of_mem_maximalAtlas φ.mem_maximalAtlas φ'.mem_maximalAtlas hm
    htm).1 ((hX.contMDiff_flow_apply t).contMDiffAt)).2.contDiffAt (by simp)
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp] at h
  have h' : ContDiffAt ℝ ∞ (φ'.toChart ∘ hX.flow t ∘ φ.toChart.symm)
      (φ.splitCoordL.symm (φ.splitCoord (φ.coord (φ.toChart m)))) := by
    simpa using h
  refine ((φ'.splitCoordL.contDiff.contDiffAt).comp _
    (h'.comp _ φ.splitCoordL.symm.contDiff.contDiffAt)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun a ↦ ?_)
  simp

end IsAdaptedPseudoGradient

end TauCeti
