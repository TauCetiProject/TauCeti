/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Gluing.Broken
import TauCeti.Analysis.Calculus.Morse.Gluing.Centre
import TauCeti.Analysis.Calculus.Morse.Gluing.FixedTime

/-!
# Gluing in a fixed time at a critical point

Let `X` be a pseudo-gradient adapted to a Morse function `f` on a compact boundaryless manifold
`M`, and `q` a critical point. Let `A` be a set through a point `a` of the stable manifold
`W^s(q)`, flattened near `a` by a chart of the maximal atlas and transverse to `W^s(q)` at `a`, and
let `Z` be a set through a point `b` of the unstable manifold `W^u(q)`, flattened near `b` and
transverse to `W^u(q)` at `b`. The orbit of `a` runs into `q` and that of `b` out of it, so
`(a, b)` is a configuration broken at `q` (the points may be `q` itself). This file shows that it
is glued by orbits of every large length: for all large `T` there is a point `w T` of `A` with
`flow T (w T) ∈ Z`, and as `T → ∞` the points `w T` tend to `a` while the points `flow T (w T)`
tend to `b`
(`TauCeti.IsAdaptedPseudoGradient.exists_tendsto_eventually_flow_mem_of_isSliceChart`). When
moreover `dim A ≤ ind q` and `dim Z + ind q ≤ dim M`, so that by transversality `A` and `Z` have
the dimensions of `W^u(q)` and `W^s(q)` and the glued orbits are isolated, these orbits are unique
near `(a, b)` (`TauCeti.IsAdaptedPseudoGradient.eventually_eq_of_flow_mem_of_isSliceChart`): for
every large `T` exactly one point of `A` near `a` is carried in time `T` into `Z` near `b`
(`TauCeti.IsAdaptedPseudoGradient.eventually_existsUnique_flow_mem_of_isSliceChart`).

No Morse–Smale condition is assumed: the two transversality conditions only concern the sets `A`
and `Z`. In Morse homology `A` and `Z` are, for instance, the image of an unstable manifold of a
first pseudo-gradient under a diffeomorphism and the preimage of a stable manifold of a third
pseudo-gradient. A transverse continuation from `X₀` to `X` along a diffeomorphism `Φ`, followed
by the flow of `X` for a long time `T` and a transverse continuation from `X` to `X₂` along `Ψ`,
counts the points of `W^u_{X₀}(p) ∩ (Ψ ∘ flow T ∘ Φ)⁻¹ W^s_{X₂}(r)`. Each pair of trajectories
broken at a critical point `q` of `f`, a point `Φ y ∈ W^s(q)` with `y ∈ W^u_{X₀}(p)` and a point
`b ∈ W^u(q) ∩ Ψ⁻¹ W^s_{X₂}(r)`, is glued by such points for every large `T`. This is the local
gluing step in comparing the composite of two continuation maps with the continuation along the
concatenated data: the long flow time inserted at the intermediate Morse function breaks the
concatenated continuation into the two given ones.

The proof flows `a` forward and `b` backward into a Morse box at `q`, where `X` is linear and its
flow is the split hyperbolic flow. There the images of `A` and `Z` contain Lipschitz graphs
`v ↦ (g v, v)` over the expanding factor and `u ↦ (u, k u)` over the contracting factor, by the
inverse function theorem, and the fixed-time gluing of the split model
(`TauCeti.eventually_existsUnique_splitQuadraticFlow_snd_eq`) joins them in every large time. For
uniqueness, in complementary dimensions the images of `A` and `Z` are near these points nothing
but such graphs (`TauCeti.exists_forall_norm_splitCoord_sub_le`), and an orbit between the two
halves of the box cannot leave it, since `f` is below `f q` on the exit face and above it on the
entrance face; so every glued orbit is an orbit of the split model between the two graphs.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.exists_tendsto_eventually_flow_mem_of_isSliceChart`: a
  configuration broken at a critical point between two transverse sets is glued by orbits of every
  large length, converging to it.
* `TauCeti.IsAdaptedPseudoGradient.eventually_eq_of_flow_mem_of_isSliceChart`: in complementary
  dimensions, the glued orbit of each large length is unique near the broken configuration.
* `TauCeti.IsAdaptedPseudoGradient.eventually_existsUnique_flow_mem_of_isSliceChart`: exactly one
  glued orbit of each large length.
* `TauCeti.IsAdaptedPseudoGradient.exists_isSliceChart_preimage_flow_of_stableSet`: the flow
  carries a set transverse to a stable manifold to sets transverse to it.
* `TauCeti.IsAdaptedPseudoGradient.forall_norm_splitQuadraticFlow_le_of_flow_eq`: an orbit from
  near the stable plane of a Morse box to near its unstable plane stays in the box.
* `TauCeti.IsAdaptedPseudoGradient.flow_toChart_symm_splitCoord_symm_of_nonneg`,
  `TauCeti.IsAdaptedPseudoGradient.flow_toChart_symm_splitCoord_symm_of_nonpos`: in a Morse box the
  flow is the split hyperbolic flow, forward and backward, while the model orbit stays in the box.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories, using a pseudo-gradient that is linear near the
  critical points).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (composition of continuation maps).
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-- On the open cube of radius `ρ` of a Morse chart at `q` where the stable and unstable sets of `q`
are the coordinate planes, they are the coordinate planes near each point of the cube. -/
private theorem eventually_mem_stableSet_iff_and_mem_unstableSet_iff
    (hX : IsAdaptedPseudoGradient f X) {q : M} (φ : MorseChart E f q) {ρ : ℝ}
    (hloc : ∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
      (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0) ∧
      (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0))
    {y : M} (hy : y ∈ φ.toChart.source) (hyρ : ‖φ.coord (φ.toChart y)‖ < ρ) :
    ∀ᶠ w in 𝓝 y, (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0) ∧
      (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0) := by
  have hc : ContinuousAt (fun w ↦ ‖φ.coord (φ.toChart w)‖) y :=
    (φ.continuous_coord.continuousAt.comp (φ.toChart.continuousAt hy)).norm
  filter_upwards [φ.toChart.open_source.mem_nhds hy, hc.eventually_lt continuousAt_const hyρ]
    with w hw hwρ
  exact hloc w hw hwρ

/-- **The flow carries a set transverse to a stable manifold along it.** Let `A` be a set through a
point `a` of `W^s(q)`, flattened near `a` by a chart of the maximal atlas and transverse to
`W^s(q)` at `a`. For every time `t`, the set `flow t '' A`, written as the preimage of `A` under
`flow (-t)`, is flattened near `flow t a` by a chart of the maximal atlas and is transverse to
`W^s(q)` there. This is `exists_isSliceChart_preimage_flow` for the reversed field `-X`. -/
theorem exists_isSliceChart_preimage_flow_of_stableSet (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {q a : M} {A : Set M} {L : Submodule ℝ E}
    {φA : OpenPartialHomeomorph M E} (hφA : φA ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hA : IsSliceChart φA (L : Set E) A) (haφA : a ∈ φA.source)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A a) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) a) = ⊤) (t : ℝ) :
    ∃ φ' : OpenPartialHomeomorph M E, φ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart φ' (L : Set E) (hX.flow (-t) ⁻¹' A) ∧ hX.flow t a ∈ φ'.source ∧
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow (-t) ⁻¹' A) (hX.flow t a)) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) (hX.flow t a)) = ⊤ := by
  rw [hX.stableSet_eq_unstableSet_neg hf] at htr ⊢
  have hset : (hX.neg hf).flow (-(-t)) ⁻¹' A = hX.flow (-t) ⁻¹' A := by
    rw [hX.neg_flow hf, neg_neg]; rfl
  have hpt : (hX.neg hf).flow (-t) a = hX.flow t a := by
    rw [hX.neg_flow hf, Flow.reverse_apply, neg_neg]
  rw [← hset, ← hpt]
  exact (hX.neg hf).exists_isSliceChart_preimage_flow hφA hA haφA htr (-t)

/-- **In a Morse box the flow is the split hyperbolic flow, forward in time.** Let `X` be linear in
the Morse chart `φ`, whose coordinate cube of radius `ε` lies in the chart. If the split
coordinates `z` have contracting part of norm at most `ε`, and the split hyperbolic orbit of `z`
has expanding part of norm at most `ε` at a time `t ≥ 0`, then at time `t` the flow of `X` from the
point with split coordinates `z` is the point with split coordinates `(e^{-t} u, e^t v)`. -/
theorem flow_toChart_symm_splitCoord_symm_of_nonneg (hX : IsAdaptedPseudoGradient f X)
    {q : M} (φ : MorseChart E f q)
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
point with split coordinates `z` is the point with split coordinates `(e^{-t} u, e^t v)`. -/
theorem flow_toChart_symm_splitCoord_symm_of_nonpos (hX : IsAdaptedPseudoGradient f X)
    {q : M} (φ : MorseChart E f q)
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

/-- An orbit leaving a Morse box near the stable plane does not reach the entrance face near the
stable plane: while it is the model orbit its contracting coordinate stays below `ε`, and once it
has left through the exit face, where `f < f q`, it cannot reach the entrance face, where
`f > f q`. -/
private theorem flow_ne_of_norm_fst_lt (hX : IsAdaptedPseudoGradient f X) {q : M}
    (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target)
    {z e : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))}
    (hzf : ‖z.fst‖ < ε) (hzs : ‖z.snd‖ ≤ ε) (hz0 : z.snd ≠ 0)
    (hzn : Module.finrank ℝ E * ‖z.fst‖ ^ 2 < ε ^ 2) (hef : ‖e.fst‖ = ε) (hes : ‖e.snd‖ ≤ ε)
    (hen : Module.finrank ℝ E * ‖e.snd‖ ^ 2 < ε ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    hX.flow t (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z))) ≠
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm e)) := by
  intro h
  have hmem (w : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)))
      (h₁ : ‖w.fst‖ ≤ ε) (h₂ : ‖w.snd‖ ≤ ε) :
      φ.coord.symm (φ.splitCoord.symm w) ∈ φ.toChart.target :=
    MorseChart.coord_symm_splitCoord_symm_mem_target_of_norm_le hε₁ h₁ h₂
  have hfst (s : ℝ) (hs : 0 ≤ s) : ‖(splitQuadraticFlow s z).fst‖ ≤ ‖z.fst‖ := by
    rw [norm_fst_splitQuadraticFlow]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
  set τ := splitExitTime ε z
  have hτ : 0 ≤ τ := splitExitTime_nonneg hzs
  rcases le_or_gt t τ with htτ | hτt
  · -- Up to the exit time the orbit is the model orbit, whose contracting coordinate is below `ε`.
    have hsnd := (norm_snd_splitQuadraticFlow_le_iff hε hz0).2 htτ
    rw [hX.flow_toChart_symm_splitCoord_symm_of_nonneg φ hφ hε₁ ht hzf.le hsnd] at h
    have h₂ := φ.injOn_toChart_symm_coord_symm_splitCoord_symm
      (hmem _ ((hfst t ht).trans hzf.le) hsnd) (hmem e hef.le hes) h
    have h₃ := hfst t ht
    rw [h₂, hef] at h₃
    linarith
  · -- At the exit time `τ` the orbit is on the exit face, where `f < f q`.
    have hexit := norm_snd_splitQuadraticFlow_splitExitTime hε hz0
    have hout : f (hX.flow τ (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z)))) < f q := by
      rw [hX.flow_toChart_symm_splitCoord_symm_of_nonneg φ hφ hε₁ hτ hzf.le hexit.le]
      refine MorseChart.apply_lt_of_norm_snd_eq (hmem _ ((hfst τ hτ).trans hzf.le) hexit.le)
        hexit ?_
      calc (Module.finrank ℝ E : ℝ) * ‖(splitQuadraticFlow τ z).fst‖ ^ 2
          ≤ Module.finrank ℝ E * ‖z.fst‖ ^ 2 := by gcongr; exact hfst τ hτ
        _ < ε ^ 2 := hzn
    have hin : f q < f (hX.flow t (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z)))) := by
      rw [h]
      exact MorseChart.lt_apply_of_norm_fst_eq (hmem e hef.le hes) hef hen
    linarith [hX.antitone_flow (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z))) hτt.le]

/-- **An orbit between the two halves of a Morse box stays in the box.** Let `X` be linear in the
Morse chart `φ` at `q`, whose coordinate cube of radius `ε` lies in the chart. Let `z` be split
coordinates near the stable plane and `e` split coordinates near the unstable plane, in the sense
that `n ‖z.fst‖² < ε²` and `n ‖e.snd‖² < ε²` for `n = dim E`. If the flow carries the point with
coordinates `z` to the point with coordinates `e` in a time `T ≥ 0`, then the split hyperbolic
orbit of `z` stays in the box `‖u‖ ≤ ε, ‖v‖ ≤ ε` up to time `T`. Otherwise the orbit would leave
the box through the exit face, where `f < f q`, and later reach the entrance face, where
`f > f q`, while `f` does not increase along the flow. -/
theorem forall_norm_splitQuadraticFlow_le_of_flow_eq (hX : IsAdaptedPseudoGradient f X)
    {q : M} (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target)
    {z e : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))}
    (hzf : ‖z.fst‖ < ε) (hzs : ‖z.snd‖ ≤ ε) (hzn : Module.finrank ℝ E * ‖z.fst‖ ^ 2 < ε ^ 2)
    (hef : ‖e.fst‖ ≤ ε) (hes : ‖e.snd‖ ≤ ε) (hen : Module.finrank ℝ E * ‖e.snd‖ ^ 2 < ε ^ 2)
    {T : ℝ} (hT : 0 ≤ T)
    (h : hX.flow T (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z))) =
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm e))) :
    ∀ s ∈ uIcc 0 T, ‖(splitQuadraticFlow s z).fst‖ ≤ ε ∧ ‖(splitQuadraticFlow s z).snd‖ ≤ ε := by
  -- It suffices that the model orbit has not left the box through the exit face by time `T`.
  rw [uIcc_of_le hT]
  suffices hsnd : ‖(splitQuadraticFlow T z).snd‖ ≤ ε from
    fun s hs ↦ norm_fst_le_and_norm_snd_le_splitQuadraticFlow hzf.le hsnd hs
  by_contra hTz
  push Not at hTz
  have hz0 : z.snd ≠ 0 := by
    rintro h0
    rw [norm_snd_splitQuadraticFlow, h0, norm_zero, mul_zero] at hTz
    linarith
  have hsnde (s : ℝ) (hs : s ≤ 0) : ‖(splitQuadraticFlow s e).snd‖ ≤ ‖e.snd‖ := by
    rw [norm_snd_splitQuadraticFlow]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 hs)
  have hflowe (ν : ℝ) : hX.flow ν (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm e))) =
      hX.flow (T + ν) (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z))) := by
    rw [← h, ← Flow.map_add, add_comm]
  by_cases hfar : e.fst = 0 ∨ splitEntryTime ε e ≤ -T
  · -- The backward model orbit from `e` stays in the box for the time `T`, so it ends at `z`, and
    -- then the forward model orbit of `z` ends at `e`, inside the box.
    have hbox : ‖(splitQuadraticFlow (-T) e).fst‖ ≤ ε := by
      by_cases h0 : e.fst = 0
      · rw [norm_fst_splitQuadraticFlow, h0, norm_zero, mul_zero]
        exact hε.le
      · exact (norm_fst_splitQuadraticFlow_le_iff hε h0).2 (hfar.resolve_left h0)
    have hb := hX.flow_toChart_symm_splitCoord_symm_of_nonpos φ hφ hε₁ (by linarith) hes hbox
    rw [hflowe, add_neg_cancel, Flow.map_zero_apply] at hb
    have hz := φ.injOn_toChart_symm_coord_symm_splitCoord_symm
      (MorseChart.coord_symm_splitCoord_symm_mem_target_of_norm_le hε₁ hzf.le hzs)
      (MorseChart.coord_symm_splitCoord_symm_mem_target_of_norm_le hε₁ hbox
        ((hsnde _ (by linarith)).trans hes)) hb
    rw [hz, ← Flow.map_add, add_neg_cancel, Flow.map_zero_apply] at hTz
    linarith
  -- Otherwise, at the time `T + ν` the orbit of `z` reaches the entrance face, which it cannot.
  push Not at hfar
  obtain ⟨he0, hν⟩ := hfar
  have hν0 : splitEntryTime ε e ≤ 0 := splitEntryTime_nonpos hef
  have hX₂ := hX.flow_toChart_symm_splitCoord_symm_of_nonpos φ hφ hε₁ hν0 hes
    (norm_fst_splitQuadraticFlow_splitEntryTime hε he0).le
  rw [hflowe] at hX₂
  exact flow_ne_of_norm_fst_lt hX φ hφ hε hε₁ hzf hzs hz0 hzn
    (norm_fst_splitQuadraticFlow_splitEntryTime hε he0) ((hsnde _ hν0).trans hes)
    (lt_of_le_of_lt (by gcongr; exact hsnde _ hν0) hen) (by linarith) hX₂

/-- Flowing a point `a` of `W^s(q)` forward into the coordinate cube of radius `r` of a Morse chart
at `q`, together with a set `A` through `a`, flattened and transverse to `W^s(q)` at `a`. -/
private theorem exists_flow_mem_source_of_mem_stableSet (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {q : M} (φ : MorseChart E f q) {r : ℝ} (hr : 0 < r) {a : M}
    {A : Set M} (ha : a ∈ hX.flow.stableSet q) {L : Submodule ℝ E}
    {φA : OpenPartialHomeomorph M E} (hφA : φA ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hA : IsSliceChart φA (L : Set E) A) (haφA : a ∈ φA.source) (haA : a ∈ A)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A a) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) a) = ⊤) :
    ∃ t : ℝ, hX.flow t a ∈ φ.toChart.source ∧ ‖φ.coord (φ.toChart (hX.flow t a))‖ < r ∧
      hX.flow t a ∈ hX.flow.stableSet q ∧ hX.flow t a ∈ hX.flow (-t) ⁻¹' A ∧
      ∃ φ' : OpenPartialHomeomorph M E, φ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
        IsSliceChart φ' (L : Set E) (hX.flow (-t) ⁻¹' A) ∧ hX.flow t a ∈ φ'.source ∧
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow (-t) ⁻¹' A) (hX.flow t a)) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) (hX.flow t a)) = ⊤ := by
  obtain ⟨t, htφ, htr'⟩ :=
    ((Flow.mem_stableSet.1 ha).eventually (φ.eventually_mem_source_norm_coord_lt hr)).exists
  exact ⟨t, htφ, htr', (Flow.apply_mem_stableSet_iff _ _).2 ha,
    by rw [mem_preimage, Flow.map_neg_apply_map]; exact haA,
    hX.exists_isSliceChart_preimage_flow_of_stableSet hf hφA hA haφA htr t⟩

/-- Flowing a point `b` of `W^u(q)` backward into the coordinate cube of radius `r` of a Morse
chart at `q`, together with a set `Z` through `b`, flattened and transverse to `W^u(q)` at `b`. -/
private theorem exists_flow_mem_source_of_mem_unstableSet (hX : IsAdaptedPseudoGradient f X)
    {q : M} (φ : MorseChart E f q) {r : ℝ} (hr : 0 < r) {b : M} {Z : Set M}
    (hb : b ∈ hX.flow.unstableSet q) {L : Submodule ℝ E} {φZ : OpenPartialHomeomorph M E}
    (hφZ : φZ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hZ : IsSliceChart φZ (L : Set E) Z)
    (hbφZ : b ∈ φZ.source) (hbZ : b ∈ Z)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) Z b) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) b) = ⊤) :
    ∃ s : ℝ, hX.flow s b ∈ φ.toChart.source ∧ ‖φ.coord (φ.toChart (hX.flow s b))‖ < r ∧
      hX.flow s b ∈ hX.flow.unstableSet q ∧ hX.flow s b ∈ hX.flow (-s) ⁻¹' Z ∧
      ∃ φ' : OpenPartialHomeomorph M E, φ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
        IsSliceChart φ' (L : Set E) (hX.flow (-s) ⁻¹' Z) ∧ hX.flow s b ∈ φ'.source ∧
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow (-s) ⁻¹' Z) (hX.flow s b)) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) (hX.flow s b)) = ⊤ := by
  obtain ⟨s, hsφ, hsr⟩ :=
    ((Flow.mem_unstableSet.1 hb).eventually (φ.eventually_mem_source_norm_coord_lt hr)).exists
  exact ⟨s, hsφ, hsr, (Flow.apply_mem_unstableSet_iff _ _).2 hb,
    by rw [mem_preimage, Flow.map_neg_apply_map]; exact hbZ,
    hX.exists_isSliceChart_preimage_flow hφZ hZ hbφZ htr s⟩

/-- A set through a point `a₁` of the stable plane of a Morse box, flattened and transverse to
`W^s(q)` there, contains near `a₁` a Lipschitz graph `v ↦ (g v, v)` over the expanding factor, read
in the split coordinates, inside the box of radius `ε`. -/
private theorem exists_graph_snd_of_isSliceChart (hX : IsAdaptedPseudoGradient f X) {q : M}
    (φ : MorseChart E f q) {ρ ε : ℝ} (hερ : ε < ρ)
    (hloc : ∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
      (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0) ∧
      (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0))
    {a₁ : M} (ha₁φ : a₁ ∈ φ.toChart.source) (ha₁ε : ‖φ.coord (φ.toChart a₁)‖ < ε)
    (ha₁s : a₁ ∈ hX.flow.stableSet q) {A₁ : Set M} {L : Submodule ℝ E}
    {φ' : OpenPartialHomeomorph M E} (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hA₁ : IsSliceChart φ' (L : Set E) A₁) (ha₁φ' : a₁ ∈ φ'.source) (ha₁A₁ : a₁ ∈ A₁)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A₁ a₁) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) a₁) = ⊤) :
    ∃ δ > 0, ∃ (K : ℝ≥0) (g : ({i // ¬φ.weight i = 1} → ℝ) → {i // φ.weight i = 1} → ℝ),
      LipschitzOnWith K g (closedBall 0 δ) ∧
      WithLp.toLp 2 (g 0, 0) = φ.splitCoord (φ.coord (φ.toChart a₁)) ∧
      ∀ v ∈ closedBall 0 δ, ‖g v‖ < ε ∧
        φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (g v, v))) ∈ φ.toChart.target ∧
        φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (g v, v)))) ∈ A₁ := by
  have ha₁Φ : (φ.splitCoord (φ.coord (φ.toChart a₁))).snd = 0 :=
    ((hloc a₁ ha₁φ (ha₁ε.trans hερ)).1).1 ha₁s
  obtain ⟨ψ, ψ', hψ, hψ', hψ₀, hψs⟩ :=
    exists_hasStrictFDerivAt_splitCoord φ (pr := WithLp.sndL 2 ℝ _ _)
      (fun v ↦ ⟨WithLp.toLp 2 (0, v), rfl⟩)
      ((hX.eventually_mem_stableSet_iff_and_mem_unstableSet_iff φ hloc ha₁φ
        (ha₁ε.trans hερ)).mono fun _ h ↦ h.1) hφ' hA₁ ha₁φ ha₁φ' ha₁A₁ ha₁s htr
  obtain ⟨δ₀, hδ₀, K, g, hg, hg₀, hgpts⟩ :=
    exists_lipschitzOnWith_graph_snd_of_hasStrictFDerivAt hψ hψ' (by rw [hψ₀]; exact ha₁Φ) hψs
  rw [hψ₀] at hg₀
  -- Shrink the ball so that the graph lies in the box of radius `ε`.
  have hg₀ε : ‖g 0‖ < ε := by
    rw [hg₀]
    exact (le_max_left _ _).trans_lt ((φ.max_norm_fst_norm_snd_splitCoord _).trans_lt ha₁ε)
  obtain ⟨δ, hδ, hδs⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (closedBall_mem_nhds 0 hδ₀)
    (((hg.continuousOn.continuousAt (closedBall_mem_nhds 0 hδ₀)).norm).eventually_lt
      continuousAt_const hg₀ε))
  refine ⟨δ, hδ, K, g, hg.mono fun v hv ↦ (hδs hv).1,
    WithLp.ofLp_injective 2 (Prod.ext (by simp only [hg₀]; rfl) (by simpa using ha₁Φ.symm)),
    fun v hv ↦ ⟨(hδs hv).2, ?_⟩⟩
  obtain ⟨z, hz, hzv⟩ := hgpts v (hδs hv).1
  rw [← hzv]
  exact hz

/-- A set through a point `b₁` of the unstable plane of a Morse box, flattened and transverse to
`W^u(q)` there, contains near `b₁` a Lipschitz graph `u ↦ (u, k u)` over the contracting factor,
read in the split coordinates, inside the box of radius `ε`. -/
private theorem exists_graph_fst_of_isSliceChart (hX : IsAdaptedPseudoGradient f X) {q : M}
    (φ : MorseChart E f q) {ρ ε : ℝ} (hερ : ε < ρ)
    (hloc : ∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
      (w ∈ hX.flow.stableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0) ∧
      (w ∈ hX.flow.unstableSet q ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0))
    {b₁ : M} (hb₁φ : b₁ ∈ φ.toChart.source) (hb₁ε : ‖φ.coord (φ.toChart b₁)‖ < ε)
    (hb₁u : b₁ ∈ hX.flow.unstableSet q) {Z₁ : Set M} {L : Submodule ℝ E}
    {φ' : OpenPartialHomeomorph M E} (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hZ₁ : IsSliceChart φ' (L : Set E) Z₁) (hb₁φ' : b₁ ∈ φ'.source) (hb₁Z₁ : b₁ ∈ Z₁)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) Z₁ b₁) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) b₁) = ⊤) :
    ∃ η > 0, ∃ (K : ℝ≥0) (k : ({i // φ.weight i = 1} → ℝ) → {i // ¬φ.weight i = 1} → ℝ),
      LipschitzOnWith K k (closedBall 0 η) ∧
      WithLp.toLp 2 (0, k 0) = φ.splitCoord (φ.coord (φ.toChart b₁)) ∧
      ∀ u ∈ closedBall 0 η, ‖k u‖ < ε ∧
        φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (u, k u))) ∈ φ.toChart.target ∧
        φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (WithLp.toLp 2 (u, k u)))) ∈ Z₁ := by
  have hb₁Φ : (φ.splitCoord (φ.coord (φ.toChart b₁))).fst = 0 :=
    ((hloc b₁ hb₁φ (hb₁ε.trans hερ)).2).1 hb₁u
  obtain ⟨χ, χ', hχ, hχ', hχ₀, hχs⟩ :=
    exists_hasStrictFDerivAt_splitCoord φ (pr := WithLp.fstL 2 ℝ _ _)
      (fun u ↦ ⟨WithLp.toLp 2 (u, 0), rfl⟩)
      ((hX.eventually_mem_stableSet_iff_and_mem_unstableSet_iff φ hloc hb₁φ
        (hb₁ε.trans hερ)).mono fun _ h ↦ h.2) hφ' hZ₁ hb₁φ hb₁φ' hb₁Z₁ hb₁u htr
  obtain ⟨η₀, hη₀, K, k, hk, hk₀, hkpts⟩ :=
    exists_lipschitzOnWith_graph_fst_of_hasStrictFDerivAt hχ hχ' (by rw [hχ₀]; exact hb₁Φ) hχs
  rw [hχ₀] at hk₀
  -- Shrink the ball so that the graph lies in the box of radius `ε`.
  have hk₀ε : ‖k 0‖ < ε := by
    rw [hk₀]
    exact (le_max_right _ _).trans_lt ((φ.max_norm_fst_norm_snd_splitCoord _).trans_lt hb₁ε)
  obtain ⟨η, hη, hηs⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (closedBall_mem_nhds 0 hη₀)
    (((hk.continuousOn.continuousAt (closedBall_mem_nhds 0 hη₀)).norm).eventually_lt
      continuousAt_const hk₀ε))
  refine ⟨η, hη, K, k, hk.mono fun u hu ↦ (hηs hu).1,
    WithLp.ofLp_injective 2 (Prod.ext (by simpa using hb₁Φ.symm) (by simp only [hk₀]; rfl)),
    fun u hu ↦ ⟨(hηs hu).2, ?_⟩⟩
  obtain ⟨z, hz, hzu⟩ := hkpts u (hηs hu).1
  rw [← hzu]
  exact hz

/-- Flowing for a fixed time `t` the points read back on `M` through a Morse chart from split
coordinates tending to those of a point `y` of the chart gives points tending to `flow t y`. -/
private theorem tendsto_flow_toChart_symm_coord_symm_splitCoord_symm
    (hX : IsAdaptedPseudoGradient f X) {q : M} (φ : MorseChart E f q) (t : ℝ) {y : M}
    (hy : y ∈ φ.toChart.source) {ι : Type*} {l : Filter ι}
    {z : ι → WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))}
    (hz : Tendsto z l (𝓝 (φ.splitCoord (φ.coord (φ.toChart y))))) :
    Tendsto (fun i ↦ hX.flow t (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (z i))))) l
      (𝓝 (hX.flow t y)) := by
  have h := (φ.continuousAt_toChart_symm_coord_symm_splitCoord_symm
    (z := φ.splitCoord (φ.coord (φ.toChart y))) (by simpa using φ.toChart.map_source hy)).tendsto
  rw [φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hy] at h
  exact ((hX.flow.continuous_toFun t).tendsto _).comp (h.comp hz)

/-- **Gluing in a fixed time at a critical point.** Let `X` be a pseudo-gradient adapted to a
Morse function `f` on a compact manifold, and `q` a critical point. Let `A` be a set through a
point `a` of `W^s(q)`, flattened near `a` by a chart of the maximal atlas and transverse to
`W^s(q)` at `a`, and `Z` a set through a point `b` of `W^u(q)`, flattened near `b` by a chart of the
maximal atlas and transverse to `W^u(q)` at `b`. Then there are points `w T` of `A`, for all large
`T`, which the flow carries in time `T` into `Z`, and as `T → ∞` the points `w T` tend to `a` while
the points `flow T (w T)` tend to `b`: the configuration broken at `q` is glued by orbits of every
large length. -/
theorem exists_tendsto_eventually_flow_mem_of_isSliceChart (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {q a b : M} {A Z : Set M} (ha : a ∈ hX.flow.stableSet q)
    (hb : b ∈ hX.flow.unstableSet q) {LA LZ : Submodule ℝ E}
    {φA φZ : OpenPartialHomeomorph M E} (hφA : φA ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hA : IsSliceChart φA (LA : Set E) A) (haφA : a ∈ φA.source) (haA : a ∈ A)
    (htrA : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A a) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) a) = ⊤)
    (hφZ : φZ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hZ : IsSliceChart φZ (LZ : Set E) Z)
    (hbφZ : b ∈ φZ.source) (hbZ : b ∈ Z)
    (htrZ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) Z b) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) b) = ⊤) :
    ∃ w : ℝ → M, Tendsto w atTop (𝓝 a) ∧ Tendsto (fun T ↦ hX.flow T (w T)) atTop (𝓝 b) ∧
      ∀ᶠ T in atTop, w T ∈ A ∧ hX.flow T (w T) ∈ Z := by
  obtain ⟨φ, ρ, hφ, hρ, hT, hloc⟩ :=
    hX.exists_morseChart_box hf (hX.mfderiv_eq_zero_of_mem_stableSet ha)
  have hε₁ : ∀ z, ‖z‖ ≤ ρ / 2 → φ.coord.symm z ∈ φ.toChart.target := fun z hz ↦
    hT z (hz.trans_lt (half_lt_self hρ))
  -- Flow `a` forward and `b` backward into the box of radius `ρ / 2`, where the images of `A` and
  -- `Z` contain Lipschitz graphs over the expanding and the contracting factor.
  obtain ⟨t₁, ha₁φ, ha₁ε, ha₁s, ha₁A, φA', hφA', hA₁, ha₁φA', htrA₁⟩ :=
    exists_flow_mem_source_of_mem_stableSet hX hf φ (half_pos hρ) ha hφA hA haφA haA htrA
  obtain ⟨s₂, hb₁φ, hb₁ε, hb₁u, hb₁Z, φZ', hφZ', hZ₁, hb₁φZ', htrZ₁⟩ :=
    exists_flow_mem_source_of_mem_unstableSet hX φ (half_pos hρ) hb hφZ hZ hbφZ hbZ htrZ
  obtain ⟨δ, hδ, Kg, g, hg, hg₀, hgpts⟩ := exists_graph_snd_of_isSliceChart hX φ
    (half_lt_self hρ) hloc ha₁φ ha₁ε ha₁s hφA' hA₁ ha₁φA' ha₁A htrA₁
  obtain ⟨η, hη, Kk, k, hk, hk₀, hkpts⟩ := exists_graph_fst_of_isSliceChart hX φ
    (half_lt_self hρ) hloc hb₁φ hb₁ε hb₁u hφZ' hZ₁ hb₁φZ' hb₁Z htrZ₁
  set Ψ : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ)) → M :=
    fun z ↦ φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z))
  -- In model time `T - t₁ + s₂`, a point of the first graph reaches the second.
  have hτ : Tendsto (fun T ↦ T - t₁ + s₂) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)
  obtain ⟨T₀, hT₀⟩ := (hτ.eventually ((eventually_existsUnique_splitQuadraticFlow_snd_eq hδ hη hg
    hk).and (eventually_ge_atTop 0))).exists_forall_of_atTop
  choose! y hy using fun T (hT : T₀ ≤ T) ↦ (hT₀ T hT).1.exists
  -- The model orbit stays in the box, where it is the flow, and it ends in the image of `Z`.
  have hev (T : ℝ) (hT : T₀ ≤ T) :
      hX.flow (-t₁) (Ψ (WithLp.toLp 2 (g (y T), y T))) ∈ A ∧
        hX.flow T (hX.flow (-t₁) (Ψ (WithLp.toLp 2 (g (y T), y T)))) =
          hX.flow (-s₂) (Ψ (splitQuadraticFlow (T - t₁ + s₂) (WithLp.toLp 2 (g (y T), y T)))) ∧
        hX.flow T (hX.flow (-t₁) (Ψ (WithLp.toLp 2 (g (y T), y T)))) ∈ Z := by
    obtain ⟨hyδ, hyη, hyk⟩ := hy T hT
    have hsq : splitQuadraticFlow (T - t₁ + s₂) (WithLp.toLp 2 (g (y T), y T)) =
        WithLp.toLp 2 (_, k _) := WithLp.ofLp_injective 2 (Prod.ext rfl hyk)
    have hend : hX.flow T (hX.flow (-t₁) (Ψ (WithLp.toLp 2 (g (y T), y T)))) =
        hX.flow (-s₂) (Ψ (splitQuadraticFlow (T - t₁ + s₂) (WithLp.toLp 2 (g (y T), y T)))) := by
      have hmodel : hX.flow (T - t₁ + s₂) (Ψ (WithLp.toLp 2 (g (y T), y T))) =
          Ψ (splitQuadraticFlow (T - t₁ + s₂) (WithLp.toLp 2 (g (y T), y T))) :=
        hX.flow_toChart_symm_splitCoord_symm_of_nonneg φ hφ hε₁ (hT₀ T hT).2
          (hgpts _ hyδ).1.le (by rw [hsq]; exact (hkpts _ hyη).1.le)
      rw [← hmodel, ← Flow.map_add, ← Flow.map_add]; congr 1; ring
    exact ⟨(hgpts _ hyδ).2.2, hend, by rw [hend, hsq]; exact (hkpts _ hyη).2.2⟩
  -- Convergence, from the model.
  obtain ⟨-, hstart, hfinish⟩ := tendsto_splitQuadraticFlow_of_splitQuadraticFlow_snd_eq hg
    hk hτ (y := y) ((eventually_ge_atTop T₀).mono fun T hT ↦ hy T hT)
  refine ⟨fun T ↦ hX.flow (-t₁) (Ψ (WithLp.toLp 2 (g (y T), y T))), ?_, ?_,
    (eventually_ge_atTop T₀).mono fun T hT ↦ ⟨(hev T hT).1, (hev T hT).2.2⟩⟩
  · simpa only [Flow.map_neg_apply_map] using
      tendsto_flow_toChart_symm_coord_symm_splitCoord_symm hX φ (-t₁) ha₁φ (hg₀ ▸ hstart)
  · have h := tendsto_flow_toChart_symm_coord_symm_splitCoord_symm hX φ (-s₂) hb₁φ (hk₀ ▸ hfinish)
    rw [Flow.map_neg_apply_map] at h
    exact h.congr' ((eventually_ge_atTop T₀).mono fun T hT ↦ (hev T hT).2.1.symm)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- A small cube of a Morse chart around a point inside it is a neighbourhood of the point. -/
private theorem setOf_mem_source_norm_coord_lt_mem_nhds {q : M} (φ : MorseChart E f q) {r : ℝ}
    {y : M} (hy : y ∈ φ.toChart.source) (hyr : ‖φ.coord (φ.toChart y)‖ < r) :
    {w | w ∈ φ.toChart.source ∧ ‖φ.coord (φ.toChart w)‖ < r} ∈ 𝓝 y := by
  have hc : ContinuousAt (fun w ↦ ‖φ.coord (φ.toChart w)‖) y :=
    (φ.continuous_coord.continuousAt.comp (φ.toChart.continuousAt hy)).norm
  filter_upwards [φ.toChart.open_source.mem_nhds hy, hc.eventually_lt continuousAt_const hyr]
    with w hw hwr using ⟨hw, hwr⟩

/-- **A glued orbit read in the Morse box.** Let `X` be linear in the Morse chart `φ` at `q`, whose
coordinate cube of radius `ε` lies in the chart, and let `r ≤ ε` with `n r² < ε²`, `n = dim E`.
If the flow carries a point `P` of the cube of radius `r` in a time `T ≥ 0` to a point `Q` of that
cube, then in the split coordinates `Φ` the orbit is that of the split hyperbolic flow:
`Φ Q = φ_T (Φ P)`. -/
private theorem splitCoord_eq_splitQuadraticFlow_of_flow_eq (hX : IsAdaptedPseudoGradient f X)
    {q : M} (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε r : ℝ} (hε : 0 < ε) (hε₁ : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target)
    (hrε : r ≤ ε) (hnr : (Module.finrank ℝ E : ℝ) * r ^ 2 < ε ^ 2) {P Q : M} {T : ℝ}
    (hT : 0 ≤ T) (hPφ : P ∈ φ.toChart.source) (hPr : ‖φ.coord (φ.toChart P)‖ < r)
    (hQφ : Q ∈ φ.toChart.source) (hQr : ‖φ.coord (φ.toChart Q)‖ < r) (hPQ : hX.flow T P = Q) :
    φ.splitCoord (φ.coord (φ.toChart Q)) =
      splitQuadraticFlow T (φ.splitCoord (φ.coord (φ.toChart P))) := by
  have hΨP := φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hPφ
  have hΨQ := φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hQφ
  have hPmax := φ.max_norm_fst_norm_snd_splitCoord (φ.coord (φ.toChart P))
  have hQmax := φ.max_norm_fst_norm_snd_splitCoord (φ.coord (φ.toChart Q))
  have hzf := (le_max_left _ _).trans_lt (hPmax.trans_lt hPr)
  have hzs := (le_max_right _ _).trans_lt (hPmax.trans_lt hPr)
  have hef := (le_max_left _ _).trans_lt (hQmax.trans_lt hQr)
  have hes := (le_max_right _ _).trans_lt (hQmax.trans_lt hQr)
  have hsq (x : ℝ) (hx₀ : 0 ≤ x) (hx : x < r) : (Module.finrank ℝ E : ℝ) * x ^ 2 < ε ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀ hx.le 2) (Nat.cast_nonneg _)).trans_lt hnr
  -- The model orbit stays in the box, where it is the flow.
  have hbox := hX.forall_norm_splitQuadraticFlow_le_of_flow_eq φ hφ hε hε₁
    (hzf.trans_le hrε) (hzs.le.trans hrε) (hsq _ (norm_nonneg _) hzf) (hef.le.trans hrε)
    (hes.le.trans hrε) (hsq _ (norm_nonneg _) hes) hT (by rw [hΨP, hΨQ]; exact hPQ)
  have hflow := hX.flow_toChart_symm_splitCoord_symm φ hφ hε₁ hbox
  rw [hΨP, hPQ] at hflow
  rw [hflow]
  obtain ⟨h₁, h₂⟩ := hbox T right_mem_uIcc
  exact φ.splitCoord_coord_toChart_toChart_symm_coord_symm_splitCoord_symm
    (MorseChart.coord_symm_splitCoord_symm_mem_target_of_norm_le hε₁ h₁ h₂)

/-- In dimension `n`, there is a radius `0 < r ≤ ε` with `n r² < ε²`. -/
private theorem exists_pos_le_mul_sq_lt {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ r > 0, r ≤ ε ∧ (n : ℝ) * r ^ 2 < ε ^ 2 := by
  refine ⟨ε / (n + 1), by positivity,
    div_le_self hε.le (le_add_of_nonneg_left (Nat.cast_nonneg n)), ?_⟩
  rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg ε, mul_pos (mul_pos hε hε) (by positivity : (0 : ℝ) < n + 1),
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **The glued orbits are unique.** In the setting of
`exists_tendsto_eventually_flow_mem_of_isSliceChart`, suppose also that `A` and `Z` have the
dimensions for which the glued orbits are isolated: `dim A ≤ ind q`, the dimension of `W^u(q)`, and
`dim Z + ind q ≤ dim M`, so that `dim Z ≤ dim W^s(q)`. By transversality both are then equalities.
Then there are neighbourhoods `Na` of `a` and `Nb` of `b` such that, for all large `T`, at most one
point of `A ∩ Na` is carried by the flow in time `T` into `Z ∩ Nb`.

In a Morse box at `q`, flowed into the box, `A` and `Z` are Lipschitz graphs over the expanding and
the contracting factor (`TauCeti.exists_forall_norm_splitCoord_sub_le`), and two glued orbits of
length `T` read there as orbits of the split hyperbolic flow between these graphs, which agree for
large `T` (`TauCeti.eq_of_norm_sub_le_of_norm_splitQuadraticFlow_sub_le`). -/
theorem eventually_eq_of_flow_mem_of_isSliceChart (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {q a b : M} {A Z : Set M} (ha : a ∈ hX.flow.stableSet q)
    (hb : b ∈ hX.flow.unstableSet q) {LA LZ : Submodule ℝ E}
    {φA φZ : OpenPartialHomeomorph M E} (hφA : φA ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hA : IsSliceChart φA (LA : Set E) A) (haφA : a ∈ φA.source) (haA : a ∈ A)
    (htrA : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A a) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) a) = ⊤)
    (hφZ : φZ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hZ : IsSliceChart φZ (LZ : Set E) Z)
    (hbφZ : b ∈ φZ.source) (hbZ : b ∈ Z)
    (htrZ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) Z b) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) b) = ⊤)
    (hdimA : Module.finrank ℝ LA ≤ manifoldMorseIndex 𝓘(ℝ, E) f q)
    (hdimZ : Module.finrank ℝ LZ + manifoldMorseIndex 𝓘(ℝ, E) f q ≤ Module.finrank ℝ E) :
    ∃ Na ∈ 𝓝 a, ∃ Nb ∈ 𝓝 b, ∀ᶠ T in atTop, ∀ w ∈ A ∩ Na, ∀ w' ∈ A ∩ Na,
      hX.flow T w ∈ Z ∩ Nb → hX.flow T w' ∈ Z ∩ Nb → w = w' := by
  obtain ⟨φ, ρ, hφ, hρ, hT, hloc⟩ :=
    hX.exists_morseChart_box hf (hX.mfderiv_eq_zero_of_mem_stableSet ha)
  have hε₁ : ∀ z, ‖z‖ ≤ ρ / 2 → φ.coord.symm z ∈ φ.toChart.target := fun z hz ↦
    hT z (hz.trans_lt (half_lt_self hρ))
  -- Work in a cube of radius `r` with `n r² < (ρ / 2)²`, flowing `a` and `b` into it; there the
  -- images of `A` and `Z` are Lipschitz graphs over the expanding and the contracting factor.
  obtain ⟨r, hr, hrε, hnr⟩ := exists_pos_le_mul_sq_lt (half_pos hρ) (Module.finrank ℝ E)
  obtain ⟨t₁, ha₁φ, ha₁r, ha₁s, ha₁A, φA', hφA', hA₁, ha₁φA', htrA₁⟩ :=
    exists_flow_mem_source_of_mem_stableSet hX hf φ hr ha hφA hA haφA haA htrA
  obtain ⟨s₂, hb₁φ, hb₁r, hb₁u, hb₁Z, φZ', hφZ', hZ₁, hb₁φZ', htrZ₁⟩ :=
    exists_flow_mem_source_of_mem_unstableSet hX φ hr hb hφZ hZ hbφZ hbZ htrZ
  have hrρ := hrε.trans_lt (half_lt_self hρ)
  obtain ⟨KA, UA, hUA, hKA⟩ := exists_forall_norm_splitCoord_sub_le φ (pr := WithLp.sndL 2 ℝ _ _)
    (fun v ↦ ⟨WithLp.toLp 2 (0, v), rfl⟩)
    ((hX.eventually_mem_stableSet_iff_and_mem_unstableSet_iff φ hloc ha₁φ
      (ha₁r.trans hrρ)).mono fun _ h ↦ h.1) hφA' hA₁ ha₁φ ha₁φA' ha₁A ha₁s htrA₁
    (by rw [φ.finrank_snd_splitCoord]; exact hdimA)
  obtain ⟨KZ, UZ, hUZ, hKZ⟩ := exists_forall_norm_splitCoord_sub_le φ (pr := WithLp.fstL 2 ℝ _ _)
    (fun u ↦ ⟨WithLp.toLp 2 (u, 0), rfl⟩)
    ((hX.eventually_mem_stableSet_iff_and_mem_unstableSet_iff φ hloc hb₁φ
      (hb₁r.trans hrρ)).mono fun _ h ↦ h.2) hφZ' hZ₁ hb₁φ hb₁φZ' hb₁Z hb₁u htrZ₁
    (by have := φ.finrank_fst_splitCoord_add_manifoldMorseIndex; omega)
  set C := {w | w ∈ φ.toChart.source ∧ ‖φ.coord (φ.toChart w)‖ < r}
  refine ⟨hX.flow t₁ ⁻¹' (UA ∩ C), (hX.flow.continuous_toFun t₁).continuousAt.preimage_mem_nhds
    (inter_mem hUA (setOf_mem_source_norm_coord_lt_mem_nhds φ ha₁φ ha₁r)),
    hX.flow s₂ ⁻¹' (UZ ∩ C), (hX.flow.continuous_toFun s₂).continuousAt.preimage_mem_nhds
      (inter_mem hUZ (setOf_mem_source_norm_coord_lt_mem_nhds φ hb₁φ hb₁r)), ?_⟩
  -- In model time `T' = T - t₁ + s₂`, eventually `T' ≥ 0` and `KA KZ < e^{2 T'}`.
  have hτ : Tendsto (fun T ↦ T - t₁ + s₂) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)
  filter_upwards [hτ.eventually (eventually_ge_atTop 0), (Real.tendsto_exp_atTop.comp
    (hτ.const_mul_atTop two_pos)).eventually (eventually_gt_atTop (KA * KZ))] with T hT₀ hTK
  rintro w ⟨hwA, hwU, hwC⟩ w' ⟨hw'A, hw'U, hw'C⟩ ⟨hwZ, hwV, hwD⟩ ⟨hw'Z, hw'V, hw'D⟩
  -- Both glued orbits read in the box as orbits of the split hyperbolic flow.
  have he (v : M) (hvC : hX.flow t₁ v ∈ C) (hvD : hX.flow s₂ (hX.flow T v) ∈ C) :=
    splitCoord_eq_splitQuadraticFlow_of_flow_eq hX φ hφ (half_pos hρ) hε₁ hrε hnr hT₀ hvC.1 hvC.2
      hvD.1 hvD.2 (by simp only [← Flow.map_add]; congr 1; ring)
  have hz := eq_of_norm_sub_le_of_norm_splitQuadraticFlow_sub_le
    (hKA _ ⟨by simpa [Flow.map_neg_apply_map] using hwA, hwU⟩ _
      ⟨by simpa [Flow.map_neg_apply_map] using hw'A, hw'U⟩)
    (by
      rw [← he w hwC hwD, ← he w' hw'C hw'D]
      exact hKZ _ ⟨by simpa [Flow.map_neg_apply_map] using hwZ, hwV⟩ _
        ⟨by simpa [Flow.map_neg_apply_map] using hw'Z, hw'V⟩) hTK
  -- The starting points have the same split coordinates, so they agree, and so do `w` and `w'`.
  have hP : hX.flow t₁ w = hX.flow t₁ w' := by
    rw [← φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hwC.1,
      ← φ.toChart_symm_coord_symm_splitCoord_symm_splitCoord_coord_toChart hw'C.1, hz]
  rw [← Flow.map_neg_apply_map hX.flow t₁ w, hP, Flow.map_neg_apply_map]

/-- **Exactly one glued orbit of each large length.** Let `X` be a pseudo-gradient adapted to a
Morse function `f` on a compact manifold, and `q` a critical point. Let `A` be a set through a
point `a` of `W^s(q)` and `Z` a set through a point `b` of `W^u(q)`, each flattened by a chart of
the maximal atlas, transverse to `W^s(q)` at `a` and to `W^u(q)` at `b` respectively, with
`dim A ≤ ind q` and `dim Z + ind q ≤ dim M`. Then there are neighbourhoods `Na` of `a` and `Nb` of
`b` such that, for all large `T`, exactly one point of `A ∩ Na` is carried by the flow in time `T`
into `Z ∩ Nb`. -/
theorem eventually_existsUnique_flow_mem_of_isSliceChart (hX : IsAdaptedPseudoGradient f X)
    (hf : IsMorse 𝓘(ℝ, E) f) {q a b : M} {A Z : Set M} (ha : a ∈ hX.flow.stableSet q)
    (hb : b ∈ hX.flow.unstableSet q) {LA LZ : Submodule ℝ E}
    {φA φZ : OpenPartialHomeomorph M E} (hφA : φA ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hA : IsSliceChart φA (LA : Set E) A) (haφA : a ∈ φA.source) (haA : a ∈ A)
    (htrA : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) A a) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) a) = ⊤)
    (hφZ : φZ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hZ : IsSliceChart φZ (LZ : Set E) Z)
    (hbφZ : b ∈ φZ.source) (hbZ : b ∈ Z)
    (htrZ : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) Z b) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet q) b) = ⊤)
    (hdimA : Module.finrank ℝ LA ≤ manifoldMorseIndex 𝓘(ℝ, E) f q)
    (hdimZ : Module.finrank ℝ LZ + manifoldMorseIndex 𝓘(ℝ, E) f q ≤ Module.finrank ℝ E) :
    ∃ Na ∈ 𝓝 a, ∃ Nb ∈ 𝓝 b, ∀ᶠ T in atTop, ∃! w, w ∈ A ∩ Na ∧ hX.flow T w ∈ Z ∩ Nb := by
  obtain ⟨Na, hNa, Nb, hNb, huniq⟩ := hX.eventually_eq_of_flow_mem_of_isSliceChart hf ha hb hφA hA
    haφA haA htrA hφZ hZ hbφZ hbZ htrZ hdimA hdimZ
  obtain ⟨w, hwa, hwb, hw⟩ := hX.exists_tendsto_eventually_flow_mem_of_isSliceChart hf ha hb hφA
    hA haφA haA htrA hφZ hZ hbφZ hbZ htrZ
  refine ⟨Na, hNa, Nb, hNb, ?_⟩
  filter_upwards [huniq, hw, hwa.eventually hNa, hwb.eventually hNb] with T hT ⟨hwA, hwZ⟩ hwN hwN'
  exact ⟨w T, ⟨⟨hwA, hwN⟩, hwZ, hwN'⟩, fun w' ⟨hw'A, hw'Z⟩ ↦ hT w' hw'A (w T) ⟨hwA, hwN⟩ hw'Z
    ⟨hwZ, hwN'⟩⟩

end IsAdaptedPseudoGradient

end TauCeti
