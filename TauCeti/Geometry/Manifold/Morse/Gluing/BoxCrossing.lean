/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Passage
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice

/-!
# Orbits near a broken trajectory cross a Morse box once

Let `x` be a critical point of a Morse function `f` on a compact boundaryless manifold, and `X` a
pseudo-gradient adapted to `f`, linear in a Morse chart `φ` at `x`. In the split coordinates
`(u, v)` of `φ` (contracting and expanding), the flow of `X` on the box `‖u‖ ≤ ε, ‖v‖ ≤ ε` is the
split hyperbolic flow, and the model passage map `TauCeti.splitPassage` sends a point of the
entrance face `‖u‖ = ε` off the stable plane to the point where its orbit leaves the box. This file
shows that the passage map describes the actual crossing of trajectories near a broken one.

In the Morse chart `f = f x + (Σᵢ uᵢ² - Σⱼ vⱼ²) / 2`. Hence `f` exceeds `f x` on the entrance face
near the stable plane `v = 0` and is below `f x` on the exit face near the unstable plane `u = 0`
(`TauCeti.MorseChart.lt_apply_of_norm_fst_eq` and `TauCeti.MorseChart.apply_lt_of_norm_snd_eq`).
Since `f` strictly decreases along non-stationary orbits, an orbit that enters the box near the
stable plane, and so leaves it near the unstable plane, cannot enter it there again: an orbit meets
the part of the entrance face near the stable plane at most once. So if a point `w₁` near the
entrance face and a point `w₂` of its orbit near the exit face both pass close to `x`, the passage
map sends the model entrance point of `w₁` to the model exit point of `w₂`. This is the step that
identifies, near a broken trajectory, the trajectories of `X` with the pairs of the model gluing
theorem `TauCeti.exists_homeomorph_closure_splitGluingPairs`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.eq_of_flow_eq_of_norm_fst_eq`: an orbit meets the entrance face
  near the stable plane at most once.
* `TauCeti.IsAdaptedPseudoGradient.splitPassage_splitEntryTime_eq_splitExitTime`: the passage map
  sends the model entrance point of a trajectory near a broken one to its model exit point.
* `TauCeti.IsAdaptedPseudoGradient.splitPassage_splitEntryTime_eq_splitExitTime_of_lt_div`: the
  same, with one bound `‖u‖ ‖v‖ / ε < ε / (n + 1)` for the closeness of the model orbits to `x`.
* `TauCeti.IsAdaptedPseudoGradient.eventually_splitPassage_eq`: the same for points near a point of
  the stable plane and a point of the unstable plane of one trajectory between two other critical
  points.
* `TauCeti.IsAdaptedPseudoGradient.forall_norm_splitQuadraticFlow_le_of_flow_eq`: an orbit from
  a point with small contracting coordinate to a point with small expanding coordinate of a Morse
  box stays in the box.
* `TauCeti.IsAdaptedPseudoGradient.splitCoord_eq_splitQuadraticFlow_of_flow_eq`: an orbit of
  length `T ≥ 0` between two points of a small cube of a Morse box is, in split coordinates, an
  orbit of the split hyperbolic flow.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories, using a pseudo-gradient that is linear near the
  critical points).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} {x : M}

namespace IsAdaptedPseudoGradient

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- An orbit through the entrance face of a Morse box near the stable plane does not meet the
entrance face near the stable plane again at a positive time: while it stays in the box its
contracting coordinate has norm less than `ε`, and once it has left the box `f` is below `f x`. -/
private theorem flow_ne_of_norm_fst_eq (hX : IsAdaptedPseudoGradient f X)
    (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target)
    {z z' : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))}
    (hz : ‖z.fst‖ = ε) (hzs : ‖z.snd‖ ≤ ε) (hz' : ‖z'.fst‖ = ε) (hz's : ‖z'.snd‖ ≤ ε)
    (hzn : Module.finrank ℝ E * ‖z.snd‖ ^ 2 < ε ^ 2)
    (hzn' : Module.finrank ℝ E * ‖z'.snd‖ ^ 2 < ε ^ 2)
    (hanti : StrictAnti fun t ↦ f (hX.flow t (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z)))))
    {t : ℝ} (ht₀ : 0 < t) :
    hX.flow t (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z))) ≠
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z')) := by
  intro h
  have hε₀ : 0 < ε := by
    rcases (hz ▸ norm_nonneg z.fst : 0 ≤ ε).eq_or_lt with h0 | h0
    · rw [← h0] at hzn'
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)) (sq_nonneg ‖z'.snd‖)]
    · exact h0
  have hmem' : φ.coord.symm (φ.splitCoord.symm z') ∈ φ.toChart.target :=
    MorseChart.coord_symm_splitCoord_symm_mem_target_of_norm_le hε hz'.le hz's
  -- While the model orbit of `z` stays in the box, the flow reads it, but at the time `t > 0` its
  -- contracting coordinate has norm `e^{-t} ε < ε`.
  have hbox_ne : (∀ s ∈ uIcc 0 t,
      ‖(splitQuadraticFlow s z).fst‖ ≤ ε ∧ ‖(splitQuadraticFlow s z).snd‖ ≤ ε) → False := by
    intro hbox
    rw [hX.flow_toChart_symm_splitCoord_symm φ hφ hε hbox] at h
    obtain ⟨h₁, h₂⟩ := hbox t right_mem_uIcc
    have hzz := φ.injOn_toChart_symm_coord_symm_splitCoord_symm
      (MorseChart.coord_symm_splitCoord_symm_mem_target_of_norm_le hε h₁ h₂) hmem' h
    have hnorm := congrArg (fun w ↦ ‖w.fst‖) hzz
    simp only [norm_fst_splitQuadraticFlow, hz, hz'] at hnorm
    have : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    nlinarith
  by_cases hs : z.snd = 0
  · -- On the stable plane the model orbit stays in the box.
    refine hbox_ne fun s hs' ↦ norm_fst_le_and_norm_snd_le_splitQuadraticFlow hz.le
      (by rw [norm_snd_splitQuadraticFlow, hs, norm_zero, mul_zero]; exact hε₀.le)
      (by rwa [uIcc_of_le ht₀.le] at hs')
  have hsrc : z ∈ (splitPassage ε).source := mem_splitPassage_source.2 ⟨hz, hs, hzs⟩
  by_cases htT : t ≤ splitExitTime ε z
  · refine hbox_ne fun s hs' ↦ ?_
    rw [uIcc_of_le ht₀.le] at hs'
    exact (norm_fst_le_and_norm_snd_le_iff_of_mem_splitPassage_source hsrc).2
      ⟨hs'.1, hs'.2.trans htT⟩
  · -- After leaving the box the orbit is below `f x`, while `f` exceeds `f x` at `z'`.
    have htgt := mem_splitPassage_target.1 ((splitPassage ε).map_source hsrc)
    have hout : f (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm (splitPassage ε z)))) <
        f x :=
      MorseChart.apply_lt_of_norm_snd_eq
        (MorseChart.coord_symm_splitCoord_symm_mem_target_of_norm_le hε htgt.2.2 htgt.1.le)
        htgt.1 (by rwa [norm_fst_splitPassage hsrc])
    have hin : f x < f (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z'))) :=
      MorseChart.lt_apply_of_norm_fst_eq hmem' hz' hzn'
    have hlt := hanti (not_le.1 htT)
    simp only [h, hX.flow_splitExitTime φ hφ hε hsrc] at hlt
    linarith

/-- An orbit leaving a Morse box near the unstable plane does not reach the entrance face near the
stable plane: while it is the model orbit its contracting coordinate stays below `ε`, and once it
has left through the exit face, where `f < f x`, it cannot reach the entrance face, where
`f > f x`. -/
private theorem flow_ne_of_norm_fst_lt (hX : IsAdaptedPseudoGradient f X)
    (φ : MorseChart E f x)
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
  · -- At the exit time `τ` the orbit is on the exit face, where `f < f x`.
    have hexit := norm_snd_splitQuadraticFlow_splitExitTime hε hz0
    have hout : f (hX.flow τ (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z)))) < f x := by
      rw [hX.flow_toChart_symm_splitCoord_symm_of_nonneg φ hφ hε₁ hτ hzf.le hexit.le]
      refine MorseChart.apply_lt_of_norm_snd_eq (hmem _ ((hfst τ hτ).trans hzf.le) hexit.le)
        hexit ?_
      calc (Module.finrank ℝ E : ℝ) * ‖(splitQuadraticFlow τ z).fst‖ ^ 2
          ≤ Module.finrank ℝ E * ‖z.fst‖ ^ 2 := by gcongr; exact hfst τ hτ
        _ < ε ^ 2 := hzn
    have hin : f x < f (hX.flow t (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z)))) := by
      rw [h]
      exact MorseChart.lt_apply_of_norm_fst_eq (hmem e hef.le hes) hef hen
    linarith [hX.antitone_flow (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z))) hτt.le]

/-- **An orbit meets the entrance face of a Morse box near the stable plane at most once.** Let
`X` be linear in the Morse chart `φ` at `x`, whose coordinate cube of radius `ε` lies in the
chart. Two points `z`, `z'` of the entrance face `‖u‖ = ε, ‖v‖ ≤ ε` whose expanding coordinates
are small enough that `f` exceeds `f x` there, and which lie on one orbit along which `f` strictly
decreases, are equal. The points may lie on the stable plane `v = 0`. -/
theorem eq_of_flow_eq_of_norm_fst_eq (hX : IsAdaptedPseudoGradient f X)
    (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target)
    {z z' : WithLp 2 (({i // φ.weight i = 1} → ℝ) × ({i // ¬φ.weight i = 1} → ℝ))}
    (hz : ‖z.fst‖ = ε) (hzs : ‖z.snd‖ ≤ ε) (hz' : ‖z'.fst‖ = ε) (hz's : ‖z'.snd‖ ≤ ε)
    (hzn : Module.finrank ℝ E * ‖z.snd‖ ^ 2 < ε ^ 2)
    (hzn' : Module.finrank ℝ E * ‖z'.snd‖ ^ 2 < ε ^ 2)
    (hanti : StrictAnti fun t ↦ f (hX.flow t (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z)))))
    {t : ℝ} (ht : hX.flow t (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z))) =
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z'))) :
    z = z' := by
  rcases lt_trichotomy t 0 with ht₀ | rfl | ht₀
  · -- Run the orbit backwards from `z'`.
    have ht' : hX.flow (-t) (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z'))) =
        φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z)) := by
      rw [← ht, Flow.map_neg_apply_map]
    have hanti' : StrictAnti fun s ↦
        f (hX.flow s (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm z')))) := fun a b hab ↦ by
      simpa only [← ht, ← Flow.map_add] using hanti (by linarith : a + t < b + t)
    exact absurd ht' (flow_ne_of_norm_fst_eq hX φ hφ hε hz' hz's hz hzs hzn' hzn hanti'
      (neg_pos.2 ht₀))
  · rw [Flow.map_zero_apply] at ht
    exact φ.injOn_toChart_symm_coord_symm_splitCoord_symm
      (MorseChart.coord_symm_splitCoord_symm_mem_target_of_norm_le hε hz.le hzs)
      (MorseChart.coord_symm_splitCoord_symm_mem_target_of_norm_le hε hz'.le hz's) ht
  · exact absurd ht (flow_ne_of_norm_fst_eq hX φ hφ hε hz hzs hz' hz's hzn hzn' hanti ht₀)


/-- **A trajectory near a broken one crosses the Morse box once.** Let `X` be linear in the Morse
chart `φ` at `x`, whose coordinate cube of radius `2 ε` lies in the chart. Let `w₁` be a point near
the entrance face, off the stable set of the model, and `w₂` a point of its orbit near the exit
face, off the unstable set of the model, such that both model orbits pass close to `x`. Then the
model entrance point of `w₁` lies on the entrance face off the stable set, and the passage map
sends it to the model exit point of `w₂`. -/
theorem splitPassage_splitEntryTime_eq_splitExitTime (hX : IsAdaptedPseudoGradient f X)
    (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    {w₁ w₂ : M} (hw₁ : w₁ ∈ φ.toChart.source)
    (hw₁f : (φ.splitCoord (φ.coord (φ.toChart w₁))).fst ≠ 0)
    (hw₁f' : ‖(φ.splitCoord (φ.coord (φ.toChart w₁))).fst‖ < 2 * ε)
    (hw₁s : (φ.splitCoord (φ.coord (φ.toChart w₁))).snd ≠ 0)
    (hw₁s' : ‖(φ.splitCoord (φ.coord (φ.toChart w₁))).snd‖ < ε)
    (hw₂ : w₂ ∈ φ.toChart.source)
    (hw₂s : (φ.splitCoord (φ.coord (φ.toChart w₂))).snd ≠ 0)
    (hw₂s' : ‖(φ.splitCoord (φ.coord (φ.toChart w₂))).snd‖ < 2 * ε)
    (hw₂f : (φ.splitCoord (φ.coord (φ.toChart w₂))).fst ≠ 0)
    (hw₂f' : ‖(φ.splitCoord (φ.coord (φ.toChart w₂))).fst‖ < ε)
    (hκ₁ : ‖(φ.splitCoord (φ.coord (φ.toChart w₁))).fst‖ *
      ‖(φ.splitCoord (φ.coord (φ.toChart w₁))).snd‖ / ε ≤ ε)
    (hn₁ : Module.finrank ℝ E * (‖(φ.splitCoord (φ.coord (φ.toChart w₁))).fst‖ *
      ‖(φ.splitCoord (φ.coord (φ.toChart w₁))).snd‖ / ε) ^ 2 < ε ^ 2)
    (hκ₂ : ‖(φ.splitCoord (φ.coord (φ.toChart w₂))).fst‖ *
      ‖(φ.splitCoord (φ.coord (φ.toChart w₂))).snd‖ / ε ≤ ε)
    (hn₂ : Module.finrank ℝ E * (‖(φ.splitCoord (φ.coord (φ.toChart w₂))).fst‖ *
      ‖(φ.splitCoord (φ.coord (φ.toChart w₂))).snd‖ / ε) ^ 2 < ε ^ 2)
    (hanti : StrictAnti fun t ↦ f (hX.flow t w₁)) {t : ℝ} (ht : hX.flow t w₁ = w₂) :
    splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w₁))))
        (φ.splitCoord (φ.coord (φ.toChart w₁))) ∈ (splitPassage ε).source ∧
      splitPassage ε (splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w₁))))
        (φ.splitCoord (φ.coord (φ.toChart w₁)))) =
      splitQuadraticFlow (splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart w₂))))
        (φ.splitCoord (φ.coord (φ.toChart w₂))) := by
  set z₁ := φ.splitCoord (φ.coord (φ.toChart w₁))
  set z₂ := φ.splitCoord (φ.coord (φ.toChart w₂))
  set E₁ := splitQuadraticFlow (splitEntryTime ε z₁) z₁
  set Q := splitQuadraticFlow (splitExitTime ε z₂) z₂
  have hε₁ : ∀ z, ‖z‖ ≤ ε → φ.coord.symm z ∈ φ.toChart.target := fun z hz ↦ hε₂ z (by linarith)
  have hEsnd : ‖E₁.snd‖ = ‖z₁.fst‖ * ‖z₁.snd‖ / ε :=
    norm_snd_splitQuadraticFlow_splitEntryTime hε hw₁f
  have hQfst : ‖Q.fst‖ = ‖z₂.fst‖ * ‖z₂.snd‖ / ε :=
    norm_fst_splitQuadraticFlow_splitExitTime hε hw₂s
  have hE : E₁ ∈ (splitPassage ε).source := by
    refine mem_splitPassage_source.2 ⟨norm_fst_splitQuadraticFlow_splitEntryTime hε hw₁f, ?_,
      hEsnd ▸ hκ₁⟩
    rw [← norm_pos_iff, hEsnd]
    have := norm_pos_iff.2 hw₁f
    have := norm_pos_iff.2 hw₁s
    positivity
  have hQ : Q ∈ (splitPassage ε).target := by
    refine mem_splitPassage_target.2 ⟨norm_snd_splitQuadraticFlow_splitExitTime hε hw₂s, ?_,
      hQfst ▸ hκ₂⟩
    rw [← norm_pos_iff, hQfst]
    have := norm_pos_iff.2 hw₂f
    have := norm_pos_iff.2 hw₂s
    positivity
  -- Both model points lie on the orbit of `w₁`, so the orbit crossing the box is unique.
  have hΨE : φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm E₁)) =
      hX.flow (splitEntryTime ε z₁) w₁ :=
    (hX.flow_splitEntryTime_of_norm_lt φ hφ hε hε₂ hw₁ hw₁f' hw₁s').symm
  have hΨQ : φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm Q)) =
      hX.flow (splitExitTime ε z₂) w₂ :=
    (hX.flow_splitExitTime_of_norm_lt φ hφ hε hε₂ hw₂ hw₂f' hw₂s').symm
  have hantiE : StrictAnti fun s ↦ f (hX.flow s
      (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm E₁)))) := fun a b hab ↦ by
    simpa only [hΨE, ← Flow.map_add] using
      hanti (by linarith : a + splitEntryTime ε z₁ < b + splitEntryTime ε z₁)
  have horb : hX.flow (splitEntryTime ε Q + splitExitTime ε z₂ + t - splitEntryTime ε z₁)
      (φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm E₁))) =
      φ.toChart.symm (φ.coord.symm (φ.splitCoord.symm ((splitPassage ε).symm Q))) := by
    rw [← hX.flow_splitEntryTime φ hφ hε₁ hQ, hΨQ, hΨE, ← ht]
    simp only [← Flow.map_add]
    congr 1
    ring
  have hE' := mem_splitPassage_source.1 ((splitPassage ε).map_target hQ)
  have hEz : E₁ = (splitPassage ε).symm Q :=
    hX.eq_of_flow_eq_of_norm_fst_eq φ hφ hε₁ (mem_splitPassage_source.1 hE).1
      (mem_splitPassage_source.1 hE).2.2 hE'.1 hE'.2.2 (by rwa [hEsnd])
      (by rwa [norm_snd_splitPassage_symm hQ, hQfst]) hantiE horb
  exact ⟨hE, by rw [hEz, (splitPassage ε).right_inv hQ]⟩

/-- **A trajectory near a broken one crosses the Morse box once**, with one bound for the closeness
of its model orbits to `x`: the form of
`TauCeti.IsAdaptedPseudoGradient.splitPassage_splitEntryTime_eq_splitExitTime` in which the
products `‖u‖ ‖v‖ / ε` of the split coordinates of `w₁` and `w₂` are below `ε / (n + 1)`, where
`n` is the dimension. -/
theorem splitPassage_splitEntryTime_eq_splitExitTime_of_lt_div (hX : IsAdaptedPseudoGradient f X)
    (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    {w₁ w₂ : M} (hw₁ : w₁ ∈ φ.toChart.source)
    (hw₁f : (φ.splitCoord (φ.coord (φ.toChart w₁))).fst ≠ 0)
    (hw₁f' : ‖(φ.splitCoord (φ.coord (φ.toChart w₁))).fst‖ < 2 * ε)
    (hw₁s : (φ.splitCoord (φ.coord (φ.toChart w₁))).snd ≠ 0)
    (hw₁s' : ‖(φ.splitCoord (φ.coord (φ.toChart w₁))).snd‖ < ε)
    (hw₂ : w₂ ∈ φ.toChart.source)
    (hw₂s : (φ.splitCoord (φ.coord (φ.toChart w₂))).snd ≠ 0)
    (hw₂s' : ‖(φ.splitCoord (φ.coord (φ.toChart w₂))).snd‖ < 2 * ε)
    (hw₂f : (φ.splitCoord (φ.coord (φ.toChart w₂))).fst ≠ 0)
    (hw₂f' : ‖(φ.splitCoord (φ.coord (φ.toChart w₂))).fst‖ < ε)
    (hκ₁ : ‖(φ.splitCoord (φ.coord (φ.toChart w₁))).fst‖ *
      ‖(φ.splitCoord (φ.coord (φ.toChart w₁))).snd‖ / ε < ε / (Module.finrank ℝ E + 1))
    (hκ₂ : ‖(φ.splitCoord (φ.coord (φ.toChart w₂))).fst‖ *
      ‖(φ.splitCoord (φ.coord (φ.toChart w₂))).snd‖ / ε < ε / (Module.finrank ℝ E + 1))
    (hanti : StrictAnti fun t ↦ f (hX.flow t w₁)) {t : ℝ} (ht : hX.flow t w₁ = w₂) :
    splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w₁))))
        (φ.splitCoord (φ.coord (φ.toChart w₁))) ∈ (splitPassage ε).source ∧
      splitPassage ε (splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart w₁))))
        (φ.splitCoord (φ.coord (φ.toChart w₁)))) =
      splitQuadraticFlow (splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart w₂))))
        (φ.splitCoord (φ.coord (φ.toChart w₂))) := by
  have hn : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  have hbound {s : ℝ} (hs : 0 ≤ s) (h : s < ε / (Module.finrank ℝ E + 1)) :
      s ≤ ε ∧ Module.finrank ℝ E * s ^ 2 < ε ^ 2 := by
    have h' : s * (Module.finrank ℝ E + 1) < ε := (lt_div_iff₀ (by linarith)).1 h
    exact ⟨by nlinarith, mul_sq_lt_sq_of_mul_add_one_le hn hs hε h'.le⟩
  obtain ⟨hκ₁', hn₁⟩ := hbound (by positivity) hκ₁
  obtain ⟨hκ₂', hn₂⟩ := hbound (by positivity) hκ₂
  exact hX.splitPassage_splitEntryTime_eq_splitExitTime φ hφ hε hε₂ hw₁ hw₁f hw₁f' hw₁s hw₁s' hw₂
    hw₂s hw₂s' hw₂f hw₂f' hκ₁' hn₁ hκ₂' hn₂ hanti ht

/-- **A trajectory near a broken one crosses the box.** Let `y` and `y'` be points of the stable and
of the unstable plane of a Morse chart `φ` at `q`, other than `q`, in the box of radius `ε`. For
points `m.1` near `y` and `m.2` near `y'` of one trajectory from `p` to `r`, with `q` distinct from
both, the split coordinates of `m.1` are nonzero, and the model passage map of the box joins the
entrance point of the model orbit of `m.1` to the exit point of the model orbit of `m.2`. -/
theorem eventually_splitPassage_eq (hX : IsAdaptedPseudoGradient f X) {p q r : M}
    (φ : MorseChart E f q)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) {y y' : M} (hyφ : y ∈ φ.toChart.source)
    (hloc : ∀ᶠ w in 𝓝 y, (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0 → w ∈ hX.flow.stableSet q)
    (hysnd : (φ.splitCoord (φ.coord (φ.toChart y))).snd = 0)
    (hyfst : (φ.splitCoord (φ.coord (φ.toChart y))).fst ≠ 0)
    (hyε : ‖(φ.splitCoord (φ.coord (φ.toChart y))).fst‖ ≤ ε) (hy'φ : y' ∈ φ.toChart.source)
    (hloc' : ∀ᶠ w in 𝓝 y', (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0 →
      w ∈ hX.flow.unstableSet q)
    (hy'fst : (φ.splitCoord (φ.coord (φ.toChart y'))).fst = 0)
    (hy'snd : (φ.splitCoord (φ.coord (φ.toChart y'))).snd ≠ 0)
    (hy'ε : ‖(φ.splitCoord (φ.coord (φ.toChart y'))).snd‖ ≤ ε) :
    ∀ᶠ m : M × M in 𝓝 (y, y'), m.1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r →
      ∀ t, hX.flow t m.1 = m.2 →
        (φ.splitCoord (φ.coord (φ.toChart m.1))).fst ≠ 0 ∧
        (φ.splitCoord (φ.coord (φ.toChart m.1))).snd ≠ 0 ∧
        splitPassage ε (splitQuadraticFlow
            (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart m.1))))
            (φ.splitCoord (φ.coord (φ.toChart m.1)))) =
          splitQuadraticFlow (splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart m.2))))
            (φ.splitCoord (φ.coord (φ.toChart m.2))) := by
  have hnorm {w : M} (hw : w ∈ φ.toChart.source) :
      ContinuousAt (fun w ↦ ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖) w ∧
        ContinuousAt (fun w ↦ ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖) w :=
    ⟨(WithLp.continuous_fst 2 _ _).norm.continuousAt.comp
        (φ.continuousAt_splitCoord_coord_toChart hw),
      (WithLp.continuous_snd 2 _ _).norm.continuousAt.comp
        (φ.continuousAt_splitCoord_coord_toChart hw)⟩
  have hsrc {w : M} (hw : w ∈ φ.toChart.source) : ∀ᶠ w' in 𝓝 w, w' ∈ φ.toChart.source :=
    φ.toChart.open_source.mem_nhds hw
  have hη : 0 < ε / (Module.finrank ℝ E + 1) := by positivity
  -- Near `y` and near `y'`, the bounds under which an orbit crosses the box once.
  have h₁ : ∀ᶠ w in 𝓝 y, w ∈ φ.toChart.source ∧
      0 < ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ *
        ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ / ε < ε / (Module.finrank ℝ E + 1) :=
    (hsrc hyφ).and <|
      ((hnorm hyφ).1.eventually (lt_mem_nhds (norm_pos_iff.2 hyfst))).and <|
      ((hnorm hyφ).1.eventually (gt_mem_nhds (by linarith))).and <|
      ((hnorm hyφ).2.eventually (gt_mem_nhds (by beta_reduce; rwa [hysnd, norm_zero]))).and <|
      (((hnorm hyφ).1.mul (hnorm hyφ).2).div_const ε).eventually
        (gt_mem_nhds (by simpa [hysnd] using hη))
  have h₂ : ∀ᶠ w in 𝓝 y', w ∈ φ.toChart.source ∧
      0 < ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ < ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart w))).fst‖ *
        ‖(φ.splitCoord (φ.coord (φ.toChart w))).snd‖ / ε < ε / (Module.finrank ℝ E + 1) :=
    (hsrc hy'φ).and <|
      ((hnorm hy'φ).2.eventually (lt_mem_nhds (norm_pos_iff.2 hy'snd))).and <|
      ((hnorm hy'φ).2.eventually (gt_mem_nhds (by linarith))).and <|
      ((hnorm hy'φ).1.eventually (gt_mem_nhds (by beta_reduce; rwa [hy'fst, norm_zero]))).and <|
      (((hnorm hy'φ).1.mul (hnorm hy'φ).2).div_const ε).eventually
        (gt_mem_nhds (by simpa [hy'fst] using hη))
  filter_upwards [(h₁.and hloc).prodMk_nhds (h₂.and hloc')]
  rintro ⟨m, m'⟩ ⟨⟨⟨hmφ, hf, hf', hs, hκ⟩, hl⟩, ⟨hm'φ, hs₂, hs₂', hf₂, hκ₂⟩, hl'⟩ hm t ht
  -- The trajectory goes from `p` to `r`, so it avoids the stable and unstable sets of `q`.
  have hm0 : (φ.splitCoord (φ.coord (φ.toChart m))).snd ≠ 0 := fun h0 ↦
    (Flow.disjoint_stableSet hqr).ne_of_mem (hl h0) hm.2 rfl
  have hm'0 : (φ.splitCoord (φ.coord (φ.toChart m'))).fst ≠ 0 := fun h0 ↦
    (Flow.disjoint_unstableSet hpq).ne_of_mem
      (ht ▸ (Flow.apply_mem_unstableSet_iff _ _).2 hm.1) (hl' h0) rfl
  exact ⟨norm_pos_iff.1 hf, hm0, (hX.splitPassage_splitEntryTime_eq_splitExitTime_of_lt_div φ hφ hε
    hε₂ hmφ (norm_pos_iff.1 hf) hf' hm0 hs hm'φ (norm_pos_iff.1 hs₂) hs₂' hm'0 hf₂ hκ hκ₂
    (hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hpr hm) ht).2⟩

/-- **An orbit between the two halves of a Morse box stays in the box.** Let `X` be linear in the
Morse chart `φ` at `x`, whose coordinate cube of radius `ε` lies in the chart. Let `z` be split
coordinates with small contracting coordinate and `e` split coordinates with small expanding
coordinate, in the sense that `n ‖z.fst‖² < ε²` and `n ‖e.snd‖² < ε²` for `n = dim E`, so that
`f < f x` where the model orbit of `z` meets the exit face and `f > f x` where the model orbit of
`e` meets the entrance face. If the flow carries the point with coordinates `z` to the point with
coordinates `e` in a time `T ≥ 0`, then the split hyperbolic orbit of `z` stays in the box
`‖u‖ ≤ ε, ‖v‖ ≤ ε` up to time `T`. Otherwise the orbit would leave the box through the exit face,
where `f < f x`, and later reach the entrance face, where `f > f x`, while `f` does not increase
along the flow. -/
theorem forall_norm_splitQuadraticFlow_le_of_flow_eq (hX : IsAdaptedPseudoGradient f X)
    (φ : MorseChart E f x)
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

/-- **A glued orbit read in the Morse box.** Let `X` be linear in the Morse chart `φ` at `x`, whose
coordinate cube of radius `ε` lies in the chart, and let `r ≤ ε` with `n r² < ε²`, `n = dim E`.
If the flow carries a point `P` of the cube of radius `r` in a time `T ≥ 0` to a point `Q` of that
cube, then in the split coordinates `Φ` the orbit is that of the split hyperbolic flow:
`Φ Q = φ_T (Φ P)`. -/
theorem splitCoord_eq_splitQuadraticFlow_of_flow_eq (hX : IsAdaptedPseudoGradient f X)
    (φ : MorseChart E f x)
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
  have hsq (c : ℝ) (hc₀ : 0 ≤ c) (hc : c < r) : (Module.finrank ℝ E : ℝ) * c ^ 2 < ε ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀ hc.le 2) (Nat.cast_nonneg _)).trans_lt hnr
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

end IsAdaptedPseudoGradient

end TauCeti
