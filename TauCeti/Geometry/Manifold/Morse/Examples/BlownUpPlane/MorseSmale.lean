/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Morse
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Diffeomorph
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# The invariant height on the blown-up plane has no invariant Morse–Smale metric

On the plane blown up at `[0 : 1 : 0]`, the incidence surface
`B = {([z₀ : z₁ : z₂], [w₀ : w₁]) | z₀ w₁ = z₂ w₀} ⊆ ℂP² × ℂP¹`, the circle-invariant height `f`
(`TauCeti.projectiveBlownUpPlaneHeight ε`) is, for `0 < ε`, a perfect Morse function with critical
points of indices `0`, `2`, `2`, `4`, the two of index `2` being the poles of the exceptional
sphere `E = {[0 : 1 : 0]} × ℂP¹`. This file proves that no pseudo-gradient adapted to `f` that is
invariant under the half turn of the circle action, and in particular no such negative gradient
of an invariant metric, is Morse–Smale.

**The symmetry.** Each rotation `t` of `B` is a diffeomorphism of its underlying real manifold
(`TauCeti.projectiveBlownUpPlaneCircleDiffeomorph`) preserving the height
(`TauCeti.projectiveBlownUpPlaneHeight_projectiveBlownUpPlaneCircleDiffeomorph`).

**Invariant flows preserve the exceptional sphere.** Let `X` be a pseudo-gradient adapted to `f`
that is invariant under the half turn `σ`, the rotation `t = π`: `dσ (X y) = X (σ y)`. Then `σ`
commutes with the flow of `X`, so the flow preserves the fixed set of `σ`. That fixed set is the
disjoint union of the two closed sets `E` and the proper transform of the line `z₁ = 0`, so the
connected orbit of a point of `E` stays in `E`
(`TauCeti.coe_flow_mem_blownUpPlaneExceptionalSphere`). The two poles are the only critical points
on `E`, and `f` decreases along orbits, from `ε` at the upper pole to `-ε` at the lower one. Hence
every point of `E` other than the poles lies on a trajectory from the upper pole to the lower pole
(`TauCeti.mem_unstableSet_inter_stableSet_of_mem_blownUpPlaneExceptionalSphere`): the space
`W^u ∩ W^s` of trajectories between them contains the real surface `E` minus two points. Under
the Morse–Smale condition the index would drop strictly along such a trajectory, but both poles
have index `2`, so `X` is not Morse–Smale (`TauCeti.not_isMorseSmale_projectiveBlownUpPlaneHeight`).

For a Riemannian metric on `B` for which `σ` is an isometry, for instance a metric invariant
under the circle action, `σ` carries the negative gradient of the invariant function `f` to
itself. So `-grad f` is not Morse–Smale whenever it is an adapted pseudo-gradient, as it is when
the metric is Euclidean in Morse charts at the critical points
(`TauCeti.not_isMorseSmale_neg_mgradient_projectiveBlownUpPlaneHeight`). The critical points are
isolated, so there is no critical manifold along which the endpoints of these trajectories could
be moved to remove them.

## Main results

* `TauCeti.coe_flow_mem_blownUpPlaneExceptionalSphere`: the flow of a pseudo-gradient invariant
  under the half turn preserves the exceptional sphere.
* `TauCeti.mem_unstableSet_inter_stableSet_of_mem_blownUpPlaneExceptionalSphere`: every point of
  `E` other than the poles lies on a trajectory from the upper pole to the lower pole.
* `TauCeti.not_isMorseSmale_projectiveBlownUpPlaneHeight`: such a pseudo-gradient is not
  Morse–Smale.
* `TauCeti.not_isMorseSmale_neg_mgradient_projectiveBlownUpPlaneHeight`: the negative gradient of
  a metric invariant under the half turn, when it is an adapted pseudo-gradient, is not
  Morse–Smale.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 2 (the Morse–Smale condition and the decrease of the index along trajectories).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Chapter 5 (circle actions, invariant metrics and their fixed point sets)
  and Chapter 7 (complex blowing up).
-/

public section

open Function Projectivization Set Filter Topology
open scoped LinearAlgebra.Projectivization Manifold ContDiff Real

namespace TauCeti

variable {ε : ℝ}

/-! ### The exceptional sphere and its critical points -/

/-- The only critical points of the height on the exceptional sphere are its two poles. -/
private theorem eq_lowerPole_or_eq_upperPole (hε : 0 < ε) {x : projectiveBlownUpPlane}
    (hx : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) (projectiveBlownUpPlaneHeight ε) x = 0)
    (hxE : (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) ∈ blownUpPlaneExceptionalSphere) :
    x = ⟨blownUpPlaneLowerPole, blownUpPlaneLowerPole_mem_projectiveBlownUpPlane⟩ ∨
      x = ⟨blownUpPlaneUpperPole, blownUpPlaneUpperPole_mem_projectiveBlownUpPlane⟩ := by
  rcases (mem_criticalPoints_projectiveBlownUpPlaneHeight_iff hε).1
    (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx) with h | h | rfl | rfl
  · exact Or.inl h
  · exact Or.inr h
  · have h : blownUpPlaneMinPoint ∈ blownUpPlaneExceptionalSphere := hxE
    rw [blownUpPlaneMinPoint_def, mk_mem_blownUpPlaneExceptionalSphere_iff] at h
    simp at h
  · have h : blownUpPlaneMaxPoint ∈ blownUpPlaneExceptionalSphere := hxE
    rw [blownUpPlaneMaxPoint_def, mk_mem_blownUpPlaneExceptionalSphere_iff] at h
    simp at h

/-! ### Invariant pseudo-gradients -/

variable {X : (x : projectiveBlownUpPlane) → TangentSpace 𝓘(ℝ, ℂ × ℂ) x}

/-- **The flow of an invariant pseudo-gradient preserves the exceptional sphere.** If a
pseudo-gradient adapted to the height is invariant under the half turn `σ`, the rotation `t = π`,
then `σ` commutes with its flow, which therefore preserves the fixed set of `σ`. The orbit of a
point of `E` is connected and the fixed set is the disjoint union of the closed sets `E` and the
proper transform of `z₁ = 0`, so the orbit stays in `E`. -/
theorem coe_flow_mem_blownUpPlaneExceptionalSphere
    (hX : IsAdaptedPseudoGradient (projectiveBlownUpPlaneHeight ε) X)
    (hσX : ∀ y, mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneCircleDiffeomorph π) y
      (X y) = X (projectiveBlownUpPlaneCircleDiffeomorph π y))
    {y : projectiveBlownUpPlane}
    (hy : (y : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) ∈ blownUpPlaneExceptionalSphere) (t : ℝ) :
    (hX.flow t y : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) ∈ blownUpPlaneExceptionalSphere := by
  set σ := projectiveBlownUpPlaneCircleDiffeomorph π
  have hσy : σ y = y := Subtype.ext <| (coe_projectiveBlownUpPlaneCircleDiffeomorph_apply π y).trans
    ((projectiveBlownUpPlaneCircleAction_pi_eq_self_iff y.property).2 (Or.inl hy))
  -- every point of the orbit of `y` is fixed by `σ`
  have hfix : ∀ s, (hX.flow s y : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) ∈
      blownUpPlaneExceptionalSphere ∪ blownUpPlaneProperTransform := fun s ↦ by
    have h : σ (hX.flow s y) = hX.flow s y := by
      rw [← IsAdaptedPseudoGradient.flow_apply_diffeomorph hX hX hσX, hσy]
    exact (projectiveBlownUpPlaneCircleAction_pi_eq_self_iff (hX.flow s y).property).1 <|
      (coe_projectiveBlownUpPlaneCircleDiffeomorph_apply π _).symm.trans (congrArg Subtype.val h)
  have hcont : Continuous fun s ↦ (hX.flow s y : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) :=
    continuous_subtypeVal.comp (hX.flow.continuous continuous_id continuous_const)
  have hdisj := disjoint_blownUpPlaneExceptionalSphere_blownUpPlaneProperTransform
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range hcont) _ _
    isClosed_blownUpPlaneExceptionalSphere isClosed_blownUpPlaneProperTransform
    (range_subset_iff.2 hfix) (by rw [hdisj.inter_eq, inter_empty]) with h | h
  · exact h (mem_range_self t)
  · refine absurd (h (mem_range_self 0)) (hdisj.notMem_of_mem_left ?_)
    simpa only [Flow.map_zero_apply] using hy

/-- **Trajectories inside the exceptional sphere join its two poles.** For `0 < ε`, let `X` be a
pseudo-gradient adapted to the height and invariant under the half turn. Every point `y` of the
exceptional sphere other than its poles lies on a trajectory from the upper pole to the lower
pole: its orbit stays in `E`, whose only critical points are the poles, and the height decreases
from `ε` at the upper pole to `-ε` at the lower pole. So `W^u ∩ W^s` of the two poles contains the
real surface `E` minus two points. -/
theorem mem_unstableSet_inter_stableSet_of_mem_blownUpPlaneExceptionalSphere (hε : 0 < ε)
    (hX : IsAdaptedPseudoGradient (projectiveBlownUpPlaneHeight ε) X)
    (hσX : ∀ y, mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneCircleDiffeomorph π) y
      (X y) = X (projectiveBlownUpPlaneCircleDiffeomorph π y))
    {y : projectiveBlownUpPlane}
    (hy : (y : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) ∈ blownUpPlaneExceptionalSphere)
    (hyl : (y : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) ≠ blownUpPlaneLowerPole)
    (hyu : (y : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) ≠ blownUpPlaneUpperPole) :
    y ∈ hX.flow.unstableSet
        ⟨blownUpPlaneUpperPole, blownUpPlaneUpperPole_mem_projectiveBlownUpPlane⟩ ∩
      hX.flow.stableSet
        ⟨blownUpPlaneLowerPole, blownUpPlaneLowerPole_mem_projectiveBlownUpPlane⟩ := by
  have hE : IsClosed (Subtype.val ⁻¹' blownUpPlaneExceptionalSphere : Set projectiveBlownUpPlane) :=
    isClosed_blownUpPlaneExceptionalSphere.preimage continuous_subtypeVal
  have hflow : ∀ t, hX.flow t y ∈ (Subtype.val ⁻¹' blownUpPlaneExceptionalSphere :
      Set projectiveBlownUpPlane) := coe_flow_mem_blownUpPlaneExceptionalSphere hX hσX hy
  -- the limits of the orbit in both directions are critical points on `E`, hence poles
  obtain ⟨b, hb, hbt⟩ := hX.exists_tendsto_atTop y
  obtain ⟨a, ha, hat⟩ := hX.exists_tendsto_atBot y
  have hbE := hE.mem_of_tendsto hbt (Eventually.of_forall hflow)
  have haE := hE.mem_of_tendsto hat (Eventually.of_forall hflow)
  have hbs : y ∈ hX.flow.stableSet b := Flow.mem_stableSet.2 hbt
  have hau : y ∈ hX.flow.unstableSet a := Flow.mem_unstableSet.2 hat
  -- the height decreases along the orbit, from `f a` to `f b`
  have hcont : ∀ x, ContinuousAt (projectiveBlownUpPlaneHeight ε) x := fun _ ↦
    (contMDiff_projectiveBlownUpPlaneHeight (r := ∞) ε).continuous.continuousAt
  have hfb : projectiveBlownUpPlaneHeight ε b ≤ projectiveBlownUpPlaneHeight ε y :=
    Flow.le_of_mem_stableSet_of_antitone hbs (hcont b) (hX.antitone_flow y)
  have hfa : projectiveBlownUpPlaneHeight ε y ≤ projectiveBlownUpPlaneHeight ε a :=
    Flow.le_of_mem_unstableSet_of_antitone hau (hcont a) (hX.antitone_flow y)
  have hab : a ≠ b := by
    rintro rfl
    have h := hX.eq_of_mem_unstableSet_inter_stableSet ⟨hau, hbs⟩
    rcases eq_lowerPole_or_eq_upperPole hε ha haE with rfl | rfl
    exacts [hyl (congrArg Subtype.val h), hyu (congrArg Subtype.val h)]
  rcases eq_lowerPole_or_eq_upperPole hε ha haE with rfl | rfl <;>
    rcases eq_lowerPole_or_eq_upperPole hε hb hbE with rfl | rfl
  · exact absurd rfl hab
  · have := hfb.trans hfa
    simp only [projectiveBlownUpPlaneHeight_lowerPole, projectiveBlownUpPlaneHeight_upperPole]
      at this
    linarith
  · exact ⟨hau, hbs⟩
  · exact absurd rfl hab

/-- **An invariant pseudo-gradient for the height on the blown-up plane is not Morse–Smale.** For
`0 < ε`, a pseudo-gradient adapted to the height and invariant under the half turn has
trajectories inside the exceptional sphere from its upper pole to its lower pole, two critical
points of the same Morse index `2`. Under the Morse–Smale condition the index would drop strictly
along such a trajectory. -/
theorem not_isMorseSmale_projectiveBlownUpPlaneHeight (hε : 0 < ε)
    (hX : IsAdaptedPseudoGradient (projectiveBlownUpPlaneHeight ε) X)
    (hσX : ∀ y, mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneCircleDiffeomorph π) y
      (X y) = X (projectiveBlownUpPlaneCircleDiffeomorph π y)) :
    ¬ hX.IsMorseSmale := by
  intro hMS
  -- the point `([0 : 1 : 0], [1 : 1])` of `E`, at height `0`
  set y := blownUpPlaneExceptionalSphereEmbedding (mk ℂ ![1, 1] (by simp))
  have hy0 : projectiveBlownUpPlaneHeight ε y = 0 := by
    rw [projectiveBlownUpPlaneHeight_eq (z := Pi.single 1 1) (w := ![1, 1]) (by simp) (by simp)
      (coe_blownUpPlaneExceptionalSphereEmbedding _)]
    simp [blownUpPlaneHeight_def]
  have hne : ∀ x : projectiveBlownUpPlane, projectiveBlownUpPlaneHeight ε x ≠ 0 →
      (y : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)) ≠ x := fun x hx h ↦
    hx (by rw [← hy0, Subtype.ext h])
  have hmem := mem_unstableSet_inter_stableSet_of_mem_blownUpPlaneExceptionalSphere hε hX hσX
    (y := y) (by simp [y]) (hne ⟨_, blownUpPlaneLowerPole_mem_projectiveBlownUpPlane⟩
      (by simp [hε.ne'])) (hne ⟨_, blownUpPlaneUpperPole_mem_projectiveBlownUpPlane⟩
      (by simp [hε.ne']))
  refine (hMS.unstableSet_inter_stableSet_eq_empty (isMorse_projectiveBlownUpPlaneHeight hε)
    (fun h ↦ ?_) ?_).subset hmem
  · have h' := congrArg (projectiveBlownUpPlaneHeight ε) h
    simp only [projectiveBlownUpPlaneHeight_lowerPole, projectiveBlownUpPlaneHeight_upperPole]
      at h'
    linarith
  · rw [manifoldMorseIndex_projectiveBlownUpPlaneHeight_upperPole hε,
      manifoldMorseIndex_projectiveBlownUpPlaneHeight_lowerPole hε.le]

/-- **The height on the blown-up plane has no invariant Morse–Smale metric.** For `0 < ε` and a
Riemannian metric on `B` for which the half turn is an isometry, if the negative gradient of the
height is an adapted pseudo-gradient, it is not Morse–Smale: the half turn preserves the height,
so it carries the negative gradient to itself. -/
theorem not_isMorseSmale_neg_mgradient_projectiveBlownUpPlaneHeight
    (g : Bundle.RiemannianBundle fun x : projectiveBlownUpPlane ↦ TangentSpace 𝓘(ℝ, ℂ × ℂ) x)
    (hε : 0 < ε)
    (hσ : letI := g
      IsLocalRiemannianIsometry 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneCircleDiffeomorph π))
    (hX : letI := g
      IsAdaptedPseudoGradient (projectiveBlownUpPlaneHeight ε)
        fun y ↦ -Manifold.mgradient 𝓘(ℝ, ℂ × ℂ) (projectiveBlownUpPlaneHeight ε) y) :
    ¬ IsAdaptedPseudoGradient.IsMorseSmale hX := by
  let := g
  refine not_isMorseSmale_projectiveBlownUpPlaneHeight hε hX fun y ↦ ?_
  have h := hσ.mfderiv_neg_mgradient_comp (φ := projectiveBlownUpPlaneHeight ε) (x := y)
    ((contMDiff_projectiveBlownUpPlaneHeight (r := ∞) ε).mdifferentiableAt (by simp))
  have hcomp : projectiveBlownUpPlaneHeight ε ∘ projectiveBlownUpPlaneCircleDiffeomorph π =
      projectiveBlownUpPlaneHeight ε :=
    funext (projectiveBlownUpPlaneHeight_projectiveBlownUpPlaneCircleDiffeomorph π)
  rw [hcomp] at h
  exact h

end TauCeti
