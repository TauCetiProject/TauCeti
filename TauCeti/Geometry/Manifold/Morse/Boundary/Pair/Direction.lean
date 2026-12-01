/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.SourceBroken
public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.TargetBroken
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Crossing

/-!
# The direction of the orientation at the broken ends of a Morse–Smale pair

Let `X₀` and `X₁` be pseudo-gradients adapted to Morse functions `f₀` and `f₁` on a compact
manifold, forming a Morse–Smale pair, and `p`, `r` critical points with `ind p = ind r + 1`. The
intersection `S = W^u_{X₀}(p) ∩ W^s_{X₁}(r)` is one-dimensional, oriented at each of its points by
`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`, and its arcs end at configurations
broken at the source or at the target. The integral continuation chain map identity compares the
signs of these configurations with the direction in which the orientation of the arcs points at
them: towards the configuration or away from it. This file proves the sign criteria from which
that direction is read: near each configuration, the orientation is the one along which a function
read through the flow increases, up to the sign `ε(y₀) ε(z₀)` of the configuration. The passage
from these signs to the direction, through crossing times which tend to infinity at the
configuration, is explained below but is not formalized in this file.

**At the source.** Near a configuration broken at the source, through a point `y₀` of a trajectory
of `X₀` from `p` to `a` and a point `z₀` of `W^u_{X₀}(a) ∩ W^s_{X₁}(r)`, the points `w` of `S` lie
on `X₀`-orbits passing near `y₀`: `Φ_{-T} w` is near `y₀` for a time `T`, which tends to `+∞` as
`w` tends to the configuration
(`TauCeti.IsAdaptedPseudoGradient.tendsto_atTop_of_tendsto_flow_of_mem_stableSet`, since
`Φ_{-T} w` tends to `y₀ ∈ W^s_{X₀}(a)` and `w` to `z₀ ∈ W^u_{X₀}(a)`). So `-T` is the crossing
time of the level of `f₀ (Φ_{-T} w)` along the `X₀`-orbit of `w`, and it tends to `-∞`. At such a
point `w`, the derivative of `f₀ ∘ Φ_{-T}` along a positively oriented tangent vector of `S` has
the sign of `ε(y₀) ε(z₀)`, where `ε(y₀)` is the sign of the trajectory and `ε(z₀)` that of the point
(`eventually_pairIntersectionOrientation_eq_iff_mvfderiv_comp_flow_neg_of_sourceBroken`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`). Informally, and not formalized here: since `f₀`
decreases along the orbits of `X₀`, a point `x` crosses that level later than `w` exactly when
`f₀ (Φ_{-T} x)` lies above the level (`Flow.lt_levelCrossingTime_iff`). So the orientation points
towards later crossing times, away from the configuration, when `ε(y₀) ε(z₀) = 1`, and towards it
when `ε(y₀) ε(z₀) = -1`.

The proof compares the derivative with its limit. Read back along the flow, the derivative of
`f₀ ∘ Φ_{-T}` along the unstable frame at `w` is `e^{-T}` times the derivative of `f₀` along the
unstable frame at `Φ_{-T} w`, which tends to `df₀_{y₀} ∘ F_p(y₀)`
(`TauCeti.IsAdaptedPseudoGradient.tendsto_exp_smul_mvfderiv_comp_flow_neg_comp_unstableFrame`).
On the vector `g` spanning the kernel of the limit of the comparison maps, `A g = (df₀ (F_p g), 0)`
for the comparison map `A` of the trajectory through `y₀`, an isomorphism, so this limit does not
vanish (`TauCeti.IsAdaptedPseudoGradient.mvfderiv_unstableFrame_ne_zero_of_sourceBroken`), and its
sign is the one of
`TauCeti.IsAdaptedPseudoGradient.eventually_pairIntersectionOrientation_eq_iff_of_sourceBroken`.

**At the target.** Near a configuration broken at the target, through a point `y₀` of
`W^u_{X₀}(p) ∩ W^s_{X₁}(b)` and a point `z₀` of a trajectory of `X₁` from `b` to `r`, the points
`w` of `S` reach points near `z₀` along their `X₁`-orbits at times `T`, which tend to `+∞` as `w`
tends to the configuration, by the same lemma for `X₁`. So `T` is the crossing time of the level of
`f₁ (Ψ_T w)`, for the flow `Ψ` of `X₁`. The derivative of `f₁ ∘ Ψ_T` along a positively oriented
tangent vector of `S` has the sign of `ε(y₀) ε(z₀)`, where `ε(y₀)` is the sign of the point and
`ε(z₀)` that of the trajectory
(`eventually_pairIntersectionOrientation_eq_iff_mvfderiv_comp_flow_of_targetBroken`, in the
namespace `TauCeti.IsAdaptedPseudoGradient`). Here the λ-lemma on frames
(`TauCeti.IsAdaptedPseudoGradient.tendsto_exp_smul_mvfderiv_comp_flow_comp`) gives the limit
`df₁_{z₀} ∘ F_b(z₀) ∘ C_{pb}(y₀)` of `e^{-T}` times these derivatives, nonzero on the kernel
of the limit of the comparison maps
(`TauCeti.IsAdaptedPseudoGradient.mvfderiv_unstableFrame_pairComparison_ne_zero_of_targetBroken`).
Informally, and not formalized here: a point `x` crosses the level of `f₁ (Ψ_T w)` later than `w`
exactly when `f₁ (Ψ_T x)` lies above it. So the orientation points towards later crossing times,
towards the configuration, when `ε(y₀) ε(z₀) = 1`, and away from it when `ε(y₀) ε(z₀) = -1`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `eventually_pairIntersectionOrientation_eq_iff_mvfderiv_comp_flow_neg_of_sourceBroken`: near a
  configuration broken at the source, the orientation of the intersection is the one along which
  `f₀ ∘ Φ_{-T}` increases exactly when `ε(y₀) ε(z₀) = 1`.
* `eventually_pairIntersectionOrientation_eq_iff_mvfderiv_comp_flow_of_targetBroken`: near a
  configuration broken at the target, it is the one along which `f₁ ∘ Ψ_T` increases exactly when
  `ε(y₀) ε(z₀) = 1`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and of their
  broken ends) and §4.1 (continuation maps).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapters 4 and 6 (orientations, and invariance of Morse homology by continuation).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-- **Signs of rescaled convergent evaluations stabilise.** If positive multiples `cₙ Lₙ` of
linear forms converge to `L₀`, the vectors `vₙ` converge to `v₀` and `L₀ v₀ ≠ 0`, then eventually
`s Lₙ vₙ` is positive exactly when `s L₀ v₀` is, since `Lₙ vₙ` eventually has the sign of
`L₀ v₀`. This is the last step of both orientation criteria below. -/
private theorem eventually_pos_mul_apply_iff_of_tendsto_smul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {ι : Type*} {l : Filter ι} {c : ι → ℝ} (hc : ∀ n, 0 < c n)
    {L : ι → V →L[ℝ] ℝ} {L₀ : V →L[ℝ] ℝ} (hL : Tendsto (fun n ↦ c n • L n) l (𝓝 L₀))
    {v : ι → V} {v₀ : V} (hv : Tendsto v l (𝓝 v₀)) (h0 : L₀ v₀ ≠ 0) (s : ℝ) :
    ∀ᶠ n in l, (0 < s * L n (v n) ↔ 0 < s * L₀ v₀) := by
  have hsign := (continuousAt_sign_of_ne_zero h0).tendsto.comp
    (((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto _).comp (hL.prodMk_nhds hv))
  rw [nhds_discrete, tendsto_pure] at hsign
  filter_upwards [hsign] with n hn
  simp only [comp_apply, smul_apply, smul_eq_mul, sign_mul, sign_pos (hc n), one_mul] at hn
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, sign_mul, sign_mul, hn]

/-! ### At a configuration broken at the source -/

section Source

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p a r : M}
  {φp : MorseChart E f₀ p} {φa : MorseChart E f₀ a} {φr : MorseChart E f₁ r}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφa : ∀ y ∈ φa.toChart.source,
    φa.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φa.toChart y (X₀ y)) =
      fun i ↦ -(φa.weight i * φa.coord (φa.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφa hφr

/-- **The derivative of `f₀` on the limiting kernel at the source does not vanish.** For
`ind p = ind a + 1 = ind r + 1`, at points `y₀` of a trajectory of `X₀` from `p` to `a` and `z₀`
of `W^u_{X₀}(a) ∩ W^s_{X₁}(r)`, the derivative of `f₀` at `y₀` does not vanish on the unstable
frame of a vector `g` spanning the kernel of the limit `C_{ar}(z₀) ∘ snd ∘ C_{pa}(y₀)` of the
comparison maps: `C_{pa}(y₀) g` is `(df₀ (F_p g), 0)`, and `C_{pa}(y₀)` is injective. -/
theorem mvfderiv_unstableFrame_ne_zero_of_sourceBroken (h₀ : hX₀.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ r) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet r)
    {g : {i // φp.weight i < 0} → ℝ} (hg : g ≠ 0)
    (hker : hX₀.pairComparison hX₁ φa φr z₀ (hX₀.trajectoryComparison φp φa y₀ g).2 = 0) :
    mvfderiv 𝓘(ℝ, E) f₀ y₀ (hX₀.unstableFrame φp y₀ g) ≠ 0 := by
  intro h0
  have hA := (bijective_trajectoryComparison hφp hφa h₀ hf₀ hpa hy₀).1
  have hB := (bijective_pairComparison hφa hφr h hf₀ har hz₀).1
  have h2 : (hX₀.trajectoryComparison φp φa y₀ g).2 = 0 := hB (by rw [hker, map_zero])
  refine hg (hA ?_)
  rw [map_zero]
  exact Prod.ext (by rw [trajectoryComparison_apply]; exact h0) h2

/-- **The orientation of the intersection near a configuration broken at the source, read through
the flow.** Let `X₀` be Morse–Smale, forming a Morse–Smale pair with `X₁`, and `p`, `a`, `r`
critical points with `ind p = ind a + 1` and `ind a = ind r`. Let `y₀` be a point of a trajectory
of `X₀` from `p` to `a`, `z₀` a point of `W^u_{X₀}(a) ∩ W^s_{X₁}(r)`, and
`wₙ ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(r)` points tending to `z₀` with `Φ_{-Tₙ} wₙ → y₀` for times `Tₙ → ∞`
and the flow `Φ` of `X₀`. Let `vₙ ∈ Vp` tend to a vector spanning the kernel of the limit
`C_{ar}(z₀) ∘ snd ∘ C_{pa}(y₀)`. Then eventually, whenever `vₙ` spans the tangent line of the
intersection at `wₙ`, read through the unstable frame, it is positive for the orientation of the
intersection exactly when `ε(y₀) ε(z₀) d(f₀ ∘ Φ_{-Tₙ})_{wₙ} (F_p vₙ) > 0`, where `ε(y₀)` is the
sign of the trajectory, `ε(z₀)` that of the point, and `F_p` the unstable frame of `W^u_{X₀}(p)`
at `wₙ`. -/
theorem eventually_pairIntersectionOrientation_eq_iff_mvfderiv_comp_flow_neg_of_sourceBroken
    (h₀ : hX₀.IsMorseSmale) (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hpa : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₀ a + 1)
    (har : manifoldMorseIndex 𝓘(ℝ, E) f₀ a = manifoldMorseIndex 𝓘(ℝ, E) f₁ r) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₀.flow.stableSet a)
    (hz₀ : z₀ ∈ hX₀.flow.unstableSet a ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (oa : Orientation ℝ ({i // φa.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ a)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (b₀ : Basis (Fin 1) ℝ (LinearMap.ker ((hX₀.pairComparison hX₁ φa φr z₀).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (hX₀.trajectoryComparison φp φa y₀))).toLinearMap))
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 z₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) (hT : Tendsto T l atTop)
    (hy : Tendsto (fun n ↦ hX₀.flow (-T n) (w n)) l (𝓝 y₀))
    {v : ι → Fin 1 → {i // φp.weight i < 0} → ℝ}
    (hv : Tendsto v l (𝓝 fun i ↦ (b₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr (w n)))
      (b : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr (w n)).toLinearMap)),
      (∀ i, (b i : {i // φp.weight i < 0} → ℝ) = v n i) →
      (hX₀.pairIntersectionOrientation hX₁ φp φr op or (by omega) (w n) hC = b.orientation ↔
        0 < (hX₀.trajectorySign φp φa op oa hpa y₀ * hX₀.pairSign hX₁ φa φr oa or har z₀ : ℝ) *
          mvfderiv 𝓘(ℝ, E) (f₀ ∘ hX₀.flow (-T n)) (w n) (hX₀.unstableFrame φp (w n) (v n 0))) := by
  -- The vector spanning the limiting kernel has nonzero derivative of `f₀` at `y₀`.
  have hker : hX₀.pairComparison hX₁ φa φr z₀
      (hX₀.trajectoryComparison φp φa y₀ (b₀ 0 : {i // φp.weight i < 0} → ℝ)).2 = 0 :=
    LinearMap.mem_ker.1 (b₀ 0).property
  have hL₀ := mvfderiv_unstableFrame_ne_zero_of_sourceBroken hφp hφa hφr h₀ h hf₀ hpa har hy₀ hz₀
    (fun h0 ↦ b₀.ne_zero 0 (Subtype.ext h0)) hker
  -- Rescaled by `e^{Tₙ}`, the derivatives of `f₀ ∘ Φ_{-Tₙ}` converge to it, so they eventually
  -- have its sign.
  filter_upwards [eventually_pairIntersectionOrientation_eq_iff_of_sourceBroken hφp hφa hφr h₀ h
    hf₀ hpa har hy₀ hz₀ op oa or b₀ hw hwl hT hy hv,
    eventually_pos_mul_apply_iff_of_tendsto_smul (fun _ ↦ Real.exp_pos _)
      (hX₀.tendsto_exp_smul_mvfderiv_comp_flow_neg_comp_unstableFrame hφp hf₀
        (hf₀.contMDiff.contMDiffAt.of_le (by simp)) hy₀.1 (hwl.mono fun _ hn ↦ hn.1) hy)
      (tendsto_pi_nhds.1 hv 0) hL₀ _] with n hn hsn hC b hb
  exact (hn hC b hb).trans hsn.symm

end Source

/-! ### At a configuration broken at the target -/

section Target

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p b r : M}
  {φp : MorseChart E f₀ p} {φb : MorseChart E f₁ b} {φr : MorseChart E f₁ r}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφb : ∀ y ∈ φb.toChart.source,
    φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₁ y)) =
      fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφb hφr

/-- **The derivative of `f₁` on the limiting kernel at the target does not vanish.** For
`ind p = ind b = ind r + 1`, at points `y₀` of `W^u_{X₀}(p) ∩ W^s_{X₁}(b)` and `z₀` of a
trajectory of `X₁` from `b` to `r`, the derivative of `f₁` at `z₀` does not vanish on the unstable
frame of `W^u_{X₁}(b)` applied to `C_{pb}(y₀) e`, for a vector `e` spanning the kernel of the limit
`snd ∘ C_{br}(z₀) ∘ C_{pb}(y₀)` of the comparison maps: `C_{br}(z₀) (C_{pb}(y₀) e)` is
`(df₁ (F_b (C_{pb}(y₀) e)), 0)`, and both comparison maps are injective. -/
theorem mvfderiv_unstableFrame_pairComparison_ne_zero_of_targetBroken (h₁ : hX₁.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ b)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    {e : {i // φp.weight i < 0} → ℝ} (he : e ≠ 0)
    (hker : (hX₁.trajectoryComparison φb φr z₀ (hX₀.pairComparison hX₁ φp φb y₀ e)).2 = 0) :
    mvfderiv 𝓘(ℝ, E) f₁ z₀ (hX₁.unstableFrame φb z₀ (hX₀.pairComparison hX₁ φp φb y₀ e)) ≠ 0 := by
  intro h0
  have hA := (bijective_pairComparison hφp hφb h hf₀ hpb hy₀).1
  have hB := (bijective_trajectoryComparison hφb hφr h₁ hf₁ hbr hz₀).1
  refine he (hA (hB ?_))
  rw [map_zero, map_zero]
  exact Prod.ext (by rw [trajectoryComparison_apply]; exact h0) hker

/-- **The orientation of the intersection near a configuration broken at the target, read through
the flow.** Let `X₁` be Morse–Smale, forming a Morse–Smale pair with `X₀`, and `p`, `b`, `r`
critical points with `ind p = ind b` and `ind b = ind r + 1`. Let `y₀` be a point of
`W^u_{X₀}(p) ∩ W^s_{X₁}(b)`, `z₀` a point of a trajectory of `X₁` from `b` to `r`, and
`wₙ ∈ W^u_{X₀}(p) ∩ W^s_{X₁}(r)` points tending to `y₀` with `Ψ_{Tₙ} wₙ → z₀` for times `Tₙ → ∞`
and the flow `Ψ` of `X₁`. Let `vₙ ∈ Vp` tend to a vector spanning the kernel of the limit
`snd ∘ C_{br}(z₀) ∘ C_{pb}(y₀)`. Then eventually, whenever `vₙ` spans the tangent line of the
intersection at `wₙ`, read through the unstable frame, it is positive for the orientation of the
intersection exactly when `ε(y₀) ε(z₀) d(f₁ ∘ Ψ_{Tₙ})_{wₙ} (F_p vₙ) > 0`, where `ε(y₀)` is the
sign of the point, `ε(z₀)` that of the trajectory, and `F_p` the unstable frame of `W^u_{X₀}(p)`
at `wₙ`. -/
theorem eventually_pairIntersectionOrientation_eq_iff_mvfderiv_comp_flow_of_targetBroken
    (h₁ : hX₁.IsMorseSmale) (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ b)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (e₀ : Basis (Fin 1) ℝ (LinearMap.ker ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₁.trajectoryComparison φb φr z₀).comp
        (hX₀.pairComparison hX₁ φp φb y₀))).toLinearMap))
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 y₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₁.flow (T n) (w n)) l (𝓝 z₀))
    {v : ι → Fin 1 → {i // φp.weight i < 0} → ℝ}
    (hv : Tendsto v l (𝓝 fun i ↦ (e₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr (w n)))
      (e : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr (w n)).toLinearMap)),
      (∀ i, (e i : {i // φp.weight i < 0} → ℝ) = v n i) →
      (hX₀.pairIntersectionOrientation hX₁ φp φr op or (by omega) (w n) hC = e.orientation ↔
        0 < (hX₀.pairSign hX₁ φp φb op ob hpb y₀ * hX₁.trajectorySign φb φr ob or hbr z₀ : ℝ) *
          mvfderiv 𝓘(ℝ, E) (f₁ ∘ hX₁.flow (T n)) (w n) (hX₀.unstableFrame φp (w n) (v n 0))) := by
  -- The vector spanning the limiting kernel has nonzero derivative of `f₁` at `z₀`.
  have hker : (hX₁.trajectoryComparison φb φr z₀
      (hX₀.pairComparison hX₁ φp φb y₀ (e₀ 0 : {i // φp.weight i < 0} → ℝ))).2 = 0 :=
    LinearMap.mem_ker.1 (e₀ 0).property
  have hL₀ := mvfderiv_unstableFrame_pairComparison_ne_zero_of_targetBroken hφp hφb hφr h₁ h hf₀
    hf₁ hpb hbr hy₀ hz₀ (fun h0 ↦ e₀.ne_zero 0 (Subtype.ext h0)) hker
  -- Rescaled by `e^{-Tₙ}`, the derivatives of `f₁ ∘ Ψ_{Tₙ}` converge to it, by the λ-lemma on
  -- frames near `b`.
  obtain ⟨s, hs⟩ := hX₁.exists_eventually_mem_linearForwardTimes hφb hy₀.2
  obtain ⟨c, hc⟩ := hX₁.exists_eventually_mem_linearBackwardTimes hφb hf₁ hz₀.1
  replace hs := hs.self_of_nhds hy₀.2
  replace hc := hc.self_of_nhds hz₀.1
  have hL := tendsto_mvfderiv_toChart_comp_flow_comp_unstableFrame hφp hf₀ hy₀.1
    ((hX₁.mem_linearForwardTimes φb).1 hs).1 hw (hwl.mono fun _ hn ↦ hn.1)
  have hlam := hX₁.tendsto_exp_smul_mvfderiv_comp_flow_comp hφb hs hc
    (hf₁.contMDiff.contMDiffAt.of_le (by simp)) hw hL hT
    (eventually_forall_linearFlow_mem_target_of_broken hφb hf₁ hy₀.2 hs hz₀.1 hc hw hz) hz
  have hL₀' : ((mvfderiv 𝓘(ℝ, E) f₁ z₀).comp ((hX₁.unstableFrame φb z₀).comp
      ((hX₁.stableNormal φb y₀).comp (hX₀.unstableFrame φp y₀)))) (e₀ 0) ≠ 0 := by
    simpa only [ContinuousLinearMap.comp_apply, ← pairComparison_apply] using hL₀
  filter_upwards [eventually_pairIntersectionOrientation_eq_iff_of_targetBroken hφp hφb hφr h₁ h
    hf₀ hf₁ hpb hbr hy₀ hz₀ op ob or e₀ hw hwl hT hz hv,
    eventually_pos_mul_apply_iff_of_tendsto_smul (fun _ ↦ Real.exp_pos _) hlam
      (tendsto_pi_nhds.1 hv 0) hL₀' _] with n hn hsn hC e he
  simp only [ContinuousLinearMap.comp_apply, ← pairComparison_apply] at hsn
  exact (hn hC e he).trans hsn.symm

end Target

end IsAdaptedPseudoGradient

end TauCeti
