/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Face.Interior
import TauCeti.Data.Fin.Basic
import TauCeti.Geometry.Manifold.Morse.Gluing.BoxCrossing
import TauCeti.Geometry.Manifold.Morse.Gluing.Broken
import TauCeti.Geometry.Manifold.Morse.Stable.Gluing
import TauCeti.Geometry.Manifold.Morse.Stable.Manifold

/-!
# The trajectory space near a once-broken trajectory

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` a pseudo-gradient adapted
to `f` satisfying the Morse–Smale condition, and record broken trajectories on countably many
levels `c i` that avoid the critical values and are dense between them. For critical points `p`
and `r`, let `L(p, r)` be the compactified space of trajectories from `p` to `r`
(`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpace`) and `∂L(p, r)` its boundary, the
trajectories that break (`TauCeti.IsAdaptedPseudoGradient.morseBrokenTrajectorySpaceBoundary`).

This file shows that, in every index difference, `L(p, r)` is a topological manifold with boundary
near each trajectory `a ⋆ b` broken exactly once, at a critical point `x`, into unbroken
trajectories `a` from `p` to `x` and `b` from `x` to `r`. If `ind p = ind x + m₁ + 1` and
`ind x = ind r + m₂ + 1`, an open neighbourhood of `a ⋆ b` is homeomorphic to a half-ball
`[0, δ) × B(0, δ)` of `ℝ × ℝ^m₁ × ℝ^m₂`, the broken trajectories going to the face `{0} × B(0, δ)`
(`IsMorseSmale.exists_homeomorph_Ico_prod_ball_morseBrokenTrajectorySpace`). Consequently every
once-broken trajectory of `∂L(p, r)` has a local collar in `L(p, r)` whose points of positive depth
are unbroken (`IsMorseSmale.exists_isCollar_of_mem_morseBrokenTrajectorySpaceFaceInterior`): this
is the local collar of M. Brown's collaring theorem (`TauCeti.IsLocallyCollared`) at the points of
the open faces. The corners, the trajectories broken several times, are not treated here.

The chart reads a trajectory near `a ⋆ b` in a Morse box at `x`, in which `X` is linear. Take the
points `y₁` and `y₂` of `a ⋆ b` on the entrance and exit faces of the box, and read each trajectory
`w` by its points `ℓ₁ w` and `ℓ₂ w` on the levels of `y₁` and `y₂`
(`TauCeti.IsAdaptedPseudoGradient.morseLevelPoint`), followed by the entrance and exit points of
the orbits of the split hyperbolic flow through them.

* Near `a ⋆ b`, a trajectory is unbroken, or broken exactly at `x`: the interior of the face of
  `x` is open in the boundary. Its points on the two levels lie on trajectories from `p` to `r`, or
  from `p` to `x` and from `x` to `r`, and they determine it, because a broken trajectory contains
  the whole orbit of each of its regular points.
* An unbroken trajectory near `a ⋆ b` crosses the box once, so its reading is a gluing pair of the
  model gluing theorem for families of transverse discs
  (`IsMorseSmale.exists_homeomorph_closure_biUnion_splitGluingPairs`), whose model chart
  identifies the closure of these pairs with `[0, r₀]` times a closed ball. The broken
  trajectories near `a ⋆ b` are limits of unbroken ones, so their readings lie in the closure.
* Conversely, every gluing pair is the reading of an unbroken trajectory, and these trajectories
  tend to `a ⋆ b` as the gluing parameter and the parameters of the discs tend to `0`, since
  `L(p, r)` is compact and `a ⋆ b` is the only trajectory with the reading of `a ⋆ b`.

So the reading is a homeomorphism near `a ⋆ b` onto a half-ball, by the general criterion
`TauCeti.exists_homeomorph_Ico_prod_ball_of_injOn`, and the collar is
`TauCeti.exists_isCollar_of_homeomorph_Ico_prod_ball`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `exists_homeomorph_Ico_prod_ball_morseBrokenTrajectorySpace`: near a trajectory broken exactly
  once, the trajectory space is a half-ball, with the broken trajectories on its face.
* `exists_isCollar_of_mem_morseBrokenTrajectorySpaceFaceInterior`: the once-broken trajectories
  have local collars.

## References

* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. (2) 166 (2007), 657–722, Appendix A.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 5 (Theorem 5.2.1).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (gluing of broken trajectories).
-/

public section

open Function Set Topology Filter Metric
open scoped ContDiff Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {ι : Type*}

variable {hX : IsAdaptedPseudoGradient f X}

/-! ### Points of a broken trajectory on a level -/

section LevelPoint

variable (hf : IsMorse 𝓘(ℝ, E) f) {p r : M} {c : ι → ℝ} {w w' : ι → M}
  (hdense : Ioo (f r) (f p) ⊆ closure (range c))
include hf hdense

/-- The point on a level of a recorded broken trajectory is a critical point of its chain or a
point of one of its orbits. -/
private theorem exists_morseLevelPoint_eq {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
    (hx0 : x 0 = p) (hxk : x (Fin.last k) = r) (hxc : ∀ j, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (x j) = 0)
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ hX.flow.unstableSet (x j.castSucc) ∩ hX.flow.stableSet (x j.succ))
    (hw : ∀ i, f (w i) = c i ∧ ∃ j t, hX.flow t (z j) = w i) {a : ℝ} (ha : a ∈ Icc (f r) (f p)) :
    (∃ l, x l = hX.morseLevelPoint p r c w a) ∨
      ∃ j t, hX.flow t (z j) = hX.morseLevelPoint p r c w a := by
  by_cases hcrit : ∃ l, f (x l) = a
  · obtain ⟨l, rfl⟩ := hcrit
    exact Or.inl ⟨l, (hX.morseLevelPoint_eq hf hdense hx0 hxk hxc hxne hz hw
      (Or.inl ⟨l, rfl⟩)).symm⟩
  push Not at hcrit
  obtain ⟨j, hj₁, hj₂⟩ := Fin.exists_succ_lt_lt_castSucc (g := fun l ↦ f (x l)) hcrit
    (lt_of_le_of_ne (by rw [hx0]; exact ha.2) (hcrit 0).symm)
    (lt_of_le_of_ne (by rw [hxk]; exact ha.1) (hcrit _))
  obtain ⟨t, ht⟩ :=
    (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet (hz j) hj₁ hj₂).exists
  refine Or.inr ⟨j, t, ?_⟩
  rw [← ht, hX.morseLevelPoint_eq hf hdense hx0 hxk hxc hxne hz hw (Or.inr ⟨j, t, rfl⟩)]

/-- **A broken trajectory contains the whole orbit of each of its regular points.** If the point
of a recorded broken trajectory on the level `a` is not a critical point, then for every time `t`
the point of the broken trajectory on the level of its image under the flow at time `t` is that
image. -/
private theorem morseLevelPoint_apply_flow (hw : w ∈ hX.morseBrokenTrajectoryRecords p r c)
    {a : ℝ} (ha : a ∈ Icc (f r) (f p))
    (hreg : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (hX.morseLevelPoint p r c w a) ≠ 0) (t : ℝ) :
    hX.morseLevelPoint p r c w (f (hX.flow t (hX.morseLevelPoint p r c w a))) =
      hX.flow t (hX.morseLevelPoint p r c w a) := by
  obtain ⟨k, x, z, hx0, hxk, hxc, hxne, hz, hrec⟩ := hX.mem_morseBrokenTrajectoryRecords.1 hw
  rcases exists_morseLevelPoint_eq hf hdense hx0 hxk hxc hxne hz hrec ha with ⟨l, hl⟩ |
    ⟨j, s, hs⟩
  · exact absurd (hl ▸ hxc l) hreg
  · rw [← hs, ← Flow.map_add]
    exact hX.morseLevelPoint_eq hf hdense hx0 hxk hxc hxne hz hrec (Or.inr ⟨j, t + s, rfl⟩)

/-- Two recorded broken trajectories with the same point `m` on a level, where `m` lies on a
trajectory from `q₁` to `q₂`, have the same points on every level between `f q₂` and `f q₁`. -/
private theorem morseLevelPoint_eq_of_morseLevelPoint_eq
    (hw : w ∈ hX.morseBrokenTrajectoryRecords p r c)
    (hw' : w' ∈ hX.morseBrokenTrajectoryRecords p r c) {a : ℝ} (ha : a ∈ Icc (f r) (f p))
    (heq : hX.morseLevelPoint p r c w a = hX.morseLevelPoint p r c w' a) {q₁ q₂ : M}
    (hq : q₁ ≠ q₂)
    (hm : hX.morseLevelPoint p r c w a ∈ hX.flow.unstableSet q₁ ∩ hX.flow.stableSet q₂) {b : ℝ}
    (hb : b ∈ Ioo (f q₂) (f q₁)) :
    hX.morseLevelPoint p r c w b = hX.morseLevelPoint p r c w' b := by
  have hreg := hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hq hm
  obtain ⟨t, rfl⟩ := (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hm hb.1
    hb.2).exists
  rw [morseLevelPoint_apply_flow hf hdense hw ha hreg, heq,
    morseLevelPoint_apply_flow hf hdense hw' ha (heq ▸ hreg)]

/-- On the record of an unbroken trajectory from `p` to `r`, the point on each level strictly
between `f r` and `f p` lies on a trajectory from `p` to `r`. -/
private theorem morseLevelPoint_mem_of_mem_morseTrajectoryRecords
    (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) (hr : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f r = 0) (hpr : p ≠ r)
    (hw : w ∈ hX.morseTrajectoryRecords p r c) {a : ℝ} (ha : a ∈ Ioo (f r) (f p)) :
    hX.morseLevelPoint p r c w a ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r := by
  obtain ⟨y, hy, hwy⟩ := hX.mem_morseTrajectoryRecords.1 hw
  obtain ⟨t, rfl⟩ :=
    (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hy ha.1 ha.2).exists
  rw [hX.morseLevelPoint_eq_of_orbit hf hdense hp hr hpr hy hwy (Or.inr (Or.inr ⟨t, rfl⟩))]
  exact hX.flow.isInvariant_unstableSet_inter_stableSet p r t hy

end LevelPoint

/-! ### Entrance and exit points in a Morse box -/

section Box

variable {x : M} (φ : MorseChart E f x) {ε : ℝ}

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The entrance point into the box of radius `ε` of the model orbit through the split coordinates
of a point of a Morse chart depends continuously on the point, where the contracting coordinate
does not vanish. -/
private theorem continuousAt_splitQuadraticFlow_splitEntryTime (hε : 0 < ε) {m : M}
    (hm : m ∈ φ.toChart.source) (hu : (φ.splitCoord (φ.coord (φ.toChart m))).fst ≠ 0) :
    ContinuousAt (fun m ↦ splitQuadraticFlow
      (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart m))))
        (φ.splitCoord (φ.coord (φ.toChart m))))
      m := by
  have hΦ := φ.continuousAt_splitCoord_coord_toChart hm
  have ht : ContinuousAt (fun m ↦ splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart m)))) m := by
    simp only [splitEntryTime_def]
    exact (((WithLp.continuous_fst 2 _ _).norm.continuousAt.comp hΦ).div_const ε).log
      (div_pos (norm_pos_iff.2 hu) hε).ne'
  exact ContinuousAt.comp (g := Function.uncurry splitQuadraticFlow)
    splitQuadraticFlow.cont'.continuousAt (ht.prodMk hΦ)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The exit point from the box of radius `ε` of the model orbit through the split coordinates of
a point of a Morse chart depends continuously on the point, where the expanding coordinate does
not vanish. -/
private theorem continuousAt_splitQuadraticFlow_splitExitTime (hε : 0 < ε) {m : M}
    (hm : m ∈ φ.toChart.source) (hv : (φ.splitCoord (φ.coord (φ.toChart m))).snd ≠ 0) :
    ContinuousAt (fun m ↦ splitQuadraticFlow
      (splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart m))))
        (φ.splitCoord (φ.coord (φ.toChart m))))
      m := by
  have hΦ := φ.continuousAt_splitCoord_coord_toChart hm
  have ht : ContinuousAt (fun m ↦ splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart m)))) m := by
    simp only [splitExitTime_def]
    exact (continuousAt_const.div ((WithLp.continuous_snd 2 _ _).norm.continuousAt.comp hΦ)
      (norm_pos_iff.2 hv).ne').log (div_pos hε (norm_pos_iff.2 hv)).ne'
  exact ContinuousAt.comp (g := Function.uncurry splitQuadraticFlow)
    splitQuadraticFlow.cont'.continuousAt (ht.prodMk hΦ)

/-- Below `ε / (n + 1)`, a nonnegative number `s` satisfies `s ≤ ε` and `n s² < ε²`. -/
private theorem le_and_mul_sq_lt_sq {n s : ℝ} (hn : 0 ≤ n) (hs : 0 ≤ s)
    (hsε : s < ε / (n + 1)) : s ≤ ε ∧ n * s ^ 2 < ε ^ 2 := by
  have h1 : s * (n + 1) < ε := (lt_div_iff₀ (by linarith)).1 hsε
  refine ⟨by nlinarith, ?_⟩
  have h2 : n * s ^ 2 ≤ (s * (n + 1)) ^ 2 := by nlinarith
  have h3 : (s * (n + 1)) ^ 2 < ε ^ 2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  linarith

/-- **The passage map along a trajectory near a broken one.** Let `φ` be a Morse chart at `x` in
which `X` is linear and which contains the cube of radius `2 ε`. If a point `m₁` of a trajectory
from `p` to `r` lies near the entrance face of the box of radius `ε` and off the stable set of `x`,
and its image `m₂` under the flow lies near the exit face and off the unstable set of `x`, then
the entrance point of the model orbit through `m₁` lies off the stable plane, and the passage map
sends it to the exit point of the model orbit through `m₂`. -/
private theorem splitPassage_eq_of_mem_unstableSet_inter_stableSet
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    (hε : 0 < ε) (hε₂ : ∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target) {p r m₁ m₂ : M}
    (hpr : p ≠ r) (hm₁ : m₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r) {t : ℝ}
    (ht : hX.flow t m₁ = m₂)
    (h₁ : m₁ ∈ φ.toChart.source ∧ 0 < ‖(φ.splitCoord (φ.coord (φ.toChart m₁))).fst‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart m₁))).fst‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart m₁))).snd‖ < ε)
    (hv₁ : (φ.splitCoord (φ.coord (φ.toChart m₁))).snd ≠ 0)
    (hκ₁ : ‖(φ.splitCoord (φ.coord (φ.toChart m₁))).fst‖ *
      ‖(φ.splitCoord (φ.coord (φ.toChart m₁))).snd‖ / ε < ε / (Module.finrank ℝ E + 1))
    (h₂ : m₂ ∈ φ.toChart.source ∧ 0 < ‖(φ.splitCoord (φ.coord (φ.toChart m₂))).snd‖ ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart m₂))).snd‖ < 2 * ε ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart m₂))).fst‖ < ε)
    (hu₂ : (φ.splitCoord (φ.coord (φ.toChart m₂))).fst ≠ 0)
    (hκ₂ : ‖(φ.splitCoord (φ.coord (φ.toChart m₂))).fst‖ *
      ‖(φ.splitCoord (φ.coord (φ.toChart m₂))).snd‖ / ε < ε / (Module.finrank ℝ E + 1)) :
    (splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart m₁))))
        (φ.splitCoord (φ.coord (φ.toChart m₁)))).snd ≠ 0 ∧
      splitPassage ε (splitQuadraticFlow (splitEntryTime ε (φ.splitCoord (φ.coord (φ.toChart m₁))))
        (φ.splitCoord (φ.coord (φ.toChart m₁)))) =
      splitQuadraticFlow (splitExitTime ε (φ.splitCoord (φ.coord (φ.toChart m₂))))
        (φ.splitCoord (φ.coord (φ.toChart m₂))) := by
  have hn : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  obtain ⟨hκ₁', hn₁⟩ := le_and_mul_sq_lt_sq hn (by positivity) hκ₁
  obtain ⟨hκ₂', hn₂⟩ := le_and_mul_sq_lt_sq hn (by positivity) hκ₂
  obtain ⟨hE, hEQ⟩ := hX.splitPassage_splitEntryTime_eq_splitExitTime φ hφ hε hε₂ h₁.1
    (norm_pos_iff.1 h₁.2.1) h₁.2.2.1 hv₁ h₁.2.2.2 h₂.1 (norm_pos_iff.1 h₂.2.1) h₂.2.2.1 hu₂
    h₂.2.2.2 hκ₁' hn₁ hκ₂' hn₂ (hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hpr hm₁) ht
  exact ⟨(mem_splitPassage_source.1 hE).2.1, hEQ⟩

end Box

/-! ### Reading the trajectory space on two levels around a break -/

namespace IsMorseSmale

section Reading

variable (hf : IsMorse 𝓘(ℝ, E) f) {c : ι → ℝ}
  (hc : ∀ i (x : criticalPoints 𝓘(ℝ, E) f), c i ≠ f x)
  (hdense : ∀ x y : criticalPoints 𝓘(ℝ, E) f, Ioo (f y) (f x) ⊆ closure (range c))
  {p x r : criticalPoints 𝓘(ℝ, E) f}

include hf hc hdense in
/-- **Two levels around `x` determine a trajectory that is unbroken or broken at `x`.** Two points
of `L(p, r)` with the same points on a level `a₁` between `f x` and `f p` and on a level `a₂`
between `f r` and `f x` are equal, provided the point of the first one on the level `a₁` lies on a
trajectory from `p` to `r`, or it lies on a trajectory from `p` to `x` and its point on the level
`a₂` on a trajectory from `x` to `r`. -/
private theorem eq_of_morseLevelPoint_eq {w w' : hX.morseBrokenTrajectorySpace c p r}
    {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ Ioo (f x) (f p)) (ha₂ : a₂ ∈ Ioo (f r) (f x))
    (h₁ : hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) w a₁ =
      hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) w' a₁)
    (h₂ : hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) w a₂ =
      hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) w' a₂)
    (hw : hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) w a₁ ∈
        hX.flow.unstableSet p ∩ hX.flow.stableSet r ∨
      hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) w a₁ ∈
          hX.flow.unstableSet p ∩ hX.flow.stableSet x ∧
        hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) w a₂ ∈
          hX.flow.unstableSet x ∩ hX.flow.stableSet r) :
    w = w' := by
  have hd := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense p r)
  have hwr := (mem_morseBrokenTrajectorySpace.1 w.property).2
  have hwr' := (mem_morseBrokenTrajectorySpace.1 w'.property).2
  have hpx : (p : M) ≠ x := fun h ↦ (ha₁.1.trans ha₁.2).ne' (congrArg f h)
  have hxr : (x : M) ≠ r := fun h ↦ (ha₂.1.trans ha₂.2).ne (congrArg f h.symm)
  have hIcc₁ : a₁ ∈ Icc (f r) (f p) := ⟨(ha₂.1.trans ha₂.2).le.trans ha₁.1.le, ha₁.2.le⟩
  have hIcc₂ : a₂ ∈ Icc (f r) (f p) := ⟨ha₂.1.le, ha₂.2.le.trans (ha₁.1.trans ha₁.2).le⟩
  refine Subtype.ext (funext fun i ↦ ?_)
  rw [← hX.morseLevelPoint_apply_level hf hd hwr i, ← hX.morseLevelPoint_apply_level hf hd hwr' i]
  have hi : (c ⁻¹' Ioo (f r) (f p)).domRestrict c i ∈ Ioo (f r) (f p) := i.property
  rcases hw with hm | ⟨hm₁, hm₂⟩
  · exact morseLevelPoint_eq_of_morseLevelPoint_eq hf hd hwr hwr' hIcc₁ h₁
      (fun h ↦ (hi.1.trans hi.2).ne (congrArg f h.symm)) hm hi
  · rcases lt_trichotomy ((c ⁻¹' Ioo (f r) (f p)).domRestrict c i) (f x) with hlt | heq | hgt
    · exact morseLevelPoint_eq_of_morseLevelPoint_eq hf hd hwr hwr' hIcc₂ h₂ hxr hm₂ ⟨hi.1, hlt⟩
    · exact absurd heq (hc i x)
    · exact morseLevelPoint_eq_of_morseLevelPoint_eq hf hd hwr hwr' hIcc₁ h₁ hpx hm₁ ⟨hgt, hi.2⟩

include hf hdense in
/-- On a trajectory broken at `x` into unbroken pieces, the points on the levels between `f x` and
`f p` lie on a trajectory from `p` to `x`, and those on the levels between `f r` and `f x` on a
trajectory from `x` to `r`. -/
private theorem morseLevelPoint_morseBrokenTrajectorySpaceComp_mem
    {a : hX.morseBrokenTrajectorySpace c p x} {b : hX.morseBrokenTrajectorySpace c x r}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c p x)
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c x r) {a₁ a₂ : ℝ}
    (ha₁ : a₁ ∈ Ioo (f x) (f p)) (ha₂ : a₂ ∈ Ioo (f r) (f x)) :
    hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c)
        (hX.morseBrokenTrajectorySpaceComp hc p x r (a, b)) a₁ ∈
        hX.flow.unstableSet p ∩ hX.flow.stableSet x ∧
      hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c)
        (hX.morseBrokenTrajectorySpaceComp hc p x r (a, b)) a₂ ∈
        hX.flow.unstableSet x ∩ hX.flow.stableSet r := by
  have hcrit (y : criticalPoints 𝓘(ℝ, E) f) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 :=
    mvfderiv_eq_zero_iff.1 (mem_criticalPoints.1 y.property)
  have hd := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense p r)
  have hd₁ := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense p x)
  have hd₂ := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x r)
  have har := (mem_morseBrokenTrajectorySpace.1 a.property).2
  have hbr := (mem_morseBrokenTrajectorySpace.1 b.property).2
  rw [coe_morseBrokenTrajectorySpaceComp_apply,
    hX.morseLevelPoint_concatLevelRecords_of_le (fun i ↦ hc i x) har hbr hf hd hd₁ ha₁.1.le,
    hX.morseLevelPoint_concatLevelRecords_of_ge (fun i ↦ hc i x) har hbr hf hd hd₂ ha₂.2.le]
  exact ⟨morseLevelPoint_mem_of_mem_morseTrajectoryRecords hf hd₁ (hcrit p) (hcrit x)
      (mem_morseBrokenTrajectorySpace.1 a.property).1
      (notMem_morseBrokenTrajectorySpaceBoundary.1 ha)
      ha₁,
    morseLevelPoint_mem_of_mem_morseTrajectoryRecords hf hd₂ (hcrit x) (hcrit r)
      (mem_morseBrokenTrajectorySpace.1 b.property).1
      (notMem_morseBrokenTrajectorySpaceBoundary.1 hb)
      ha₂⟩

include hf hdense in
/-- **The record of a trajectory.** Every point `y` of a trajectory from `p` to `r` lies on an
unbroken trajectory of `L(p, r)`, whose point on the level of each point of the orbit of `y` is that
point. -/
private theorem exists_notMem_morseBrokenTrajectorySpaceBoundary {y : M}
    (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r) (hpr : (p : M) ≠ r) :
    ∃ w : hX.morseBrokenTrajectorySpace c p r, w ∉ hX.morseBrokenTrajectorySpaceBoundary c p r ∧
      ∀ t, hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) w
        (f (hX.flow t y)) = hX.flow t y := by
  have hcrit (z : criticalPoints 𝓘(ℝ, E) f) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0 :=
    mvfderiv_eq_zero_iff.1 (mem_criticalPoints.1 z.property)
  -- The points of the orbit of `y` on the levels.
  choose τ hτ using fun i : c ⁻¹' Ioo (f r) (f p) ↦
    (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hy i.property.1
      i.property.2).exists
  have hrec : (fun i ↦ hX.flow (τ i) y) ∈
      hX.morseTrajectoryRecords p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) :=
    hX.mem_morseTrajectoryRecords.2 ⟨y, hy, fun i ↦ ⟨hτ i, τ i, rfl⟩⟩
  refine ⟨⟨_, mem_morseBrokenTrajectorySpace.2 ⟨hpr,
    hX.morseTrajectoryRecords_subset_morseBrokenTrajectoryRecords (hcrit p) (hcrit r) hpr _ hrec⟩⟩,
    notMem_morseBrokenTrajectorySpaceBoundary.2 hrec, fun t ↦ ?_⟩
  exact hX.morseLevelPoint_eq_of_orbit hf (subset_closure_range_domRestrict_preimage isOpen_Ioo
    (hdense p r)) (hcrit p) (hcrit r) hpr hy (fun i ↦ ⟨hτ i, τ i, rfl⟩) (Or.inr (Or.inr ⟨t, rfl⟩))

include hf hdense in
/-- **A Morse box at a once-broken trajectory.** At a trajectory of `L(p, r)` broken at `x` into
unbroken pieces there are a Morse chart `φ` at `x` in which `X` is linear, a radius `ε` such that
the cube of radius `2 ε` lies in the chart and the stable and unstable sets of `x` are the
coordinate planes on a cube of radius larger than `2 ε`, and the points `y₁` and `y₂` of the
broken trajectory on the entrance and exit faces of the box of radius `ε`. -/
private theorem exists_morseBox_morseBrokenTrajectorySpaceComp (h : hX.IsMorseSmale)
    {a : hX.morseBrokenTrajectorySpace c p x} {b : hX.morseBrokenTrajectorySpace c x r}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c p x)
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c x r) :
    ∃ (φ : MorseChart E f x) (ε ρ : ℝ) (y₁ y₂ : M),
      (∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
        fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i)) ∧
      0 < ε ∧ 2 * ε < ρ ∧ (∀ z, ‖z‖ ≤ 2 * ε → φ.coord.symm z ∈ φ.toChart.target) ∧
      (∀ w ∈ φ.toChart.source, ‖φ.coord (φ.toChart w)‖ < ρ →
        (w ∈ hX.flow.stableSet x ↔ (φ.splitCoord (φ.coord (φ.toChart w))).snd = 0) ∧
        (w ∈ hX.flow.unstableSet x ↔ (φ.splitCoord (φ.coord (φ.toChart w))).fst = 0)) ∧
      y₁ ∈ φ.toChart.source ∧ y₂ ∈ φ.toChart.source ∧
      (φ.splitCoord (φ.coord (φ.toChart y₁))).snd = 0 ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart y₁))).fst‖ = ε ∧
      (φ.splitCoord (φ.coord (φ.toChart y₂))).fst = 0 ∧
      ‖(φ.splitCoord (φ.coord (φ.toChart y₂))).snd‖ = ε ∧
      y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet x ∧
      y₂ ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet r ∧
      hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c)
        (hX.morseBrokenTrajectorySpaceComp hc p x r (a, b)) (f y₁) = y₁ ∧
      hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c)
        (hX.morseBrokenTrajectorySpaceComp hc p x r (a, b)) (f y₂) = y₂ := by
  have hcrit (z : criticalPoints 𝓘(ℝ, E) f) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0 :=
    mvfderiv_eq_zero_iff.1 (mem_criticalPoints.1 z.property)
  have hpx := (mem_morseBrokenTrajectorySpace.1 a.property).1
  have hxr := (mem_morseBrokenTrajectorySpace.1 b.property).1
  obtain ⟨za, hza, hzaw⟩ := hX.mem_morseTrajectoryRecords.1
    (notMem_morseBrokenTrajectorySpaceBoundary.1 ha)
  obtain ⟨zb, hzb, hzbw⟩ := hX.mem_morseTrajectoryRecords.1
    (notMem_morseBrokenTrajectorySpaceBoundary.1 hb)
  -- The stable manifold of `r` is flattened near `zb`, and transverse there to `W^u(x)`.
  obtain ⟨φr, -, hφr, -, -, -⟩ := hX.exists_morseChart_box hf (hcrit r)
  obtain ⟨q, hzbq, hq, hqs⟩ := hX.exists_stableSet_chart φr hφr hzb.2
  have hzbx : zb ≠ x := fun h' ↦
    hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hxr hzb (h' ▸ hcrit x)
  obtain ⟨-, φ, ε, ρ, T₁, T₂, y₁, y₂, -, -, hφ, hε, hερ, hε₂, hloc, rfl, rfl, hy₁φ, hy₂φ, hy₁s,
    hy₁ε, hy₂u, hy₂ε, hy₁, -⟩ := hX.exists_morseBox_of_broken_of_isSliceChart hf hpx hza hzb.1
      hzbx hq (isSliceChart_iff.2 hqs) hzbq hzb.2
      (by rw [sup_comm]; exact h.span_mtangentConeAt_sup_eq_top hzb)
  have hy₂ := hX.flow.isInvariant_unstableSet_inter_stableSet x r T₂ hzb
  have hd := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense p r)
  have hd₁ := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense p x)
  have hd₂ := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense x r)
  have har := (mem_morseBrokenTrajectorySpace.1 a.property).2
  have hbr := (mem_morseBrokenTrajectorySpace.1 b.property).2
  refine ⟨φ, ε, ρ, _, _, hφ, hε, hερ, hε₂, hloc, hy₁φ, hy₂φ, hy₁s, hy₁ε, hy₂u, hy₂ε, hy₁, hy₂,
    ?_, ?_⟩
  · rw [coe_morseBrokenTrajectorySpaceComp_apply,
      hX.morseLevelPoint_concatLevelRecords_of_le (fun i ↦ hc i x) har hbr hf hd hd₁
        (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hpx hy₁).1.le]
    exact hX.morseLevelPoint_eq_of_orbit hf hd₁ (hcrit p) (hcrit x) hpx hza hzaw
      (Or.inr (Or.inr ⟨T₁, rfl⟩))
  · rw [coe_morseBrokenTrajectorySpaceComp_apply,
      hX.morseLevelPoint_concatLevelRecords_of_ge (fun i ↦ hc i x) har hbr hf hd hd₂
        (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxr hy₂).2.le]
    exact hX.morseLevelPoint_eq_of_orbit hf hd₂ (hcrit x) (hcrit r) hxr hzb hzbw
      (Or.inr (Or.inr ⟨T₂, rfl⟩))

include hf hc hdense in
/-- **Near a trajectory broken once at `x`, every trajectory is unbroken or broken exactly at
`x`.** Some open neighbourhood of the trajectory `a ⋆ b` of `L(p, r)` broken at `x` consists of
unbroken trajectories, whose points on a level `a₁` between `f x` and `f p` lie on trajectories
from `p` to `r`, and of trajectories broken exactly at `x`, whose points on `a₁` lie on
trajectories from `p` to `x` and whose points on a level `a₂` between `f r` and `f x` lie on
trajectories from `x` to `r`. -/
private theorem exists_isOpen_forall_morseLevelPoint_mem (h : hX.IsMorseSmale) [Countable ι]
    {a : hX.morseBrokenTrajectorySpace c p x} {b : hX.morseBrokenTrajectorySpace c x r}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c p x)
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c x r) {a₁ a₂ : ℝ}
    (ha₁ : a₁ ∈ Ioo (f x) (f p)) (ha₂ : a₂ ∈ Ioo (f r) (f x)) :
    ∃ O : Set (hX.morseBrokenTrajectorySpace c p r), IsOpen O ∧
      hX.morseBrokenTrajectorySpaceComp hc p x r (a, b) ∈ O ∧ ∀ w ∈ O,
        (w ∉ hX.morseBrokenTrajectorySpaceBoundary c p r ∧
          hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) w a₁ ∈
            hX.flow.unstableSet p ∩ hX.flow.stableSet r) ∨
        (w ∈ hX.morseBrokenTrajectorySpaceBoundary c p r ∧
          hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) w a₁ ∈
            hX.flow.unstableSet p ∩ hX.flow.stableSet x ∧
          hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) w a₂ ∈
            hX.flow.unstableSet x ∩ hX.flow.stableSet r) := by
  have hcrit (z : criticalPoints 𝓘(ℝ, E) f) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0 :=
    mvfderiv_eq_zero_iff.1 (mem_criticalPoints.1 z.property)
  -- The interior of the face of `x` is open in the boundary: it is cut out by an open set `G`.
  obtain ⟨G, hG, hGeq⟩ := isOpen_induced_iff.1
    (h.isOpenEmbedding_morseBrokenTrajectorySpaceComp_compl_prod_compl hc hf hdense p x
      r).isOpen_range
  have hpr : (p : M) ≠ r := fun h' ↦
    (ha₂.1.trans (ha₂.2.trans (ha₁.1.trans ha₁.2))).ne (congrArg f h'.symm)
  refine ⟨(hX.morseBrokenTrajectorySpaceBoundary c p r)ᶜ ∪ G,
    (h.isClosed_morseBrokenTrajectorySpaceBoundary hf hc hdense p r).isOpen_compl.union hG,
    Or.inr ?_, fun w hw ↦ ?_⟩
  · have hmem := hX.morseBrokenTrajectorySpaceComp_mem_morseBrokenTrajectorySpaceBoundary hc
      hdense p x r (a, b)
    have : (⟨_, hmem⟩ : hX.morseBrokenTrajectorySpaceBoundary c p r) ∈ Subtype.val ⁻¹' G :=
      hGeq ▸ ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    exact this
  by_cases hw' : w ∈ hX.morseBrokenTrajectorySpaceBoundary c p r
  · -- A broken trajectory near `a ⋆ b` is broken exactly at `x`.
    have hwG : (⟨w, hw'⟩ : hX.morseBrokenTrajectorySpaceBoundary c p r) ∈
        Subtype.val ⁻¹' G := hw.resolve_left (not_not.2 hw')
    rw [hGeq] at hwG
    obtain ⟨⟨a', b'⟩, hab'⟩ := hwG
    obtain rfl : hX.morseBrokenTrajectorySpaceComp hc p x r (a'.val, b'.val) = w :=
      congrArg Subtype.val hab'
    exact Or.inr ⟨hw', morseLevelPoint_morseBrokenTrajectorySpaceComp_mem hf hc hdense
      a'.property b'.property ha₁ ha₂⟩
  · exact Or.inl ⟨hw', morseLevelPoint_mem_of_mem_morseTrajectoryRecords hf
      (subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense p r)) (hcrit p) (hcrit r) hpr
      (notMem_morseBrokenTrajectorySpaceBoundary.1 hw') ⟨ha₂.1.trans (ha₂.2.trans ha₁.1), ha₁.2⟩⟩

include hf hc hdense in
/-- **Reading the trajectory space in a Morse box at a once-broken trajectory.** Near the trajectory
`a ⋆ b` of `L(p, r)` broken at `x` into unbroken pieces, there is a map `Ξ` to `ℝ × ℝ^m₁ × ℝ^m₂`,
continuous and injective on an open neighbourhood `O₁`, with nonnegative first coordinate there,
vanishing exactly on the broken trajectories of `O₁`, and sending `a ⋆ b` to `0`; the points of
positive first coordinate near `0` are its values at points converging to `a ⋆ b`. -/
private theorem exists_reading (h : hX.IsMorseSmale) [Countable ι] {m₁ m₂ : ℕ}
    (hpx : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f x + m₁ + 1)
    (hxr : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f r + m₂ + 1)
    {a : hX.morseBrokenTrajectorySpace c p x} {b : hX.morseBrokenTrajectorySpace c x r}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c p x)
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c x r) :
    ∃ (Ξ : hX.morseBrokenTrajectorySpace c p r →
        ℝ × (EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂)))
      (O₁ : Set (hX.morseBrokenTrajectorySpace c p r))
      (Λ : ℝ × (EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂)) →
        hX.morseBrokenTrajectorySpace c p r),
      IsOpen O₁ ∧ hX.morseBrokenTrajectorySpaceComp hc p x r (a, b) ∈ O₁ ∧ ContinuousOn Ξ O₁ ∧
      InjOn Ξ O₁ ∧ (∀ w ∈ O₁, 0 ≤ (Ξ w).1) ∧
      Ξ (hX.morseBrokenTrajectorySpaceComp hc p x r (a, b)) = 0 ∧
      Tendsto Λ (𝓝[{s | 0 < s.1}] 0) (𝓝 (hX.morseBrokenTrajectorySpaceComp hc p x r (a, b))) ∧
      (∀ᶠ s in 𝓝[{s | 0 < s.1}] 0, Ξ (Λ s) = s) ∧
      ∀ w ∈ O₁, (w ∈ hX.morseBrokenTrajectorySpaceBoundary c p r ↔ (Ξ w).1 = 0) := by
  -- Structure of the proof. All steps use the Morse box at `x` and the model chart `e` of the
  -- gluing theorem, obtained together below, so they are kept in one proof.
  -- 1. The box, its level cuts `U ∋ y₁` and `V ∋ y₂`, and the model chart `e`.
  -- 2. The reading `Ψ = (entrance of ℓ₁, exit of ℓ₂)` on an open neighbourhood `O₁` of `a ⋆ b`:
  --    unbroken trajectories read as gluing pairs, all of `O₁` reads into their closure `K`,
  --    `Ψ` is continuous and injective there, and `a ⋆ b` reads as the centre of `e`.
  -- 3. Every gluing pair is the reading of a trajectory `R`; `Λ` collects these.
  -- 4. `Ξ = e⁻¹ ∘ Ψ`, and its properties; `Λ` tends to `a ⋆ b` by compactness, since a cluster
  --    point has the reading of `a ⋆ b`.
  have hd := subset_closure_range_domRestrict_preimage isOpen_Ioo (hdense p r)
  have hpx' := (mem_morseBrokenTrajectorySpace.1 a.property).1
  have hxr' := (mem_morseBrokenTrajectorySpace.1 b.property).1
  set w₀ := hX.morseBrokenTrajectorySpaceComp hc p x r (a, b)
  obtain ⟨φ, ε, ρ, y₁, y₂, hφ, hε, hερ, hε₂, hloc, hy₁φ, hy₂φ, hy₁s, hy₁ε, hy₂u, hy₂ε, hy₁, hy₂,
    hw₁, hw₂⟩ := exists_morseBox_morseBrokenTrajectorySpaceComp hf hc hdense h ha hb
  have hfy₁ := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hpx' hy₁
  have hfy₂ := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hxr' hy₂
  have hpr : (p : M) ≠ r := fun h' ↦
    (hfy₂.1.trans (hfy₂.2.trans (hfy₁.1.trans hfy₁.2))).ne (congrArg f h'.symm)
  -- Split coordinates, and the entrance and exit points of the model orbits.
  set Φ := fun m ↦ φ.splitCoord (φ.coord (φ.toChart m))
  set En := fun m ↦ splitQuadraticFlow (splitEntryTime ε (Φ m)) (Φ m)
  set Ex := fun m ↦ splitQuadraticFlow (splitExitTime ε (Φ m)) (Φ m)
  -- Neighbourhoods of `y₁` and `y₂` near the faces of the box, where orbits cross it once.
  obtain ⟨hA₁, hA₂, hκ₁, hκ₂⟩ :=
    hX.eventually_of_morseBox φ hε hερ hloc hy₁φ hy₂φ hy₁s hy₁ε hy₂u hy₂ε
  set η := ε / (Module.finrank ℝ E + 1)
  have hη : 0 < η := by positivity
  have hsmall {z : M} (hz : Tendsto (fun m ↦ ‖(Φ m).fst‖ * ‖(Φ m).snd‖) (𝓝 z) (𝓝 0)) :
      ∀ᶠ m in 𝓝 z, ‖(Φ m).fst‖ * ‖(Φ m).snd‖ / ε < η :=
    (hz.div_const ε).eventually (gt_mem_nhds (by simpa using hη))
  obtain ⟨U, hU, hUc, hUP⟩ := exists_mem_nhds_isClosed_subset (hA₁.and (hsmall hκ₁))
  obtain ⟨V, hV, hVc, hVP⟩ := exists_mem_nhds_isClosed_subset (hA₂.and (hsmall hκ₂))
  -- The model chart of the glued trajectories near `(y₁, y₂)`.
  obtain ⟨r₀, ρ', hr₀, hρ', g, k, hg₀, hk₀, ⟨e, he₁, he₂, he₃⟩, -, -, hpairs, hev⟩ :=
    h.exists_homeomorph_closure_biUnion_splitGluingPairs hf hpx hxr φ hy₁ hy₁φ hy₂ hy₂φ
      (hA₁.mono fun _ hm ↦ hm.2.2.2.2.1) (hA₂.mono fun _ hm ↦ hm.2.2.2.2.1) hε hy₁ε hy₂ε hU hV
  -- The reading of a trajectory: its points on the levels of `y₁` and `y₂`, then the entrance and
  -- exit points of their model orbits.
  set Θ : hX.morseBrokenTrajectorySpace c p r → M × M := fun w ↦
    (hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) w (f y₁),
      hX.morseLevelPoint p r ((c ⁻¹' Ioo (f r) (f p)).domRestrict c) w (f y₂))
  have hΘ : Continuous Θ := by
    have hℓ := (hX.continuousOn_morseLevelPoint hf hd).comp_continuous
      (continuous_subtypeVal.prodMk (continuous_const (y := f y₁)))
      fun w : hX.morseBrokenTrajectorySpace c p r ↦
        ⟨(mem_morseBrokenTrajectorySpace.1 w.property).2, mem_univ _⟩
    have hℓ' := (hX.continuousOn_morseLevelPoint hf hd).comp_continuous
      (continuous_subtypeVal.prodMk (continuous_const (y := f y₂)))
      fun w : hX.morseBrokenTrajectorySpace c p r ↦
        ⟨(mem_morseBrokenTrajectorySpace.1 w.property).2, mem_univ _⟩
    exact hℓ.prodMk hℓ'
  have hΘf (w : hX.morseBrokenTrajectorySpace c p r) : f (Θ w).1 = f y₁ ∧ f (Θ w).2 = f y₂ :=
    ⟨hX.apply_morseLevelPoint (mem_morseBrokenTrajectorySpace.1 w.property).2
        ⟨(hfy₂.1.trans (hfy₂.2.trans hfy₁.1)).le, hfy₁.2.le⟩,
      hX.apply_morseLevelPoint (mem_morseBrokenTrajectorySpace.1 w.property).2
        ⟨hfy₂.1.le, (hfy₂.2.trans (hfy₁.1.trans hfy₁.2)).le⟩⟩
  set Ψ := fun w ↦ (En (Θ w).1, Ex (Θ w).2)
  obtain ⟨O₀, hO₀, hw₀O₀, hcls⟩ :=
    exists_isOpen_forall_morseLevelPoint_mem hf hc hdense h ha hb hfy₁ hfy₂
  obtain ⟨W, hWsub, hWo, hyW⟩ := mem_nhds_iff.1 hev
  set O₁ := O₀ ∩ Θ ⁻¹' ((interior U ×ˢ interior V) ∩ W)
  have hO₁ : IsOpen O₁ :=
    hO₀.inter (((isOpen_interior.prod isOpen_interior).inter hWo).preimage hΘ)
  have hΘw₀ : Θ w₀ = (y₁, y₂) := Prod.ext hw₁ hw₂
  have hw₀O₁ : w₀ ∈ O₁ := ⟨hw₀O₀, by
    rw [mem_preimage, hΘw₀]
    exact ⟨⟨mem_interior_iff_mem_nhds.2 hU, mem_interior_iff_mem_nhds.2 hV⟩, hyW⟩⟩
  have hO₁P {w} (hw : w ∈ O₁) := And.intro (hUP (interior_subset hw.2.1.1))
    (hVP (interior_subset hw.2.1.2))
  -- An unbroken trajectory of `O₁` crosses the box once: its reading is a gluing pair.
  have hΨarc {w} (hw : w ∈ O₁) (hwb : w ∉ hX.morseBrokenTrajectorySpaceBoundary c p r) :
      Ψ w ∈ ⋃ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂)) ρ',
        splitGluingPairs ε r₀ (fun v ↦ g (q.1, v)) (fun u ↦ k (q.2, u)) := by
    obtain ⟨⟨hP₁, hκw₁⟩, hP₂, hκw₂⟩ := hO₁P hw
    have hm₁ : (Θ w).1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r :=
      (hcls w hw.1).elim (·.2) fun h' ↦ absurd h'.1 hwb
    obtain ⟨t, ht⟩ := (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hm₁ hfy₂.1
      (hfy₂.2.trans (hfy₁.1.trans hfy₁.2))).exists
    have hm₂ : hX.flow t (Θ w).1 = (Θ w).2 := by
      have := morseLevelPoint_apply_flow hf hd (mem_morseBrokenTrajectorySpace.1 w.property).2
        ⟨(hfy₂.1.trans (hfy₂.2.trans hfy₁.1)).le, hfy₁.2.le⟩
        (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hpr hm₁) t
      rw [ht] at this
      exact this.symm
    have hv₁ : (Φ (Θ w).1).snd ≠ 0 := fun h0 ↦
      (Flow.disjoint_stableSet (fun h' : (x : M) = r ↦ hxr' h')).ne_of_mem (hP₁.2.2.2.2.2 h0)
        hm₁.2 rfl
    have hu₂ : (Φ (Θ w).2).fst ≠ 0 := fun h0 ↦
      (Flow.disjoint_unstableSet hpx').ne_of_mem
        (hm₂ ▸ (Flow.apply_mem_unstableSet_iff _ _).2 hm₁.1) (hP₂.2.2.2.2.2 h0) rfl
    obtain ⟨hsnd, hpass⟩ := splitPassage_eq_of_mem_unstableSet_inter_stableSet φ hφ hε hε₂ hpr
      hm₁ hm₂ ⟨hP₁.1, hP₁.2.1, hP₁.2.2.1, hP₁.2.2.2.1⟩ hv₁ hκw₁
      ⟨hP₂.1, hP₂.2.1, hP₂.2.2.1, hP₂.2.2.2.1⟩ hu₂ hκw₂
    obtain ⟨q, hq, hmem⟩ := hWsub hw.2.2 hm₁.1 (hΘf w).1
      (hm₂ ▸ (Flow.apply_mem_stableSet_iff _ _).2 hm₁.2) (hΘf w).2 hsnd hpass
    exact mem_iUnion₂.2 ⟨q, hq, hmem⟩
  have hΨc : ContinuousOn Ψ O₁ := fun w hw ↦ by
    obtain ⟨⟨hP₁, -⟩, hP₂, -⟩ := hO₁P hw
    exact (((continuousAt_splitQuadraticFlow_splitEntryTime φ hε hP₁.1
      (norm_pos_iff.1 hP₁.2.1)).comp (f := fun w ↦ (Θ w).1)
        (continuous_fst.comp hΘ).continuousAt).prodMk
      ((continuousAt_splitQuadraticFlow_splitExitTime φ hε hP₂.1
        (norm_pos_iff.1 hP₂.2.1)).comp (f := fun w ↦ (Θ w).2)
          (continuous_snd.comp hΘ).continuousAt)).continuousWithinAt
  -- The readings of the trajectories of `O₁` lie in the closure of the gluing pairs, as limits of
  -- those of unbroken trajectories.
  let K := closure (⋃ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂))
    ρ', splitGluingPairs ε r₀ (fun v ↦ g (q.1, v)) (fun u ↦ k (q.2, u)))
  have hΨK {w} (hw : w ∈ O₁) : Ψ w ∈ K := by
    have hD : Dense {w : hX.morseBrokenTrajectorySpace c p r |
        w ∉ hX.morseBrokenTrajectorySpaceBoundary c p r} := by
      refine IsInducing.subtypeVal.dense_iff.2 fun w ↦ ?_
      have hL := Set.ext_iff.1 (h.morseBrokenTrajectorySpace_eq_closure hf hc hpr)
      refine closure_mono (fun v hv ↦ ?_) ((hL _).1 w.property)
      have hvL : v ∈ hX.morseBrokenTrajectorySpace c p r := (hL v).2 (subset_closure hv)
      exact ⟨⟨v, hvL⟩, notMem_morseBrokenTrajectorySpaceBoundary.2 hv, rfl⟩
    refine closure_minimal ?_ isClosed_closure
      (((hΨc w hw).mono inter_subset_left).mem_closure_image (hD.open_subset_closure_inter hO₁ hw))
    rintro _ ⟨w', hw', rfl⟩
    exact subset_closure (hΨarc hw'.1 hw'.2)
  -- Two trajectories of `O₁` with the same reading are equal.
  have hΨinj : InjOn Ψ O₁ := fun w hw w' hw' hww' ↦ by
    have h₁ := φ.eq_of_splitQuadraticFlow_eq (hO₁P hw).1.1.1 (hO₁P hw').1.1.1
      ((hΘf w).1.trans (hΘf w').1.symm) (congrArg Prod.fst hww')
    have h₂ := φ.eq_of_splitQuadraticFlow_eq (hO₁P hw).2.1.1 (hO₁P hw').2.1.1
      ((hΘf w).2.trans (hΘf w').2.symm) (congrArg Prod.snd hww')
    exact eq_of_morseLevelPoint_eq hf hc hdense hfy₁ hfy₂ h₁ h₂ ((hcls w hw.1).imp (·.2) (·.2))
  -- The reading of `a ⋆ b` is the broken pair at the centre of the model chart.
  let S := (Icc 0 r₀ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂)) ρ' :
    Set (ℝ × (EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂))))
  have h0S : (0 : ℝ × (EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂))) ∈ S :=
    ⟨left_mem_Icc.2 hr₀.le, mem_closedBall_self hρ'.le⟩
  have hΨw₀ : Ψ w₀ = (e ⟨0, h0S⟩ : _ × _) := by
    refine Eq.trans ?_ (he₃ 0 (mem_closedBall_self hρ'.le)).symm
    simp only [Ψ, hΘw₀]
    have hE : splitEntryTime ε (Φ y₁) = 0 := by
      simp only [Φ, splitEntryTime_def]; rw [hy₁ε, div_self hε.ne', Real.log_one]
    have hX' : splitExitTime ε (Φ y₂) = 0 := by
      simp only [Φ, splitExitTime_def]; rw [hy₂ε, div_self hε.ne', Real.log_one]
    simp only [En, Ex, hE, hX', Flow.map_zero_apply]
    exact Prod.ext (WithLp.ofLp_injective 2 (Prod.ext hg₀.symm
      (by simpa using hy₁s))) (WithLp.ofLp_injective 2 (Prod.ext (by simpa using hy₂u)
        hk₀.symm))
  -- Every point of positive gluing parameter of the model chart is the reading of an unbroken
  -- trajectory through the level cuts `U` and `V`.
  have hrec (q : S) (hq : 0 < q.val.1) : ∃ w, Ψ w = (e q).val ∧ (Θ w).1 ∈ U ∧
      (Θ w).2 ∈ V := by
    have harc := he₂ q hq
    obtain ⟨⟨m₁, hm₁U, hm₁u, hm₁f, hm₁e⟩, m₂, hm₂V, hm₂s, hm₂f, hm₂e⟩ :=
      hpairs _ q.property.2 _ harc
    obtain ⟨hfl₁, hfl₃, hfl₂⟩ := hX.flow_eq_of_mem_splitGluingPairs φ hφ hε hε₂ harc
      (hUP hm₁U).1.1 (hUP hm₁U).1.2.2.1 (hUP hm₁U).1.2.2.2.1 hm₁e (hVP hm₂V).1.1
      (hVP hm₂V).1.2.2.2.1 (hVP hm₂V).1.2.2.1 hm₂e
    obtain ⟨τ, hτ⟩ : ∃ τ, hX.flow τ m₁ = m₂ := ⟨_, by
      rw [Flow.map_add, Flow.map_add, hfl₁, hfl₃, ← hfl₂, Flow.map_neg_apply_map]⟩
    have hm₁r : m₁ ∈ hX.flow.stableSet r := (Flow.apply_mem_stableSet_iff _ τ).1 (hτ ▸ hm₂s)
    obtain ⟨w, -, hwℓ⟩ :=
      exists_notMem_morseBrokenTrajectorySpaceBoundary hf hdense ⟨hm₁u, hm₁r⟩ hpr
    have hΘ₁ : (Θ w).1 = m₁ := by
      have := hwℓ 0
      rwa [Flow.map_zero_apply, hm₁f] at this
    have hΘ₂ : (Θ w).2 = m₂ := by
      have := hwℓ τ
      rwa [hτ, hm₂f] at this
    exact ⟨w, by simp only [Ψ, hΘ₁, hΘ₂]; exact Prod.ext hm₁e hm₂e, hΘ₁ ▸ hm₁U, hΘ₂ ▸ hm₂V⟩
  choose R hR using hrec
  -- The chart: the reading followed by the inverse of the model chart.
  classical
  let Ξ : hX.morseBrokenTrajectorySpace c p r →
      ℝ × (EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂)) := fun w ↦
    if hw : Ψ w ∈ K then (e.symm ⟨Ψ w, hw⟩).val else 0
  have hΞ {w} (hw : Ψ w ∈ K) : Ξ w = (e.symm ⟨Ψ w, hw⟩).val := dite_eq_left hw
  let Λ : ℝ × (EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂)) →
      hX.morseBrokenTrajectorySpace c p r := fun q ↦
    if hq : q ∈ S ∧ 0 < q.1 then R ⟨q, hq.1⟩ hq.2 else w₀
  have hΛ {q} (hq : q ∈ S ∧ 0 < q.1) : Λ q = R ⟨q, hq.1⟩ hq.2 := dite_eq_left hq
  -- Near `0`, the points of positive first coordinate lie in the model.
  have hSev : ∀ᶠ q in 𝓝[{q | 0 < q.1}]
      (0 : ℝ × (EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂))), q ∈ S ∧ 0 < q.1 := by
    have h1 : ∀ᶠ q : ℝ × (EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂)) in 𝓝 0,
        q.1 < r₀ ∧ ‖q.2‖ < ρ' :=
      ((continuous_fst.tendsto 0).eventually (gt_mem_nhds (by simpa using hr₀))).and
        ((continuous_snd.norm.tendsto 0).eventually (gt_mem_nhds (by simpa using hρ')))
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with q hq hq0
    exact ⟨⟨⟨le_of_lt hq0, hq.1.le⟩, mem_closedBall_zero_iff.2 hq.2.le⟩, hq0⟩
  have hΞΛ {q} (hq : q ∈ S ∧ 0 < q.1) : Ψ (Λ q) ∈ K ∧ Ξ (Λ q) = q := by
    rw [hΛ hq]
    have hK : Ψ (R ⟨q, hq.1⟩ hq.2) ∈ K := (hR ⟨q, hq.1⟩ hq.2).1 ▸ (e _).property
    refine ⟨hK, ?_⟩
    rw [hΞ hK, show (⟨Ψ (R ⟨q, hq.1⟩ hq.2), hK⟩ : K) = e ⟨q, hq.1⟩ from
      Subtype.ext (hR ⟨q, hq.1⟩ hq.2).1, e.symm_apply_apply]
  refine ⟨Ξ, O₁, Λ, hO₁, hw₀O₁, ?_, fun w hw w' hw' hww' ↦ ?_, fun w hw ↦ ?_, ?_, ?_,
    hSev.mono fun q hq ↦ (hΞΛ hq).2, fun w hw ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : O₁.domRestrict Ξ = fun w : O₁ ↦ (e.symm ⟨Ψ w, hΨK w.property⟩).val :=
      funext fun w ↦ hΞ (hΨK w.property)
    rw [this]
    exact continuous_subtypeVal.comp (e.symm.continuous.comp
      ((continuousOn_iff_continuous_domRestrict.1 hΨc).subtype_mk _))
  · rw [hΞ (hΨK hw), hΞ (hΨK hw')] at hww'
    exact hΨinj hw hw' (congrArg Subtype.val (e.symm.injective (Subtype.ext hww')))
  · rw [hΞ (hΨK hw)]
    exact (e.symm _).property.1.1
  · have hK : Ψ w₀ ∈ K := hΨw₀ ▸ (e _).property
    rw [hΞ hK, show (⟨Ψ w₀, hK⟩ : K) = e ⟨0, h0S⟩ from Subtype.ext hΨw₀, e.symm_apply_apply]
  · -- A cluster point of `Λ` at `0` has the reading of `a ⋆ b`, so it is `a ⋆ b`.
    have := h.compactSpace_morseBrokenTrajectorySpace hf hc p r
    refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (univ_mem' fun _ ↦ mem_univ _)
      fun y _ hy ↦ ?_
    let ê : ℝ × (EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂)) → _ := fun q ↦
      if hq : q ∈ S then (e ⟨q, hq⟩).val else Ψ w₀
    have hê : Tendsto ê (𝓝[{q | 0 < q.1}] 0) (𝓝 (Ψ w₀)) := by
      have hcont : ContinuousOn ê S := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : S.domRestrict ê = fun q : S ↦ (e q).val := funext fun q ↦ dite_eq_left q.property
        rw [this]
        exact continuous_subtypeVal.comp e.continuous
      have hê0 : ê 0 = Ψ w₀ := (dite_eq_left h0S).trans hΨw₀.symm
      rw [← hê0]
      exact (hcont 0 h0S).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (hSev.mono fun _ h ↦ h.1)))
    have hev' : ∀ᶠ q in 𝓝[{q | 0 < q.1}] 0, Ψ (Λ q) = ê q ∧ (Θ (Λ q)).1 ∈ U ∧
        (Θ (Λ q)).2 ∈ V := hSev.mono fun q hq ↦ by
      rw [hΛ hq, show ê q = (e ⟨q, hq.1⟩).val from dite_eq_left hq.1]
      exact hR ⟨q, hq.1⟩ hq.2
    have hc₁ := hy.continuousAt_comp (continuous_fst.comp hΘ).continuousAt
    have hc₂ := hy.continuousAt_comp (continuous_snd.comp hΘ).continuousAt
    have hU' : (Θ y).1 ∈ U := hUc.closure_subset
      (ClusterPt.mem_closure_of_mem hc₁ U (mem_map.2 (hev'.mono fun _ h ↦ h.2.1)))
    have hV' : (Θ y).2 ∈ V := hVc.closure_subset
      (ClusterPt.mem_closure_of_mem hc₂ V (mem_map.2 (hev'.mono fun _ h ↦ h.2.2)))
    have h₁ : (Θ y).1 = y₁ := by
      have hc := hc₁.continuousAt_comp (continuousAt_splitQuadraticFlow_splitEntryTime φ hε
        (hUP hU').1.1 (norm_pos_iff.1 (hUP hU').1.2.1))
      have ht : Tendsto (fun q ↦ En (Θ (Λ q)).1) (𝓝[{q | 0 < q.1}] 0) (𝓝 (Ψ w₀).1) :=
        ((continuous_fst.tendsto _).comp hê).congr'
          (hev'.mono fun _ h ↦ (congrArg Prod.fst h.1).symm)
      have heq : En (Θ y).1 = En (Θ w₀).1 := eq_of_nhds_neBot (ClusterPt.mono hc ht)
      rw [hΘw₀] at heq
      exact φ.eq_of_splitQuadraticFlow_eq (hUP hU').1.1 hy₁φ (hΘf y).1 heq
    have h₂ : (Θ y).2 = y₂ := by
      have hc := hc₂.continuousAt_comp (continuousAt_splitQuadraticFlow_splitExitTime φ hε
        (hVP hV').1.1 (norm_pos_iff.1 (hVP hV').1.2.1))
      have ht : Tendsto (fun q ↦ Ex (Θ (Λ q)).2) (𝓝[{q | 0 < q.1}] 0) (𝓝 (Ψ w₀).2) :=
        ((continuous_snd.tendsto _).comp hê).congr'
          (hev'.mono fun _ h ↦ (congrArg Prod.snd h.1).symm)
      have heq : Ex (Θ y).2 = Ex (Θ w₀).2 := eq_of_nhds_neBot (ClusterPt.mono hc ht)
      rw [hΘw₀] at heq
      exact φ.eq_of_splitQuadraticFlow_eq (hVP hV').1.1 hy₂φ (hΘf y).2 heq
    exact (eq_of_morseLevelPoint_eq hf hc hdense hfy₁ hfy₂ (hw₁.trans h₁.symm) (hw₂.trans h₂.symm)
      (Or.inr ⟨by rw [hw₁]; exact hy₁, by rw [hw₂]; exact hy₂⟩)).symm
  · -- On `O₁`, the gluing coordinate vanishes exactly on the broken trajectories.
    obtain ⟨⟨hP₁, -⟩, -⟩ := hO₁P hw
    rw [hΞ (hΨK hw), he₁, div_eq_zero_iff, or_iff_left hε.ne']
    simp only [Ψ, En]
    rw [norm_snd_splitQuadraticFlow, mul_eq_zero, or_iff_right (Real.exp_pos _).ne', norm_eq_zero,
      ← hP₁.2.2.2.2]
    rcases hcls w hw.1 with ⟨hwb, hm⟩ | ⟨hwb, hm, -⟩
    · exact iff_of_false hwb fun h' ↦
        (Flow.disjoint_stableSet (fun h'' : (x : M) = r ↦ hxr' h'')).ne_of_mem h' hm.2 rfl
    · exact iff_of_true hwb hm.2

/-! ### The chart and the collar at a once-broken trajectory -/

include hf hc hdense in
/-- **The trajectory space is a manifold with boundary along its once-broken trajectories.** Let
`X` satisfy the Morse–Smale condition, and record the broken trajectories on countably many levels
that avoid the critical values and are dense between them. Let `a ⋆ b` be a trajectory of
`L(p, r)` broken exactly at `x`, into unbroken trajectories `a` from `p` to `x` and `b` from `x` to
`r`, where `ind p = ind x + m₁ + 1` and `ind x = ind r + m₂ + 1`. Then an open neighbourhood of
`a ⋆ b` in `L(p, r)` is homeomorphic to a half-ball `[0, δ) × B(0, δ)` of `ℝ × ℝ^m₁ × ℝ^m₂`, by a
homeomorphism carrying the broken trajectories of the neighbourhood onto the face
`{0} × B(0, δ)`. The first coordinate is the gluing parameter at `x`, and the ball parametrizes
the nearby trajectories from `p` to `x` and from `x` to `r`. -/
theorem exists_homeomorph_Ico_prod_ball_morseBrokenTrajectorySpace (h : hX.IsMorseSmale)
    [Countable ι] {m₁ m₂ : ℕ}
    (hpx : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f x + m₁ + 1)
    (hxr : manifoldMorseIndex 𝓘(ℝ, E) f x = manifoldMorseIndex 𝓘(ℝ, E) f r + m₂ + 1)
    {a : hX.morseBrokenTrajectorySpace c p x} {b : hX.morseBrokenTrajectorySpace c x r}
    (ha : a ∉ hX.morseBrokenTrajectorySpaceBoundary c p x)
    (hb : b ∉ hX.morseBrokenTrajectorySpaceBoundary c x r) :
    ∃ (O : Set (hX.morseBrokenTrajectorySpace c p r)) (δ : ℝ)
      (χ : O ≃ₜ (Ico 0 δ ×ˢ ball (0 : EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂)) δ :
        Set (ℝ × (EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂))))),
      IsOpen O ∧ hX.morseBrokenTrajectorySpaceComp hc p x r (a, b) ∈ O ∧ 0 < δ ∧
      ∀ w : O, (w : hX.morseBrokenTrajectorySpace c p r) ∈
        hX.morseBrokenTrajectorySpaceBoundary c p r ↔
          (χ w : ℝ × (EuclideanSpace ℝ (Fin m₁) × EuclideanSpace ℝ (Fin m₂))).1 = 0 := by
  obtain ⟨Ξ, O₁, Λ, hO₁, hw₀, hcont, hinj, hnonneg, hzero, hΛ, hΞΛ, hbdry⟩ :=
    exists_reading hf hc hdense h hpx hxr ha hb
  have := h.compactSpace_morseBrokenTrajectorySpace hf hc p r
  obtain ⟨O, δ, χ, hO, hwO, hOO₁, hδ, hχ⟩ :=
    exists_homeomorph_Ico_prod_ball_of_injOn hO₁ hw₀ hcont hinj hnonneg hzero hΛ hΞΛ
  exact ⟨O, δ, χ, hO, hwO, hδ, fun w ↦ (hχ w).symm ▸ hbdry w (hOO₁ w.property)⟩

include hf hc hdense in
/-- **Local collars of the trajectory space at its once-broken trajectories.** Let `X` satisfy
the Morse–Smale condition, and record the broken trajectories on countably many levels that avoid
the critical values and are dense between them. Every trajectory of `∂L(p, r)` broken exactly once
has an open neighbourhood `U` in `∂L(p, r)` with a collar `U × [0, 1) → L(p, r)`, in the sense of
`TauCeti.IsCollar`, whose points of positive depth are unbroken trajectories. This is the
condition of M. Brown's local collars (`TauCeti.IsLocallyCollared`) at the once-broken
trajectories. -/
theorem exists_isCollar_of_mem_morseBrokenTrajectorySpaceFaceInterior (h : hX.IsMorseSmale)
    [Countable ι] {p r : criticalPoints 𝓘(ℝ, E) f}
    {w : hX.morseBrokenTrajectorySpaceBoundary c p r}
    (hw : w ∈ hX.morseBrokenTrajectorySpaceFaceInterior hc p r) :
    ∃ U : Set (hX.morseBrokenTrajectorySpaceBoundary c p r), IsOpen U ∧ w ∈ U ∧
      ∃ col : U × Ico (0 : ℝ) 1 → hX.morseBrokenTrajectorySpace c p r,
        IsCollar (Subtype.val ∘ ((↑) : U → hX.morseBrokenTrajectorySpaceBoundary c p r)) col ∧
          ∀ q, col q ∈ range (Subtype.val : hX.morseBrokenTrajectorySpaceBoundary c p r →
            hX.morseBrokenTrajectorySpace c p r) → (q.2 : ℝ) = 0 := by
  obtain ⟨x, a, b, ha, hb, hab⟩ := (hX.mem_morseBrokenTrajectorySpaceFaceInterior hc).1 hw
  have hpx := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf a.property
  have hxr := h.manifoldMorseIndex_lt_of_mem_morseBrokenTrajectorySpace hf b.property
  obtain ⟨O, δ, χ, hO, hwO, hδ, hχ⟩ := exists_homeomorph_Ico_prod_ball_morseBrokenTrajectorySpace
    hf hc hdense h (m₁ := manifoldMorseIndex 𝓘(ℝ, E) f p - manifoldMorseIndex 𝓘(ℝ, E) f x - 1)
    (m₂ := manifoldMorseIndex 𝓘(ℝ, E) f x - manifoldMorseIndex 𝓘(ℝ, E) f r - 1) (by omega)
    (by omega) ha hb
  obtain ⟨col, hcol, hpos⟩ := exists_isCollar_of_homeomorph_Ico_prod_ball hO hδ χ hχ
  exact ⟨_, hO.preimage continuous_subtypeVal,
    show (w : hX.morseBrokenTrajectorySpace c p r) ∈ O from hab ▸ hwO, col, hcol, hpos⟩

end Reading

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
