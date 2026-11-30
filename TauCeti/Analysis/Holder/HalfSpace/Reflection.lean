/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace
public import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder derivatives of the two-term reflection across a hyperplane

The two-term higher-order reflection of Hestenes,
`TauCeti.HalfSpaceExtension.halfSpaceReflection 2 f`, extends a `C¹` function `f` from the closed
upper half-space of `ℝ × E` to a `C¹` function on `ℝ × E`. This file proves that it also keeps a
Hölder bound on the derivative.

* `TauCeti.HalfSpaceExtension.exists_holderOnWith_fderiv_halfSpaceReflection_two`: below the
  hyperplane the derivative of the reflection is `∑ⱼ cⱼ Df(Tⱼ y) ∘ Tⱼ`, where the `Tⱼ` are time
  dilations by negative factors of size at most one, so a `β`-Hölder derivative of `f` near a point
  of the hyperplane gives a `β`-Hölder derivative of the extension there. The bounds on the two
  sides glue across the hyperplane by `HolderOnWith.of_inter_le_of_inter_ge`.
* `TauCeti.HalfSpaceExtension.exists_local_contDiff_holderOnWith_extension_halfSpace`: cutting `f`
  off near a boundary point, a function that is `C¹` near that point of the half-space with
  `β`-Hölder derivative agrees there with a `C¹` function on `ℝ × E` with `β`-Hölder derivative
  near the point. This is the `C^{1,β}` counterpart of
  `TauCeti.HalfSpaceExtension.exists_local_contDiff_extension_halfSpace`, and the local step of the
  extension of `C^{1,β}` functions across a boundary.

## References

* M. R. Hestenes, *Extension of the range of a differentiable function*, Duke Math. J. 8 (1941),
  183–192.
-/

public section

noncomputable section

open Set

open scoped NNReal

namespace TauCeti.HalfSpaceExtension

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The time dilations of the two-term reflection have operator norm at most one. -/
private theorem norm_timeScale_higherReflectionNode_le (j : Fin 2) :
    ‖(timeScale (higherReflectionNode j) : (ℝ × E) →L[ℝ] ℝ × E)‖ ≤ 1 := by
  refine (norm_timeScale_le _).trans (max_le ?_ le_rfl)
  rw [higherReflectionNode_eq, abs_neg, abs_inv, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by simp)

/-- The moment identities of the two-term reflection for a linear map: weighting the compositions
of `A` with the two time dilations by the reflection coefficients returns `A`. This is the case
of one-multilinear maps of `sum_higherReflectionCoeff_smul_compContinuousLinearMap_timeScale`. -/
private theorem sum_higherReflectionCoeff_smul_comp_timeScale (A : (ℝ × E) →L[ℝ] F) :
    ∑ j : Fin 2, higherReflectionCoeff 2 j • A.comp (timeScale (higherReflectionNode j)) = A := by
  have h := sum_higherReflectionCoeff_smul_compContinuousLinearMap_timeScale (K := 2)
    ((continuousMultilinearCurryFin1 ℝ (ℝ × E) F).symm A) (by norm_num)
  refine ContinuousLinearMap.ext fun v => ?_
  simpa using congrArg (fun B : (ℝ × E) [×1]→L[ℝ] F => B fun _ => v) h

/-- In the closed upper half-space the derivative of the two-term reflection of `f` is the
derivative of `f` within the half-space. -/
private theorem fderiv_halfSpaceReflection_two_of_nonneg {f : ℝ × E → F}
    (hf : ContDiffOn ℝ 1 f (upperHalfSpace E)) {y : ℝ × E} (hy : 0 ≤ y.1)
    {f' : (ℝ × E) →L[ℝ] F} (hfy : HasFDerivWithinAt f f' (upperHalfSpace E) y) :
    fderiv ℝ (halfSpaceReflection 2 f) y = f' :=
  (uniqueDiffOn_upperHalfSpace y (mem_upperHalfSpace.2 hy)).eq
    (((contDiff_halfSpaceReflection (by norm_num) f hf).differentiable one_ne_zero
      y).hasFDerivAt.hasFDerivWithinAt)
    (hfy.congr (fun _ hz => halfSpaceReflection_eqOn_upperHalfSpace 2 f hz)
      (halfSpaceReflection_eqOn_upperHalfSpace 2 f (mem_upperHalfSpace.2 hy)))

/-- In the closed lower half-space the derivative of the two-term reflection of `f` is
`∑ⱼ cⱼ Df(Tⱼ y) ∘ Tⱼ`, with `Tⱼ` the time dilations and `cⱼ` the reflection coefficients. -/
private theorem fderiv_halfSpaceReflection_two_of_nonpos {f : ℝ × E → F}
    (hf : ContDiffOn ℝ 1 f (upperHalfSpace E)) {f' : ℝ × E → (ℝ × E) →L[ℝ] F} {y : ℝ × E}
    (hy : y.1 ≤ 0) (hfy : ∀ j : Fin 2, HasFDerivWithinAt f
      (f' (timeScale (higherReflectionNode j) y)) (upperHalfSpace E)
      (timeScale (higherReflectionNode j) y)) :
    fderiv ℝ (halfSpaceReflection 2 f) y = ∑ j : Fin 2, higherReflectionCoeff 2 j •
      (f' (timeScale (higherReflectionNode j) y)).comp (timeScale (higherReflectionNode j)) := by
  rcases hy.lt_or_eq with hy0 | hy0
  · -- Below the hyperplane the reflection is `∑ⱼ cⱼ f ∘ Tⱼ` near `y`, and `Tⱼ y` lies above it.
    have hd : HasFDerivAt (fun z => ∑ j : Fin 2, higherReflectionCoeff 2 j •
        f (timeScale (higherReflectionNode j) z)) (∑ j : Fin 2, higherReflectionCoeff 2 j •
          (f' (timeScale (higherReflectionNode j) y)).comp (timeScale (higherReflectionNode j)))
        y := by
      refine HasFDerivAt.fun_sum fun j _ =>
        (HasFDerivAt.comp y ((hfy j).hasFDerivAt (Filter.mem_of_superset
          (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_fst |>.mem_nhds ?_)
          fun z hz => mem_upperHalfSpace.2 (le_of_lt hz)))
          (ContinuousLinearMap.hasFDerivAt _)).const_smul _
      simpa using mul_pos_of_neg_of_neg (higherReflectionNode_neg j) hy0
    refine (hd.congr_of_eventuallyEq ?_).fderiv
    filter_upwards [isOpen_lt continuous_fst (continuous_const (y := (0 : ℝ))) |>.mem_nhds hy0]
      with z hz
    exact halfSpaceReflection_of_neg 2 f hz
  · -- On the hyperplane the dilations fix `y`, and the moment identities apply.
    have hTy (j : Fin 2) : timeScale (higherReflectionNode j) y = y := by ext <;> simp [hy0]
    simp only [hTy] at hfy ⊢
    rw [sum_higherReflectionCoeff_smul_comp_timeScale]
    exact fderiv_halfSpaceReflection_two_of_nonneg hf hy0.ge (hfy 0)

/-- The time dilations of the two-term reflection map the part of a ball `B(p, r)` centred on the
hyperplane in the closed lower half-space into its part in the closed upper half-space. -/
private theorem timeScale_higherReflectionNode_mem_inter_ball {p y : ℝ × E} (hp : p.1 = 0)
    {r : ℝ} (j : Fin 2) (hy : y ∈ Metric.ball p r) (hy0 : y.1 ≤ 0) :
    timeScale (higherReflectionNode j) y ∈ upperHalfSpace E ∩ Metric.ball p r := by
  refine ⟨timeScale_higherReflectionNode_mem_upperHalfSpace j hy0, ?_⟩
  have hTp : timeScale (higherReflectionNode j) p = p := by ext <;> simp [hp]
  rw [Metric.mem_ball, dist_eq_norm, ← hTp, ← map_sub]
  exact ((timeScale (E := E) (higherReflectionNode j)).le_opNorm _).trans_lt (by
    nlinarith [norm_timeScale_higherReflectionNode_le (E := E) j, norm_nonneg (y - p),
      Metric.mem_ball.1 hy, dist_eq_norm y p])

/-- **The derivative of the two-term reflection is Hölder near the hyperplane.** Let `f` be `C¹`
on the closed upper half-space `{0 ≤ t}` of `ℝ × E`, let `p` lie on the hyperplane `t = 0`, and
suppose that on the part of the ball `B(p, r)` in the closed upper half-space `f` has derivative
`f' y` within the half-space, with `f'` `β`-Hölder there. Then the derivative of the two-term
reflection `halfSpaceReflection 2 f`, a `C¹` function on all of `ℝ × E`, is `β`-Hölder on the whole
ball `B(p, r)`. -/
theorem exists_holderOnWith_fderiv_halfSpaceReflection_two {f : ℝ × E → F}
    (hf : ContDiffOn ℝ 1 f (upperHalfSpace E)) {f' : ℝ × E → (ℝ × E) →L[ℝ] F} {p : ℝ × E}
    (hp : p.1 = 0) {r : ℝ} {C β : ℝ≥0}
    (hf' : ∀ y ∈ upperHalfSpace E ∩ Metric.ball p r,
      HasFDerivWithinAt f (f' y) (upperHalfSpace E) y)
    (hH : HolderOnWith C β f' (upperHalfSpace E ∩ Metric.ball p r)) :
    ∃ K, HolderOnWith K β (fderiv ℝ (halfSpaceReflection 2 f)) (Metric.ball p r) := by
  set T : Fin 2 → (ℝ × E) →L[ℝ] ℝ × E := fun j => timeScale (higherReflectionNode j)
  have hT := fun j {y} => timeScale_higherReflectionNode_mem_inter_ball (E := E) (y := y) hp
    (r := r) j
  -- On the lower half of the ball, the derivative is a sum of terms `cⱼ f'(Tⱼ y) ∘ Tⱼ`, each
  -- Hölder there since `Tⱼ` is `1`-Lipschitz.
  set L : Fin 2 → ((ℝ × E) →L[ℝ] F) →L[ℝ] (ℝ × E) →L[ℝ] F := fun j =>
    higherReflectionCoeff 2 j • (ContinuousLinearMap.compL ℝ (ℝ × E) (ℝ × E) F).flip (T j)
  have hterm (j : Fin 2) : HolderOnWith (‖L j‖₊ * (C * 1 ^ (β : ℝ))) β
      (fun y => higherReflectionCoeff 2 j • (f' (T j y)).comp (T j))
      (Metric.ball p r ∩ {y | y.1 ≤ 0}) := by
    have hlip : LipschitzOnWith 1 (T j) (Metric.ball p r ∩ {y | y.1 ≤ 0}) :=
      ((T j).lipschitzWith.weaken
        (by exact_mod_cast norm_timeScale_higherReflectionNode_le j)).lipschitzOnWith
    exact (L j).lipschitzWith.comp_holderOnWith
      (hH.comp_lipschitzOnWith hlip fun y hy => hT j hy.1 hy.2)
  have hup : HolderOnWith C β (fderiv ℝ (halfSpaceReflection 2 f))
      (upperHalfSpace E ∩ Metric.ball p r) := hH.congr fun y hy =>
    (fderiv_halfSpaceReflection_two_of_nonneg hf (mem_upperHalfSpace.1 hy.1) (hf' y hy)).symm
  refine ⟨_, HolderOnWith.of_inter_le_of_inter_ge (convex_ball p r) continuous_fst
    ((HolderOnWith.sum (s := Finset.univ) fun j _ => hterm j).congr fun y hy => ?_)
    (hup.mono fun y hy => ⟨mem_upperHalfSpace.2 hy.2, hy.1⟩)⟩
  exact (fderiv_halfSpaceReflection_two_of_nonpos hf hy.2 fun j =>
    hf' _ (hT j hy.1 hy.2)).symm

/-- **Local `C^{1,β}` extension across a hyperplane.** Let `f` be `C¹` on the part of an open set
`W` in the closed upper half-space of `ℝ × E`, with derivative `f' y` within the half-space, and let
`p ∈ W` lie on the hyperplane `t = 0`. If `f'` is `β`-Hölder on the part of a ball `B(p, r)` in the
half-space, then near `p` the function `f` agrees on the half-space with a function `g` that is
`C¹` on all of `ℝ × E` and whose derivative is `β`-Hölder on a ball around `p`. -/
theorem exists_local_contDiff_holderOnWith_extension_halfSpace [HasContDiffBump (ℝ × E)]
    {f : ℝ × E → F} {W : Set (ℝ × E)} (hW : IsOpen W) (hf : ContDiffOn ℝ 1 f (upperHalfSpace E ∩ W))
    {f' : ℝ × E → (ℝ × E) →L[ℝ] F}
    (hf' : ∀ y ∈ upperHalfSpace E ∩ W, HasFDerivWithinAt f (f' y) (upperHalfSpace E) y)
    {p : ℝ × E} (hp : p.1 = 0) (hpW : p ∈ W) {r : ℝ} (hr : 0 < r) {C β : ℝ≥0}
    (hH : HolderOnWith C β f' (upperHalfSpace E ∩ Metric.ball p r)) :
    ∃ δ > 0, ∃ g : ℝ × E → F, ContDiff ℝ 1 g ∧
      (∃ K, HolderOnWith K β (fderiv ℝ g) (Metric.ball p δ)) ∧
      EqOn g f (upperHalfSpace E ∩ Metric.ball p δ) := by
  obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hpW)
  -- Cut `f` off near `p` with a bump equal to one on `B(p, ε)`, `ε = min (δ / 4) r`.
  let b : ContDiffBump p :=
    { rIn := min (δ / 4) r
      rOut := δ / 2
      rIn_pos := lt_min (by positivity) hr
      rIn_lt_rOut := (min_le_left _ _).trans_lt (by linarith) }
  have hbW : tsupport b ⊆ W := by
    rw [b.tsupport_eq]
    exact fun z hz => hδW (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by dsimp [b]; linarith))
  set ε := min (δ / 4) r
  have hε : 0 < ε := b.rIn_pos
  have hb1 : ∀ y ∈ Metric.ball p ε, b y = 1 := fun y hy =>
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  set H : ℝ × E → F := fun y => b y • f y
  have hHc : ContDiffOn ℝ 1 H (upperHalfSpace E) := by
    intro y hy
    by_cases hyb : y ∈ tsupport b
    · exact b.contDiffAt.contDiffWithinAt.smul
        ((contDiffWithinAt_inter (hW.mem_nhds (hbW hyb))).mp (hf y ⟨hy, hbW hyb⟩))
    · refine ((contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hyb] with z hz
      simp only [H, hz, Pi.zero_apply, zero_smul]
  have hHf : EqOn H f (Metric.ball p ε) := fun y hy => by simp only [H, hb1 y hy, one_smul]
  have hεδ : Metric.ball p ε ⊆ W :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith))).trans hδW
  -- Near `p`, `H = f`, so it has the derivative `f'` there, and the two-term reflection applies.
  obtain ⟨K, hK⟩ := exists_holderOnWith_fderiv_halfSpaceReflection_two hHc hp
    (fun y hy => (hf' y ⟨hy.1, hεδ hy.2⟩).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds (Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds hy.2) hHf)) (hHf hy.2))
    (hH.mono (inter_subset_inter_right _ (Metric.ball_subset_ball (min_le_right _ _))))
  exact ⟨ε, hε, halfSpaceReflection 2 H, contDiff_halfSpaceReflection (by norm_num) H hHc, ⟨K, hK⟩,
    fun y hy => (halfSpaceReflection_eqOn_upperHalfSpace 2 H hy.1).trans (hHf hy.2)⟩

end TauCeti.HalfSpaceExtension
