/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Hofer
public import TauCeti.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Hofer's lemma on a ball and rescaling where derivatives blow up

Hofer's lemma (`hofer` in Mathlib) moves a point `x` of a complete metric space, by at most `2 ε`,
to a point `x'` at which a continuous nonnegative function `ϕ` controls itself on a whole ball:
`ϕ ≤ 2 ϕ(x')` on the ball of radius `ε' ≤ ε` about `x'`, while `ε ϕ(x) ≤ ε' ϕ(x')`. It is the
device that turns blow-up of the derivatives of a sequence of maps into a rescaled sequence with
uniformly bounded derivatives, the first step in extracting bubbles in Gromov compactness.

The maps arising there are only defined, or only `C¹`, near the point of blow-up, so this file
first localizes the lemma: `ϕ` only needs to be continuous and nonnegative on the closed ball of
radius `3 ε` about `x`, which contains every point the lemma looks at
(`TauCeti.hofer_of_continuousOn_closedBall`).

Applied along a sequence of functions `ϕ i`, continuous and nonnegative on a closed ball about
`x₀`, with `ϕ i (x i) → ∞` at points `x i → x₀`, it gives centres `c i → x₀` and radii `ρ i → 0`
with `ρ i * ϕ i (c i) → ∞` and `ϕ i ≤ 2 ϕ i (c i)` on the ball of radius `ρ i` about `c i`
(`TauCeti.exists_tendsto_hofer`).

Bubbling at the boundary of a domain needs the same lemma for functions that are only defined, or
only continuous, on a complete subset `S`, such as the norms of the derivatives within the closed
upper half-plane of maps that are only `C¹` up to its boundary. Hofer's lemma applies on `S`
itself, and gives centres `c i ∈ S → x₀` and scales `ε i → 0` with `ε i * ϕ i (c i) = 1` and
`ε i * ϕ i ≤ 2` at the points of `S` within `ε i * R i` of `c i`, where `R i → ∞` and
`ε i * R i → 0` (`TauCeti.exists_tendsto_mul_rescale_le_of_isComplete`).

For the derivatives `ϕ i = ‖du i‖` of maps `u i` from a complete real normed space to a real
normed space, rescaling by `ε i = 1 / ‖du i (c i)‖` gives maps `v i (w) = u i (c i + ε i w)` whose
derivatives have norm one at the origin and norm at most two on balls of radii `R i → ∞`, while the
rescaled balls `c i + ε i • closedBall 0 (R i)` shrink to the point of blow-up
(`TauCeti.exists_tendsto_norm_fderiv_rescale_le`). This is the normalization of
McDuff–Salamon, Section 4.2. Extracting a convergent subsequence of the rescaled maps needs
elliptic estimates for the equation they solve and is not part of this file.

The same rescaling applies to any function `e i` that scales by `ε ^ 2` under `w ↦ c + ε • w`,
such as the energy density of a map into a manifold, which needs no norm on the target. Applying
this normalization to `√(e i)` gives centres and scales for which `ε i ^ 2 * e i (c i) = 1` and
`ε i ^ 2 * e i ≤ 4` on the rescaled balls of radii `R i → ∞`
(`TauCeti.exists_tendsto_sq_mul_rescale_le`).

## Main results

* `TauCeti.hofer_of_continuousOn_closedBall`: Hofer's lemma for a function continuous on a closed
  ball.
* `TauCeti.exists_tendsto_hofer`: Hofer's lemma along a sequence of functions blowing up at a
  point.
* `TauCeti.exists_tendsto_mul_rescale_le_of_isComplete`: Hofer's rescaling for functions blowing
  up at a point of a complete set, with centres in the set.
* `TauCeti.exists_tendsto_norm_fderiv_rescale_le`: rescaling maps whose derivatives blow up at a
  point to maps with derivatives of norm one at the origin and at most two on growing balls.
* `TauCeti.exists_tendsto_sq_mul_rescale_le`: the same normalization for a function blowing up at
  a point, read as a density scaling by `ε ^ 2`.

## References

* H. Hofer and C. Viterbo, *The Weinstein conjecture in the presence of holomorphic spheres*,
  Comm. Pure Appl. Math. 45 (1992), 583–622.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.2 (rescaling at a point where the derivatives
  blow up) and Section 4.6 (Hofer's lemma).
-/

public section

open Filter Metric Set Topology

namespace TauCeti

section Hofer

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- **Hofer's lemma on a closed ball.** Let `ϕ` be continuous and nonnegative on the closed ball
of radius `3 ε` about `x`. Then there are `0 < ε' ≤ ε` and a point `x'` within `2 ε` of `x` with
`ε ϕ(x) ≤ ε' ϕ(x')` and `ϕ ≤ 2 ϕ(x')` on the closed ball of radius `ε'` about `x'`. -/
theorem hofer_of_continuousOn_closedBall (x : X) {ε : ℝ} (hε : 0 < ε) {ϕ : X → ℝ}
    (hϕ : ContinuousOn ϕ (closedBall x (3 * ε))) (hϕ₀ : ∀ y ∈ closedBall x (3 * ε), 0 ≤ ϕ y) :
    ∃ ε' > 0, ∃ x' : X, ε' ≤ ε ∧ dist x' x ≤ 2 * ε ∧ ε * ϕ x ≤ ε' * ϕ x' ∧
      ∀ y, dist x' y ≤ ε' → ϕ y ≤ 2 * ϕ x' := by
  set S := closedBall x (3 * ε)
  have : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  -- Apply Hofer's lemma in the complete metric space `S`, on which `ϕ` is continuous.
  obtain ⟨ε', hε', x', hε'ε, hx'x, hϕx, hball⟩ := hofer (X := S)
    ⟨x, mem_closedBall_self (by positivity)⟩ ε hε hϕ.domRestrict fun y ↦ hϕ₀ y y.property
  rw [Subtype.dist_eq] at hx'x
  refine ⟨ε', hε', x', hε'ε, hx'x, by simpa using hϕx, fun y hy ↦ ?_⟩
  -- Every point within `ε'` of `x'` lies in `S`, so the conclusion of the lemma applies to it.
  have hyS : y ∈ S := mem_closedBall.2 <| by
    have := dist_triangle y x' x
    rw [dist_comm] at hy
    linarith
  exact hball ⟨y, hyS⟩ (by rwa [Subtype.dist_eq])

variable {ι : Type*} {l : Filter ι}

/-- **Hofer's lemma along a sequence blowing up at a point.** Let the functions `ϕ i` be continuous
and nonnegative on a closed ball about `x₀`, and let `ϕ i (x i) → ∞` along points `x i → x₀`.
Then there are centres `c i → x₀` and radii `ρ i > 0` with `ρ i → 0` and `ρ i * ϕ i (c i) → ∞`,
such that eventually `ϕ i (x i) ≤ ϕ i (c i)` and `ϕ i ≤ 2 ϕ i (c i)` on the closed ball of radius
`ρ i` about `c i`. -/
theorem exists_tendsto_hofer {ϕ : ι → X → ℝ} {x : ι → X} {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hϕ : ∀ i, ContinuousOn (ϕ i) (closedBall x₀ r)) (hϕ₀ : ∀ i, ∀ y ∈ closedBall x₀ r, 0 ≤ ϕ i y)
    (hx : Tendsto x l (𝓝 x₀)) (hϕx : Tendsto (fun i ↦ ϕ i (x i)) l atTop) :
    ∃ (c : ι → X) (ρ : ι → ℝ), (∀ i, 0 < ρ i) ∧ Tendsto c l (𝓝 x₀) ∧ Tendsto ρ l (𝓝 0) ∧
      Tendsto (fun i ↦ ρ i * ϕ i (c i)) l atTop ∧
      ∀ᶠ i in l, ϕ i (x i) ≤ ϕ i (c i) ∧ ∀ y, dist (c i) y ≤ ρ i → ϕ i y ≤ 2 * ϕ i (c i) := by
  -- Apply Hofer's lemma at `x i` with the radius `ε i = ϕ i (x i) ^ (-1/2)`, so that `ε i → 0`
  -- while `ε i * ϕ i (x i) = √(ϕ i (x i)) → ∞`.
  set ε : ι → ℝ := fun i ↦ (√(max 1 (ϕ i (x i))))⁻¹
  have hε (i : ι) : 0 < ε i := inv_pos.2 <| Real.sqrt_pos.2 <| lt_max_of_lt_left one_pos
  have hmax : Tendsto (fun i ↦ max 1 (ϕ i (x i))) l atTop :=
    tendsto_atTop_mono (fun i ↦ le_max_right _ _) hϕx
  have hε0 : Tendsto ε l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hmax)
  have hεϕ : Tendsto (fun i ↦ ε i * ϕ i (x i)) l atTop := by
    refine (Real.tendsto_sqrt_atTop.comp hϕx).congr' ?_
    filter_upwards [hϕx.eventually_ge_atTop 1] with i hi
    simp only [ε, Function.comp_apply, max_eq_right hi, ← div_eq_inv_mul, Real.div_sqrt]
  have hdx : Tendsto (fun i ↦ dist (x i) x₀) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hx
  -- Eventually the ball of radius `3 ε i` about `x i`, where Hofer's lemma looks, lies in the
  -- ball where the functions are continuous.
  have hP : ∀ᶠ i in l, dist (x i) x₀ + 3 * ε i ≤ r := by
    have h := hdx.add (hε0.const_mul 3)
    rw [mul_zero, add_zero] at h
    exact (h.eventually (gt_mem_nhds hr)).mono fun i hi ↦ hi.le
  have hsub (i : ι) (hi : dist (x i) x₀ + 3 * ε i ≤ r) :
      closedBall (x i) (3 * ε i) ⊆ closedBall x₀ r :=
    closedBall_subset_closedBall' (by linarith)
  have key (i : ι) : ∃ c ρ, 0 < ρ ∧ ρ ≤ ε i ∧ dist c (x i) ≤ 2 * ε i ∧
      (dist (x i) x₀ + 3 * ε i ≤ r →
        ε i * ϕ i (x i) ≤ ρ * ϕ i c ∧ ∀ y, dist c y ≤ ρ → ϕ i y ≤ 2 * ϕ i c) := by
    by_cases hi : dist (x i) x₀ + 3 * ε i ≤ r
    · obtain ⟨ρ, hρ, c, hρε, hcx, hϕc, hball⟩ := hofer_of_continuousOn_closedBall (x i) (hε i)
        ((hϕ i).mono (hsub i hi)) fun y hy ↦ hϕ₀ i y (hsub i hi hy)
      exact ⟨c, ρ, hρ, hρε, hcx, fun _ ↦ ⟨hϕc, hball⟩⟩
    · exact ⟨x i, ε i, hε i, le_rfl, by simpa using (hε i).le, fun h ↦ absurd h hi⟩
  choose c ρ hρ hρε hcx hc using key
  have hcx₀ (i : ι) : dist (c i) x₀ ≤ 2 * ε i + dist (x i) x₀ := by
    linarith [dist_triangle (c i) (x i) x₀, hcx i]
  refine ⟨c, ρ, hρ, ?_, squeeze_zero (fun i ↦ (hρ i).le) hρε hε0, ?_, ?_⟩
  · refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) hcx₀ ?_)
    simpa using (hε0.const_mul 2).add hdx
  · exact tendsto_atTop_mono' l (hP.mono fun i hi ↦ (hc i hi).1) hεϕ
  · filter_upwards [hP] with i hi
    refine ⟨?_, (hc i hi).2⟩
    -- From `ε ϕ(x) ≤ ρ ϕ(c) ≤ ε ϕ(c)`, using that `c` stays in the ball where `ϕ ≥ 0`.
    have hc₀ : 0 ≤ ϕ i (c i) := hϕ₀ i _ <| hsub i hi <| mem_closedBall.2 <| by
      linarith [hcx i, hε i]
    exact le_of_mul_le_mul_left ((hc i hi).1.trans
      (mul_le_mul_of_nonneg_right (hρε i) hc₀)) (hε i)

end Hofer

section CompleteSet

variable {X : Type*} [MetricSpace X] {ι : Type*} {l : Filter ι}

/-- **Rescaling within a complete set where a function blows up.** Let `S` be a complete subset of
a metric space, let the functions `ϕ i` be continuous and nonnegative on `S ∩ closedBall x₀ r` for
some `r > 0`, and let `ϕ i (x i) → ∞` along points `x i ∈ S` tending to `x₀ ∈ S`. Then there are
centres `c i ∈ S` with `c i → x₀`, scales `ε i > 0` with `ε i → 0` and radii `R i → ∞` with
`ε i * R i → 0`, such that eventually `ε i * ϕ i (c i) = 1` and `ε i * ϕ i y ≤ 2` at every `y ∈ S`
within `ε i * R i` of `c i`.

For instance, `S` may be a closed subset of a complete space, such as the closed upper half-plane,
where the norms of the derivatives within `S` of maps that are only `C¹` up to its boundary are
continuous. -/
theorem exists_tendsto_mul_rescale_le_of_isComplete {S : Set X} (hS : IsComplete S)
    {ϕ : ι → X → ℝ} {x : ι → X} {x₀ : X} {r : ℝ} (hr : 0 < r) (hx₀ : x₀ ∈ S)
    (hϕ : ∀ i, ContinuousOn (ϕ i) (S ∩ closedBall x₀ r))
    (hϕ₀ : ∀ i, ∀ y ∈ S ∩ closedBall x₀ r, 0 ≤ ϕ i y) (hxS : ∀ i, x i ∈ S)
    (hx : Tendsto x l (𝓝 x₀)) (hϕx : Tendsto (fun i ↦ ϕ i (x i)) l atTop) :
    ∃ (c : ι → X) (ε R : ι → ℝ), (∀ i, c i ∈ S) ∧ (∀ i, 0 < ε i) ∧ Tendsto c l (𝓝 x₀) ∧
      Tendsto ε l (𝓝 0) ∧ Tendsto R l atTop ∧ Tendsto (fun i ↦ ε i * R i) l (𝓝 0) ∧
      ∀ᶠ i in l, ε i * ϕ i (c i) = 1 ∧
        ∀ y ∈ S, dist y (c i) ≤ ε i * R i → ε i * ϕ i y ≤ 2 := by
  have : CompleteSpace S := hS.completeSpace_coe
  -- Hofer's lemma on the complete metric space `S`.
  have hball (y : S) (hy : y ∈ closedBall (⟨x₀, hx₀⟩ : S) r) : (y : X) ∈ S ∩ closedBall x₀ r :=
    ⟨y.property, by simpa [mem_closedBall, Subtype.dist_eq] using hy⟩
  obtain ⟨c, ρ, hρ, hc, hρ0, hρN, hev⟩ := exists_tendsto_hofer (X := S) (x := fun i ↦ ⟨x i, hxS i⟩)
    (ϕ := fun i y ↦ ϕ i y) hr
    (fun i ↦ (hϕ i).comp continuous_subtypeVal.continuousOn fun y hy ↦ hball y hy)
    (fun i y hy ↦ hϕ₀ i y (hball y hy)) (tendsto_subtype_rng.2 hx) hϕx
  -- Rescale by the inverse of `N i = max 1 (ϕ i (c i))`, over the radius `R i = ρ i * N i`.
  set N : ι → ℝ := fun i ↦ max 1 (ϕ i (c i))
  have hN (i : ι) : 0 < N i := lt_max_of_lt_left one_pos
  have hNc : Tendsto (fun i ↦ ϕ i (c i)) l atTop :=
    tendsto_atTop_mono' l (hev.mono fun i hi ↦ hi.1) hϕx
  have hNtop : Tendsto N l atTop := tendsto_atTop_mono (fun i ↦ le_max_right _ _) hNc
  refine ⟨fun i ↦ c i, fun i ↦ (N i)⁻¹, fun i ↦ ρ i * N i, fun i ↦ (c i).property,
    fun i ↦ inv_pos.2 (hN i), tendsto_subtype_rng.1 hc, tendsto_inv_atTop_zero.comp hNtop,
    tendsto_atTop_mono (fun i ↦ mul_le_mul_of_nonneg_left (le_max_right _ _) (hρ i).le) hρN,
    hρ0.congr fun i ↦ by field_simp [(hN i).ne'], ?_⟩
  filter_upwards [hev, hNc.eventually_ge_atTop 1] with i hi hNi
  have hNeq : N i = ϕ i (c i) := max_eq_right hNi
  refine ⟨by rw [← hNeq, inv_mul_cancel₀ (hN i).ne'], fun y hy hyc ↦ ?_⟩
  -- The point `y` lies within `ρ i` of `c i`, where `ϕ i ≤ 2 N i`.
  have hdist : dist (c i) (⟨y, hy⟩ : S) ≤ ρ i := by
    rw [Subtype.dist_eq, dist_comm]
    have hρ' : (N i)⁻¹ * (ρ i * N i) = ρ i := by field_simp [(hN i).ne']
    rwa [hρ'] at hyc
  rw [inv_mul_le_iff₀ (hN i), hNeq, mul_comm]
  exact hi.2 _ hdist

end CompleteSet

section Rescale

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {l : Filter ι}

/-- **Rescaling where a quadratic density blows up.** Let the functions `e i` be continuous on a
closed ball about `z₀`, and let `e i (z i) → ∞` along points `z i → z₀`. Then there are centres
`c i → z₀`, scales `ε i > 0` with `ε i → 0` and radii `R i → ∞` with `ε i * R i → 0`, such that
eventually `ε i ^ 2 * e i (c i) = 1` and `ε i ^ 2 * e i (c i + ε i • w) ≤ 4` whenever
`‖w‖ ≤ R i`.

A density which scales by `ε ^ 2` under the rescaling `w ↦ c + ε • w`, such as the energy density
of a map from the plane, is therefore equal to one at the origin for the rescaled maps and at most
four on the closed balls of radius `R i`. No sign condition on `e i` is needed. -/
theorem exists_tendsto_sq_mul_rescale_le {e : ι → E → ℝ} {z : ι → E} {z₀ : E} {r : ℝ}
    (hr : 0 < r) (he : ∀ i, ContinuousOn (e i) (closedBall z₀ r))
    (hz : Tendsto z l (𝓝 z₀)) (hblow : Tendsto (fun i ↦ e i (z i)) l atTop) :
    ∃ (c : ι → E) (ε R : ι → ℝ), (∀ i, 0 < ε i) ∧ Tendsto c l (𝓝 z₀) ∧ Tendsto ε l (𝓝 0) ∧
      Tendsto R l atTop ∧ Tendsto (fun i ↦ ε i * R i) l (𝓝 0) ∧
      ∀ᶠ i in l, ε i ^ 2 * e i (c i) = 1 ∧
        ∀ w, ‖w‖ ≤ R i → ε i ^ 2 * e i (c i + ε i • w) ≤ 4 := by
  -- Rescale where the nonnegative continuous functions `√(e i)` blow up, in the whole space.
  obtain ⟨c, ε, R, -, hε, hc, hε0, hR, hεR, hev⟩ := exists_tendsto_mul_rescale_le_of_isComplete
    (completeSpace_iff_isComplete_univ.1 ‹_›) (ϕ := fun i y ↦ √(e i y)) hr (mem_univ z₀)
    (fun i ↦ (Real.continuous_sqrt.comp_continuousOn (he i)).mono inter_subset_right)
    (fun _ _ _ ↦ Real.sqrt_nonneg _) (fun i ↦ mem_univ (z i)) hz
    (Real.tendsto_sqrt_atTop.comp hblow)
  refine ⟨c, ε, R, hε, hc, hε0, hR, hεR, hev.mono fun i hi ↦ ⟨?_, fun w hw ↦ ?_⟩⟩
  · -- From `ε √e(c) = 1`, the value `e(c)` is positive, and squaring gives `ε ^ 2 e(c) = 1`.
    have hpos : 0 < e i (c i) := Real.sqrt_pos.1 (pos_of_mul_pos_right (hi.1.symm ▸ one_pos)
      (hε i).le)
    rw [← Real.sq_sqrt hpos.le, ← mul_pow, hi.1, one_pow]
  · -- The point `c + ε • w` lies within `ε R` of `c`, where `ε √e ≤ 2`.
    have hdist : dist (c i + ε i • w) (c i) ≤ ε i * R i := by
      rw [dist_comm, dist_self_add_right, norm_smul, Real.norm_of_nonneg (hε i).le]
      exact mul_le_mul_of_nonneg_left hw (hε i).le
    have h2 := hi.2 _ (mem_univ _) hdist
    rcases le_or_gt 0 (e i (c i + ε i • w)) with he0 | he0
    · rw [← Real.sq_sqrt he0, ← mul_pow]
      nlinarith [mul_nonneg (hε i).le (Real.sqrt_nonneg (e i (c i + ε i • w)))]
    · nlinarith [sq_nonneg (ε i)]

/-- **Rescaling where derivatives blow up.** Let the derivatives of maps `u i` be continuous on a
closed ball about `z₀`, and let `‖du i (z i)‖ → ∞` along points `z i → z₀`. Then there are centres
`c i → z₀`, scales `ε i > 0` with `ε i → 0` and radii `R i → ∞` with `ε i * R i → 0`, such that
eventually the rescaled maps `w ↦ u i (c i + ε i • w)` have derivative of norm one at the origin
and derivatives of norm at most two on the closed ball of radius `R i`. -/
theorem exists_tendsto_norm_fderiv_rescale_le {u : ι → E → F} {z : ι → E} {z₀ : E} {r : ℝ}
    (hr : 0 < r) (hu : ∀ i, ContinuousOn (fderiv ℝ (u i)) (closedBall z₀ r))
    (hz : Tendsto z l (𝓝 z₀)) (hblow : Tendsto (fun i ↦ ‖fderiv ℝ (u i) (z i)‖) l atTop) :
    ∃ (c : ι → E) (ε R : ι → ℝ), (∀ i, 0 < ε i) ∧ Tendsto c l (𝓝 z₀) ∧ Tendsto ε l (𝓝 0) ∧
      Tendsto R l atTop ∧ Tendsto (fun i ↦ ε i * R i) l (𝓝 0) ∧
      ∀ᶠ i in l, ‖fderiv ℝ (fun w ↦ u i (c i + ε i • w)) 0‖ = 1 ∧
        ∀ w, ‖w‖ ≤ R i → ‖fderiv ℝ (fun w ↦ u i (c i + ε i • w)) w‖ ≤ 2 := by
  -- Apply the rescaling to the squared norms `‖du i‖ ^ 2`, which scale by `ε ^ 2`.
  obtain ⟨c, ε, R, hε, hc, hε0, hR, hεR, hev⟩ :=
    exists_tendsto_sq_mul_rescale_le (e := fun i y ↦ ‖fderiv ℝ (u i) y‖ ^ 2) hr
      (fun i ↦ (hu i).norm.pow 2) hz ((tendsto_pow_atTop two_ne_zero).comp hblow)
  refine ⟨c, ε, R, hε, hc, hε0, hR, hεR, hev.mono fun i hi ↦ ⟨?_, fun w hw ↦ ?_⟩⟩
  · rw [fderiv_comp_add_smul, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg (hε i).le]
    refine (pow_eq_one_iff_of_nonneg (mul_nonneg (hε i).le (norm_nonneg _)) two_ne_zero).1 ?_
    rw [mul_pow]
    exact hi.1
  · rw [fderiv_comp_add_smul, norm_smul, Real.norm_of_nonneg (hε i).le]
    have h := hi.2 w hw
    rw [← mul_pow] at h
    nlinarith [mul_nonneg (hε i).le (norm_nonneg (fderiv ℝ (u i) (c i + ε i • w)))]

end Rescale

end TauCeti
