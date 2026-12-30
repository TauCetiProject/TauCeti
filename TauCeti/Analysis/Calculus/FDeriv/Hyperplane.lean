/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Differentiability across a hyperplane

Let `ℓ` be a nonzero continuous linear functional on a real normed space `E`, so that `ker ℓ` is
a closed hyperplane separating the open half-spaces `{ℓ > 0}` and `{ℓ < 0}`. A function that is
continuous on the part of an open set `B` in the closed half-space `{ℓ ≥ 0}`, differentiable at
the points of `B` with `ℓ > 0`, and whose derivative there extends continuously to `B ∩ {ℓ ≥ 0}`,
has the extended derivative within `{ℓ ≥ 0}` at every point of `B ∩ {ℓ ≥ 0}`
(`TauCeti.hasFDerivWithinAt_setOf_nonneg_of_hasFDerivAt`). Gluing the two sides, a function that is
continuous on `B`, differentiable at the points of `B` off the hyperplane, and whose derivative
there extends continuously to all of `B`, is differentiable on `B`, with the extended derivative
(`TauCeti.hasFDerivAt_of_forall_ne_zero_hasFDerivAt`). Iterating, if the first and second
derivatives off the hyperplane extend continuously, the function is `C²` on `B`
(`TauCeti.contDiffOn_two_of_forall_ne_zero_hasFDerivAt`).

This is how functions defined piecewise on the two sides of a flat boundary, such as odd or even
reflections, are shown to be smooth across it: only the matching of the one-sided limits of the
derivatives on the hyperplane has to be checked.

The one-sided statement applies Mathlib's `hasFDerivWithinAt_closure_of_tendsto_fderiv` on the open
half-ball `B(x, r) ∩ {ℓ > 0}`, which is convex, and whose closure contains `B(x, r) ∩ {ℓ ≥ 0}`.

Separately, a map that sends the hyperplane `ρ = 0` into a hyperplane `σ = 0` and has positive
transverse derivative `σ (Df v)` in a direction `v` with `ρ v = 1` sends each side to the
corresponding side: on an open convex set containing the segment from a point to its projection
on the hyperplane, `σ ∘ f ≥ 0` exactly when `ρ ≥ 0`, and `σ ∘ f = 0` exactly when `ρ = 0`
(`TauCeti.transverse_nonneg_and_eq_zero_iff_of_mem_convex`). At a point of the hyperplane, the
derivative of such a map has normal component proportional to `ρ`:
`σ (Df w) = σ (Df v) * ρ w` (`HasFDerivAt.apply_eq_mul_of_flatSeam`).
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace TauCeti

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {ℓ : E →L[ℝ] ℝ}

/-- A point of the hyperplane `ker ℓ` in a ball lies in the closure of each of the two open
half-balls. -/
private theorem mem_closure_ball_inter_of_apply_eq_zero {x y e : E} {r : ℝ} (hy : y ∈ ball x r)
    (he : 0 < ℓ e) (hy0 : ℓ y = 0) :
    y ∈ closure (ball x r ∩ {z | 0 < ℓ z}) := by
  have hc : Tendsto (fun t : ℝ ↦ y + t • e) (𝓝[>] 0) (𝓝 y) := by
    have : Continuous fun t : ℝ ↦ y + t • e := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  have hball : ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • e ∈ ball x r :=
    hc.eventually (isOpen_ball.mem_nhds hy)
  filter_upwards [hball, self_mem_nhdsWithin] with t ht ht0
  refine ⟨ht, ?_⟩
  simp only [mem_ofPred_eq, map_add, map_smul, hy0, smul_eq_mul, zero_add]
  exact mul_pos ht0 he

/-- **Differentiability up to a hyperplane.** Let `ℓ ≠ 0` and let `B` be open. If `f` and `f'` are
continuous on the part `B ∩ {ℓ ≥ 0}` of `B` in the closed half-space, and `f` has derivative
`f' x` at every point `x` of `B` with `ℓ x > 0`, then `f` has derivative `f' x` within the closed
half-space `{ℓ ≥ 0}` at every point `x` of `B` in it. -/
theorem hasFDerivWithinAt_setOf_nonneg_of_hasFDerivAt (hℓ : ℓ ≠ 0) {B : Set E} (hB : IsOpen B)
    {f : E → G} {f' : E → E →L[ℝ] G} (hf : ContinuousOn f (B ∩ {x | 0 ≤ ℓ x}))
    (hf' : ContinuousOn f' (B ∩ {x | 0 ≤ ℓ x})) (hd : ∀ x ∈ B, 0 < ℓ x → HasFDerivAt f (f' x) x)
    {x : E} (hx : x ∈ B) (hx0 : 0 ≤ ℓ x) : HasFDerivWithinAt f (f' x) {x | 0 ≤ ℓ x} x := by
  obtain ⟨r, hr, hrB⟩ := nhds_basis_closedBall.mem_iff.1 (hB.mem_nhds hx)
  obtain ⟨e, he⟩ : ∃ e, 0 < ℓ e := by
    obtain ⟨e, he⟩ : ∃ e, ℓ e ≠ 0 := by
      by_contra! h
      exact hℓ (ContinuousLinearMap.ext h)
    rcases he.lt_or_gt with he | he
    · exact ⟨-e, by simpa using he⟩
    · exact ⟨e, he⟩
  -- The derivative within the closure of the open half-ball `s`.
  set s := ball x r ∩ {z | 0 < ℓ z}
  have hsB : closure s ⊆ B ∩ {z | 0 ≤ ℓ z} :=
    (closure_inter_subset_inter_closure _ _).trans <| inter_subset_inter
      (closure_ball_subset_closedBall.trans hrB)
      (closure_lt_subset_le continuous_const ℓ.continuous)
  have hsd : ∀ z ∈ s, HasFDerivAt f (f' z) z := fun z hz ↦
    hd z (hsB (subset_closure hz)).1 hz.2
  have hcl : HasFDerivWithinAt f (f' x) (closure s) x := by
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun z hz ↦ (hsd z hz).differentiableAt.differentiableWithinAt)
      ((convex_ball x r).inter (convex_halfSpace_gt ℓ.isLinear 0))
      (isOpen_ball.inter (isOpen_lt continuous_const ℓ.continuous))
      (fun z hz ↦ (hf z (hsB hz)).mono (subset_closure.trans hsB)) ?_
    refine ((hf' x ⟨hx, hx0⟩).mono (subset_closure.trans hsB)).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hsd z hz).fderiv.symm
  -- Near `x`, the closed half-space lies in the closure of `s`.
  refine (hasFDerivWithinAt_inter (ball_mem_nhds x hr)).1 (hcl.mono fun y hy ↦ ?_)
  rcases (mem_ofPred.1 hy.1).eq_or_lt with hy0 | hy0
  · exact mem_closure_ball_inter_of_apply_eq_zero hy.2 he hy0.symm
  · exact subset_closure ⟨hy.2, hy0⟩

/-- **Differentiability across a hyperplane.** Let `ℓ ≠ 0`. If `f` is continuous on an open set
`B`, has derivative `f' x` at every point `x` of `B` off the hyperplane `ℓ x = 0`, and `f'` is
continuous on `B`, then `f` has derivative `f' x` at every point of `B`. -/
theorem hasFDerivAt_of_forall_ne_zero_hasFDerivAt (hℓ : ℓ ≠ 0) {B : Set E} (hB : IsOpen B)
    {f : E → G} {f' : E → E →L[ℝ] G} (hf : ContinuousOn f B) (hf' : ContinuousOn f' B)
    (hd : ∀ x ∈ B, ℓ x ≠ 0 → HasFDerivAt f (f' x) x) {x : E} (hx : x ∈ B) :
    HasFDerivAt f (f' x) x := by
  -- The derivatives within the two closed half-spaces `{σ ℓ ≥ 0}`, `σ = ±1`, glue.
  have hside (σ : ℝ) (hσ : σ ≠ 0) (hxσ : 0 ≤ (σ • ℓ) x) :
      HasFDerivWithinAt f (f' x) {z | 0 ≤ (σ • ℓ) z} x :=
    hasFDerivWithinAt_setOf_nonneg_of_hasFDerivAt (smul_ne_zero hσ hℓ) hB
      (hf.mono inter_subset_left) (hf'.mono inter_subset_left)
      (fun z hz hz0 ↦ hd z hz (by simpa [hσ] using hz0.ne')) hx hxσ
  by_cases hx0 : ℓ x ≠ 0
  · exact hd x hx hx0
  push Not at hx0
  have hpos := hside 1 one_ne_zero (by simp [hx0])
  have hneg := hside (-1) (by norm_num) (by simp [hx0])
  refine (hpos.union hneg).hasFDerivAt (Filter.univ_mem' fun y ↦ ?_)
  rcases le_total 0 (ℓ y) with hy | hy
  · exact Or.inl (by simpa using hy)
  · exact Or.inr (by simpa using hy)

/-- **`C²` across a hyperplane.** Let `ℓ ≠ 0`. If `f` is continuous on an open set `B`, and off
the hyperplane `ℓ x = 0` it has derivative `f₁ x` and `f₁` has derivative `f₂ x`, where `f₁` and
`f₂` are continuous on all of `B`, then `f` is `C²` on `B`, with first derivative `f₁` and second
derivative `f₂` at every point of `B`. -/
theorem contDiffOn_two_of_forall_ne_zero_hasFDerivAt (hℓ : ℓ ≠ 0) {B : Set E} (hB : IsOpen B)
    {f : E → G} {f₁ : E → E →L[ℝ] G} {f₂ : E → E →L[ℝ] E →L[ℝ] G} (hf : ContinuousOn f B)
    (hf₁ : ContinuousOn f₁ B) (hf₂ : ContinuousOn f₂ B)
    (h₁ : ∀ x ∈ B, ℓ x ≠ 0 → HasFDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ B, ℓ x ≠ 0 → HasFDerivAt f₁ (f₂ x) x) :
    ContDiffOn ℝ 2 f B ∧ ∀ x ∈ B, fderiv ℝ f x = f₁ x ∧ fderiv ℝ (fderiv ℝ f) x = f₂ x := by
  have hd₁ : ∀ x ∈ B, HasFDerivAt f (f₁ x) x := fun x hx ↦
    hasFDerivAt_of_forall_ne_zero_hasFDerivAt hℓ hB hf hf₁ h₁ hx
  have hd₂ : ∀ x ∈ B, HasFDerivAt f₁ (f₂ x) x := fun x hx ↦
    hasFDerivAt_of_forall_ne_zero_hasFDerivAt hℓ hB hf₁ hf₂ h₂ hx
  have heq : EqOn (fderiv ℝ f) f₁ B := fun x hx ↦ (hd₁ x hx).fderiv
  have heq₂ : ∀ x ∈ B, fderiv ℝ (fderiv ℝ f) x = f₂ x := fun x hx ↦ by
    rw [(Filter.eventuallyEq_of_mem (hB.mem_nhds hx) heq).fderiv_eq]
    exact (hd₂ x hx).fderiv
  refine ⟨?_, fun x hx ↦ ⟨heq hx, heq₂ x hx⟩⟩
  rw [← one_add_one_eq_two, contDiffOn_succ_iff_fderiv_of_isOpen hB]
  refine ⟨fun x hx ↦ (hd₁ x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ContDiffOn.congr ?_ heq
  rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_fderiv_of_isOpen hB]
  refine ⟨fun x hx ↦ (hd₂ x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hf₂.congr fun x hx ↦ (hd₂ x hx).fderiv


/-- Let `f` be differentiable on an open convex set `s`, send the zero set of `ρ` in `s` into
the zero set of `σ`, and have positive transverse derivative `σ (Df v)` on `s`, where
`ρ v = 1`. If `x` and its projection `x - ρ x • v` lie in `s`, then `σ (f x) ≥ 0` exactly
when `ρ x ≥ 0`, and `σ (f x) = 0` exactly when `ρ x = 0`. -/
theorem transverse_nonneg_and_eq_zero_iff_of_mem_convex
    {ρ : E →L[ℝ] ℝ} {σ : G →L[ℝ] ℝ} {v x : E} (hv : ρ v = 1)
    {s : Set E} (hs : IsOpen s) (hconv : Convex ℝ s)
    {f : E → G} (hf : DifferentiableOn ℝ f s)
    (hseam : ∀ z ∈ s, ρ z = 0 → σ (f z) = 0)
    (hpos : ∀ z ∈ s, 0 < σ (fderiv ℝ f z v))
    (hx : x ∈ s) (hp : x - ρ x • v ∈ s) :
    (0 ≤ σ (f x) ↔ 0 ≤ ρ x) ∧ (σ (f x) = 0 ↔ ρ x = 0) := by
  by_cases h0 : ρ x = 0
  · simp [h0, hseam x hx h0]
  let p := x - ρ x • v
  have hp₀ : ρ p = 0 := by simp [p, map_sub, map_smul, hv]
  have hxp : x - p = ρ x • v := by simp [p]
  let path := AffineMap.lineMap (k := ℝ) p x
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1, path t ∈ s := fun t ht =>
    hconv.segment_subset hp hx (lineMap_mem_segment ℝ p x ht)
  let g (t : ℝ) := ρ x * σ (f (path t))
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g ((ρ x) ^ 2 * σ (fderiv ℝ f (path t) v)) t := by
    have hdpath : HasDerivAt path (ρ x • v) t := hxp ▸ AffineMap.hasDerivAt_lineMap
    have hdf : HasDerivAt (f ∘ path) (fderiv ℝ f (path t) (ρ x • v)) t :=
      ((hf (path t) (hpath t ht)).differentiableAt
      (hs.mem_nhds (hpath t ht))).hasFDerivAt.comp_hasDerivAt t hdpath
    have hdσ := (σ.hasFDerivAt.comp_hasDerivAt t hdf).const_mul (ρ x)
    simpa only [g, Function.comp_apply, map_smul, smul_eq_mul, pow_two, mul_assoc] using hdσ
  have hg : StrictMonoOn g (Icc (0 : ℝ) 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt) fun t ht => by
      rw [(hder t (interior_subset ht)).deriv]
      exact mul_pos (sq_pos_of_ne_zero h0) (hpos (path t) (hpath t (interior_subset ht)))
  have hg₀ : g 0 = 0 := by simp [g, path, hseam p hp hp₀]
  have hg₁ : g 1 = ρ x * σ (f x) := by simp [g, path]
  have hmul := hg (show (0 : ℝ) ∈ Icc 0 1 by simp) (show (1 : ℝ) ∈ Icc 0 1 by simp) zero_lt_one
  rw [hg₀, hg₁] at hmul
  rcases mul_pos_iff.mp hmul with ⟨hρ, hσ⟩ | ⟨hρ, hσ⟩
  · exact ⟨iff_of_true hσ.le hρ.le, iff_of_false hσ.ne' hρ.ne'⟩
  · exact ⟨iff_of_false hσ.not_ge hρ.not_ge, iff_of_false hσ.ne hρ.ne⟩

end TauCeti

/-- A map sending the hyperplane `ρ = 0` near a point `x₀` of that hyperplane into the hyperplane
`σ = 0` has a derivative at `x₀` whose normal component is proportional to `ρ`:
`σ (D w) = σ (D v) * ρ w`, where `ρ v = 1`. -/
theorem HasFDerivAt.apply_eq_mul_of_flatSeam {𝕜 E G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {f : E → G}
    {D : E →L[𝕜] G} {x₀ : E} (hf : HasFDerivAt f D x₀) {ρ : E →L[𝕜] 𝕜} {σ : G →L[𝕜] 𝕜} {v : E}
    (hv : ρ v = 1)
    {s : Set E} (hs : s ∈ 𝓝 x₀) (hρ₀ : ρ x₀ = 0) (hseam : ∀ x ∈ s, ρ x = 0 → σ (f x) = 0)
    (w : E) : σ (D w) = σ (D v) * ρ w := by
  -- Along the hyperplane direction `w' = w - ρ w • v`, the function `t ↦ σ (f (x₀ + t w'))`
  -- vanishes near `0`, so its derivative `σ (D w')` there vanishes.
  set w' := w - ρ w • v
  have hw' : ρ w' = 0 := by simp [w', hv]
  have hline : HasDerivAt (fun t : 𝕜 ↦ x₀ + t • w') w' 0 := by
    simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const w').const_add x₀
  have hd : HasDerivAt (fun t : 𝕜 ↦ σ (f (x₀ + t • w'))) (σ (D w')) 0 :=
    σ.hasFDerivAt.comp_hasDerivAt (0 : 𝕜) (hf.comp_hasDerivAt_of_eq (0 : 𝕜) hline (by simp))
  have hzero : (fun t : 𝕜 ↦ σ (f (x₀ + t • w'))) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hline.continuousAt.preimage_mem_nhds (by simpa using hs)] with t ht
    exact hseam _ ht (by simp [hρ₀, hw'])
  have h0 : σ (D w') = 0 :=
    hd.unique ((hasDerivAt_const (0 : 𝕜) (0 : 𝕜)).congr_of_eventuallyEq hzero)
  have hw : w = w' + ρ w • v := by simp [w']
  rw [hw]
  simp only [map_add, map_smul, smul_eq_mul, h0, hw', hv]
  ring
