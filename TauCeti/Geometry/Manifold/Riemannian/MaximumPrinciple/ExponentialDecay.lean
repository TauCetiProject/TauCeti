/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Tactic
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Exponential decay of subsolutions at small scales

Let `M` be a compact Riemannian manifold without boundary. This file proves an interior estimate
for functions `u` satisfying, at a small scale `h > 0`,

`u ≤ h² Δ u + B` at the points where `u > 0`

on a closed ball of radius `R`. If moreover `u ≤ A` on the ball, then at its centre `z`

`u(z) ≤ 2 A exp (-c R / h) + 2 B`

(`TauCeti.Manifold.exists_forall_le_mul_exp_neg_of_le_sq_mul_laplaceBeltrami`). The constant `c > 0`
and the largest scale allowed depend only on `M`. In particular the radius `R` may be much larger
than the injectivity radius, and `u` need not be defined by an equation outside the ball.

## The argument

The comparison functions are smooth functions `f_z ≥ 0` on `M`, one for each centre `z`, with
`f_z(z) = 0`, with `f_z(y) ≥ d(z, y)²` near `z`, and with `|Δ f_z|` bounded by one constant `D`
(`TauCeti.Manifold.exists_forall_contMDiff_dist_sq_le_abs_laplaceBeltrami_le`). They are squared
distances in finitely many charts, cut off outside the charts, so no curvature enters.

At a maximum of `u - A f_z / s²` over the closed ball of radius `s` about `z`, either the value is
at most zero, or the point is interior and the differential inequality gives
`u ≤ h² A D / s² + B`. When `s = L h` with `L² ≥ 2 D` this is `u(z) ≤ A / 2 + B`: moving inwards by
`L h` halves the bound, up to `B`. Repeating this `R / (L h)` times gives the exponential.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 3.1 (the maximum principle).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4, where such an estimate gives the exponential
  decay of solutions away from the zeros of the spinor.
-/

public section

open Bundle Filter Metric Module Set
open scoped ContDiff Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### Comparison functions -/

/-- Near every point there are finitely many globally defined smooth functions which separate
points at least as much as a multiple of the distance. -/
private theorem exists_contMDiff_forall_dist_sq_le [IsRiemannianManifold I M] (p : M) :
    ∃ W ∈ 𝓝 p, ∃ C ≥ 0, ∃ u : Fin (finrank ℝ E) → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (u i)) ∧
      ∀ a ∈ W, ∀ b ∈ W, dist a b ^ 2 ≤ C * ∑ i, (u i b - u i a) ^ 2 := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  let φ := extChartAt I p
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction I p) := inferInstance
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := toEuclidean
  let g : M → E := fun x ↦ χ x • φ x
  let N : ℝ := ‖(e.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E)‖
  have hg : ContMDiff I 𝓘(ℝ, E) ∞ g := χ.contMDiff_smul contMDiffOn_extChartAt
  obtain ⟨K, t, ht, hK⟩ := locallyLipschitzOn_extChartAt_symm (I := I) p (mem_extChartAt_target p)
  -- On this neighbourhood `g` is the chart, whose inverse is Lipschitz.
  have hW : {x | φ x ∈ t} ∩ (φ.source ∩ {x | χ x = 1}) ∈ 𝓝 p := by
    refine inter_mem ?_ (inter_mem (extChartAt_source_mem_nhds p) χ.eventuallyEq_one)
    rw [nhdsWithin_extChartAt_target_eq, ← map_extChartAt_nhds] at ht
    exact ht
  refine ⟨_, hW, (K * N) ^ 2, by positivity, fun i x ↦ e (g x) i, fun i ↦ ?_,
    fun a ⟨hat, has, haχ⟩ b ⟨hbt, hbs, hbχ⟩ ↦ ?_⟩
  · exact ((EuclideanSpace.proj i : _ →L[ℝ] ℝ).comp (e : E →L[ℝ] _)).contMDiff.comp hg
  · have hga : g a = φ a := by simp only [g, mem_ofPred_eq.mp haχ, one_smul]
    have hgb : g b = φ b := by simp only [g, mem_ofPred_eq.mp hbχ, one_smul]
    have h₁ : dist a b ≤ K * dist (φ a) (φ b) := by
      simpa only [φ, (extChartAt I p).left_inv has, (extChartAt I p).left_inv hbs] using
        hK.dist_le_mul _ hat _ hbt
    have h₂ : dist (φ a) (φ b) ≤ N * ‖e (g b) - e (g a)‖ := by
      rw [dist_comm, dist_eq_norm, ← hga, ← hgb, ← map_sub]
      simpa using ContinuousLinearMap.le_opNorm
        (e.symm : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E) (e (g b - g a))
    calc dist a b ^ 2 ≤ (K * (N * ‖e (g b) - e (g a)‖)) ^ 2 := by
          gcongr
          exact h₁.trans (by gcongr)
      _ = (K * N) ^ 2 * ‖e (g b) - e (g a)‖ ^ 2 := by ring
      _ = _ := by simp [EuclideanSpace.norm_sq_eq]

/-- The Laplacian of a sum of squares `C ∑ᵢ (uᵢ - uᵢ(z))²` is bounded uniformly in `z`. -/
private theorem exists_forall_abs_laplaceBeltrami_sum_sq_le [CompactSpace M] {ι : Type*}
    [Fintype ι] (C : ℝ) {u : ι → M → ℝ} (hu : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (u i)) :
    ∃ D, ∀ z y, |laplaceBeltrami I (fun x ↦ C * ∑ i, (u i x - u i z) ^ 2) y| ≤ D := by
  have hu2 (i : ι) : ContMDiff I 𝓘(ℝ) 2 (u i) := (hu i).of_le (by simp)
  have hsq (i : ι) : ContMDiff I 𝓘(ℝ) 2 (fun x ↦ u i x ^ 2) := (hu2 i).pow 2
  have hcont : Continuous fun q : M × M ↦ C * ∑ i, (laplaceBeltrami I (fun x ↦ u i x ^ 2) q.2 +
      -2 * u i q.1 * laplaceBeltrami I (u i) q.2) := by
    have h₁ (i : ι) := continuous_laplaceBeltrami (hsq i)
    have h₂ (i : ι) := continuous_laplaceBeltrami (hu2 i)
    have h₃ (i : ι) := (hu i).continuous
    fun_prop
  obtain ⟨D, hD⟩ := (isCompact_univ (X := M × M)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨D, fun z y ↦ (le_of_eq ?_).trans (hD (z, y) (mem_univ _))⟩
  rw [Real.norm_eq_abs]
  congr 1
  have hterm (i : ι) : (fun x ↦ (u i x - u i z) ^ 2) =
      (fun x ↦ u i x ^ 2) + ((-2 * u i z) • u i + fun _ ↦ u i z ^ 2) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hlin (i : ι) : ContMDiff I 𝓘(ℝ) 2 ((-2 * u i z) • u i) := 
    (contMDiff_const (c := -2 * u i z)).mul (hu2 i)
  have hsum : ContMDiff I 𝓘(ℝ) 2 fun x ↦ ∑ i, (u i x - u i z) ^ 2 :=
    contMDiff_finsetSum fun i _ ↦ ((hu2 i).sub contMDiff_const).pow 2
  change laplaceBeltrami I (C • fun x ↦ ∑ i, (u i x - u i z) ^ 2) y = _
  rw [laplaceBeltrami_smul_of_contMDiffAt I C hsum.contMDiffAt,
    laplaceBeltrami_fun_sum_of_contMDiffAt I _
      fun i _ ↦ (((hu2 i).sub contMDiff_const).pow 2).contMDiffAt]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hterm i, laplaceBeltrami_add_of_contMDiffAt I (hsq i).contMDiffAt
      ((hlin i).add contMDiff_const).contMDiffAt,
    laplaceBeltrami_add_of_contMDiffAt I (hlin i).contMDiffAt contMDiffAt_const,
    laplaceBeltrami_smul_of_contMDiffAt I _ (hu2 i).contMDiffAt, laplaceBeltrami_const, add_zero]

variable (I M) in
/-- **Smooth majorants of the squared distance.** On a compact Riemannian manifold there are a
radius `δ > 0` and a constant `D` such that every point `z` has a smooth function `f ≥ 0` on `M`
with `f z = 0`, with `dist z y ^ 2 ≤ f y` on the ball of radius `δ` about `z`, and with
`|Δ f| ≤ D` everywhere. -/
theorem exists_forall_contMDiff_dist_sq_le_abs_laplaceBeltrami_le [CompactSpace M]
    [IsRiemannianManifold I M] :
    ∃ δ > 0, ∃ D, ∀ z : M, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ f z = 0 ∧ (∀ y, 0 ≤ f y) ∧
      (∀ y ∈ ball z δ, dist z y ^ 2 ≤ f y) ∧ ∀ y, |laplaceBeltrami I f y| ≤ D := by
  choose W hW C hC u hu hdist using exists_contMDiff_forall_dist_sq_le (I := I) (M := M)
  choose D hD using fun p ↦ exists_forall_abs_laplaceBeltrami_sum_sq_le (C p) (hu p)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun p ↦ interior (W p))
    fun p ↦ interior_mem_nhds.2 (hW p)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := M))
    (c := fun p : t ↦ interior (W p)) (fun _ ↦ isOpen_interior) (by
      intro x _
      have hx : x ∈ ⋃ p ∈ t, interior (W p) := ht ▸ mem_univ x
      simpa using hx)
  refine ⟨δ, hδ, ∑ p ∈ t, |D p|, fun z ↦ ?_⟩
  obtain ⟨p, hp⟩ := hball z (mem_univ z)
  refine ⟨fun y ↦ C p * ∑ i, (u p i y - u p i z) ^ 2, ?_, by simp, fun y ↦ ?_, fun y hy ↦ ?_,
    fun y ↦ (hD p z y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun p ↦ |D p|) (fun _ _ ↦ abs_nonneg _) p.property))⟩
  · exact contMDiff_const.mul (contMDiff_finsetSum fun i _ ↦ ((hu p i).sub contMDiff_const).pow 2)
  · exact mul_nonneg (hC p) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · exact hdist p z (interior_subset (hp (mem_ball_self hδ))) y (interior_subset (hp hy))

/-! ### Interior decay -/

/-- One step inwards: if `f` is a comparison function centred at `z` whose Laplacian is at most
`s² / (2 h²)`, then moving from the ball of radius `s` to its centre halves the bound on `u`, up to
the inhomogeneous term. -/
private theorem le_half_add_of_le_sq_mul_laplaceBeltrami [CompactSpace M] [I.Boundaryless]
    {u f : M → ℝ} {z : M} {s h A B D : ℝ} (hs : 0 < s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfz : f z = 0) (hf0 : ∀ y, 0 ≤ f y)
    (hfs : ∀ y, dist z y = s → s ^ 2 ≤ f y) (hD : ∀ y, laplaceBeltrami I f y ≤ D)
    (hsD : 2 * h ^ 2 * D ≤ s ^ 2)
    (hu : ∀ y ∈ closedBall z s, ContMDiffAt I 𝓘(ℝ) 2 u y) (huA : ∀ y ∈ closedBall z s, u y ≤ A)
    (hsub : ∀ y ∈ closedBall z s, 0 < u y → u y ≤ h ^ 2 * laplaceBeltrami I u y + B) :
    u z ≤ A / 2 + B := by
  have : 0 < s ^ 2 := by positivity
  have hzs : z ∈ closedBall z s := mem_closedBall_self hs.le
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall z s).exists_isMaxOn ⟨z, hzs⟩
    (f := fun y ↦ u y + -(A / s ^ 2) * f y)
    (fun y hy ↦ ((hu y hy).continuousAt.add
      (continuousAt_const.mul hf.continuous.continuousAt)).continuousWithinAt)
  have hz : u z ≤ u y - A / s ^ 2 * f y := by
    have h₁ := hmax hzs
    simp only [mem_ofPred_eq, hfz, mul_zero, add_zero] at h₁
    linarith
  have hfy : 0 ≤ A / s ^ 2 * f y := mul_nonneg (by positivity) (hf0 y)
  rcases le_or_gt (u y) 0 with h0 | h0
  · linarith
  rcases (mem_closedBall'.1 hy).eq_or_lt with hys | hys
  · -- On the sphere the comparison function dominates `u`.
    have h₁ : A ≤ A / s ^ 2 * f y := by
      calc A = A / s ^ 2 * s ^ 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hfs y hys) (by positivity)
    linarith [huA y hy]
  · -- An interior maximum.
    have hloc := hmax.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds (mem_ball'.2 hys))
      ball_subset_closedBall)
    have hΔ := laplaceBeltrami_add_mul_nonpos_of_isLocalMax (hu y hy)
      (hf.contMDiffAt.of_le (by simp)) BoundarylessManifold.isInteriorPoint hloc
    have h₁ : A / s ^ 2 * laplaceBeltrami I f y ≤ A / s ^ 2 * D := by gcongr; exact hD y
    have h₂ : h ^ 2 * laplaceBeltrami I u y ≤ h ^ 2 * (A / s ^ 2 * D) := by gcongr; linarith
    have h₃ : h ^ 2 * (A / s ^ 2 * D) ≤ A / 2 := by
      calc h ^ 2 * (A / s ^ 2 * D) = A / 2 * (2 * h ^ 2 * D) / s ^ 2 := by ring
        _ ≤ A / 2 * s ^ 2 / s ^ 2 := by gcongr
        _ = A / 2 := by field_simp
    linarith [hsub y hy h0]

/-- Iterating `le_half_add_of_le_sq_mul_laplaceBeltrami`: on a ball containing `n` steps of length
`s` in every direction, the bound at the centre is halved `n` times, up to the inhomogeneous
term. -/
private theorem le_div_two_pow_add_of_le_sq_mul_laplaceBeltrami [CompactSpace M] [I.Boundaryless]
    {u : M → ℝ} {S : Set M} {s δ h A B D : ℝ} (hs : 0 < s) (hsδ : s < δ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : ∀ w : M, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ f w = 0 ∧ (∀ y, 0 ≤ f y) ∧
      (∀ y ∈ ball w δ, dist w y ^ 2 ≤ f y) ∧ ∀ y, |laplaceBeltrami I f y| ≤ D)
    (hsD : 2 * h ^ 2 * D ≤ s ^ 2) (hu : ∀ y ∈ S, ContMDiffAt I 𝓘(ℝ) 2 u y)
    (huA : ∀ y ∈ S, u y ≤ A)
    (hsub : ∀ y ∈ S, 0 < u y → u y ≤ h ^ 2 * laplaceBeltrami I u y + B) (n : ℕ) :
    ∀ w, closedBall w (n * s) ⊆ S → u w ≤ A / 2 ^ n + 2 * B := by
  induction n with
  | zero =>
    intro w hw
    have h₁ := huA w (hw (by simp))
    simp only [pow_zero, div_one]
    linarith
  | succ n ih =>
    intro w hw
    have hsub' {y : M} (hy : y ∈ closedBall w s) : closedBall y (n * s) ⊆ S :=
      (closedBall_subset_closedBall' (by
        have := mem_closedBall.1 hy
        push_cast
        linarith)).trans hw
    have hmem {y : M} (hy : y ∈ closedBall w s) : y ∈ S :=
      hsub' hy (mem_closedBall_self (by positivity))
    obtain ⟨f, hf, hfw, hf0, hfd, hfD⟩ := hD w
    have h₁ := le_half_add_of_le_sq_mul_laplaceBeltrami (B := B) (A := A / 2 ^ n + 2 * B) hs
      (by positivity) hB hf hfw hf0
      (fun y hy ↦ hy ▸ hfd y (mem_ball'.2 (hy.trans_lt hsδ)))
      (fun y ↦ (le_abs_self _).trans (hfD y)) hsD (fun y hy ↦ hu y (hmem hy))
      (fun y hy ↦ ih y (hsub' hy)) (fun y hy ↦ hsub y (hmem hy))
    rw [pow_succ, ← div_div]
    linarith

variable (I M) in
/-- **Exponential decay of subsolutions.** On a compact Riemannian manifold `M` without boundary
there are `c > 0` and `h₀ > 0` with the following property. Let `0 < h ≤ h₀` and let `u` be `C²` on
the closed ball of radius `R` about `z`, with `u ≤ A` there and `u ≤ h² Δ u + B` at the points of
the ball where `u > 0`. Then `u z ≤ 2 A exp (-c R / h) + 2 B`. The radius `R` is arbitrary. -/
theorem exists_forall_le_mul_exp_neg_of_le_sq_mul_laplaceBeltrami [CompactSpace M]
    [I.Boundaryless] [IsRiemannianManifold I M] :
    ∃ c > 0, ∃ h₀ > 0, ∀ (u : M → ℝ) (z : M) (h R A B : ℝ), 0 < h → h ≤ h₀ → 0 ≤ R → 0 ≤ A →
      0 ≤ B → (∀ y ∈ closedBall z R, ContMDiffAt I 𝓘(ℝ) 2 u y) → (∀ y ∈ closedBall z R, u y ≤ A) →
      (∀ y ∈ closedBall z R, 0 < u y → u y ≤ h ^ 2 * laplaceBeltrami I u y + B) →
      u z ≤ 2 * A * Real.exp (-(c * R / h)) + 2 * B := by
  obtain ⟨δ, hδ, D, hD⟩ := exists_forall_contMDiff_dist_sq_le_abs_laplaceBeltrami_le I M
  -- The step is `L h`, with `2 D ≤ L²`.
  set L : ℝ := 1 + 2 * |D|
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hL0 : 0 < L := by linarith
  have hDL : 2 * D ≤ L ^ 2 := by nlinarith [le_abs_self D, abs_nonneg D]
  have : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 / L, by positivity, δ / (2 * L), by positivity,
    fun u z h R A B hh hh₀ hR hA hB hu huA hsub ↦ ?_⟩
  set s : ℝ := L * h
  have hs : 0 < s := by positivity
  have hsδ : s < δ := by
    have h₁ : s ≤ L * (δ / (2 * L)) := mul_le_mul_of_nonneg_left hh₀ hL0.le
    have h₂ : L * (δ / (2 * L)) = δ / 2 := by field_simp
    linarith
  have hstep : 2 * h ^ 2 * D ≤ s ^ 2 := by
    calc 2 * h ^ 2 * D = 2 * D * h ^ 2 := by ring
      _ ≤ L ^ 2 * h ^ 2 := by gcongr
      _ = s ^ 2 := by ring
  have hn := le_div_two_pow_add_of_le_sq_mul_laplaceBeltrami hs hsδ hA hB hD hstep hu huA hsub
    ⌊R / s⌋₊ z (closedBall_subset_closedBall
    ((le_div_iff₀ hs).1 (Nat.floor_le (by positivity))))
  have hexp : A / 2 ^ ⌊R / s⌋₊ ≤ 2 * A * Real.exp (-(Real.log 2 / L * R / h)) := by
    have h₁ : R / s ≤ ⌊R / s⌋₊ + 1 := (Nat.lt_floor_add_one _).le
    have h₂ : Real.log 2 / L * R / h = Real.log 2 * (R / s) := by simp only [s]; field_simp
    have h₃ : (2 : ℝ) * Real.exp (-(Real.log 2 * (⌊R / s⌋₊ + 1))) = (2 ^ ⌊R / s⌋₊)⁻¹ := by
      rw [Real.exp_neg, Real.exp_mul, Real.exp_log two_pos, Real.rpow_add_one two_ne_zero,
        Real.rpow_natCast]
      field_simp
    calc A / 2 ^ ⌊R / s⌋₊ = A * (2 * Real.exp (-(Real.log 2 * (⌊R / s⌋₊ + 1)))) := by
          rw [h₃, div_eq_mul_inv]
      _ ≤ A * (2 * Real.exp (-(Real.log 2 * (R / s)))) := by gcongr
      _ = _ := by rw [h₂]; ring
  linarith

end TauCeti.Manifold
