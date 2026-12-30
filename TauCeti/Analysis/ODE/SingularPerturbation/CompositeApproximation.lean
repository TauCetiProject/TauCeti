/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.SingularPerturbation.CriticalManifold
public import TauCeti.Analysis.ODE.SingularPerturbation.InvariantGraph
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Compact
import TauCeti.Analysis.Normed.Algebra.Exponential.UniformDecay
import TauCeti.Analysis.ODE.Gronwall.Bootstrap
import TauCeti.Analysis.ODE.LyapunovStability.ExponentialConvergence
import TauCeti.Analysis.ODE.SingularPerturbation.InitialLayer
import TauCeti.Analysis.ODE.SingularPerturbation.SlowlyVarying
import TauCeti.Analysis.ODE.SingularPerturbation.Tikhonov
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# The first-order composite approximation of a slow–fast system

For a small parameter `ε > 0` consider the slow–fast system

`x' = f (x, y, ε)`, `ε y' = g (x, y, ε)`, `x 0 = ξ`, `y 0 = η`

near a critical manifold `y = h x`, `g (x, h x, 0) = 0`, with exponentially stable fast Jacobians
`∂_y g (x, h x, 0)`. Let `x₀` solve the reduced equation `x₀' = f (x₀, h x₀, 0)`, `x₀ 0 = ξ`, on
`[0, T]`, and let the solution of the layer equation `Y' = g (ξ, Y, 0)`, `Y 0 = η`, tend to `h ξ`.
Tikhonov's theorem says that `x` is close to `x₀ t` and `y` to the composite
`h (x₀ t) + (Y (t / ε) - h ξ)`, uniformly on `[0, T]`. If `g` is `C²` along the critical manifold,
both errors are `O(ε)`.

## Main results

* `LocallyLipschitz.exists_eventually_norm_sub_composite_le`: the errors
  `‖x t - x₀ t‖` and `‖y t - h (x₀ t) - (Y (t / ε) - h ξ)‖` are at most `K ε` on `[0, T]`.
* `LocallyLipschitz.exists_eventually_norm_sub_criticalManifold_le`: the initial-layer estimate
  `‖y t - h (x₀ t)‖ ≤ K (ε + e^{-c t / ε})` on `[0, T]`, with `c > 0`.

The spaces may be arbitrary real Banach spaces, and `f` is only assumed locally Lipschitz.

## Proof

Write `u = x - x₀` and `v = y - h (x₀) - ℓ` for the errors, where `ℓ t = Y (t / ε) - h ξ`. The
layer solution converges exponentially fast, `‖ℓ t‖ ≤ M e^{-c t / ε}`.

* Up to a time `ε S` the solution is within `O(ε)` of the layer solution, and the reduced solution
  moves by `O(ε)`. So both errors are `O(ε)` there.
* If `S` is large, `ℓ` is small after time `ε S`, and so are `u` and `v` by Tikhonov's theorem.
  Then `ε v' = B t v + r`, with `B t` the fast Jacobian at `x₀ t` and a remainder bounded by a
  small multiple of `‖v‖` and a multiple of `‖u‖ + ε + t ‖ℓ t‖`. The last term comes from the
  second difference of `g` in the directions of the critical manifold and of `ℓ`. It is `O(ε)`,
  because `t e^{-c t / ε} ≤ ε / c`. The estimate for slowly varying systems
  (`TauCeti.norm_le_of_slowlyVarying`) bounds `v t` by `‖v (ε S)‖`, `ε` and the supremum of `‖u‖`
  over the past.
* The slow equation gives `‖u'‖ ≤ L (‖u‖ + ‖v‖ + ‖ℓ‖ + ε)`, in which `ℓ` has integral `O(ε)`. An
  exponentially weighted bound closes the estimate.

## References

* F. Verhulst, *Methods and Applications of Singular Perturbations*, Texts in Applied Mathematics
  50, Springer, 2005, §8.3, Theorem 8.2 (the case `m = 0`).
* R. E. O'Malley, Jr., *Singular Perturbation Methods for Ordinary Differential Equations*,
  Applied Mathematical Sciences 89, Springer, 1991, §2E, pp. 56–58.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E × F × ℝ → E} {g : E × F × ℝ → F} {h : E → F} {x₀ : ℝ → E} {Y : ℝ → F}
  {U : Set E} {T : ℝ}

/-- Along the reduced solution the critical manifold is `C¹` in time, and the reduced curve is
Lipschitz. -/
private theorem exists_hasDerivWithinAt_criticalManifold_comp (hf : Continuous f)
    (hh : ContDiffOn ℝ 1 h U)
    (hx₀ : IsIntegralCurveOn x₀ (fun _ x ↦ f (x, h x, 0)) (Icc 0 T))
    (hx₀U : ∀ t ∈ Icc 0 T, x₀ t ∈ U) :
    ∃ k' : ℝ → F, ∃ N ≥ (0 : ℝ), ContinuousOn k' (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t ↦ h (x₀ t)) (k' t) (Icc 0 T) t ∧ ‖k' t‖ ≤ N) ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        ‖((x₀ t, h (x₀ t), 0) : E × F × ℝ) - (x₀ s, h (x₀ s), 0)‖ ≤ N * |t - s| := by
  rcases le_or_gt T 0 with hT | hT
  · have hs : (Icc 0 T).Subsingleton := subsingleton_Icc_of_ge hT
    refine ⟨0, 0, le_rfl, continuousOn_const, fun t _ ↦ ⟨?_, by simp⟩, fun s hs' t ht ↦ ?_⟩
    · simpa using (HasFDerivWithinAt.of_subsingleton (f' := 0) hs).hasDerivWithinAt
    · simp [hs hs' ht]
  have hx₀c : ContinuousOn x₀ (Icc 0 T) := hx₀.continuousOn
  have hfc : ContinuousOn (fun t ↦ f (x₀ t, h (x₀ t), 0)) (Icc 0 T) :=
    hf.comp_continuousOn (hx₀c.prodMk ((hh.continuousOn.comp hx₀c hx₀U).prodMk continuousOn_const))
  have hud : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hx₀1 : ContDiffOn ℝ 1 x₀ (Icc 0 T) := (contDiffOn_one_iff_derivWithin hud).2
    ⟨fun t ht ↦ (hx₀ t ht).differentiableWithinAt,
      hfc.congr fun t ht ↦ (hx₀ t ht).derivWithin (hud t ht)⟩
  have hk : ContDiffOn ℝ 1 (fun t ↦ h (x₀ t)) (Icc 0 T) := hh.comp hx₀1 hx₀U
  have hk'c := hk.continuousOn_derivWithin hud le_rfl
  obtain ⟨N₁, hN₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  obtain ⟨N₂, hN₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hk'c
  have hk (t : ℝ) (ht : t ∈ Icc 0 T) :=
    (hk.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  refine ⟨_, max (max N₁ N₂) 0, le_max_right _ _, hk'c, fun t ht ↦ ⟨hk t ht,
    (hN₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _))⟩, fun s hs t ht ↦ ?_⟩
  exact (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hx₀ t ht).prodMk ((hk t ht).prodMk (hasDerivWithinAt_const t _ (0 : ℝ))))
    (fun t ht ↦ norm_prod_le_iff.2 ⟨(hN₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
      norm_prod_le_iff.2 ⟨(hN₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _)),
        norm_zero.trans_le (le_max_right _ _)⟩⟩) hs ht

omit [NormedSpace ℝ E] in
/-- A curve with `‖p t - p s‖ ≤ N |t - s|` on a set is continuous there. -/
private theorem continuousOn_of_forall_norm_sub_le {p : ℝ → E} {N : ℝ} {s : Set ℝ}
    (hp : ∀ a ∈ s, ∀ t ∈ s, ‖p t - p a‖ ≤ N * |t - a|) : ContinuousOn p s :=
  (LipschitzOnWith.of_dist_le' fun t ht a ha ↦ by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hp a ha t ht).continuousOn

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- The slow field near the reduced curve: `u`, `v` are the errors and `ℓ` the layer term. -/
private theorem exists_norm_slow_sub_le (hf : LocallyLipschitz f)
    (hP : ContinuousOn (fun t ↦ ((x₀ t, h (x₀ t), 0) : E × F × ℝ)) (Icc 0 T)) :
    ∃ L ≥ (0 : ℝ), ∃ R > (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ (u : E) (v ℓ : F), ∀ ε ∈ Icc 0 R,
      ‖u‖ ≤ R → ‖v‖ ≤ R → ‖ℓ‖ ≤ R →
      ‖f (x₀ t + u, h (x₀ t) + ℓ + v, ε) - f (x₀ t, h (x₀ t), 0)‖ ≤
        L * (‖u‖ + ‖v‖ + ‖ℓ‖ + ε) := by
  obtain ⟨L, δ, hδ, hL⟩ := (isCompact_Icc.image_of_continuousOn
    hP).exists_lipschitzOnWith_cthickening (fun q _ ↦ hf q)
  refine ⟨L, L.coe_nonneg, δ / 2, half_pos hδ, fun t ht u v ℓ ε hε hu hv hℓ ↦ ?_⟩
  have hmem := mem_image_of_mem (fun t ↦ ((x₀ t, h (x₀ t), 0) : E × F × ℝ)) ht
  have hdiff : ((x₀ t + u, h (x₀ t) + ℓ + v, ε) : E × F × ℝ) - (x₀ t, h (x₀ t), 0) =
      (u, ℓ + v, ε) := by simp [add_assoc]
  have hε' : ‖ε‖ = ε := Real.norm_of_nonneg hε.1
  have hv' := norm_add_le ℓ v
  refine (hL.norm_sub_le (closedBall_subset_cthickening hmem δ ?_)
    (self_subset_cthickening _ hmem)).trans ?_
  · rw [mem_closedBall, dist_eq_norm, hdiff]
    exact norm_prod_le_iff.2 ⟨by dsimp only; linarith, norm_prod_le_iff.2
      ⟨by dsimp only; linarith, by dsimp only; linarith [hε.2]⟩⟩
  · rw [hdiff]
    refine mul_le_mul_of_nonneg_left (norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩)
      L.coe_nonneg <;> dsimp only <;>
      linarith [norm_nonneg u, norm_nonneg v, norm_nonneg ℓ, hε.1]

/-- The fast field at the composite differs from the fast field of the layer equation by a second
difference, in the directions of the reduced curve and of the layer term `ℓ`. -/
private theorem exists_norm_fast_composite_sub_le
    (hg : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 2 g (x₀ t, h (x₀ t), 0))
    (hroot : ∀ t ∈ Icc 0 T, g (x₀ t, h (x₀ t), 0) = 0) {N : ℝ}
    (hP : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖((x₀ t, h (x₀ t), 0) : E × F × ℝ) - (x₀ s, h (x₀ s), 0)‖ ≤ N * |t - s|) :
    ∃ G ≥ (0 : ℝ), ∃ R > (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ ℓ : F, ‖ℓ‖ ≤ R →
      ‖g (x₀ t, h (x₀ t) + ℓ, 0) - g (x₀ 0, h (x₀ 0) + ℓ, 0)‖ ≤ G * (t * ‖ℓ‖) := by
  obtain ⟨K, hK, δ, hδ, hsecond⟩ :=
    (isCompact_Icc.image_of_continuousOn
      (continuousOn_of_forall_norm_sub_le hP)).exists_norm_image_add_sub_sub_le (g := g)
      (forall_mem_image.2 hg)
  refine ⟨K * |N|, by positivity, δ, hδ, fun t ht ℓ hℓ ↦ ?_⟩
  have hT : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 (ht.1.trans ht.2)
  have hw : ‖((0, ℓ, 0) : E × F × ℝ)‖ = ‖ℓ‖ := by simp [Prod.norm_def]
  have h1 := hsecond _ (mem_image_of_mem _ ht) _ (mem_image_of_mem _ hT) (0, ℓ, 0)
    (hw.trans_le hℓ)
  simp only [Prod.mk_add_mk, add_zero, hroot t ht, hroot 0 hT, sub_zero, hw] at h1
  have hNt : ‖((x₀ t, h (x₀ t), 0) : E × F × ℝ) - (x₀ 0, h (x₀ 0), 0)‖ ≤ |N| * t := by
    refine (hP 0 hT t ht).trans ?_
    rw [sub_zero, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_right (le_abs_self N) ht.1
  calc _ ≤ K * (|N| * t) * ‖ℓ‖ := h1.trans (by gcongr)
    _ = _ := by ring

/-- The linearization of the fast field at the composite: `u`, `v` are the errors and `ℓ` the
layer term. -/
private theorem exists_norm_fast_sub_composite_le
    (hg : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 g (x₀ t, h (x₀ t), 0))
    (hPc : ContinuousOn (fun t ↦ ((x₀ t, h (x₀ t), 0) : E × F × ℝ)) (Icc 0 T)) :
    ∃ G ≥ (0 : ℝ), ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ (u : E) (v ℓ : F),
      ∀ ε ∈ Icc 0 R, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖ℓ‖ ≤ R →
      ‖g (x₀ t + u, h (x₀ t) + ℓ + v, ε) - g (x₀ t, h (x₀ t) + ℓ, 0) -
        fastJacobian g h (x₀ t) v‖ ≤ η * ‖v‖ + G * (‖u‖ + ε) := by
  have hQ := isCompact_Icc.image_of_continuousOn hPc
  have hQg : ∀ x ∈ (fun t ↦ ((x₀ t, h (x₀ t), 0) : E × F × ℝ)) '' Icc 0 T, ContDiffAt ℝ 1 g x :=
    forall_mem_image.2 hg
  obtain ⟨G₁, hG₁⟩ := hQ.exists_bound_of_continuousOn (f := fderiv ℝ g) fun x hx ↦
    ((hQg x hx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  refine ⟨1 + |G₁|, by positivity, fun η hη ↦ ?_⟩
  obtain ⟨δ, hδ, happ⟩ := hQ.exists_approximatesLinearOn_ball
    (fun x hx ↦ (hQg x hx).hasStrictFDerivAt_fderiv one_ne_zero)
    (c := min 1 η.toNNReal) (lt_min one_pos (Real.toNNReal_pos.2 hη))
  refine ⟨δ / 3, by positivity, fun t ht u v ℓ ε hε hu hv hℓ ↦ ?_⟩
  have hmem := mem_image_of_mem (fun t ↦ ((x₀ t, h (x₀ t), 0) : E × F × ℝ)) ht
  have hε' : ‖ε‖ = ε := Real.norm_of_nonneg hε.1
  have huε : ‖((u, 0, ε) : E × F × ℝ)‖ ≤ ‖u‖ + ε :=
    norm_prod_le_iff.2 ⟨by simp [hε.1], norm_prod_le_iff.2 ⟨by simp [add_nonneg, hε.1], by
      simp [hε']⟩⟩
  have hJ : fastJacobian g h (x₀ t) v = fderiv ℝ g (x₀ t, h (x₀ t), 0) (0, v, 0) := by
    simp [fastJacobian_eq_fderiv_comp ((hg t ht).differentiableAt one_ne_zero)]
  have hdiff : ((x₀ t + u, h (x₀ t) + ℓ + v, ε) : E × F × ℝ) - (x₀ t, h (x₀ t) + ℓ, 0) =
      (u, 0, ε) + (0, v, 0) := by simp
  have h1 := happ _ hmem (x₀ t + u, h (x₀ t) + ℓ + v, ε) (by
      have := norm_add_le ℓ v
      rw [mem_ball, dist_eq_norm, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.norm_def, Prod.norm_def,
        max_lt_iff, max_lt_iff]
      exact ⟨by simpa using hu.trans_lt (by linarith),
        by simpa [add_assoc] using this.trans_lt (by linarith),
        by simpa [hε'] using hε.2.trans_lt (by linarith)⟩)
    (x₀ t, h (x₀ t) + ℓ, 0) (by
      rw [mem_ball, dist_eq_norm]
      simpa [Prod.norm_def, hδ] using hℓ.trans_lt (by linarith))
  rw [hdiff, map_add, ← hJ] at h1
  have h2 : ‖fderiv ℝ g (x₀ t, h (x₀ t), 0) (u, 0, ε)‖ ≤ |G₁| * (‖u‖ + ε) :=
    ContinuousLinearMap.le_of_opNorm_le_of_le _ ((hG₁ _ hmem).trans (le_abs_self _)) huε
  have h3 : ‖((u, 0, ε) : E × F × ℝ) + (0, v, 0)‖ ≤ ‖u‖ + ε + ‖v‖ :=
    (norm_add_le _ _).trans (add_le_add huε (by simp [Prod.norm_def]))
  have hc1 : ((min 1 η.toNNReal : NNReal) : ℝ) ≤ 1 := by exact_mod_cast min_le_left _ _
  have hcη : ((min 1 η.toNNReal : NNReal) : ℝ) ≤ η :=
    (NNReal.coe_le_coe.2 (min_le_right _ _)).trans_eq (Real.coe_toNNReal η hη.le)
  have hu0 : 0 ≤ ‖u‖ + ε := add_nonneg (norm_nonneg u) hε.1
  rw [← sub_sub, sub_right_comm] at h1
  calc _ ≤ (min 1 η.toNNReal : NNReal) * (‖u‖ + ε + ‖v‖) + |G₁| * (‖u‖ + ε) :=
        (norm_le_norm_sub_add _ _).trans (add_le_add (h1.trans (by gcongr)) h2)
    _ ≤ (1 * (‖u‖ + ε) + η * ‖v‖) + |G₁| * (‖u‖ + ε) := by rw [mul_add]; gcongr
    _ = _ := by ring

/-- The fast field near the reduced curve: `u`, `v` are the errors and `ℓ` the layer term. The
difference to the fast field of the layer equation is the fast Jacobian applied to `v`, up to a
small multiple of `‖v‖` and a multiple of `‖u‖ + ε + t ‖ℓ‖`. -/
private theorem exists_norm_fast_sub_le (hg : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 2 g (x₀ t, h (x₀ t), 0))
    (hroot : ∀ t ∈ Icc 0 T, g (x₀ t, h (x₀ t), 0) = 0) {N : ℝ}
    (hP : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖((x₀ t, h (x₀ t), 0) : E × F × ℝ) - (x₀ s, h (x₀ s), 0)‖ ≤ N * |t - s|) :
    ∃ G ≥ (0 : ℝ), ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ (u : E) (v ℓ : F),
      ∀ ε ∈ Icc 0 R, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖ℓ‖ ≤ R →
      ‖g (x₀ t + u, h (x₀ t) + ℓ + v, ε) - g (x₀ 0, h (x₀ 0) + ℓ, 0) -
        fastJacobian g h (x₀ t) v‖ ≤ η * ‖v‖ + G * (‖u‖ + ε + t * ‖ℓ‖) := by
  obtain ⟨G₁, hG₁, R₁, hR₁, h1⟩ := exists_norm_fast_composite_sub_le hg hroot hP
  obtain ⟨G₂, hG₂, h2⟩ :=
    exists_norm_fast_sub_composite_le (fun t ht ↦ (hg t ht).of_le one_le_two)
      (continuousOn_of_forall_norm_sub_le hP)
  refine ⟨G₁ + G₂, by positivity, fun η hη ↦ ?_⟩
  obtain ⟨R₂, hR₂, h2⟩ := h2 η hη
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, fun t ht u v ℓ ε hε hu hv hℓ ↦ ?_⟩
  have h1 := h1 t ht ℓ (hℓ.trans (min_le_left _ _))
  have h2 := h2 t ht u v ℓ ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ (hu.trans (min_le_right _ _))
    (hv.trans (min_le_right _ _)) (hℓ.trans (min_le_right _ _))
  have h3 : 0 ≤ G₁ * (‖u‖ + ε) := mul_nonneg hG₁ (add_nonneg (norm_nonneg u) hε.1)
  have h4 : 0 ≤ G₂ * (t * ‖ℓ‖) := mul_nonneg hG₂ (mul_nonneg ht.1 (norm_nonneg ℓ))
  rw [show g (x₀ t + u, h (x₀ t) + ℓ + v, ε) - g (x₀ 0, h (x₀ 0) + ℓ, 0) -
      fastJacobian g h (x₀ t) v = (g (x₀ t + u, h (x₀ t) + ℓ + v, ε) -
        g (x₀ t, h (x₀ t) + ℓ, 0) - fastJacobian g h (x₀ t) v) +
      (g (x₀ t, h (x₀ t) + ℓ, 0) - g (x₀ 0, h (x₀ 0) + ℓ, 0)) by abel]
  exact (norm_add_le _ _).trans (by linarith)

/-- The fast Jacobian along the reduced curve is Lipschitz in time. -/
private theorem exists_norm_fastJacobian_sub_le
    (hg : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 2 g (x₀ t, h (x₀ t), 0)) {N : ℝ}
    (hP : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖((x₀ t, h (x₀ t), 0) : E × F × ℝ) - (x₀ s, h (x₀ s), 0)‖ ≤ N * |t - s|) :
    ∃ q : ℝ, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T,
      ‖fastJacobian g h (x₀ t) - fastJacobian g h (x₀ t')‖ ≤ q * |t - t'| := by
  obtain ⟨K, δ, -, hK⟩ := (isCompact_Icc.image_of_continuousOn
    (continuousOn_of_forall_norm_sub_le hP)).exists_lipschitzOnWith_cthickening (f := fderiv ℝ g)
    (forall_mem_image.2 fun t ht ↦
      ((hg t ht).fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith)
  let J := ContinuousLinearMap.inr ℝ E (F × ℝ) ∘L ContinuousLinearMap.inl ℝ F ℝ
  have hmem (t : ℝ) (ht : t ∈ Icc 0 T) := self_subset_cthickening (δ := δ) _
    (mem_image_of_mem (fun t ↦ ((x₀ t, h (x₀ t), 0) : E × F × ℝ)) ht)
  refine ⟨K * N * ‖J‖, fun t ht t' ht' ↦ ?_⟩
  rw [fastJacobian_eq_fderiv_comp ((hg t ht).differentiableAt two_ne_zero),
    fastJacobian_eq_fderiv_comp ((hg t' ht').differentiableAt two_ne_zero),
    ← ContinuousLinearMap.sub_comp]
  calc _ ≤ K * (N * |t - t'|) * ‖J‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        gcongr
        exact (hK.norm_sub_le (hmem t ht) (hmem t' ht')).trans (by gcongr; exact hP t' ht' t ht))
    _ = _ := by ring

/-- The bound for the slow error: if `‖u'‖ ≤ L (‖u‖ + φ) + β`, where `φ` is controlled by the
supremum of `‖u‖` over the past and `β` has a primitive `J` that grows by at most `D`, then
`u` grows at most by a constant factor and a constant multiple of the data. -/
private theorem norm_le_of_norm_deriv_le_of_forall_le {u u' : ℝ → E} {φ β J : ℝ → ℝ}
    {a b L K P D : ℝ} (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hu' : ∀ t ∈ Icc a b, ‖u' t‖ ≤ L * (‖u t‖ + φ t) + β t)
    (hJ : ∀ t, HasDerivAt J (β t) t) (hJD : ∀ t ∈ Icc a b, J t - J a ≤ D)
    (hφ : ∀ t ∈ Icc a b, ∀ B : ℝ, (∀ σ ∈ Icc a t, ‖u σ‖ ≤ B) → φ t ≤ K * (B + P)) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ 2 * (‖u a‖ + L * K * P * (b - a) + D) *
      Real.exp ((2 * L * (1 + K) + 1) * (t - a)) := by
  intro t ht
  have huc : ContinuousOn u (Icc a b) := fun t ht ↦ (hu t ht).continuousWithinAt
  have hD : 0 ≤ D := (sub_self (J a)).symm.trans_le (hJD a (left_mem_Icc.2 (ht.1.trans ht.2)))
  have hba : 0 ≤ b - a := sub_nonneg.2 (ht.1.trans ht.2)
  have hK : 0 ≤ K := by
    by_contra! hK
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
    have h1 := hφ t ht (max M ((φ t - 1) / K - P)) fun σ hσ ↦
      (hM σ ⟨hσ.1, hσ.2.trans ht.2⟩).trans (le_max_left _ _)
    have h2 := mul_le_mul_of_nonpos_left (le_max_right M ((φ t - 1) / K - P)) hK.le
    rw [mul_sub, mul_div_cancel₀ _ hK.ne] at h2
    linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 2 * L * (1 + K) + 1 := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  rw [← hΛ]
  have h := le_two_mul_exp_add_of_forall_le (φ := fun t ↦ ‖u t‖) (c := -Λ) (Q := 0)
    (P := ‖u a‖ + L * K * P * (b - a) + D) ht.1 (huc.mono (Icc_subset_Icc_right ht.2)).norm
    (by positivity) fun τ hτ M hM huM ↦ ?_
  · simpa using h
  simp only [neg_neg, add_zero] at huM ⊢
  have hsub : Icc a τ ⊆ Icc a b := Icc_subset_Icc_right (hτ.2.trans ht.2)
  have hB (σ : ℝ) : HasDerivAt (fun σ ↦ ‖u a‖ + M / 2 * Real.exp (Λ * (σ - a)) +
      L * K * P * (σ - a) + (J σ - J a))
      (M / 2 * (Real.exp (Λ * (σ - a)) * Λ) + L * K * P + β σ) σ := by
    have h1 := (((hasDerivAt_id σ).sub_const a).const_mul Λ).exp.const_mul (M / 2)
    have h2 := ((hasDerivAt_id σ).sub_const a).const_mul (L * K * P)
    simpa using ((h1.const_add ‖u a‖).fun_add h2).fun_add ((hJ σ).sub_const (J a))
  have hexp {σ : ℝ} (hσ : a ≤ σ) : 1 ≤ Real.exp (Λ * (σ - a)) :=
    Real.one_le_exp (mul_nonneg hΛ0.le (sub_nonneg.2 hσ))
  have hbound (σ : ℝ) (hσ : σ ∈ Ico a τ) :
      ‖u' σ‖ ≤ M / 2 * (Real.exp (Λ * (σ - a)) * Λ) + L * K * P + β σ := by
    have hσ' := Ico_subset_Icc_self hσ
    have h1 := hφ σ (hsub hσ') (M * Real.exp (Λ * (σ - a))) fun σ' hσ'' ↦
      (huM σ' ⟨hσ''.1, hσ''.2.trans hσ'.2⟩).trans (by gcongr; exact hσ''.2)
    calc ‖u' σ‖ ≤ L * (‖u σ‖ + φ σ) + β σ := hu' σ (hsub hσ')
      _ ≤ L * (M * Real.exp (Λ * (σ - a)) + K * (M * Real.exp (Λ * (σ - a)) + P)) + β σ := by
          gcongr
          exact huM σ hσ'
      _ = M / 2 * (Real.exp (Λ * (σ - a)) * (2 * L * (1 + K))) + L * K * P + β σ := by ring
      _ ≤ _ := by gcongr; linarith
  have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary (huc.mono hsub)
    (fun σ hσ ↦ (hu σ (hsub (Ico_subset_Icc_self hσ))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hσ.1, hσ.2.trans_le (hτ.2.trans ht.2)⟩))
    (by simpa using div_nonneg hM zero_le_two) hB hbound (right_mem_Icc.2 hτ.1)
  have h1 : L * K * P * (τ - a) ≤ L * K * P * (b - a) := by
    gcongr; exact hτ.2.trans ht.2
  calc ‖u τ‖ ≤ (‖u a‖ + L * K * P * (b - a) + D) * 1 + M / 2 * Real.exp (Λ * (τ - a)) := by
        linarith [hJD τ (hsub (right_mem_Icc.2 hτ.1))]
    _ ≤ _ := by rw [add_mul _ (M / 2)]; gcongr; exact hexp hτ.1

/-- `t e^{-c t / ε}` is `O(ε)`, uniformly in `t`. -/
private theorem mul_exp_neg_mul_div_le {c ε t : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    t * Real.exp (-c * (t / ε)) ≤ ε / c := by
  have h : c * (t / ε) * Real.exp (-(c * (t / ε))) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.2 (by norm_num))
  calc t * Real.exp (-c * (t / ε)) = ε / c * (c * (t / ε) * Real.exp (-(c * (t / ε)))) := by
        rw [neg_mul]; field_simp
    _ ≤ ε / c := mul_le_of_le_one_right (by positivity) h

/-- The equation for the fast error `v = y - h (x₀) - (Y (· / ε) - h (x₀ 0))`: it is a linear
equation with the coefficient `A`, any family of operators, and a remainder. -/
private theorem hasDerivWithinAt_fast_error {A : ℝ → F →L[ℝ] F} {k' : ℝ → F} {γ : ℝ → E × F}
    {ε s t : ℝ} (hε : 0 < ε) (hs : 0 ≤ s)
    (hk : ∀ σ ∈ Icc s t, HasDerivWithinAt (fun σ ↦ h (x₀ σ)) (k' σ) (Icc s t) σ)
    (hY : IsIntegralCurveOn Y (fun _ y ↦ g (x₀ 0, y, 0)) (Ici 0))
    (hγ : IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc s t)) :
    ∀ σ ∈ Icc s t, HasDerivWithinAt
      (fun σ ↦ (γ σ).2 - h (x₀ σ) - (Y (σ / ε) - h (x₀ 0)))
      (ε⁻¹ • (A σ ((γ σ).2 - h (x₀ σ) - (Y (σ / ε) - h (x₀ 0))) +
        (g ((γ σ).1, (γ σ).2, ε) - g (x₀ 0, Y (σ / ε), 0) -
          A σ ((γ σ).2 - h (x₀ σ) - (Y (σ / ε) - h (x₀ 0))) - ε • k' σ))) (Icc s t) σ := by
  intro σ hσ
  have hYε : HasDerivWithinAt (fun σ ↦ Y (σ / ε)) (ε⁻¹ • g (x₀ 0, Y (σ / ε), 0)) (Icc s t) σ := by
    simpa [Function.comp_def] using (hY (σ / ε) (div_nonneg (hs.trans hσ.1) hε.le)).scomp σ
      ((hasDerivWithinAt_id σ (Icc s t)).div_const ε)
      fun σ hσ ↦ div_nonneg (hs.trans hσ.1) hε.le
  refine (((hγ.hasDerivWithinAt_snd_slowFastField hσ).sub (hk σ hσ)).sub
    (hYε.sub_const _)).congr_deriv ?_
  rw [← add_sub_assoc, add_sub_cancel, smul_sub, smul_sub, inv_smul_smul₀ hε.ne']
  abel

omit [NormedSpace ℝ E] in
/-- The remainder in the equation for the fast error is continuous. -/
private theorem continuousOn_fast_remainder {A : ℝ → F →L[ℝ] F} {k' v : ℝ → F} {γ : ℝ → E × F}
    {ε s t : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) (hg : Continuous g) (hA : ContinuousOn A (Icc s t))
    (hk' : ContinuousOn k' (Icc s t)) (hv : ContinuousOn v (Icc s t))
    (hY : ContinuousOn Y (Ici 0)) (hγ : ContinuousOn γ (Icc s t)) :
    ContinuousOn (fun σ ↦ g ((γ σ).1, (γ σ).2, ε) - g (x₀ 0, Y (σ / ε), 0) - A σ (v σ) -
      ε • k' σ) (Icc s t) := by
  have hYc : ContinuousOn (fun σ ↦ Y (σ / ε)) (Icc s t) := hY.comp
    (continuous_id.div_const ε).continuousOn fun σ hσ ↦ div_nonneg (hs.trans hσ.1) hε
  exact (((hg.comp_continuousOn (hγ.fst.prodMk (hγ.snd.prodMk continuousOn_const))).sub
    (hg.comp_continuousOn (continuousOn_const.prodMk (hYc.prodMk continuousOn_const)))).sub
      (hA.clm_apply hv)).sub (hk'.const_smul ε)

/-- The arithmetic of the bound for the fast error: `V` is the maximum of the fast error, `V₀` its
initial value, and `B` bounds the slow error. -/
private theorem le_mul_of_le_exp_mul_add {C μ M c G N ε B V V₀ e : ℝ} (hC : 0 < C) (hμ : 0 < μ)
    (hM : 0 ≤ M) (hc : 0 < c) (hG : 0 ≤ G) (hN : 0 ≤ N) (hε : 0 < ε) (hB : 0 ≤ B) (hV₀ : 0 ≤ V₀)
    (he : e ≤ 1)
    (h : V ≤ 2 * C * e * V₀ +
      2 * C * (μ / (4 * C) * V + (G * (B + ε + M * (ε / c)) + N * ε)) / μ) :
    V ≤ (4 * C + 4 * C / μ * (G * (1 + M / c) + N)) * (B + (V₀ + ε)) := by
  obtain ⟨W, hW⟩ : ∃ W, W = G * (1 + M / c) + N := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have h1 : 2 * C * e * V₀ ≤ 2 * C * 1 * V₀ := by gcongr
  have h2 : 2 * C * (μ / (4 * C) * V + (G * (B + ε + M * (ε / c)) + N * ε)) / μ =
      V / 2 + 2 * C / μ * (G * (B + ε + M * (ε / c)) + N * ε) := by field_simp; ring
  have h3 : G * (B + ε + M * (ε / c)) + N * ε ≤ W * (B + ε) := by
    calc _ ≤ G * (B + ε + M * (ε / c)) + N * ε + (G * (M / c) * B + N * B) :=
          le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [hW]; ring
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * C / μ)
  rw [← hW]
  calc V ≤ 4 * C * V₀ + 2 * (2 * C / μ * (W * (B + ε))) := by linarith
    _ ≤ 4 * C * V₀ + 2 * (2 * C / μ * (W * (B + ε))) + (4 * C * (B + ε) + 4 * C / μ * W * V₀) :=
        le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

/-- The remainder in the equation for the fast error, while all errors are small. The rate `η` is
as small as desired, and `V` and `B` bound the fast and the slow error. -/
private theorem norm_fast_remainder_le {k' y z Av ℓ v : F} {η G N M c ε σ u V B : ℝ}
    (hη : 0 ≤ η) (hG : 0 ≤ G) (hc : 0 < c) (hε : 0 < ε)
    (hfast : ‖y - z - Av‖ ≤ η * ‖v‖ + G * (u + ε + σ * ‖ℓ‖))
    (hℓ : ‖ℓ‖ ≤ M * Real.exp (-c * (σ / ε))) (hk' : ‖k'‖ ≤ N) (hv : ‖v‖ ≤ V) (hu : u ≤ B) :
    ‖y - z - Av - ε • k'‖ ≤ η * V + (G * (B + ε + M * (ε / c)) + N * ε) := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hℓ) (Real.exp_pos _)
  have h2 : σ * ‖ℓ‖ ≤ M * (ε / c) := by
    rcases le_total σ 0 with hσ | hσ
    · exact (mul_nonpos_of_nonpos_of_nonneg hσ (norm_nonneg _)).trans (by positivity)
    calc _ ≤ σ * (M * Real.exp (-c * (σ / ε))) := by gcongr
      _ = M * (σ * Real.exp (-c * (σ / ε))) := by ring
      _ ≤ _ := by gcongr; exact mul_exp_neg_mul_div_le hc hε
  have h3 : ‖ε • k'‖ ≤ N * ε := by
    rw [norm_smul, Real.norm_of_nonneg hε.le, mul_comm]
    gcongr
  calc _ ≤ η * ‖v‖ + G * (u + ε + σ * ‖ℓ‖) + N * ε :=
        (norm_sub_le _ _).trans (add_le_add hfast h3)
    _ ≤ η * V + G * (B + ε + M * (ε / c)) + N * ε := by gcongr
    _ = _ := add_assoc _ _ _

/-- The bound for the fast error after the initial layer: while all errors are small, the fast
error is controlled by its initial value, `ε`, and the supremum of the slow error over the past. -/
private theorem exists_eventually_norm_fast_error_le [CompleteSpace F] (hf : Continuous f)
    (hg : Continuous g) (hgU : ∀ x ∈ U, ContDiffAt ℝ 2 g (x, h x, 0))
    (hh : ContDiffOn ℝ 1 h U) (hroot : ∀ x ∈ U, g (x, h x, 0) = 0)
    (hstab : ∀ x ∈ U, Tendsto (fun σ : ℝ ↦ NormedSpace.exp (σ • fastJacobian g h x)) atTop (𝓝 0))
    (hx₀ : IsIntegralCurveOn x₀ (fun _ x ↦ f (x, h x, 0)) (Icc 0 T))
    (hx₀U : ∀ t ∈ Icc 0 T, x₀ t ∈ U)
    (hY : IsIntegralCurveOn Y (fun _ y ↦ g (x₀ 0, y, 0)) (Ici 0)) {M c : ℝ} (hc : 0 < c)
    (hYM : ∀ τ ∈ Ici (0 : ℝ), ‖Y τ - h (x₀ 0)‖ ≤ M * Real.exp (-c * τ)) :
    ∃ K ≥ (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc 0 T, ∀ γ : ℝ → E × F,
      IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc 0 T) →
      (∀ t ∈ Icc s T, ‖(γ t).1 - x₀ t‖ ≤ R ∧ ‖(γ t).2 - h (x₀ t) - (Y (t / ε) - h (x₀ 0))‖ ≤ R ∧
        ‖Y (t / ε) - h (x₀ 0)‖ ≤ R) →
      ∀ t ∈ Icc s T, ∀ B : ℝ, (∀ σ ∈ Icc s t, ‖(γ σ).1 - x₀ σ‖ ≤ B) →
        ‖(γ t).2 - h (x₀ t) - (Y (t / ε) - h (x₀ 0))‖ ≤
          K * (B + (‖(γ s).2 - h (x₀ s) - (Y (s / ε) - h (x₀ 0))‖ + ε)) := by
  obtain ⟨k', N, hN, hk'c, hk, hP⟩ :=
    exists_hasDerivWithinAt_criticalManifold_comp hf hh hx₀ hx₀U
  have hx₀c : ContinuousOn x₀ (Icc 0 T) := hx₀.continuousOn
  have hgT (t : ℝ) (ht : t ∈ Icc 0 T) := hgU _ (hx₀U t ht)
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hYM 0 self_mem_Ici)) (Real.exp_pos _)
  -- The fast Jacobian along the reduced curve is uniformly stable and Lipschitz in time.
  have hAc : ContinuousOn (fun t ↦ fastJacobian g h (x₀ t)) (Icc 0 T) :=
    (continuousOn_fastJacobian (fun x hx ↦ (hgU x hx).of_le one_le_two) hh.continuousOn).comp
      hx₀c hx₀U
  obtain ⟨C, ω, hC, hω, hdecay⟩ := isCompact_Icc.exists_norm_exp_smul_le hAc
    fun t ht ↦ hstab _ (hx₀U t ht)
  obtain ⟨μ, hμ, rfl⟩ : ∃ μ > 0, ω = 2 * μ := ⟨ω / 2, half_pos hω, by ring⟩
  obtain ⟨q, hq⟩ := exists_norm_fastJacobian_sub_le hgT hP
  obtain ⟨G, hG, hfast⟩ := exists_norm_fast_sub_le hgT (fun t ht ↦ hroot _ (hx₀U t ht)) hP
  obtain ⟨R, hR, hfast⟩ := hfast (μ / (4 * C)) (by positivity)
  refine ⟨4 * C + 4 * C / μ * (G * (1 + M / c) + N), by positivity, R, hR, ?_⟩
  have hsmall_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * C * q < μ ^ 2 / 2 :=
    ((continuous_mul_const C).mul_const q).continuousWithinAt.eventually_lt_const (by
      simpa using pow_pos hμ 2)
  filter_upwards [Ioo_mem_nhdsGT hR, hsmall_ev] with ε ⟨hε, hεR⟩ hεq s hs γ hγ hsmall t ht B hB
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs.1 ht.2
  have hvd := hasDerivWithinAt_fast_error (A := fun σ ↦ fastJacobian g h (x₀ σ)) hε hs.1
    (fun σ hσ ↦ (hk σ (hsub hσ)).1.mono hsub) hY (hγ.mono hsub)
  have hvc : ContinuousOn _ (Icc s t) := fun σ hσ ↦ (hvd σ hσ).continuousWithinAt
  have hrc := continuousOn_fast_remainder (x₀ := x₀) hε.le hs.1 hg (hAc.mono hsub) (hk'c.mono hsub)
    hvc hY.continuousOn (hγ.continuousOn.mono hsub)
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht.1) hvc.norm
  have hr (σ : ℝ) (hσ : σ ∈ Icc s t) := by
    obtain ⟨hu, hv, hℓ⟩ := hsmall σ ⟨hσ.1, hσ.2.trans ht.2⟩
    have h1 := hfast σ (hsub hσ) _ _ _ ε ⟨hε.le, hεR.le⟩ hu hv hℓ
    rw [add_sub_cancel, add_sub_cancel, add_assoc, add_sub_cancel, add_sub_cancel] at h1
    exact norm_fast_remainder_le (by positivity) hG hc hε h1
      (hYM _ (div_nonneg (hs.1.trans hσ.1) hε.le)) (hk σ (hsub hσ)).2 (hmax hσ) (hB σ hσ)
  have hslow := norm_le_of_slowlyVarying hμ hε
    (fun σ hσ ↦ by simpa only [neg_mul] using hdecay σ (hsub hσ))
    (fun σ hσ σ' hσ' ↦ hq σ (hsub hσ) σ' (hsub hσ')) hεq.le hrc hr hvd s
    (left_mem_Icc.2 ht.1) τ hτ
  refine (hmax (right_mem_Icc.2 ht.1)).trans (le_mul_of_le_exp_mul_add hC hμ hM hc hG hN hε
    ((norm_nonneg _).trans (hB s (left_mem_Icc.2 ht.1))) (norm_nonneg _) ?_ hslow)
  exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hμ.le) (sub_nonneg.2 hτ.1)) hε.le)

/-- The forcing `M e^{-c t / ε} + ε` of the slow equation has a primitive which grows by at most
`(M / c + T) ε` on `[0, T]`. -/
private theorem exists_primitive_layer_forcing {M c ε : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hε : 0 < ε) :
    ∃ J : ℝ → ℝ, (∀ t, HasDerivAt J (M * Real.exp (-c * (t / ε)) + ε) t) ∧
      ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, J t - J s ≤ (M / c + T) * ε := by
  refine ⟨fun t ↦ -(M * (ε / c)) * Real.exp (-c * (t / ε)) + ε * t, fun t ↦ ?_,
    fun s hs t ht ↦ ?_⟩
  · refine (((((hasDerivAt_id t).div_const ε).const_mul (-c)).exp.const_mul
      (-(M * (ε / c)))).add ((hasDerivAt_id t).const_mul ε)).congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
  · have h1 : M * (ε / c) * Real.exp (-c * (s / ε)) ≤ M * (ε / c) :=
      mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hc.le) (div_nonneg hs.1 hε.le)))
    have h2 : 0 ≤ M * (ε / c) * Real.exp (-c * (t / ε)) := by positivity
    have h3 : ε * t ≤ ε * T := mul_le_mul_of_nonneg_left ht.2 hε.le
    have h4 : 0 ≤ ε * s := mul_nonneg hε.le hs.1
    have h5 : (M / c + T) * ε = M * (ε / c) + ε * T := by ring
    linarith

/-- The arithmetic of the bound for the slow error: a bound linear in the initial errors `u₀`, `v₀`
and `ε`, with a constant independent of the lengths `r, r' ≤ T`. -/
private theorem two_mul_mul_exp_le {L K₁ D ε r r' u₀ v₀ : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hK₁ : 0 ≤ K₁) (hD : 0 ≤ D) (hε : 0 ≤ ε) (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hr : r ≤ T)
    (hr' : r' ≤ T) :
    2 * (u₀ + L * K₁ * (v₀ + ε) * r + L * (D * ε)) * Real.exp ((2 * L * (1 + K₁) + 1) * r') ≤
      2 * (1 + L * K₁ * T + L * D) * Real.exp ((2 * L * (1 + K₁) + 1) * T) * (u₀ + v₀ + ε) := by
  set Θ := Real.exp ((2 * L * (1 + K₁) + 1) * T)
  calc _ ≤ 2 * (u₀ + L * K₁ * (v₀ + ε) * T + L * (D * ε)) * Θ := by simp only [Θ]; gcongr
    _ ≤ 2 * (u₀ + L * K₁ * (v₀ + ε) * T + L * (D * ε)) * Θ +
        2 * (v₀ + ε + L * K₁ * T * u₀ + L * D * (u₀ + v₀)) * Θ :=
        le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

/-- The error bound after the initial layer: while the errors and the layer term are small, the
errors are controlled by their initial values and `ε`. -/
private theorem exists_eventually_norm_error_le [CompleteSpace F] (hf : LocallyLipschitz f)
    (hg : Continuous g) (hgU : ∀ x ∈ U, ContDiffAt ℝ 2 g (x, h x, 0))
    (hh : ContDiffOn ℝ 1 h U) (hroot : ∀ x ∈ U, g (x, h x, 0) = 0)
    (hstab : ∀ x ∈ U, Tendsto (fun σ : ℝ ↦ NormedSpace.exp (σ • fastJacobian g h x)) atTop (𝓝 0))
    (hx₀ : IsIntegralCurveOn x₀ (fun _ x ↦ f (x, h x, 0)) (Icc 0 T))
    (hx₀U : ∀ t ∈ Icc 0 T, x₀ t ∈ U)
    (hY : IsIntegralCurveOn Y (fun _ y ↦ g (x₀ 0, y, 0)) (Ici 0)) {M c : ℝ} (hc : 0 < c)
    (hYM : ∀ τ ∈ Ici (0 : ℝ), ‖Y τ - h (x₀ 0)‖ ≤ M * Real.exp (-c * τ)) :
    ∃ K ≥ (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc 0 T, ∀ γ : ℝ → E × F,
      IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc 0 T) →
      (∀ t ∈ Icc s T, ‖(γ t).1 - x₀ t‖ ≤ R ∧ ‖(γ t).2 - h (x₀ t) - (Y (t / ε) - h (x₀ 0))‖ ≤ R ∧
        ‖Y (t / ε) - h (x₀ 0)‖ ≤ R) →
      ∀ t ∈ Icc s T,
        ‖(γ t).1 - x₀ t‖ ≤ K * (‖(γ s).1 - x₀ s‖ +
          ‖(γ s).2 - h (x₀ s) - (Y (s / ε) - h (x₀ 0))‖ + ε) ∧
        ‖(γ t).2 - h (x₀ t) - (Y (t / ε) - h (x₀ 0))‖ ≤ K * (‖(γ s).1 - x₀ s‖ +
          ‖(γ s).2 - h (x₀ s) - (Y (s / ε) - h (x₀ 0))‖ + ε) := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨0, le_rfl, 1, one_pos, .of_forall fun ε s hs ↦ by simp [Icc_eq_empty_of_lt hT] at hs⟩
  obtain ⟨K₁, hK₁, R₁, hR₁, hfast⟩ := exists_eventually_norm_fast_error_le hf.continuous hg hgU
    hh hroot hstab hx₀ hx₀U hY hc hYM
  have hx₀c : ContinuousOn x₀ (Icc 0 T) := hx₀.continuousOn
  obtain ⟨L, hL, R₂, hR₂, hslow⟩ := exists_norm_slow_sub_le (h := h) hf
    (hx₀c.prodMk ((hh.continuousOn.comp hx₀c hx₀U).prodMk continuousOn_const))
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hYM 0 self_mem_Ici)) (Real.exp_pos _)
  -- The growth factor and the constant of the slow error, then of the fast error.
  let K₂ := 2 * (1 + L * K₁ * T + L * (M / c + T)) * Real.exp ((2 * L * (1 + K₁) + 1) * T)
  refine ⟨K₂ + K₁ * (K₂ + 1), by positivity, min R₁ R₂, lt_min hR₁ hR₂, ?_⟩
  filter_upwards [hfast, Ioc_mem_nhdsGT (lt_min hR₁ hR₂)] with ε hfast ⟨hε, hεR⟩ s hs γ hγ hsmall
  set v₀ := ‖(γ s).2 - h (x₀ s) - (Y (s / ε) - h (x₀ 0))‖
  set u₀ := ‖(γ s).1 - x₀ s‖
  have hu₀ : 0 ≤ u₀ := norm_nonneg _
  have hv₀ : 0 ≤ v₀ := norm_nonneg _
  have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc_left hs.1
  have hφ := hfast s hs γ hγ fun t ht ↦
    ⟨(hsmall t ht).1.trans (min_le_left _ _), (hsmall t ht).2.1.trans (min_le_left _ _),
      (hsmall t ht).2.2.trans (min_le_left _ _)⟩
  obtain ⟨J, hJ, hJD⟩ := exists_primitive_layer_forcing (T := T) hM hc hε
  have hu := norm_le_of_norm_deriv_le_of_forall_le (u := fun t ↦ (γ t).1 - x₀ t) hL
    (add_nonneg hv₀ hε.le)
    (fun t ht ↦ (((hγ.hasDerivWithinAt_fst_slowFastField (hsub ht)).sub
      (hx₀ t (hsub ht))).mono hsub)) (fun t ht ↦ ?_) (fun t ↦ (hJ t).const_mul L)
    (D := L * ((M / c + T) * ε)) (fun t ht ↦ ?_) hφ
  · have hu' (t : ℝ) (ht : t ∈ Icc s T) : ‖(γ t).1 - x₀ t‖ ≤ K₂ * (u₀ + v₀ + ε) := by
      exact (hu t ht).trans (two_mul_mul_exp_le (D := M / c + T) hT hL hK₁ (by positivity)
        hε.le hu₀ hv₀ (sub_le_self T hs.1) ((sub_le_self t hs.1).trans ht.2))
    refine fun t ht ↦ ⟨(hu' t ht).trans ?_, ?_⟩
    · gcongr
      exact le_add_of_nonneg_right (by positivity)
    · refine (hφ t ht _ fun σ hσ ↦ hu' σ ⟨hσ.1, hσ.2.trans ht.2⟩).trans ?_
      have h1 : 0 ≤ K₂ * (u₀ + v₀ + ε) + K₁ * u₀ := by positivity
      linarith
  · obtain ⟨h1, h2, h3⟩ := hsmall t ht
    have h := hslow t (hsub ht) ((γ t).1 - x₀ t) _ (Y (t / ε) - h (x₀ 0)) ε
      ⟨hε.le, hεR.trans (min_le_right _ _)⟩ (h1.trans (min_le_right _ _))
      (h2.trans (min_le_right _ _)) (h3.trans (min_le_right _ _))
    rw [add_sub_cancel, add_assoc, add_sub_cancel, add_sub_cancel] at h
    have h4 := mul_le_mul_of_nonneg_left (hYM (t / ε) (div_nonneg (hs.1.trans ht.1) hε.le)) hL
    linarith
  · rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hJD s hs t ht) hL

variable [CompleteSpace E] [CompleteSpace F]

/-- The errors of the composite approximation are `O(ε)` during the initial layer, that is, up to
a time `ε S`. -/
private theorem exists_eventually_norm_error_le_of_mem_Icc_mul (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz g) (hh : ContDiffOn ℝ 1 h U) (hT : 0 < T)
    (hx₀ : IsIntegralCurveOn x₀ (fun _ x ↦ f (x, h x, 0)) (Icc 0 T))
    (hx₀U : ∀ t ∈ Icc 0 T, x₀ t ∈ U)
    (hY : IsIntegralCurveOn Y (fun _ y ↦ g (x₀ 0, y, 0)) (Ici 0)) (S : ℝ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * S < T ∧ ∀ γ : ℝ → E × F, γ 0 = (x₀ 0, Y 0) →
      IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc 0 T) → ∀ t ∈ Icc 0 (ε * S),
        ‖(γ t).1 - x₀ t‖ ≤ K * ε ∧ ‖(γ t).2 - h (x₀ t) - (Y (t / ε) - h (x₀ 0))‖ ≤ K * ε := by
  rcases lt_or_ge S 0 with hS | hS
  · refine ⟨0, le_rfl, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hεS : ε * S < 0 := mul_neg_of_pos_of_neg hε hS
    exact ⟨hεS.trans hT, fun γ _ _ t ht ↦ absurd (ht.1.trans ht.2) hεS.not_ge⟩
  obtain ⟨K₂, hK₂, hlayer⟩ := hf.exists_isIntegralCurveOn_slowFastField_and_dist_le hg hS
    (hY.mono Icc_subset_Ici_self)
  obtain ⟨-, N, hN, -, -, hP⟩ :=
    exists_hasDerivWithinAt_criticalManifold_comp hf.continuous hh hx₀ hx₀U
  refine ⟨K₂ + N * S, by positivity, ?_⟩
  filter_upwards [hlayer, self_mem_nhdsWithin,
    (continuous_mul_const S).continuousWithinAt.eventually_lt_const ((zero_mul S).trans_lt hT)]
    with ε hlayer (_ : 0 < ε) hεS
  refine ⟨hεS, fun γ hγ0 hγ t ht ↦ ?_⟩
  have h1 := hlayer.2 γ hγ0 (hγ.mono (Icc_subset_Icc_right hεS.le)) t ht
  have h2 := hP t ⟨ht.1, ht.2.trans hεS.le⟩ 0 (left_mem_Icc.2 hT.le)
  rw [zero_sub, abs_neg, abs_of_nonneg ht.1] at h2
  have h3 : N * t ≤ N * S * ε := by
    calc N * t ≤ N * (ε * S) := by gcongr; exact ht.2
      _ = _ := by ring
  rw [dist_eq_norm] at h1
  obtain ⟨h1x, h1y⟩ := norm_prod_le_iff.1 h1
  obtain ⟨h2x, h2y⟩ := norm_prod_le_iff.1 h2
  have h2y' := (norm_prod_le_iff.1 h2y).1
  dsimp only [Prod.fst_sub, Prod.snd_sub] at h1x h1y h2x h2y'
  rw [add_mul]
  constructor
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (x₀ 0) _).trans (by linarith)
  · rw [show (γ t).2 - h (x₀ t) - (Y (t / ε) - h (x₀ 0)) =
      ((γ t).2 - Y (t / ε)) + (h (x₀ 0) - h (x₀ t)) by abel]
    exact (norm_add_le _ _).trans (by linarith)

/-- **The first-order composite approximation.** Let `f` and `g` be locally Lipschitz, and let
`y = h x` be a critical manifold over an open set `U`, with `h` continuous on `U`, along which `g`
is `C²` and whose fast Jacobians are exponentially stable. Let `x₀` solve the reduced equation
`x₀' = f (x₀, h x₀, 0)` on `[0, T]` inside `U`, and let the solution `Y` of the layer equation
`Y' = g (x₀ 0, Y, 0)` tend to `h (x₀ 0)`. Then there is a constant `K` such that, for all
sufficiently small `ε > 0`, every solution `(x, y)` of `x' = f`, `ε y' = g` on `[0, T]` from
`(x₀ 0, Y 0)` satisfies `‖x t - x₀ t‖ ≤ K ε` and
`‖y t - h (x₀ t) - (Y (t / ε) - h (x₀ 0))‖ ≤ K ε` for all `t ∈ [0, T]`. -/
theorem _root_.LocallyLipschitz.exists_eventually_norm_sub_composite_le
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (hU : IsOpen U)
    (hgU : ∀ x ∈ U, ContDiffAt ℝ 2 g (x, h x, 0))
    (hh : ContinuousOn h U) (hroot : ∀ x ∈ U, g (x, h x, 0) = 0)
    (hstab : ∀ x ∈ U, Tendsto (fun σ : ℝ ↦ NormedSpace.exp (σ • fastJacobian g h x)) atTop (𝓝 0))
    (hx₀ : IsIntegralCurveOn x₀ (fun _ x ↦ f (x, h x, 0)) (Icc 0 T))
    (hx₀U : ∀ t ∈ Icc 0 T, x₀ t ∈ U)
    (hY : IsIntegralCurveOn Y (fun _ y ↦ g (x₀ 0, y, 0)) (Ici 0))
    (hlim : Tendsto Y atTop (𝓝 (h (x₀ 0)))) :
    ∃ K : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → E × F, γ 0 = (x₀ 0, Y 0) →
      IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc 0 T) → ∀ t ∈ Icc 0 T,
        ‖(γ t).1 - x₀ t‖ ≤ K * ε ∧ ‖(γ t).2 - h (x₀ t) - (Y (t / ε) - h (x₀ 0))‖ ≤ K * ε := by
  rcases le_or_gt T 0 with hT | hT
  · refine ⟨0, .of_forall fun ε γ hγ0 _ t ht ↦ ?_⟩
    simp [le_antisymm (ht.2.trans hT) ht.1, hγ0]
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hgU1 (x : E) (hx : x ∈ U) := (hgU x hx).of_le one_le_two
  have hh1 := contDiffOn_of_tendsto_exp_smul_fastJacobian hgU1 hh hroot hstab
  obtain ⟨M, c, hc, hYM⟩ := HasFDerivAt.exists_norm_sub_le_mul_exp_of_tendsto
    ((hgU1 _ (hx₀U 0 h0)).differentiableAt one_ne_zero).hasFDerivAt_fastJacobian
    (hstab _ (hx₀U 0 h0)) hY hlim
  obtain ⟨K₁, hK₁, R, hR, hlate⟩ := exists_eventually_norm_error_le hf hg.continuous hgU hh1
    hroot hstab hx₀ hx₀U hY hc hYM
  -- After a fast time `S` the layer term is small.
  obtain ⟨S, hSR⟩ := eventually_atTop.1 ((hlim.eventually (closedBall_mem_nhds _ hR)).and
    (eventually_ge_atTop 0))
  have hS : 0 ≤ S := (hSR S le_rfl).2
  obtain ⟨K₃, hK₃, hlayer⟩ :=
    exists_eventually_norm_error_le_of_mem_Icc_mul hf hg hh1 hT hx₀ hx₀U hY S
  refine ⟨K₃ + K₁ * (2 * K₃ + 1), ?_⟩
  have htik := hf.eventually_exists_isIntegralCurveOn_slowFastField_and_norm_sub_le hg hU hgU1 hh
    hroot hstab hx₀ hx₀U hY hlim hR
  filter_upwards [hlate, hlayer, htik, self_mem_nhdsWithin]
    with ε hlate ⟨hεS, hlayer⟩ htik hε γ hγ0 hγ
  have hε0 : 0 < ε := hε
  have hs : ε * S ∈ Icc 0 T := ⟨mul_nonneg hε0.le hS, hεS.le⟩
  have hearly := hlayer γ hγ0 hγ
  intro t ht
  rcases le_total t (ε * S) with hts | hts
  · have hle : K₃ * ε ≤ (K₃ + K₁ * (2 * K₃ + 1)) * ε := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    exact ⟨(hearly t ⟨ht.1, hts⟩).1.trans hle, (hearly t ⟨ht.1, hts⟩).2.trans hle⟩
  · obtain ⟨h1, h2⟩ := hearly _ (right_mem_Icc.2 hs.1)
    have hle : K₁ * (‖(γ (ε * S)).1 - x₀ (ε * S)‖ + ‖(γ (ε * S)).2 - h (x₀ (ε * S)) -
        (Y (ε * S / ε) - h (x₀ 0))‖ + ε) ≤ (K₃ + K₁ * (2 * K₃ + 1)) * ε := by
      calc _ ≤ K₁ * (K₃ * ε + K₃ * ε + ε) := by gcongr
        _ ≤ K₁ * (K₃ * ε + K₃ * ε + ε) + K₃ * ε := le_add_of_nonneg_right (by positivity)
        _ = _ := by ring
    have h3 := hlate _ hs γ hγ (fun σ hσ ↦ ?_) t ⟨hts, ht.2⟩
    · exact ⟨h3.1.trans hle, h3.2.trans hle⟩
    · obtain ⟨h4, h5⟩ := htik.2 γ hγ0 hγ σ ⟨hs.1.trans hσ.1, hσ.2⟩
      refine ⟨h4, h5, ?_⟩
      rw [← dist_eq_norm]
      exact (hSR (σ / ε) ((le_div_iff₀' hε0).2 hσ.1)).1

/-- **The initial-layer estimate.** Under the hypotheses of
`LocallyLipschitz.exists_eventually_norm_sub_composite_le` there are constants `K` and `c > 0` such
that, for all sufficiently small `ε > 0`, every solution `(x, y)` of `x' = f`, `ε y' = g` on
`[0, T]` from `(x₀ 0, Y 0)` satisfies `‖y t - h (x₀ t)‖ ≤ K (ε + e^{-c t / ε})` for all
`t ∈ [0, T]`. -/
theorem _root_.LocallyLipschitz.exists_eventually_norm_sub_criticalManifold_le
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (hU : IsOpen U)
    (hgU : ∀ x ∈ U, ContDiffAt ℝ 2 g (x, h x, 0))
    (hh : ContinuousOn h U) (hroot : ∀ x ∈ U, g (x, h x, 0) = 0)
    (hstab : ∀ x ∈ U, Tendsto (fun σ : ℝ ↦ NormedSpace.exp (σ • fastJacobian g h x)) atTop (𝓝 0))
    (hx₀ : IsIntegralCurveOn x₀ (fun _ x ↦ f (x, h x, 0)) (Icc 0 T))
    (hx₀U : ∀ t ∈ Icc 0 T, x₀ t ∈ U)
    (hY : IsIntegralCurveOn Y (fun _ y ↦ g (x₀ 0, y, 0)) (Ici 0))
    (hlim : Tendsto Y atTop (𝓝 (h (x₀ 0)))) :
    ∃ K : ℝ, ∃ c > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → E × F, γ 0 = (x₀ 0, Y 0) →
      IsIntegralCurveOn γ (fun _ ↦ slowFastField f g ε) (Icc 0 T) → ∀ t ∈ Icc 0 T,
        ‖(γ t).2 - h (x₀ t)‖ ≤ K * (ε + Real.exp (-c * t / ε)) := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨0, 1, one_pos, .of_forall fun ε γ _ _ t ht ↦ by simp [Icc_eq_empty_of_lt hT] at ht⟩
  have h0U : x₀ 0 ∈ U := hx₀U 0 (left_mem_Icc.2 hT)
  obtain ⟨M, c, hc, hYM⟩ := HasFDerivAt.exists_norm_sub_le_mul_exp_of_tendsto
    ((hgU _ h0U).differentiableAt two_ne_zero).hasFDerivAt_fastJacobian (hstab _ h0U) hY hlim
  obtain ⟨K, hK⟩ := hf.exists_eventually_norm_sub_composite_le hg hU hgU hh hroot hstab hx₀ hx₀U
    hY hlim
  refine ⟨max K M, c, hc, ?_⟩
  filter_upwards [hK, self_mem_nhdsWithin] with ε hK hε γ hγ0 hγ t ht
  have hε0 : 0 < ε := hε
  have h1 := (hK γ hγ0 hγ t ht).2
  have h2 := hYM (t / ε) (div_nonneg ht.1 hε0.le)
  rw [← mul_div_assoc] at h2
  calc ‖(γ t).2 - h (x₀ t)‖ ≤ K * ε + M * Real.exp (-c * t / ε) :=
        (norm_le_norm_sub_add _ _).trans (add_le_add h1 h2)
    _ ≤ max K M * ε + max K M * Real.exp (-c * t / ε) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = _ := (mul_add _ _ _).symm

end TauCeti
