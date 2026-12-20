/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.CriticalPoints
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone

/-!
# Negative gradient trajectories

On a preconnected time set, a negative gradient trajectory through a critical point of `f`
is constant if `f` is `C²` at that point. This includes critical points reached at an endpoint
and gives zero length for every subinterval. A trajectory through a noncritical point instead
has strictly decreasing `f`, provided `f` is `C²` at any critical points it meets. Neither
assertion requires a Hausdorff manifold or a boundaryless model.

For trajectories defined for all times, differentiability of `f` along the trajectory alone
suffices for monotonicity. This uses only a `C¹` atlas and a pointwise metric.

## Main results

* `IsMIntegralCurveOn.apply_eq_of_mem_criticalPoints_neg_mgradient` and
  `IsMIntegralCurve.apply_eq_of_mem_criticalPoints_neg_mgradient` give constancy.
* `IsMIntegralCurveOn.pathELength_eq_zero_of_mem_criticalPoints_neg_mgradient` gives zero length.
* `IsMIntegralCurveOn.strictAntiOn_comp_neg_mgradient` and
  `IsMIntegralCurve.strictAnti_comp_neg_mgradient` give strict decrease.
* `IsMIntegralCurve.antitone_comp_neg_mgradient` gives monotonicity.
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {γ : ℝ → M}

/-- **A trajectory through a critical point is constant.** On a preconnected time set `s`,
if `f` is `C²` at a critical point reached at `t₀ ∈ s`, its negative gradient trajectory stays
there throughout `s`. Either time may be an endpoint. -/
theorem IsMIntegralCurveOn.apply_eq_of_mem_criticalPoints_neg_mgradient {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) s) (hs : IsPreconnected s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t₀))
    (hcrit : γ t₀ ∈ criticalPoints I f) (ht : t ∈ s) : γ t = γ t₀ :=
  hγ.apply_eq_of_eq_zero hs ht₀ (contMDiffAt_neg_mgradient_one hf)
    (neg_mgradient_eq_zero_of_mem_criticalPoints hcrit) ht

/-- **Off the equilibria, `f` strictly decreases.** A negative gradient trajectory with one
noncritical point on a preconnected time set `s` avoids all critical points throughout `s`,
provided `f` is `C²` at any critical point it meets. Then `f` has negative derivative
`-‖grad f‖²` along the trajectory at interior times. -/
theorem IsMIntegralCurveOn.strictAntiOn_comp_neg_mgradient {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) s) (hs : IsPreconnected s)
    (hf : ∀ t ∈ s, γ t ∈ criticalPoints I f → ContMDiffAt I 𝓘(ℝ) 2 f (γ t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (h₀ : γ t₀ ∉ criticalPoints I f) : StrictAntiOn (f ∘ γ) s := by
  have hcrit (t : ℝ) (ht : t ∈ s) : γ t ∉ criticalPoints I f := fun h ↦ h₀ <| by
    rwa [hγ.apply_eq_of_mem_criticalPoints_neg_mgradient hs ht (hf t ht h) h ht₀]
  have h (t : ℝ) (ht : t ∈ s) :=
    mdifferentiableAt_and_mvfderiv_neg_of_smul_neg_mgradient
      (x := γ t) (f := f) (v := (-mgradient I f) (γ t))
      ⟨1, zero_le_one, by rw [one_smul, Pi.neg_apply]⟩ (by
        rw [Pi.neg_apply, neg_ne_zero, Ne, mgradient_eq_zero_iff, ← mem_criticalPoints]
        exact hcrit t ht)
  exact hγ.strictAntiOn_comp hs.ordConnected.convex (fun t ht ↦ (h t ht).1)
    fun t ht ↦ (h t (interior_subset ht)).2

omit [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- **Energy monotonicity along a trajectory.** If `f` is differentiable at each point of a
negative gradient trajectory, it does not increase along the trajectory. -/
theorem IsMIntegralCurve.antitone_comp_neg_mgradient [IsManifold I 1 M]
    (hγ : IsMIntegralCurve γ (-mgradient I f))
    (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) f (γ t)) : Antitone (f ∘ γ) :=
  hγ.antitone_comp hf fun _ ↦ by
    rw [Pi.neg_apply, mvfderiv_apply_neg_mgradient, neg_nonpos]
    positivity

/-- **A trajectory through a critical point is constant.** A negative gradient trajectory
meeting a critical point at which `f` is `C²` stays there for all time. -/
theorem IsMIntegralCurve.apply_eq_of_mem_criticalPoints_neg_mgradient
    (hγ : IsMIntegralCurve γ (-mgradient I f)) {t₀ : ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t₀))
    (hcrit : γ t₀ ∈ criticalPoints I f) (t : ℝ) : γ t = γ t₀ :=
  (hγ.isMIntegralCurveOn univ).apply_eq_of_mem_criticalPoints_neg_mgradient
    isPreconnected_univ (mem_univ t₀) hf hcrit (mem_univ t)

/-- **Off the equilibria, `f` strictly decreases along a trajectory.** If `f` is `C²` at
each critical point on a negative gradient trajectory, one noncritical point suffices for
strict decrease on the whole line. -/
theorem IsMIntegralCurve.strictAnti_comp_neg_mgradient
    (hγ : IsMIntegralCurve γ (-mgradient I f))
    (hf : ∀ t, γ t ∈ criticalPoints I f → ContMDiffAt I 𝓘(ℝ) 2 f (γ t))
    {t₀ : ℝ} (h₀ : γ t₀ ∉ criticalPoints I f) : StrictAnti (f ∘ γ) :=
  strictAntiOn_univ.mp <| (hγ.isMIntegralCurveOn univ).strictAntiOn_comp_neg_mgradient
    isPreconnected_univ (fun t _ ↦ hf t) (mem_univ t₀) h₀

/-- **The equilibrium has length zero.** If a negative gradient trajectory on a preconnected
time set `s` meets a critical point at which `f` is `C²`, its length from `a` to `b` vanishes
whenever `(a, b) ⊆ s`. -/
theorem IsMIntegralCurveOn.pathELength_eq_zero_of_mem_criticalPoints_neg_mgradient {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) s) (hs : IsPreconnected s)
    {t₀ a b : ℝ} (ht₀ : t₀ ∈ s) (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t₀))
    (hcrit : γ t₀ ∈ criticalPoints I f) (hab : Ioo a b ⊆ s) :
    Manifold.pathELength I γ a b = 0 := by
  rw [Manifold.pathELength_congr_Ioo (γ' := fun _ ↦ γ t₀) fun _ hu ↦
    hγ.apply_eq_of_mem_criticalPoints_neg_mgradient hs ht₀ hf hcrit (hab hu)]
  simp [Manifold.pathELength_eq_lintegral_mfderiv_Icc, mfderiv_const]
