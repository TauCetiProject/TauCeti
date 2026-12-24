/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subgradient.Image
public import TauCeti.Analysis.Convex.Differentiability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import TauCeti.Analysis.Convex.Function.Minimizer
import TauCeti.Analysis.Convex.Function.Uniform

/-!
# Conjugates of superlinear convex functions

A real function is superlinear here when `h x / ‖x‖` tends to infinity outside compact
sets. Subtracting a continuous linear functional then gives a coercive function. Thus a
lower semicontinuous superlinear function on a proper normed space attains every tilted minimum.
For a strictly convex function the minimizer is unique. In finite-dimensional real inner
product spaces this identifies the gradient of the Legendre–Fenchel conjugate with the
unique point at which the conjugate supremum is attained, without assuming that the
original function is differentiable; when the function is differentiable, the conjugate
gradient is the two-sided inverse of its gradient.

The conjugate and subgradient reciprocity are those of `TauCeti.Analysis.Convex.Conjugate.Basic`
and `TauCeti.Analysis.Convex.Subdifferential.Basic`. Tilted minima are attained on compact
sublevels.
Continuity of the minimizer uses the local boundedness of
conjugate subgradients and `IsCompact.tendsto_nhds_of_unique_mapClusterPt`.

## Main statements

* `LowerSemicontinuous.exists_isMinOn_sub_of_superlinear` gives a tilted minimizer.
* `LowerSemicontinuous.exists_forall_mul_norm_sub_le_of_superlinear` bounds such a function below
  by every linear function of the norm, up to a constant.
* `LowerSemicontinuous.isGreatest_legendreTransformToReal` characterizes the real transform
  as the attained maximum on a proper real inner product space.
* `StrictConvexOn.contDiff_legendreTransformToReal_of_superlinear` gives continuous
  differentiability in finite dimension.
* `StrictConvexOn.invFun_deriv_eq_gradient_legendreTransformToReal` identifies the inverse
  derivative on the line with the gradient of the transform.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, §26.
* W. Gangbo and R. J. McCann, *The geometry of optimal transportation*, Acta Math. 177
  (1996), for the inverse subgradient in strictly convex displacement costs.
-/

public section

noncomputable section

namespace TauCeti

open Filter Set Metric
open scoped Topology

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E] {h : E → ℝ}

/-- A lower semicontinuous superlinear function on a proper space dominates every linear growth
of the norm: for every slope `K` there is a constant `M` with `K ‖x‖ - M ≤ h x` everywhere. -/
theorem _root_.LowerSemicontinuous.exists_forall_mul_norm_sub_le_of_superlinear
    (hc : LowerSemicontinuous h) (hh : Tendsto (fun x => h x / ‖x‖) (cocompact E) atTop)
    (K : ℝ) : ∃ M, ∀ x, K * ‖x‖ - M ≤ h x := by
  -- Outside a compact set `S` the quotient `h x / ‖x‖` exceeds `K`; on `S` the function `h` is
  -- bounded below and the norm is bounded above.
  obtain ⟨S, hS, hSc⟩ := mem_cocompact.1 ((hh.eventually_ge_atTop K).and
    (tendsto_norm_cocompact_atTop.eventually_ge_atTop (1 : ℝ)))
  obtain ⟨m, hm⟩ := (hc.lowerSemicontinuousOn S).bddBelow_of_isCompact hS
  obtain ⟨r, hr⟩ := hS.isBounded.subset_closedBall 0
  refine ⟨max 0 (|K| * r - m), fun x ↦ ?_⟩
  by_cases hx : x ∈ S
  · have hxr : ‖x‖ ≤ r := mem_closedBall_zero_iff.1 (hr hx)
    have hK : K * ‖x‖ ≤ |K| * r :=
      (le_abs_self _).trans ((abs_mul K ‖x‖).trans_le (by
        rw [abs_norm]; exact mul_le_mul_of_nonneg_left hxr (abs_nonneg K)))
    linarith [hm (mem_image_of_mem h hx), le_max_right 0 (|K| * r - m)]
  · obtain ⟨hxK, hx1⟩ := hSc hx
    have hpos : 0 < ‖x‖ := zero_lt_one.trans_le hx1
    linarith [(le_div_iff₀ hpos).1 hxK, le_max_left 0 (|K| * r - m)]

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {h : E → ℝ}

/-- Subtracting a continuous linear functional from a superlinear function is coercive. -/
theorem tendsto_sub_atTop_of_superlinear
    (hh : Tendsto (fun x => h x / ‖x‖) (cocompact E) atTop) (ℓ : E →L[ℝ] ℝ) :
    Tendsto (fun x => h x - ℓ x) (cocompact E) atTop := by
  refine tendsto_atTop_mono' (cocompact E) ?_ tendsto_norm_cocompact_atTop
  filter_upwards [hh.eventually_ge_atTop (‖ℓ‖ + 1),
    tendsto_norm_cocompact_atTop.eventually_ge_atTop (1 : ℝ)] with x hx hn
  have hp : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hn
  have hb := (le_div_iff₀ hp).1 hx
  have hl : ℓ x ≤ ‖ℓ‖ * ‖x‖ := (le_abs_self _).trans (ℓ.le_opNorm x)
  nlinarith

/-- A lower semicontinuous superlinear function on a proper space attains every minimum
after a continuous linear tilt. -/
theorem _root_.LowerSemicontinuous.exists_isMinOn_sub_of_superlinear (hc : LowerSemicontinuous h)
    (hh : Tendsto (fun x => h x / ‖x‖) (cocompact E) atTop) (ℓ : E →L[ℝ] ℝ) :
    ∃ x, IsMinOn (fun z => h z - ℓ z) univ x := by
  let g : E → ℝ := fun z ↦ h z - ℓ z
  have hg : LowerSemicontinuous g := by
    simpa only [g, sub_eq_add_neg, Function.comp_def] using
      hc.add (continuous_neg.comp ℓ.continuous).lowerSemicontinuous
  let s := g ⁻¹' Iic (g 0)
  have hco : sᶜ ∈ cocompact E :=
    ((tendsto_sub_atTop_of_superlinear hh ℓ).eventually_gt_atTop (g 0)).mono
      fun _ hz ↦ hz.not_ge
  obtain ⟨K, hK, hsK⟩ := mem_cocompact'.1 hco
  have hs : IsCompact s :=
    hK.of_isClosed_subset (hg.isClosed_preimage _) (by simpa only [compl_compl] using hsK)
  have h0 : 0 ∈ s := le_rfl
  obtain ⟨x, _, hx⟩ := (hg.lowerSemicontinuousOn s).exists_isMinOn ⟨0, h0⟩ hs
  refine ⟨x, fun z _ ↦ ?_⟩
  by_cases hz : z ∈ s
  · exact hx hz
  · exact (hx h0).trans (le_of_not_ge hz)

/-- A strictly convex superlinear function has a unique tilted minimizer. -/
theorem existsUnique_isMinOn_sub_of_superlinear (hs : StrictConvexOn ℝ univ h)
    (hh : Tendsto (fun x => h x / ‖x‖) (cocompact E) atTop) (ℓ : E →L[ℝ] ℝ) :
    ∃! x, IsMinOn (fun z => h z - ℓ z) univ x := by
  have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
  have hc : Continuous h := continuousOn_univ.1 (hs.convexOn.continuousOn isOpen_univ)
  obtain ⟨x, hx⟩ := hc.lowerSemicontinuous.exists_isMinOn_sub_of_superlinear hh ℓ
  exact ⟨x, hx, fun y hy =>
    (hs.sub_concaveOn (ℓ.toLinearMap.concaveOn convex_univ)).eq_of_isMinOn hy hx
      (mem_univ _) (mem_univ _)⟩

/-- A real function with positive strong convexity modulus on a proper real normed space
is superlinear. Continuity follows from convexity in finite dimension. -/
theorem _root_.StrongConvexOn.tendsto_div_norm_cocompact_atTop {θ : ℝ}
    (hs : StrongConvexOn univ θ h) (hθ : 0 < θ) :
    Tendsto (fun x ↦ h x / ‖x‖) (cocompact E) atTop := by
  have : FiniteDimensional ℝ E := .of_locallyCompactSpace ℝ
  have hc : Continuous h :=
    continuousOn_univ.1 ((hs.strictConvexOn hθ).convexOn.continuousOn isOpen_univ)
  obtain ⟨x₀, ⟨_, hx₀⟩, _⟩ :=
    hs.existsUnique_isMinOn hθ isComplete_univ univ_nonempty
      (hc.lowerSemicontinuous.lowerSemicontinuousOn univ)
  refine tendsto_atTop.2 fun A ↦ ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop
    (max 1 (max (2 * ‖x₀‖) (8 / θ * (A + |h x₀|))))] with x hx
  have hn : 1 ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hrad : 2 * ‖x₀‖ ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hA : 8 / θ * (A + |h x₀|) ≤ ‖x‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hdist : ‖x‖ / 2 ≤ ‖x₀ - x‖ := by
    have ht := norm_sub_le x₀ (x₀ - x)
    rw [sub_sub_cancel] at ht
    linarith
  have hsq : ‖x‖ ^ 2 / 4 ≤ ‖x₀ - x‖ ^ 2 := by
    nlinarith [norm_nonneg (x₀ - x), norm_nonneg x]
  have hquad := hs.mul_norm_sub_sq_le_sub_of_isMinOn (mem_univ x₀) hx₀ (mem_univ x)
  have hquad' : θ / 8 * ‖x‖ ^ 2 + h x₀ ≤ h x := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hθ.le]
  have hA' : A + |h x₀| ≤ θ / 8 * ‖x‖ := by
    rw [div_mul_eq_mul_div] at hA
    have := (div_le_iff₀ hθ).1 hA
    linarith
  apply (le_div_iff₀ (by linarith : 0 < ‖x‖)).2
  have := mul_le_mul_of_nonneg_right hA' (norm_nonneg x)
  have := mul_le_mul_of_nonneg_left hn (abs_nonneg (h x₀))
  nlinarith [neg_abs_le (h x₀)]

end Normed

section InnerProduct

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  {h : E → ℝ}

/-- The conjugate supremum of a lower semicontinuous superlinear function on a proper
real inner product space is attained and finite. -/
theorem _root_.LowerSemicontinuous.exists_fenchelConjugate_eq_of_superlinear
    (hc : LowerSemicontinuous h)
    (hh : Tendsto (fun x => h x / ‖x‖) (cocompact E) atTop) (y : E) :
    ∃ x, fenchelConjugate (innerₗ E) (fun z => (h z : EReal)) y =
      ((inner ℝ x y - h x : ℝ) : EReal) := by
  obtain ⟨x, hx⟩ := hc.exists_isMinOn_sub_of_superlinear hh (InnerProductSpace.toDual ℝ E y)
  have hmin : IsMinOn (fun z ↦ h z - innerₗ E z y) univ x := by
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm, innerₗ_apply_apply] using hx
  exact ⟨x, by simpa only [innerₗ_apply_apply] using hmin.fenchelConjugate_coe_eq⟩

/-- On a proper real inner product space, the conjugate of a lower semicontinuous superlinear
function is finite at every point. -/
theorem _root_.LowerSemicontinuous.fenchelConjugate_coe_ne_top_of_superlinear
    (hc : LowerSemicontinuous h)
    (hh : Tendsto (fun x ↦ h x / ‖x‖) (cocompact E) atTop) (y : E) :
    fenchelConjugate (innerₗ E) (fun x ↦ (h x : EReal)) y ≠ ⊤ := by
  obtain ⟨x, hx⟩ := hc.exists_fenchelConjugate_eq_of_superlinear hh y
  exact hx ▸ EReal.coe_ne_top _

/-- For a lower semicontinuous superlinear function on a proper real inner product space,
the real Legendre transform is the greatest value of the tilted objective. -/
theorem _root_.LowerSemicontinuous.isGreatest_legendreTransformToReal (hc : LowerSemicontinuous h)
    (hh : Tendsto (fun p ↦ h p / ‖p‖) (cocompact E) atTop) (q : E) :
    IsGreatest (range fun p ↦ ⟪p, q⟫_ℝ - h p) (legendreTransformToReal h q) := by
  obtain ⟨p, hp⟩ := hc.exists_isMinOn_sub_of_superlinear hh (InnerProductSpace.toDual ℝ E q)
  have hmax : IsMaxOn (fun x ↦ ⟪x, q⟫_ℝ - h x) univ p := by
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm, neg_sub] using hp.neg
  rw [hmax.legendreTransformToReal_eq]
  exact ⟨mem_range_self p, fun _ ⟨x, hx⟩ ↦ hx ▸ isMaxOn_univ_iff.1 hmax x⟩

end InnerProduct

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {h : E → ℝ} {T : E → E}

/-- A selection of the tilted minimizers of a strictly convex function is
continuous, provided a minimizer exists for every tilt. -/
theorem continuous_of_isMinOn_sub_inner (hs : StrictConvexOn ℝ univ h)
    (hT : ∀ y, IsMinOn (fun z => h z - inner ℝ z y) univ (T y)) : Continuous T := by
  have hc : Continuous h := continuousOn_univ.1 (hs.convexOn.continuousOn isOpen_univ)
  let g := fenchelConjugate (innerₗ E) (fun z => (h z : EReal))
  have hprimal : ∀ y, y ∈ subdifferential (innerₗ E) (fun z => (h z : EReal)) (T y) :=
    fun y => (mem_subdifferential_coe_iff_isMinOn_sub (innerₗ E) h).2 (hT y)
  have hsub : ∀ y, T y ∈ subdifferential (innerₗ E) g y := fun y => by
    simpa only [flip_innerₗ] using
      mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ E)
        (hprimal y)
  have hbot : ∀ y, g y ≠ ⊥ := fun y => ne_bot_of_mem_subdifferential _ (hsub y)
  have htop : ∀ y, g y ≠ ⊤ := fun y => ne_top_of_mem_subdifferential _ (hsub y)
  have hdom : interior {y | g y ≠ ⊤} = univ := by simp [htop]
  apply continuous_iff_continuousAt.2
  intro y
  obtain ⟨R, hR⟩ := exists_norm_le_of_mem_subdifferential
    (convex_epigraph_fenchelConjugate (innerₗ E) _) hbot
    (isCompact_closedBall y 1) (by simpa only [g] using
      (hdom.symm ▸ subset_univ (closedBall y 1)))
  refine (isCompact_closedBall (0 : E) R).tendsto_nhds_of_unique_mapClusterPt
    (eventually_of_mem (closedBall_mem_nhds y zero_lt_one) fun z hz =>
      mem_closedBall_zero_iff.2 (hR z hz (T z) (hsub z))) ?_
  intro x _ hx
  obtain ⟨u, hTu, hu⟩ := hx.exists_seq_tendsto
  have hmin : IsMinOn (fun z => h z - inner ℝ z y) univ x := by
    rw [isMinOn_iff]
    intro z _
    exact le_of_tendsto_of_tendsto
      ((hc.continuousAt.tendsto.comp hTu).sub (hTu.inner hu))
      (tendsto_const_nhds.sub (tendsto_const_nhds.inner hu))
      (Eventually.of_forall fun n => isMinOn_iff.1 (hT (u n)) z (mem_univ z))
  exact (hs.sub_concaveOn (((innerₗ E).flip y).concaveOn convex_univ)).eq_of_isMinOn
    hmin (hT y) (mem_univ _) (mem_univ _)

/-- The conjugate of a strictly convex superlinear function is differentiable
everywhere. Its gradient is the continuous, unique maximizer of the conjugate supremum. -/
theorem _root_.StrictConvexOn.exists_continuous_hasGradientAt_legendreTransformToReal_of_superlinear
    (hs : StrictConvexOn ℝ univ h)
    (hh : Tendsto (fun x => h x / ‖x‖) (cocompact E) atTop) :
    ∃ T : E → E, Continuous T ∧
      ∀ y, HasGradientAt (legendreTransformToReal h) (T y) y ∧
        ∀ x, (y ∈ subdifferential (innerₗ E) (fun z => (h z : EReal)) x ↔ x = T y) := by
  have hc : Continuous h := continuousOn_univ.1 (hs.convexOn.continuousOn isOpen_univ)
  have hex : ∀ y, ∃ x, IsMinOn (fun z => h z - inner ℝ z y) univ x := fun y => by
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using
      hc.lowerSemicontinuous.exists_isMinOn_sub_of_superlinear hh (InnerProductSpace.toDual ℝ E y)
  choose T hT using hex
  have hcont := continuous_of_isMinOn_sub_inner hs hT
  have hsub : ∀ y, y ∈ subdifferential (innerₗ E) (fun z => (h z : EReal)) (T y) :=
    fun y => (mem_subdifferential_coe_iff_isMinOn_sub (innerₗ E) h).2 (hT y)
  refine ⟨T, hcont, fun y => ⟨?_, fun x => ?_⟩⟩
  · rw [funext (legendreTransformToReal_apply h)]
    apply hasGradientAt_toReal_of_continuousAt_subgradient hcont.continuousAt
    exact Eventually.of_forall fun z => by
      simpa only [flip_innerₗ] using
        mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ E) (hsub z)
  · constructor
    · intro hx
      have hmin : IsMinOn (fun z => h z - inner ℝ z y) univ x :=
        (mem_subdifferential_coe_iff_isMinOn_sub (innerₗ E) h).1 hx
      exact (hs.sub_concaveOn (((innerₗ E).flip y).concaveOn convex_univ)).eq_of_isMinOn
        hmin (hT y) (mem_univ _) (mem_univ _)
    · rintro rfl
      exact hsub y

/-- The real representative of the conjugate of a strictly convex superlinear
function is continuously differentiable. -/
theorem _root_.StrictConvexOn.contDiff_legendreTransformToReal_of_superlinear
    (hs : StrictConvexOn ℝ univ h)
    (hh : Tendsto (fun x => h x / ‖x‖) (cocompact E) atTop) :
    ContDiff ℝ 1 (legendreTransformToReal h) := by
  obtain ⟨T, hT, hgrad⟩ :=
    hs.exists_continuous_hasGradientAt_legendreTransformToReal_of_superlinear hh
  exact contDiff_one_iff_hasFDerivAt.2 ⟨fun y => InnerProductSpace.toDual ℝ E (T y),
    (InnerProductSpace.toDual ℝ E).continuous.comp hT,
    fun y => hasGradientAt_iff_hasFDerivAt.1 (hgrad y).1⟩

/-- For a strictly convex superlinear cost, the gradient of its conjugate is
the inverse of its subgradient relation. No differentiability of the cost is assumed. -/
theorem
    _root_.StrictConvexOn.mem_subdifferential_iff_eq_gradient_legendreTransformToReal_of_superlinear
    (hs : StrictConvexOn ℝ univ h)
    (hh : Tendsto (fun x => h x / ‖x‖) (cocompact E) atTop) (x y : E) :
    y ∈ subdifferential (innerₗ E) (fun z => (h z : EReal)) x ↔
      x = gradient (legendreTransformToReal h) y := by
  obtain ⟨T, _, hgrad⟩ :=
    hs.exists_continuous_hasGradientAt_legendreTransformToReal_of_superlinear hh
  rw [(hgrad y).1.gradient]
  exact (hgrad y).2 x

/-- At a point where a strictly convex superlinear function `h` is differentiable, `y = ∇h x`
holds if and only if `x` is the gradient of the real representative of `h⋆` at `y`. -/
theorem _root_.StrictConvexOn.eq_gradient_iff_eq_gradient_legendreTransformToReal_of_superlinear
    (hs : StrictConvexOn ℝ univ h)
    (hh : Tendsto (fun x => h x / ‖x‖) (cocompact E) atTop) {x : E}
    (hd : DifferentiableAt ℝ h x) (y : E) :
    y = gradient h x ↔
      x = gradient (legendreTransformToReal h) y := by
  rw [← hs.mem_subdifferential_iff_eq_gradient_legendreTransformToReal_of_superlinear hh x y]
  have hepi : Convex ℝ {p : E × ℝ | (h p.1 : EReal) ≤ p.2} := hs.convexOn.convex_epigraph_coe
  have hd' : DifferentiableAt ℝ (fun z => (h z : EReal).toReal) x := by
    simpa only [EReal.toReal_coe] using hd
  refine ⟨?_, fun hy => ?_⟩
  · rintro rfl
    simpa only [EReal.toReal_coe] using gradient_toReal_mem_subdifferential hepi
      (fun z => EReal.coe_ne_bot (h z)) (EReal.coe_ne_top (h x)) hd'
  · have hgrad := gradient_toReal_eq_of_mem_subdifferential hy
      (Eventually.of_forall fun z => EReal.coe_ne_top (h z)) hd'
    simpa only [EReal.toReal_coe] using hgrad.symm

/-- For a differentiable strictly convex superlinear function, the gradient of the real
representative of its conjugate is a left inverse of its gradient. -/
theorem _root_.StrictConvexOn.leftInverse_gradient_legendreTransformToReal_of_superlinear
    (hs : StrictConvexOn ℝ univ h)
    (hh : Tendsto (fun x => h x / ‖x‖) (cocompact E) atTop)
    (hd : Differentiable ℝ h) :
    Function.LeftInverse
      (gradient (legendreTransformToReal h))
      (gradient h) := fun x =>
  ((hs.eq_gradient_iff_eq_gradient_legendreTransformToReal_of_superlinear hh (hd x) _).1 rfl).symm

/-- For a differentiable strictly convex superlinear function, the gradient of the real
representative of its conjugate is a right inverse of its gradient. -/
theorem _root_.StrictConvexOn.rightInverse_gradient_legendreTransformToReal_of_superlinear
    (hs : StrictConvexOn ℝ univ h)
    (hh : Tendsto (fun x => h x / ‖x‖) (cocompact E) atTop)
    (hd : Differentiable ℝ h) :
    Function.RightInverse
      (gradient (legendreTransformToReal h))
      (gradient h) := fun y =>
  ((hs.eq_gradient_iff_eq_gradient_legendreTransformToReal_of_superlinear hh (hd _) y).2 rfl).symm

/-- On the line, the inverse flux derivative is the gradient of the real Legendre
transform, the velocity-to-state map in the Lax–Oleinik formula. -/
theorem _root_.StrictConvexOn.invFun_deriv_eq_gradient_legendreTransformToReal {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ univ f) (hs : Tendsto (fun p ↦ f p / ‖p‖) (cocompact ℝ) atTop)
    (hd : Differentiable ℝ f) :
    Function.invFun (deriv f) = gradient (legendreTransformToReal f) := by
  have he : gradient f = deriv f := funext fun _ ↦ gradient_eq_deriv'
  rw [← he]
  exact Function.invFun_eq_of_injective_of_rightInverse
    (hf.leftInverse_gradient_legendreTransformToReal_of_superlinear hs hd).injective
    (hf.rightInverse_gradient_legendreTransformToReal_of_superlinear hs hd)

end FiniteDimensional

end TauCeti
