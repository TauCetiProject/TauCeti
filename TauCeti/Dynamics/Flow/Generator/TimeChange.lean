/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Generator
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Interval
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Integral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time changes of flows on manifolds

Let `g` be a jointly differentiable flow on a manifold with generator `X`, let `h` be a continuous
nowhere vanishing function, and let `ψ` be a jointly differentiable flow with generator `h X`. The
two flows have the same orbits, run at different speeds: `ψ` reaches `g^t x` from `x` at the time
`σ(t, x) = ∫₀ᵗ ds / h(g^s x)`. This file proves `ψ^(σ(t, x)) x = g^t x` and, for `C¹` data `g` and
`h`, differentiates it in `x`:
`Dψ^σ v = Dg^t v - (∫₀ᵗ d(1/h ∘ g^s)(v) ds) h X`.

The first identity holds because the curve `t ↦ ψ^(-σ(t, x)) (g^t x)` has velocity zero. The
second follows from the first by the chain rule for a flow at a variable time,
`Flow.mfderiv_apply_comp_apply`.

The rescaling of time by a constant is `Flow.timeChange`. That `σ(·, x)` takes every value when `h`
is positive and `x` lies in a compact invariant set is `Flow.exists_intervalIntegral_inv_eq`.

## Main results

* `Flow.apply_intervalIntegral_inv`: the orbits of a time change.
* `Flow.exists_mem_Ioo_apply_eq_of_generator_eq_smul`: before the time `σ(T, x)` the orbit of
  `x` under `ψ` is still between `x` and `g^T x`.
* `Flow.exists_apply_eq_of_generator_eq_smul`: every orbit of `ψ` is contained in an orbit of `g`.
* `IsInvariant.flow_of_generator_eq_smul`: a set invariant under `g` is invariant under `ψ`.
* `Flow.tangentMap_intervalIntegral_inv`: the linearized time change.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  Chapter 17.
-/

public section

open Bundle Function Set
open scoped Manifold ContDiff Topology

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable {g ψ : Flow ℝ M} {h : M → ℝ}

/-- For a jointly `C^n` flow `g` and a nowhere vanishing `C^n` function `h`, the function
`(t, x) ↦ 1 / h(g^t x)` is `C^n`. -/
theorem contMDiff_uncurry_inv_comp {n : ℕ∞ω} (hg : ContMDiff (𝓘(ℝ).prod I) I n (uncurry g.toFun))
    (hh : ContMDiff I 𝓘(ℝ) n h) (h0 : ∀ x, h x ≠ 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry fun t x ↦ (h (g t x))⁻¹) :=
  (hh.comp hg).inv₀ fun _ ↦ h0 _

variable [IsManifold I 1 M]

/-- **Orbits of a time change.** Let `g` and `ψ` be jointly differentiable flows, and let the
generator of `ψ` be `h X`, for the generator `X` of `g` and a continuous nowhere vanishing function
`h`. Then `ψ` reaches `g^t x` from `x` at the time `∫₀ᵗ ds / h(g^s x)`. -/
theorem apply_intervalIntegral_inv (hg : MDifferentiable (𝓘(ℝ).prod I) I (uncurry g.toFun))
    (hψ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ψ.toFun)) (hh : Continuous h)
    (h0 : ∀ x, h x ≠ 0) (hgen : ∀ x, ψ.generator I x = h x • g.generator I x) (t : ℝ) (x : M) :
    ψ (∫ s in 0..t, (h (g s x))⁻¹) x = g t x := by
  have hq : Continuous fun s ↦ (h (g s x))⁻¹ :=
    (hh.comp (g.continuous continuous_id continuous_const)).inv₀ fun _ ↦ h0 _
  have hσ (t : ℝ) : HasDerivAt (fun t ↦ -∫ s in 0..t, (h (g s x))⁻¹) (-(h (g t x))⁻¹) t :=
    (hq.integral_hasStrictDerivAt 0 t).hasDerivAt.neg
  -- The curve `t ↦ ψ^(-σ(t)) (g^t x)` has velocity zero, hence is constant.
  let F : ℝ → M := fun t ↦ ψ (-∫ s in 0..t, (h (g s x))⁻¹) (g t x)
  have horb (t : ℝ) : MDifferentiableAt 𝓘(ℝ) I (fun s ↦ g s x) t :=
    (hg (t, x)).comp t (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hF : MDifferentiable 𝓘(ℝ) I F := fun t ↦
    (hψ (-∫ s in 0..t, (h (g s x))⁻¹, g t x)).comp t
      ((hσ t).differentiableAt.mdifferentiableAt.prodMk (horb t))
  have hzero (t : ℝ) : mfderiv 𝓘(ℝ) I F t = 0 := by
    have hgenF : mfderiv I I (ψ (-∫ s in 0..t, (h (g s x))⁻¹)) (g t x) (g.generator I (g t x)) =
        (h (g t x))⁻¹ • ψ.generator I (F t) := by
      rw [← mfderiv_time_generator hψ, ← map_smul, hgen, inv_smul_smul₀ (h0 _)]
    have hσt : mvfderiv 𝓘(ℝ) (fun t ↦ -∫ s in 0..t, (h (g s x))⁻¹) t (1 : ℝ) =
        -(h (g t x))⁻¹ := by
      rw [mvfderiv_eq_fderiv]
      -- `comp_apply` does not rewrite here, since `1 : ℝ` is a tangent vector only after unfolding
      -- `TangentSpace`. State the value of the composition with `fromTangentSpace`, the identity.
      change fderiv ℝ (fun t ↦ -∫ s in 0..t, (h (g s x))⁻¹) t 1 = _
      rw [fderiv_apply_one_eq_deriv, (hσ t).deriv]
    refine ContinuousLinearMap.ext_ring ?_
    refine (mfderiv_apply_comp_apply (hψ _) (hσ t).differentiableAt.mdifferentiableAt (horb t)
      (1 : ℝ)).trans ?_
    rw [mfderiv_orbit_apply_one, hgenF, hσt, neg_smul, add_neg_cancel]
    -- The goal is `0 = 0 1`. The rewrite with `zero_apply` fails, since `ext_ring` sees the tangent
    -- space of `ℝ` at `t`, the domain of the zero map, as `ℝ` only after unfolding `TangentSpace`.
    rfl
  have hconst : F t = x := by
    rw [hF.apply_eq_of_mfderiv_eq_zero hzero t 0]
    simp only [F, intervalIntegral.integral_same, neg_zero, map_zero_apply]
  calc ψ (∫ s in 0..t, (h (g s x))⁻¹) x = ψ (∫ s in 0..t, (h (g s x))⁻¹) (F t) := by rw [hconst]
    _ = g t x := by rw [← map_add, add_neg_cancel, map_zero_apply]

/-- **Intermediate points of a time change.** In the situation of
`Flow.apply_intervalIntegral_inv`, at every time strictly between `0` and the time
`∫₀ᵀ ds / h(g^s x)` at which `ψ` reaches `g^T x` from `x`, `T ≥ 0`, the point `x` has moved to
`g^t x` with `0 < t < T`. -/
theorem exists_mem_Ioo_apply_eq_of_generator_eq_smul
    (hg : MDifferentiable (𝓘(ℝ).prod I) I (uncurry g.toFun))
    (hψ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ψ.toFun)) (hh : Continuous h)
    (h0 : ∀ x, h x ≠ 0) (hgen : ∀ x, ψ.generator I x = h x • g.generator I x) {T : ℝ}
    (hT : 0 ≤ T) {x : M} {τ : ℝ} (hτ : τ ∈ Ioo 0 (∫ s in 0..T, (h (g s x))⁻¹)) :
    ∃ t ∈ Ioo 0 T, ψ τ x = g t x := by
  have hq : Continuous fun s ↦ (h (g s x))⁻¹ :=
    (hh.comp (g.continuous continuous_id continuous_const)).inv₀ fun _ ↦ h0 _
  have hivt := intermediate_value_Ioo (f := fun t ↦ ∫ s in 0..t, (h (g s x))⁻¹) hT
    (intervalIntegral.continuous_primitive (fun _ _ ↦ hq.intervalIntegrable _ _) 0).continuousOn
  simp only [intervalIntegral.integral_same] at hivt
  obtain ⟨t, ht, rfl⟩ := hivt hτ
  exact ⟨t, ht, apply_intervalIntegral_inv hg hψ hh h0 hgen t x⟩

/-- **Orbits of a time change.** Let `g` and `ψ` be jointly differentiable flows, and let the
generator of `ψ` be `h X`, for the generator `X` of `g` and a continuous nowhere vanishing function
`h`. Then the `ψ`-orbit of `x` is contained in the `g`-orbit of `x`. -/
theorem exists_apply_eq_of_generator_eq_smul
    (hg : MDifferentiable (𝓘(ℝ).prod I) I (uncurry g.toFun))
    (hψ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ψ.toFun)) (hh : Continuous h)
    (h0 : ∀ x, h x ≠ 0) (hgen : ∀ x, ψ.generator I x = h x • g.generator I x) (τ : ℝ) (x : M) :
    ∃ t, ψ τ x = g t x := by
  -- Near every `τ₀` the point `ψ^τ x` moves along the `g`-orbit of `ψ^τ₀ x`.
  have hloc (τ₀ : ℝ) : ∀ᶠ τ in 𝓝 τ₀, ∃ t, ψ τ x = g t (ψ τ₀ x) := by
    have hq : Continuous fun s ↦ (h (g s (ψ τ₀ x)))⁻¹ :=
      (hh.comp (g.continuous continuous_id continuous_const)).inv₀ fun _ ↦ h0 _
    have hmap := HasStrictDerivAt.map_nhds_eq (hq.integral_hasStrictDerivAt 0 0)
      (inv_ne_zero (h0 _))
    rw [intervalIntegral.integral_same] at hmap
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∃ t, ψ r (ψ τ₀ x) = g t (ψ τ₀ x) := by
      rw [← hmap]
      exact Filter.eventually_map.2
        (.of_forall fun t ↦ ⟨t, apply_intervalIntegral_inv hg hψ hh h0 hgen t _⟩)
    have hsub : Filter.Tendsto (fun τ ↦ τ - τ₀) (𝓝 τ₀) (𝓝 0) := by
      simpa only [sub_self] using (continuous_sub_right τ₀).tendsto τ₀
    filter_upwards [hsub.eventually hev] with τ hτ
    simpa only [← map_add, sub_add_cancel] using hτ
  -- So the set of times `τ` at which `ψ^τ x` lies on the `g`-orbit of `x` is open and closed.
  have hconst : IsLocallyConstant fun τ ↦ ∃ t, ψ τ x = g t x := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun τ₀ ↦ ?_
    filter_upwards [hloc τ₀] with τ ⟨r, hr⟩
    refine propext ⟨fun ⟨t, ht⟩ ↦ ⟨-r + t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨r + t, ?_⟩⟩
    · rw [map_add, ← ht, hr, ← map_add, neg_add_cancel, map_zero_apply]
    · rw [map_add, ← ht, hr]
  exact (hconst.apply_eq_of_preconnectedSpace 0 τ).mp ⟨0, by rw [map_zero_apply, map_zero_apply]⟩

/-- A set invariant under a jointly differentiable flow `g` with generator `X` is invariant under
every jointly differentiable flow with generator `h X`, for a continuous nowhere vanishing function
`h`. -/
theorem _root_.IsInvariant.flow_of_generator_eq_smul {Λ : Set M} (hΛ : IsInvariant g Λ)
    (hg : MDifferentiable (𝓘(ℝ).prod I) I (uncurry g.toFun))
    (hψ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ψ.toFun)) (hh : Continuous h)
    (h0 : ∀ x, h x ≠ 0) (hgen : ∀ x, ψ.generator I x = h x • g.generator I x) :
    IsInvariant ψ Λ := fun τ x hx ↦ by
  obtain ⟨t, ht⟩ := exists_apply_eq_of_generator_eq_smul hg hψ hh h0 hgen τ x
  rw [ht]
  exact hΛ t hx

/-- **The linearized time change.** Let the generator of the jointly differentiable flow `ψ` be
`h X`, for the generator `X` of the jointly `C¹` flow `g` and a nowhere vanishing `C¹` function `h`,
and let `σ = ∫₀ᵗ ds / h(g^s x)` be the time at which `ψ` reaches `g^t x` from `x`. Then
`Dψ^σ v = Dg^t v - (∫₀ᵗ d(1/h ∘ g^s)(v) ds) h X` in the tangent space at `ψ^σ x = g^t x`. -/
theorem tangentMap_intervalIntegral_inv
    (hg : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry g.toFun))
    (hψ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ψ.toFun)) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (h0 : ∀ x, h x ≠ 0) (hgen : ∀ x, ψ.generator I x = h x • g.generator I x) (t : ℝ) {x : M}
    (v : TangentSpace I x) :
    tangentMap I I (ψ (∫ s in 0..t, (h (g s x))⁻¹)) ⟨x, v⟩ =
      ⟨g t x, mfderiv I I (g t) x v -
        (∫ s in 0..t, mvfderiv I (fun y ↦ (h (g s y))⁻¹) x v) • ψ.generator I (g t x)⟩ := by
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry fun s y ↦ (h (g s y))⁻¹) :=
    contMDiff_uncurry_inv_comp hg hh h0
  have hσ : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ∫ s in 0..t, (h (g s y))⁻¹) x :=
    (hG.parametric_intervalIntegral (n := 1) 0 t).mdifferentiableAt one_ne_zero
  have heq : (fun y ↦ ψ (∫ s in 0..t, (h (g s y))⁻¹) y) = g t :=
    funext fun y ↦ apply_intervalIntegral_inv (hg.mdifferentiable one_ne_zero) hψ hh.continuous
      h0 hgen t y
  set c := ∫ s in 0..t, mvfderiv I (fun y ↦ (h (g s y))⁻¹) x v with hc
  -- Differentiate `ψ^(σ(y)) y = g^t y` at `y = x`.
  have hd : tangentMap I I (g t) ⟨x, v⟩ =
      ⟨ψ (∫ s in 0..t, (h (g s x))⁻¹) x, mfderiv I I (ψ (∫ s in 0..t, (h (g s x))⁻¹)) x v +
        c • ψ.generator I (ψ (∫ s in 0..t, (h (g s x))⁻¹) x)⟩ := by
    rw [← heq]
    refine congrArg (TotalSpace.mk _) ((mfderiv_apply_comp_apply (hψ _) hσ mdifferentiableAt_id
      v).trans ?_)
    rw [TauCeti.Manifold.mvfderiv_intervalIntegral_apply hG 0 t, ← hc, mfderiv_id,
      ContinuousLinearMap.id_apply]
    simp only [id_eq]
  -- Subtract `c h X` in the fibres.
  have hsub := congrArg (fun p : TangentBundle I M ↦
    (⟨p.proj, p.snd - c • ψ.generator I p.proj⟩ : TangentBundle I M)) hd
  simp only [tangentMap, add_sub_cancel_right] at hsub
  exact hsub.symm

end Flow
