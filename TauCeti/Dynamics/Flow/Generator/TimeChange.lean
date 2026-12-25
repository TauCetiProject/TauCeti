/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Generator
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Dynamics.Flow.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Integral
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time changes of flows on manifolds

Let `g` be a flow on a manifold with generator `X`, let `h` be a nowhere vanishing function, and
let `ψ` be a flow with generator `h X`. The two flows have the same orbits, run at different
speeds: `ψ` reaches `g^t x` from `x` at the time `σ(t, x) = ∫₀ᵗ ds / h(g^s x)`. This file proves
`ψ^(σ(t, x)) x = g^t x` and differentiates it in `x`:
`Dψ^σ v = Dg^t v - (∫₀ᵗ d(1/h ∘ g^s)(v) ds) h X`.

The first identity holds because the curve `t ↦ ψ^(-σ(t, x)) (g^t x)` has velocity zero. The
second follows from the first by the chain rule for a flow at a variable time.

The rescaling of time by a constant is `Flow.timeChange`.

## Main results

* `Flow.mfderiv_apply_comp_apply`: the differential of `y ↦ ϕ^(a y) (f y)`.
* `Flow.apply_intervalIntegral_inv`: the orbits of a time change.
* `Flow.tangentMap_intervalIntegral_inv`: the linearized time change.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  Chapter 17.
-/

public section

open Bundle Function Set
open scoped Manifold ContDiff

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The chain rule for a flow at a variable time.** For a jointly differentiable flow `ϕ`, a
function `a : N → ℝ` and a map `f : N → M`, the map `y ↦ ϕ^(a y) (f y)` has differential
`v ↦ Dϕ^(a y) (df v) + da(v) X`, with the generator `X` of `ϕ` taken at `ϕ^(a y) (f y)`. -/
theorem mfderiv_apply_comp_apply {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {ϕ : Flow ℝ M} (hϕ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ϕ.toFun)) {a : N → ℝ}
    {f : N → M} {y : N} (ha : MDifferentiableAt J 𝓘(ℝ) a y) (hf : MDifferentiableAt J I f y)
    (v : TangentSpace J y) :
    mfderiv J I (fun y ↦ ϕ (a y) (f y)) y v =
      mfderiv I I (ϕ (a y)) (f y) (mfderiv J I f y v) +
        mvfderiv J a y v • ϕ.generator I (ϕ (a y) (f y)) := by
  have h := mfderiv_comp_apply (I' := 𝓘(ℝ).prod I) y (hϕ (a y, f y)) (ha.prodMk hf) v
  rw [mfderiv_prod_eq_add_apply (hϕ (a y, f y)), mfderiv_prodMk ha hf] at h
  refine (h.trans (add_comm _ _)).trans (congrArg₂ (· + ·) rfl ?_)
  have hs := TauCeti.Manifold.mfderiv_apply_eq_smul_curveVelocity (I := I)
    (γ := fun t : ℝ ↦ ϕ t (f y)) (t := a y) (mvfderiv J a y v)
  rw [TauCeti.Manifold.curveVelocity_apply, mfderiv_orbit_apply_one] at hs
  exact hs

variable {g ψ : Flow ℝ M} {h : M → ℝ}

/-- For a jointly `C^n` flow `g` and a nowhere vanishing `C^n` function `h`, the function
`(t, x) ↦ 1 / h(g^t x)` is `C^n`. -/
theorem contMDiff_uncurry_inv_comp {n : ℕ∞ω} (hg : ContMDiff (𝓘(ℝ).prod I) I n (uncurry g.toFun))
    (hh : ContMDiff I 𝓘(ℝ) n h) (h0 : ∀ x, h x ≠ 0) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry fun t x ↦ (h (g t x))⁻¹) :=
  (hh.comp hg).inv₀ fun _ ↦ h0 _

variable [IsManifold I 1 M]

/-- **Orbits of a time change.** Let the generator of the flow `ψ` be `h X`, for the generator `X`
of `g` and a continuous nowhere vanishing function `h`. Then `ψ` reaches `g^t x` from `x` at the
time `∫₀ᵗ ds / h(g^s x)`. -/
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
      exact (hσ t).deriv
    refine ContinuousLinearMap.ext_ring ?_
    refine (mfderiv_apply_comp_apply hψ (hσ t).differentiableAt.mdifferentiableAt (horb t)
      (1 : ℝ)).trans ?_
    rw [mfderiv_orbit_apply_one, hgenF, hσt, neg_smul]
    exact add_neg_cancel _
  have hconst : F t = x := by
    rw [hF.apply_eq_of_mfderiv_eq_zero hzero t 0]
    simp only [F, intervalIntegral.integral_same, neg_zero, map_zero_apply]
  calc ψ (∫ s in 0..t, (h (g s x))⁻¹) x = ψ (∫ s in 0..t, (h (g s x))⁻¹) (F t) := by rw [hconst]
    _ = g t x := by rw [← map_add, add_neg_cancel, map_zero_apply]

variable [BoundarylessManifold I M]

/-- **The linearized time change.** Let the generator of the flow `ψ` be `h X`, for the generator
`X` of the `C¹` flow `g` and a nowhere vanishing `C¹` function `h`, and let
`σ = ∫₀ᵗ ds / h(g^s x)` be the time at which `ψ` reaches `g^t x` from `x`. Then
`Dψ^σ v = Dg^t v - (∫₀ᵗ d(1/h ∘ g^s)(v) ds) h X` in the tangent space at `ψ^σ x = g^t x`. -/
theorem tangentMap_intervalIntegral_inv
    (hg : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry g.toFun))
    (hψ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ψ.toFun)) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (h0 : ∀ x, h x ≠ 0) (hgen : ∀ x, ψ.generator I x = h x • g.generator I x) (t : ℝ) (x : M)
    (v : TangentSpace I x) :
    tangentMap I I (ψ (∫ s in 0..t, (h (g s x))⁻¹)) ⟨x, v⟩ =
      ⟨g t x, mfderiv I I (g t) x v -
        (∫ s in 0..t, mvfderiv I (fun y ↦ (h (g s y))⁻¹) x v) • ψ.generator I (g t x)⟩ := by
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry fun s y ↦ (h (g s y))⁻¹) :=
    contMDiff_uncurry_inv_comp hg hh h0
  have hσ : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ∫ s in 0..t, (h (g s y))⁻¹) x :=
    (TauCeti.Manifold.contMDiff_intervalIntegral (n := 1) hG 0 t).mdifferentiableAt one_ne_zero
  have heq : (fun y ↦ ψ (∫ s in 0..t, (h (g s y))⁻¹) y) = g t :=
    funext fun y ↦ apply_intervalIntegral_inv (hg.mdifferentiable one_ne_zero) hψ hh.continuous
      h0 hgen t y
  set c := ∫ s in 0..t, mvfderiv I (fun y ↦ (h (g s y))⁻¹) x v with hc
  -- Differentiate `ψ^(σ(y)) y = g^t y` at `y = x`.
  have hd : tangentMap I I (g t) ⟨x, v⟩ =
      ⟨ψ (∫ s in 0..t, (h (g s x))⁻¹) x, mfderiv I I (ψ (∫ s in 0..t, (h (g s x))⁻¹)) x v +
        c • ψ.generator I (ψ (∫ s in 0..t, (h (g s x))⁻¹) x)⟩ := by
    rw [← heq]
    refine congrArg (TotalSpace.mk _) ((mfderiv_apply_comp_apply hψ hσ mdifferentiableAt_id
      v).trans ?_)
    rw [TauCeti.Manifold.mvfderiv_intervalIntegral_apply hG, ← hc, mfderiv_id]
    rfl
  -- Subtract `c h X` in the fibres.
  have hsub := congrArg (fun p : TangentBundle I M ↦
    (⟨p.proj, p.snd - c • ψ.generator I p.proj⟩ : TangentBundle I M)) hd
  simp only [tangentMap, add_sub_cancel_right] at hsub
  exact hsub.symm

end Flow
