/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Dynamics.Flow.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Translation
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The infinitesimal generator of a real flow

The generator is the velocity at zero of an orbit. Differentiating the flow law shows
that orbits are integral curves of the generator. Its tangent section has one fewer
derivative than the joint flow, and a differentiable semiconjugacy transports generators.
For a function `a` and a map `f`, the map `y ↦ ϕ^(a y) (f y)` has differential
`v ↦ Dϕ^(a y) (df v) + da(v) X` (`Flow.mfderiv_apply_comp`).

See J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 9.
-/

public section

open Bundle Function
open scoped Manifold ContDiff

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The generator of a real flow is its orbit velocity at time zero. -/
noncomputable def generator (ϕ : Flow ℝ M) (x : M) : TangentSpace I x :=
  TauCeti.Manifold.curveVelocity I (fun t : ℝ ↦ ϕ t x) 0

/-- The generator is obtained by applying the orbit derivative at zero to the unit time vector. -/
theorem generator_def (ϕ : Flow ℝ M) (x : M) :
    ϕ.generator I x = mfderiv 𝓘(ℝ) I (fun t : ℝ ↦ ϕ t x) 0 (1 : ℝ) := by
  rw [generator, TauCeti.Manifold.curveVelocity_apply]

variable {I}

/-- A differentiable joint flow has differentiable time orbits. -/
theorem mdifferentiable_orbit {ϕ : Flow ℝ M}
    (hϕ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ϕ.toFun)) (x : M) :
    MDifferentiable 𝓘(ℝ) I (fun t : ℝ ↦ ϕ t x) :=
  hϕ.comp (mdifferentiable_id.prodMk mdifferentiable_const)

/-- Constant rescaling of time preserves the differentiability class of the joint flow. -/
theorem contMDiff_timeChange {ϕ : Flow ℝ M} {n : ℕ∞ω}
    (hϕ : ContMDiff (𝓘(ℝ).prod I) I n (uncurry ϕ.toFun)) (c : ℝ) :
    ContMDiff (𝓘(ℝ).prod I) I n (uncurry (ϕ.timeChange c).toFun) := by
  have hscale : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n (fun t : ℝ ↦ c * t) :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hfun : uncurry (ϕ.timeChange c).toFun =
      uncurry ϕ.toFun ∘ fun p : ℝ × M ↦ (c * p.1, p.2) :=
    funext fun p ↦ congrFun (ϕ.timeChange_apply c p.1) p.2
  rw [hfun]
  exact hϕ.comp ((hscale.comp contMDiff_fst).prodMk contMDiff_snd)

/-- Time reversal preserves the differentiability class of the joint flow. -/
theorem contMDiff_reverse {ϕ : Flow ℝ M} {n : ℕ∞ω}
    (hϕ : ContMDiff (𝓘(ℝ).prod I) I n (uncurry ϕ.toFun)) :
    ContMDiff (𝓘(ℝ).prod I) I n (uncurry ϕ.reverse.toFun) := by
  rw [reverse_eq_timeChange_neg_one]
  exact contMDiff_timeChange hϕ (-1)

/-- A constant change of time multiplies the generator by the time-scale factor. -/
@[simp]
theorem generator_timeChange (ϕ : Flow ℝ M) (c : ℝ) (x : M) :
    (ϕ.timeChange c).generator I x = c • ϕ.generator I x := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hconst : (fun t : ℝ ↦ ϕ.timeChange 0 t x) = fun _ ↦ x :=
      funext fun t ↦ by rw [timeChange_apply, zero_mul, map_zero_apply]
    rw [generator, generator, hconst, TauCeti.Manifold.curveVelocity_const]
    exact (zero_smul ℝ (A := E) _).symm
  by_cases h : MDifferentiableAt 𝓘(ℝ) I (fun t : ℝ ↦ ϕ t x) 0
  · have hcurve := TauCeti.Manifold.curveVelocity_comp (I := I)
      (γ := fun t : ℝ ↦ ϕ t x) (hasDerivAt_const_mul (x := (0 : ℝ)) c)
      (by simpa only [mul_zero] using h)
    have horbit : (fun t : ℝ ↦ ϕ.timeChange c t x) =
        (fun t : ℝ ↦ ϕ t x) ∘ (fun t : ℝ ↦ c * t) :=
      funext fun t ↦ congrFun (ϕ.timeChange_apply c t) x
    rw [generator, generator, horbit]
    rw [mul_zero] at hcurve
    exact hcurve
  -- Rescaling by `c⁻¹` recovers the orbit, so the rescaled orbit is not differentiable either.
  have h' : ¬MDifferentiableAt 𝓘(ℝ) I (fun t : ℝ ↦ ϕ.timeChange c t x) 0 := fun h' ↦ h <| by
    simpa only [Function.comp_def, id_eq, timeChange_apply, mul_inv_cancel_left₀ hc] using
      h'.comp_of_eq (0 : ℝ)
        ((differentiableAt_id.const_mul c⁻¹).mdifferentiableAt) (mul_zero c⁻¹)
  rw [generator_def, generator_def, mfderiv_zero_of_not_mdifferentiableAt h,
    mfderiv_zero_of_not_mdifferentiableAt h']
  exact (smul_zero (A := E) c).symm

/-- The generator of the reversed flow is the negative of the generator. -/
@[simp]
theorem generator_reverse (ϕ : Flow ℝ M) (x : M) :
    ϕ.reverse.generator I x = -ϕ.generator I x := by
  rw [reverse_eq_timeChange_neg_one, generator_timeChange, neg_one_smul]

/-- A flow and its reverse have the same flow direction: their generators span the same line. -/
theorem span_generator_reverse (ϕ : Flow ℝ M) (x : M) :
    Submodule.span ℝ {ϕ.reverse.generator I x} = Submodule.span ℝ {ϕ.generator I x} := by
  rw [generator_reverse, ← Set.neg_singleton, Submodule.span_neg]

/-- The derivative of an orbit at time `t` equals the generator at the orbit point. -/
theorem mfderiv_orbit_apply_one (ϕ : Flow ℝ M) (x : M) (t : ℝ) :
    mfderiv 𝓘(ℝ) I (fun s : ℝ ↦ ϕ s x) t (1 : ℝ) = ϕ.generator I (ϕ t x) := by
  have h := TauCeti.mfderiv_comp_add_right (I := I) (fun s : ℝ ↦ ϕ s x) 0 t
  have horbit : (fun s : ℝ ↦ ϕ (s + t) x) = fun s ↦ ϕ s (ϕ t x) :=
    funext fun s ↦ ϕ.map_add s t x
  rw [horbit, zero_add] at h
  rw [generator_def, h]
  rfl

/-- Every orbit of a differentiable joint flow is an integral curve of its generator. -/
theorem isMIntegralCurve_orbit {ϕ : Flow ℝ M}
    (hϕ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ϕ.toFun)) (x : M) :
    IsMIntegralCurve (fun t ↦ ϕ t x) (ϕ.generator I) := by
  intro t
  have h := TauCeti.Manifold.hasMFDerivAt_curveVelocity ((mdifferentiable_orbit hϕ x) t)
  simpa only [TauCeti.Manifold.curveVelocity_apply, mfderiv_orbit_apply_one] using h

/-- The tangent map of the joint flow sends the unit time vector to the generator. -/
theorem generator_eq_mfderiv_uncurry {ϕ : Flow ℝ M}
    (hϕ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ϕ.toFun)) (x : M) :
    ϕ.generator I x = mfderiv (𝓘(ℝ).prod I) I (uncurry ϕ.toFun) (0, x) (1, 0) := by
  have h := (hϕ (0, x)).curveVelocity_eq_mfderiv_uncurry_apply_mk_zero
    (f := ϕ.toFun) (g := id) (hasDerivAt_id (0 : ℝ))
  dsimp only [id] at h
  rw [TauCeti.Manifold.curveVelocity_apply] at h
  rw [generator_def]
  exact h

/-- The generator of a `C^n` flow is a `C^m` tangent section when `m + 1 ≤ n`. -/
theorem contMDiff_generator [IsManifold I 1 M] {ϕ : Flow ℝ M} {m n : ℕ∞ω}
    (hϕ : ContMDiff (𝓘(ℝ).prod I) I n (uncurry ϕ.toFun)) (hmn : m + 1 ≤ n) :
    ContMDiff I I.tangent m (fun x ↦ (⟨x, ϕ.generator I x⟩ : TangentBundle I M)) := by
  let σ : M → TangentBundle (𝓘(ℝ).prod I) (ℝ × M) :=
    fun x ↦ (equivTangentBundleProd 𝓘(ℝ) ℝ I M).symm (⟨0, (1 : ℝ)⟩, ⟨x, 0⟩)
  have hσ : ContMDiff I (𝓘(ℝ).prod I).tangent m σ :=
    contMDiff_equivTangentBundleProd_symm.comp
      (contMDiff_const.prodMk (contMDiff_zeroSection ℝ (TangentSpace I)))
  have hn : 1 ≤ n := (le_add_self (a := 1) (b := m)).trans hmn
  refine ((hϕ.contMDiff_tangentMap hmn).comp hσ).congr fun x ↦ ?_
  simp only [Function.comp_apply, σ, tangentMap, equivTangentBundleProd_symm_apply_snd]
  rw [equivTangentBundleProd_symm_apply_proj]
  dsimp only
  have hg := generator_eq_mfderiv_uncurry
    (hϕ.mdifferentiable (ne_of_gt (zero_lt_one.trans_le hn))) x
  exact TotalSpace.ext (ϕ.map_zero_apply x).symm (heq_of_eq hg)

/-- The generator of a `C¹` flow is a continuous tangent section. -/
theorem continuous_generator [IsManifold I 1 M] {ϕ : Flow ℝ M}
    (hϕ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ϕ.toFun)) :
    Continuous (fun x ↦ (⟨x, ϕ.generator I x⟩ : TangentBundle I M)) :=
  (contMDiff_generator hϕ (m := 0) (by simp)).continuous

/-- Differentiating a normed-space-valued function `ψ` along an orbit of `ϕ` at time `0` gives
`mvfderiv I ψ x (ϕ.generator I x)`. -/
theorem hasDerivAt_comp_orbit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ϕ : Flow ℝ M} {ψ : M → F} {x : M}
    (hψ : MDifferentiableAt I 𝓘(ℝ, F) ψ x)
    (hϕ : MDifferentiableAt 𝓘(ℝ) I (fun t : ℝ ↦ ϕ t x) 0) :
    HasDerivAt (fun t : ℝ ↦ ψ (ϕ t x)) (mvfderiv I ψ x (ϕ.generator I x)) 0 := by
  have h := TauCeti.Manifold.hasDerivAt_comp_curve (γ := fun t : ℝ ↦ ϕ t x) (t := 0)
    (by simpa only [ϕ.map_zero_apply] using hψ) (TauCeti.Manifold.hasMFDerivAt_curveVelocity hϕ)
  refine h.congr_deriv ?_
  have hgen (y : M) (hy : y = x) :
      mvfderiv I ψ y (TauCeti.Manifold.curveVelocity I (fun t : ℝ ↦ ϕ t x) 0) =
        mvfderiv I ψ x (ϕ.generator I x) := by
    subst hy
    rfl
  exact hgen (ϕ 0 x) (ϕ.map_zero_apply x)

/-- The directional derivative of a `C^n` function along the generator of a `C^n` flow is `C^m`
whenever `m + 1 ≤ n`. -/
theorem contMDiff_mvfderiv_generator [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ϕ : Flow ℝ M} {ψ : M → F} {m n : ℕ∞ω}
    (hϕ : ContMDiff (𝓘(ℝ).prod I) I n (uncurry ϕ.toFun))
    (hψ : ContMDiff I 𝓘(ℝ, F) n ψ) (hmn : m + 1 ≤ n) :
    ContMDiff I 𝓘(ℝ, F) m (fun x ↦ mvfderiv I ψ x (ϕ.generator I x)) :=
  (hψ.contMDiff_mvfderiv_apply hmn).comp (contMDiff_generator hϕ hmn)

/-- The directional derivative of a `C¹` function along the generator of a `C¹` flow is
continuous. -/
theorem continuous_mvfderiv_generator [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ϕ : Flow ℝ M} {ψ : M → F}
    (hϕ : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry ϕ.toFun))
    (hψ : ContMDiff I 𝓘(ℝ, F) 1 ψ) :
    Continuous (fun x ↦ mvfderiv I ψ x (ϕ.generator I x)) :=
  (contMDiff_mvfderiv_generator (m := 0) hϕ hψ (by simp)).continuous

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- **The chain rule for a flow at a variable time.** For a function `a : N → ℝ` and a map
`f : N → M`, differentiable at `y`, and a flow `ϕ` jointly differentiable at `(a y, f y)`, the map
`y ↦ ϕ^(a y) (f y)` has differential `v ↦ Dϕ^(a y) (df v) + da(v) X` at `y`, with the generator `X`
of `ϕ` taken at `ϕ^(a y) (f y)`. -/
theorem mfderiv_apply_comp_apply {ϕ : Flow ℝ M} {a : N → ℝ} {f : N → M} {y : N}
    (hϕ : MDifferentiableAt (𝓘(ℝ).prod I) I (uncurry ϕ.toFun) (a y, f y))
    (ha : MDifferentiableAt J 𝓘(ℝ) a y) (hf : MDifferentiableAt J I f y) (v : TangentSpace J y) :
    mfderiv J I (fun y ↦ ϕ (a y) (f y)) y v =
      mfderiv I I (ϕ (a y)) (f y) (mfderiv J I f y v) +
        mvfderiv J a y v • ϕ.generator I (ϕ (a y) (f y)) := by
  have h := mfderiv_comp_apply (I' := 𝓘(ℝ).prod I) y hϕ (ha.prodMk hf) v
  have hs := TauCeti.Manifold.mfderiv_apply_eq_smul_curveVelocity (I := I)
    (γ := fun t : ℝ ↦ ϕ t (f y)) (t := a y) (mvfderiv J a y v)
  rw [TauCeti.Manifold.curveVelocity_apply, mfderiv_orbit_apply_one,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply] at hs
  rw [mfderiv_prod_eq_add_apply hϕ, mfderiv_prodMk ha hf, add_comm] at h
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, ← hs]
  -- It remains to evaluate the components of `(da).prod (df)` at `v`. The rewrite with
  -- `ContinuousLinearMap.prod_apply` fails: the values lie in the tangent space of `ℝ × M`, which
  -- is the product of the tangent spaces only after unfolding `TangentSpace`.
  exact h

/-- **The chain rule for a flow at a variable time**, as an identity of continuous linear maps: the
differential of `y ↦ ϕ^(a y) (f y)` is `Dϕ^(a y) ∘ df + da ⊗ X`, with the generator `X` of `ϕ` taken
at `ϕ^(a y) (f y)`. -/
theorem mfderiv_apply_comp {ϕ : Flow ℝ M} {a : N → ℝ} {f : N → M} {y : N}
    (hϕ : MDifferentiableAt (𝓘(ℝ).prod I) I (uncurry ϕ.toFun) (a y, f y))
    (ha : MDifferentiableAt J 𝓘(ℝ) a y) (hf : MDifferentiableAt J I f y) :
    mfderiv J I (fun y ↦ ϕ (a y) (f y)) y =
      (mfderiv I I (ϕ (a y)) (f y)).comp (mfderiv J I f y) +
        (mvfderiv J a y).smulRight (ϕ.generator I (ϕ (a y) (f y))) :=
  ContinuousLinearMap.ext fun v ↦ by
    rw [mfderiv_apply_comp_apply hϕ ha hf, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply]

/-- A differentiable map intertwining time maps sends the first generator to the second. -/
theorem mfderiv_generator_of_semiconj {ϕ : Flow ℝ M} {ψ : Flow ℝ N} {f : M → N} {x : M}
    (hϕ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ϕ.toFun))
    (hf : MDifferentiableAt I J f x) (h : ∀ t, Semiconj f (ϕ t) (ψ t)) :
    mfderiv I J f x (ϕ.generator I x) = ψ.generator J (f x) := by
  have hc := mfderiv_comp_apply_of_eq (0 : ℝ) hf ((mdifferentiable_orbit hϕ x) 0)
    (ϕ.map_zero_apply x) (1 : ℝ)
  have horbit : (f ∘ fun t : ℝ ↦ ϕ t x) = fun t : ℝ ↦ ψ t (f x) :=
    funext fun t ↦ h t x
  rw [horbit] at hc
  rw [generator_def, generator_def]
  exact hc.symm

/-- Every time map of a differentiable flow preserves the generator. -/
theorem mfderiv_time_generator {ϕ : Flow ℝ M}
    (hϕ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ϕ.toFun)) (t : ℝ) (x : M) :
    mfderiv I I (ϕ t) x (ϕ.generator I x) = ϕ.generator I (ϕ t x) :=
  mfderiv_generator_of_semiconj hϕ (mdifferentiable_toFun hϕ t x)
    (fun s y ↦ by rw [← ϕ.map_add, ← ϕ.map_add, add_comm t s])

/-- Every iterate of a time map of a differentiable flow preserves the generator. -/
theorem mfderiv_iterate_generator {ϕ : Flow ℝ M}
    (hϕ : MDifferentiable (𝓘(ℝ).prod I) I (uncurry ϕ.toFun)) (t : ℝ) (n : ℕ) (x : M) :
    mfderiv I I (ϕ t)^[n] x (ϕ.generator I x) = ϕ.generator I ((ϕ t)^[n] x) := by
  rw [← ϕ.map_nsmul]
  exact mfderiv_time_generator hϕ _ x

end Flow
