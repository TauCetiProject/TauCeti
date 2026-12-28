/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace

/-!
# The hyperbolic metric on the graph of the hyperboloid

Let `E` be a finite-dimensional real inner product space. The upper sheet of the hyperboloid
`{s² = 1 + ‖x‖²}` in Minkowski space `ℝ × E` is the graph of `x ↦ √(1 + ‖x‖²)`, parametrized by
`TauCeti.Hyperboloid.parametrization`. The Lorentz form `TauCeti.lorentzForm` restricted to its
tangent hyperplanes and read on `E` is the Riemannian metric

`h_x(v, w) = ⟪v, w⟫ - ⟪x, v⟫ ⟪x, w⟫ / (1 + ‖x‖²)`,

the metric of hyperbolic space. In polar coordinates `x = sinh r • ω`, with `ω` in the unit sphere
of `E`, it is `dr² + sinh² r g`, where `g` is the round metric of the unit sphere.

## Main definitions

* `TauCeti.Manifold.hyperboloidGraphMetric`: the hyperbolic metric on `E` read on the graph.

## Main results

* `TauCeti.Manifold.hyperboloidGraphMetric_inner_eq_lorentzForm`: the metric is induced from the
  Lorentz form by the graph parametrization.
* `TauCeti.Manifold.hyperboloidGraphMetric_inner_mfderiv_polar`: the metric in polar coordinates.

## References

* J. Ratcliffe, *Foundations of Hyperbolic Manifolds*, third edition, Sections 3.1–3.2
  (the hyperboloid model).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Cache the canonical operator norm on bilinear forms, to keep instance search within its limit.
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The coefficients of the hyperbolic metric on the graph of `x ↦ √(1 + ‖x‖²)`. -/
private def hyperboloidGraphForm (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let b : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  b - (1 + ‖x‖ ^ 2)⁻¹ • (b x).smulRight (b x)

variable {E} in
private theorem hyperboloidGraphForm_apply (x v w : E) :
    hyperboloidGraphForm E x v w = ⟪v, w⟫_ℝ - ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ / (1 + ‖x‖ ^ 2) := by
  simp only [hyperboloidGraphForm, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply ℝ, smul_eq_mul]
  ring

variable {E} in
/-- The coefficients are the Lorentz form on the tangent lifts at `parametrization x`. -/
private theorem hyperboloidGraphForm_apply_eq_lorentzForm (x v w : E) :
    hyperboloidGraphForm E x v w =
      lorentzForm (Hyperboloid.tangentLift (Hyperboloid.parametrization x) v)
        (Hyperboloid.tangentLift (Hyperboloid.parametrization x) w) := by
  rw [Hyperboloid.lorentzForm_tangentLift, Hyperboloid.coe_parametrization,
    Real.sq_sqrt (by positivity), hyperboloidGraphForm_apply]

variable {E} in
private theorem hyperboloidGraphForm_comm (x v w : E) :
    hyperboloidGraphForm E x v w = hyperboloidGraphForm E x w v := by
  rw [hyperboloidGraphForm_apply_eq_lorentzForm, lorentzForm_comm,
    ← hyperboloidGraphForm_apply_eq_lorentzForm]

private theorem contDiff_hyperboloidGraphForm (k : ℕ∞ω) :
    ContDiff ℝ k (hyperboloidGraphForm E) := by
  have h1 : ContDiff ℝ k fun x : E ↦ (1 + ‖x‖ ^ 2)⁻¹ :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).inv fun x ↦ by positivity
  have h2 : ContDiff ℝ k fun x : E ↦
      ((innerSL ℝ x).smulRight (innerSL ℝ x) : E →L[ℝ] E →L[ℝ] ℝ) :=
    (innerSL ℝ).contDiff.smulRight (innerSL ℝ).contDiff
  exact contDiff_const.sub (h1.smul h2)

variable {E} in
private theorem hyperboloidGraphForm_self_pos (x : E) {v : E} (hv : v ≠ 0) :
    0 < hyperboloidGraphForm E x v v := by
  rw [hyperboloidGraphForm_apply_eq_lorentzForm]
  refine Hyperboloid.lorentzForm_self_pos _ ⟨_, Hyperboloid.tangentLift_mem _ v⟩ fun h ↦ hv ?_
  simpa using congrArg (fun u : Hyperboloid.tangent _ ↦ (u : ℝ × E).2) h

variable [FiniteDimensional ℝ E]

/-- The **hyperbolic metric on the graph of the hyperboloid**: the Riemannian metric on `E`
pairing `v` and `w` at `x` to `⟪v, w⟫ - ⟪x, v⟫ ⟪x, w⟫ / (1 + ‖x‖²)`. It is induced from the
Lorentz form by `Hyperboloid.parametrization`, see `hyperboloidGraphMetric_inner_eq_lorentzForm`.
-/
def hyperboloidGraphMetric (k : ℕ∞ω := ∞) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) k E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
  let b : BilinearSection 𝓘(ℝ, E) E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) ℝ k :=
    ⟨hyperboloidGraphForm E,
      contMDiff_section_model_space_iff.mpr (contDiff_hyperboloidGraphForm E k).contMDiff⟩
  .ofPositiveDefiniteSection b ((mem_positiveDefiniteBilinearSections b).mpr
    ⟨(mem_symmetricBilinearSections b).mpr hyperboloidGraphForm_comm,
      fun x _ hv ↦ hyperboloidGraphForm_self_pos x hv⟩)

variable {E} {k : ℕ∞ω}

/-- The hyperbolic metric on the graph, in coordinates. -/
@[simp]
theorem hyperboloidGraphMetric_inner (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (hyperboloidGraphMetric E k).inner x v w =
      ⟪NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x w⟫_ℝ -
        ⟪x, NormedSpace.fromTangentSpace x v⟫_ℝ * ⟪x, NormedSpace.fromTangentSpace x w⟫_ℝ /
          (1 + ‖x‖ ^ 2) :=
  (ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ x v w).trans
    (hyperboloidGraphForm_apply x v w)

/-- **The hyperboloid.** The metric `hyperboloidGraphMetric` is induced from the Lorentz form
`-ds² + dx²` on `ℝ × E` by the graph parametrization `x ↦ (√(1 + ‖x‖²), x)` of the upper
hyperboloid. -/
theorem hyperboloidGraphMetric_inner_eq_lorentzForm (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (hyperboloidGraphMetric E k).inner x v w =
      lorentzForm
        (fderiv ℝ (fun y : E ↦ (Hyperboloid.parametrization y : ℝ × E)) x
          (NormedSpace.fromTangentSpace x v))
        (fderiv ℝ (fun y : E ↦ (Hyperboloid.parametrization y : ℝ × E)) x
          (NormedSpace.fromTangentSpace x w)) := by
  rw [(Hyperboloid.hasFDerivAt_parametrization x).fderiv,
    ← hyperboloidGraphForm_apply_eq_lorentzForm, hyperboloidGraphForm_apply,
    hyperboloidGraphMetric_inner]

/-! ### Polar coordinates -/

section Polar

omit [FiniteDimensional ℝ E] in
/-- For `u` in the unit sphere, `1 + ‖sinh r • u‖² = cosh² r`. -/
theorem one_add_norm_sinh_smul_coe_sphere_sq (r : ℝ) (u : Metric.sphere (0 : E) 1) :
    1 + ‖Real.sinh r • (u : E)‖ ^ 2 = Real.cosh r ^ 2 := by
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs, Real.cosh_sq]
  ring

variable {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

omit [FiniteDimensional ℝ E] in
/-- The polar coordinate map `(r, ω) ↦ sinh r • ω` of hyperbolic space is smooth. -/
theorem contMDiff_sinh_smul_coe_sphere {m : ℕ∞ω} :
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, E) m
      (fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sinh q.1 • (q.2 : E)) :=
  (contMDiff_smul_coe_sphere Real.contDiff_sinh).comp (contMDiff_snd.prodMk contMDiff_fst)

/-- **The hyperbolic metric in polar coordinates.** The map `(r, ω) ↦ sinh r • ω` pulls the
hyperbolic metric on `E` back to `dr² + sinh² r g_{S^n}`, where `dim E = n + 1` and `g_{S^n}` is
the round metric of the unit sphere of `E`. -/
theorem hyperboloidGraphMetric_inner_mfderiv_polar (q : ℝ × Metric.sphere (0 : E) 1)
    (v w : TangentSpace (𝓘(ℝ).prod (𝓡 n)) q) :
    (hyperboloidGraphMetric E k).inner (Real.sinh q.1 • (q.2 : E))
        (mfderiv (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, E)
          (fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sinh q.1 • (q.2 : E)) q v)
        (mfderiv (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, E)
          (fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sinh q.1 • (q.2 : E)) q w) =
      NormedSpace.fromTangentSpace q.1 (tangentSpaceProdEquiv q v).1 *
          NormedSpace.fromTangentSpace q.1 (tangentSpaceProdEquiv q w).1 +
        Real.sinh q.1 ^ 2 * sphereRoundMetric.inner q.2 (tangentSpaceProdEquiv q v).2
          (tangentSpaceProdEquiv q w).2 := by
  -- The polar map is `(ω, r) ↦ sinh r • ω` on the cylinder `Sⁿ × ℝ`, precomposed with
  -- `Prod.swap`.
  have hF : MDifferentiableAt ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, E)
      (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ Real.sinh p.2 • (p.1 : E)) q.swap :=
    (contMDiff_smul_coe_sphere Real.contDiff_sinh).mdifferentiableAt (n := 1) one_ne_zero
  have hd (u : TangentSpace (𝓘(ℝ).prod (𝓡 n)) q) :
      NormedSpace.fromTangentSpace _ (mfderiv (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, E)
        (fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sinh q.1 • (q.2 : E)) q u) =
      mvfderiv ((𝓡 n).prod 𝓘(ℝ))
        (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ Real.sinh p.2 • (p.1 : E)) q.swap
        ((tangentSpaceProdEquiv q.swap).symm
          ((tangentSpaceProdEquiv q u).2, (tangentSpaceProdEquiv q u).1)) := by
    rw [← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply
        (fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sinh q.1 • (q.2 : E)),
      show (fun q : ℝ × Metric.sphere (0 : E) 1 ↦ Real.sinh q.1 • (q.2 : E)) =
        (fun p : Metric.sphere (0 : E) 1 × ℝ ↦ Real.sinh p.2 • (p.1 : E)) ∘ Prod.swap from rfl,
      mvfderiv_comp_apply q hF (mdifferentiableAt_snd.prodMk mdifferentiableAt_fst),
      TauCeti.mfderiv_swap, tangentSpaceProdEquiv_symm_apply, tangentSpaceProdEquiv_apply]
    -- `(snd.prod fst) u` is `(u.2, u.1)` by definition. The domain of `snd.prod fst`, the product
    -- of the coordinate tangent spaces, is the tangent space of the product only by definition,
    -- so `ContinuousLinearMap.prod_apply`, `coe_fst'` and `coe_snd'` cannot be rewritten here.
    rfl
  have hω : ⟪(q.2 : E), q.2⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  rw [hyperboloidGraphMetric_inner, hd, hd,
    inner_mvfderiv_smul_coe_sphere q.swap (Real.differentiable_sinh _),
    mvfderiv_smul_coe_sphere_apply q.swap (Real.differentiable_sinh _),
    mvfderiv_smul_coe_sphere_apply q.swap (Real.differentiable_sinh _), Real.deriv_sinh,
    one_add_norm_sinh_smul_coe_sphere_sq, sphereRoundMetric_inner]
  simp only [ContinuousLinearEquiv.apply_symm_apply, Prod.fst_swap, Prod.snd_swap,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, hω,
    inner_coe_mvfderiv_subtypeVal_sphere]
  field_simp
  linear_combination
    (NormedSpace.fromTangentSpace q.1 (tangentSpaceProdEquiv q v).1 *
      NormedSpace.fromTangentSpace q.1 (tangentSpaceProdEquiv q w).1 * Real.cosh q.1 ^ 2) *
      Real.cosh_sq_sub_sinh_sq q.1

end Polar

end TauCeti.Manifold
