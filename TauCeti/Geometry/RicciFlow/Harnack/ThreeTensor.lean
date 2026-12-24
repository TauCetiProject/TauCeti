/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.SecondDerivative

/-!
# Hamilton's three-tensor

The antisymmetrized covariant derivative of Ricci curvature appears in the mixed
term of Hamilton's matrix Harnack quadratic. Its trace is half the scalar-curvature
differential by the contracted second Bianchi identity.
If the two relevant Ricci derivative evaluations are bounded in absolute value by `K`,
the corresponding mixed coefficient is bounded by `2 * K`.
The covariant derivative of the three-tensor is the antisymmetrized second derivative of Ricci;
contracting the derivative of the curvature tensor gives the three-tensor by contracted Bianchi.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Appendix F.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace CovariantDerivative

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- Hamilton's three-tensor as a curried trilinear map at a point. -/
def harnackPTrilin (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  -- Subtraction on the outer linear map needs the additive group on its nested hom
  -- codomain. Instance search does not synthesize this group through the tangent-space
  -- hom type, so supply the pointwise linear-map group explicitly.
  letI : AddCommGroup (TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :=
    LinearMap.addCommGroup
  let D := (cov.derivRicciTensor x).toLinearMap₁₂.compr₂ (ContinuousLinearMap.coeLM ℝ)
  let D' := LinearMap.lflip.toLinearMap.comp D
  D'.flip - D'

/-- Hamilton's three-tensor is `P(u, v, w) = (∇ᵤ Ric)(v,w) - (∇ᵥ Ric)(u,w)`. -/
def harnackP (x : M) (u v w : TangentSpace I x) : ℝ :=
  cov.harnackPTrilin x u v w

/-- The bundled trilinear map evaluates to Hamilton's three-tensor. -/
@[simp]
theorem harnackPTrilin_apply (x : M) (u v w : TangentSpace I x) :
    cov.harnackPTrilin x u v w = cov.harnackP x u v w := (rfl)

/-- Evaluate Hamilton's three-tensor as the difference of two covariant Ricci derivatives. -/
theorem harnackP_def (x : M) (u v w : TangentSpace I x) :
    cov.harnackP x u v w =
      cov.derivRicciTensor x v w u - cov.derivRicciTensor x u w v := by
  -- Use the pointwise group in the definition so the first subtraction rewrites.
  let : AddCommGroup (TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :=
    LinearMap.addCommGroup
  rw [harnackP, harnackPTrilin, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply]
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.lflip_apply, LinearMap.compr₂_apply,
    ContinuousLinearMap.coeLM_apply, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    ContinuousLinearMap.coe_coe]

/-- Hamilton's three-tensor is antisymmetric in its first two arguments. -/
theorem harnackP_antisymm (x : M) (u v w : TangentSpace I x) :
    cov.harnackP x u v w = -cov.harnackP x v u w := by
  simp only [harnackP_def, neg_sub]

/-- The antisymmetrized Ricci derivative is bounded by twice a common coefficient bound. -/
theorem abs_harnackP_le_of_bound (x : M) (u v w : TangentSpace I x) {K : ℝ}
    (h₁ : |cov.derivRicciTensor x v w u| ≤ K)
    (h₂ : |cov.derivRicciTensor x u w v| ≤ K) : |cov.harnackP x u v w| ≤ 2 * K := by
  rw [cov.harnackP_def]
  calc
    _ ≤ |cov.derivRicciTensor x v w u| + |cov.derivRicciTensor x u w v| := abs_sub _ _
    _ ≤ _ := by linarith only [h₁, h₂]

/-- The covariant derivative of Hamilton's three-tensor, with the derivative direction first.
The remaining slots are ordered as in `harnackP`. -/
def derivHarnackP (x : M) (e a b c : TangentSpace I x) : ℝ :=
  cov.secondCovariantDerivativeRicciTensor x e a b c -
    cov.secondCovariantDerivativeRicciTensor x e b a c

/-- The derivative of Hamilton's three-tensor is the antisymmetrized Ricci second derivative. -/
theorem derivHarnackP_def (x : M) (e a b c : TangentSpace I x) :
    cov.derivHarnackP x e a b c = cov.secondCovariantDerivativeRicciTensor x e a b c -
      cov.secondCovariantDerivativeRicciTensor x e b a c := (rfl)

/-- On vector fields, the derivative of the three-tensor is the derivative of its scalar
evaluation minus the connection correction for each of the three input fields. -/
theorem derivHarnackP_apply (x : M) (e : TangentSpace I x)
    {U V W : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x)
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x) :
    cov.derivHarnackP x e (U x) (V x) (W x) =
      mvfderiv I (fun y ↦ cov.harnackP y (U y) (V y) (W y)) x e -
        cov.harnackP x (cov U x e) (V x) (W x) -
        cov.harnackP x (U x) (cov V x e) (W x) -
        cov.harnackP x (U x) (V x) (cov W x e) := by
  simp only [harnackP_def, derivHarnackP_def]
  rw [mvfderiv_fun_sub (cov.mdifferentiableAt_derivRicciTensor_apply hU hV hW)
    (cov.mdifferentiableAt_derivRicciTensor_apply hV hU hW), sub_apply,
    cov.mvfderiv_derivRicciTensor_apply hU hV hW,
    cov.mvfderiv_derivRicciTensor_apply hV hU hW]
  ring

/-- Antisymmetry in the first two three-tensor arguments survives differentiation. -/
theorem derivHarnackP_antisymm (x : M) (e a b c : TangentSpace I x) :
    cov.derivHarnackP x e a b c = -cov.derivHarnackP x e b a c := by
  simp only [derivHarnackP_def, neg_sub]

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The cyclic sum of Hamilton's three-tensor vanishes for a metric-compatible,
torsion-free connection. -/
theorem IsLeviCivitaConnection.harnackP_cyclic_eq_zero
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    (x : M) (u v w : TangentSpace I x) :
    cov.harnackP x u v w + cov.harnackP x v w u + cov.harnackP x w u v = 0 := by
  simp only [harnackP_def]
  have hsymm := hcov.isMetricCompatible.derivRicciTensor_comm hcov.torsion x
  rw [hsymm w u, hsymm w v, hsymm u v]
  ring

/-- Tracing the last two slots of Hamilton's three-tensor gives half the scalar
curvature differential. -/
theorem IsLeviCivitaConnection.two_mul_sum_harnackP_eq_mvfderiv_scalarCurvature
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : TangentSpace I x) :
    2 * (∑ i, cov.harnackP x v (b i) (b i)) = mvfderiv I cov.scalarCurvature x v := by
  simp only [harnackP_def, Finset.sum_sub_distrib, mul_sub,
    hcov.isMetricCompatible.sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature x b v]
  simp_rw [hcov.isMetricCompatible.derivRicciTensor_comm hcov.torsion x v,
    hcov.isMetricCompatible.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature
      hcov.torsion x b v]
  ring

variable {cov} in
/-- Contracting the derivative of the metric-lowered curvature over the
derivative and first curvature slots gives Hamilton's three-tensor. -/
theorem IsLeviCivitaConnection.sum_inner_derivCurvatureTensor_self_eq_harnackP
    (hcov : CovariantDerivative.IsLeviCivitaConnection (I := I) (M := M) cov)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v w : TangentSpace I x) :
    (∑ i, inner ℝ (cov.derivCurvatureTensor cov x (b i) (b i) u w) v) =
      cov.harnackP x v w u := by
  rw [hcov.isMetricCompatible.sum_inner_derivCurvatureTensor_self_eq_sub hcov.torsion,
    cov.harnackP_def,
    hcov.isMetricCompatible.derivRicciTensor_comm hcov.torsion x u w,
    hcov.isMetricCompatible.derivRicciTensor_comm hcov.torsion x u v]

end CovariantDerivative
