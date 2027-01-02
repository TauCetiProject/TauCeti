/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Sectional
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature under a conformal change of a nondegenerate metric

Let `g` be a nondegenerate metric of any signature on `M`, `u` a function, and `ĝ = e^{2u} g`. Write
`∇` for a Levi-Civita connection of `g`, `grad u` for the metric gradient,
`Hess u(v, w) = g(∇_v grad u, w)`, `Δu = tr(v ↦ ∇_v grad u)`, `N = g(grad u, grad u)`, which may be
negative or zero, and `R(v, w)z = ∇_v ∇_w z - ∇_w ∇_v z - ∇_[v, w] z`. The curvature tensors satisfy

`R^ĝ(v, w)z = R(v, w)z + Hess u(v, z) w - Hess u(w, z) v + g(v, z) ∇_w grad u - g(w, z) ∇_v grad u`
`  + du(w) du(z) v - du(v) du(z) w + (du(v) g(w, z) - du(w) g(v, z)) grad u`
`  - N (g(w, z) v - g(v, z) w)`.

In dimension `d` its contractions are

* `Ric^ĝ = Ric - (d - 2) (Hess u - du ⊗ du) - (Δu + (d - 2) N) g`,
* `S^ĝ = e^{-2u} (S - 2 (d - 1) Δu - (d - 1) (d - 2) N)`,
* `G^ĝ = G - (d - 2) (Hess u - du ⊗ du) + (d - 2) (Δu + (d - 3) N / 2) g` for the Einstein tensor,

and for a pair `v, w` spanning a nondegenerate plane, with `D = g(v, v) g(w, w) - g(v, w)²`,

`K^ĝ(v, w) = e^{-2u} (K(v, w) + Q / D - N)`, where
`Q = 2 g(v, w) Hess u(v, w) - g(v, v) Hess u(w, w) - g(w, w) Hess u(v, v)`
`  + g(v, v) du(w)² + g(w, w) du(v)² - 2 g(v, w) du(v) du(w)`.

The formula for the curvature operator on vector fields holds for strong metrics of class `C^k`,
`k ≥ 1`, on Banach manifolds, for `u` of class `C^k` on `M` and in addition `C²` at the point; the
second condition matters only for `k = 1`. There `grad u` is written as the sharp
`(g y).inverse (du)`. The tensor formulas are for finite-dimensional manifolds and
connections of class `C¹`, since these are the connections with a
`CovariantDerivative.curvatureTensor`; `g` and `u` are of class `C^k` with `2 ≤ k`.

The Riemannian case, for the metrics of Riemannian bundle instances, is deduced from this file in
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Basic`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsMetricCompatible.curvatureOperator_conformal`: the curvature operator of `e^{2u} g`.
* `IsLeviCivitaConnection.curvatureTensor_conformal`: the curvature tensor.
* `IsLeviCivitaConnection.ricciTensor_conformal`: the Ricci tensor.
* `IsLeviCivitaConnection.scalarCurvature_conformal`: the scalar curvature.
* `IsLeviCivitaConnection.einsteinTensor_conformal`: the Einstein tensor.
* `IsLeviCivitaConnection.sectionalCurvature_conformal`: the sectional curvatures of nondegenerate
  planes.

## References

* A. L. Besse, *Einstein Manifolds*, Springer (1987), Section 1.J.
* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press (1983),
  Chapter 3, for the gradient, the Hessian and the curvature tensor at any signature.
-/

public section

open Bundle CovariantDerivative Filter Module
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### The contractions of the correction term -/

section LinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {B : LinearMap.BilinForm ℝ V} {S : V →ₗ[ℝ] V} {φ : V →ₗ[ℝ] ℝ} {a : V}

/-- The trace over `z` of the conformal correction of `R(z, v)w`. Here `B`, `S`, `φ` and `a` stand
for `g`, `∇ grad u`, `du` and `grad u`. -/
private theorem trace_eq_of_conformal {R R' : V →ₗ[ℝ] V} (hφ : ∀ z, B a z = φ z)
    (v w : V)
    (h : ∀ z, R' z = R z + B (S z) w • v - B (S v) w • z + B z w • S v - B v w • S z +
      (φ v * φ w) • z - (φ z * φ w) • v + (φ z * B v w - φ v * B z w) • a -
      φ a • (B v w • z - B z w • v)) :
    LinearMap.trace ℝ V R' = LinearMap.trace ℝ V R -
      (finrank ℝ V - 2) * (B (S v) w - φ v * φ w) -
      (LinearMap.trace ℝ V S + (finrank ℝ V - 2) * φ a) * B v w := by
  have hR' : R' = R + ((LinearMap.flip B w).comp S).smulRight v - B (S v) w • LinearMap.id +
      (LinearMap.flip B w).smulRight (S v) - B v w • S + (φ v * φ w) • LinearMap.id -
      φ w • φ.smulRight v + B v w • φ.smulRight a - φ v • (LinearMap.flip B w).smulRight a -
      φ a • B v w • LinearMap.id + φ a • (LinearMap.flip B w).smulRight v := by
    ext z
    rw [h z]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.id_apply]
    module
  rw [hR']
  simp only [map_add, map_sub, map_smul, LinearMap.trace_smulRight, LinearMap.trace_id,
    LinearMap.comp_apply, LinearMap.flip_apply, smul_eq_mul, hφ]
  ring

/-- The metric trace of the conformal change of the Ricci tensor. -/
private theorem traceOf_eq_of_conformal (hB : B.Nondegenerate) (hφ : ∀ z, B a z = φ z)
    {Ric Ric' : LinearMap.BilinForm ℝ V}
    (h : ∀ v w, Ric' v w = Ric v w - (finrank ℝ V - 2) * (B (S v) w - φ v * φ w) -
      (LinearMap.trace ℝ V S + (finrank ℝ V - 2) * φ a) * B v w) :
    B.traceOf hB Ric' = B.traceOf hB Ric - 2 * (finrank ℝ V - 1) * LinearMap.trace ℝ V S -
      (finrank ℝ V - 1) * (finrank ℝ V - 2) * φ a := by
  have hS : B.traceOf hB (B.compLeft S) = LinearMap.trace ℝ V S :=
    B.traceOf_eq_trace hB fun v w ↦ (B.compLeft_apply S v w).symm
  have hφφ : B.traceOf hB (LinearMap.BilinForm.linMulLin φ φ) = φ a := by
    rw [B.traceOf_eq_trace hB (S := φ.smulRight a) (fun v w ↦ by simp [hφ]),
      LinearMap.trace_smulRight]
  have hRic : Ric' = Ric - ((finrank ℝ V - 2 : ℝ) • (B.compLeft S -
      LinearMap.BilinForm.linMulLin φ φ) +
        (LinearMap.trace ℝ V S + (finrank ℝ V - 2) * φ a) • B) := by
    ext v w
    simp [h, sub_sub]
  rw [hRic, LinearMap.BilinForm.traceOf_sub, map_add, map_smul, map_smul,
    LinearMap.BilinForm.traceOf_sub, hS, hφφ, LinearMap.BilinForm.traceOf_self]
  simp only [smul_eq_mul]
  ring

end LinearAlgebra

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {u : M → ℝ} {hu : ContMDiff I 𝓘(ℝ) k u}

/-! ### The curvature operator -/

/-- **Curvature under a conformal change, on vector fields.** Let `g` be a strong metric of class
`C^k`, `k ≥ 1`, of any signature, on a manifold `M` modelled on a Banach space, and let `u` be of
class `C^k` on `M` and in addition `C²` at `x`, which matters only for `k = 1`. Let `∇` and `∇^ĝ` be
torsion-free connections compatible with `g` and `ĝ = e^{2u} g`. With `G = g^♯(du)`,

`R^ĝ(X, Y)Z = R(X, Y)Z + g(∇_X G, Z) Y - g(∇_Y G, Z) X + g(X, Z) ∇_Y G - g(Y, Z) ∇_X G`
`  + du(Y) du(Z) X - du(X) du(Z) Y + (du(X) g(Y, Z) - du(Y) g(X, Z)) G`
`  - du(G) (g(Y, Z) X - g(X, Z) Y)`

at `x`. The hypotheses on the fields are that `X`, `Y`, `∇_X Z` and `∇_Y Z` are differentiable at
`x`, and that `Z` is differentiable near `x`. -/
theorem IsMetricCompatible.curvatureOperator_conformal [CompleteSpace E]
    (h : g.IsMetricCompatible cov) (ht : cov.IsTorsionFree) (hg : g.IsStrong) (hk : 1 ≤ k)
    (h' : (g.conformal u hu).IsMetricCompatible cov') (ht' : cov'.IsTorsionFree) {x : M}
    (hux : ContMDiffAt I 𝓘(ℝ) 2 u x) {X Y Z : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : ∀ᶠ y in 𝓝 x, MDiffAt (T% Z) y)
    (hXZ : MDiffAt (T% (fun y ↦ cov Z y (X y))) x)
    (hYZ : MDiffAt (T% (fun y ↦ cov Z y (Y y))) x) :
    letI G := fun y ↦ (g y).inverse (mvfderiv I u y)
    cov'.curvatureOperator X Y Z x =
      cov.curvatureOperator X Y Z x +
        g x (cov G x (X x)) (Z x) • Y x - g x (cov G x (Y x)) (Z x) • X x +
        g x (X x) (Z x) • cov G x (Y x) - g x (Y x) (Z x) • cov G x (X x) +
        (mvfderiv I u x (Y x) * mvfderiv I u x (Z x)) • X x -
        (mvfderiv I u x (X x) * mvfderiv I u x (Z x)) • Y x +
        (mvfderiv I u x (X x) * g x (Y x) (Z x) -
          mvfderiv I u x (Y x) * g x (X x) (Z x)) • G x -
        mvfderiv I u x (G x) • (g x (Y x) (Z x) • X x - g x (X x) (Z x) • Y x) := by
  set G : Π y : M, TangentSpace I y := fun y ↦ (g y).inverse (mvfderiv I u y) with hG_def
  have hZx := hZ.self_of_nhds
  -- `∇^ĝ` is `∇ + A` on differentiable fields, with `A` the conformal connection tensor.
  rw [curvatureOperator_eq_of_forall_apply_eq_add
    (fun _ _ hτ v ↦ h.apply_eq_add_conformalConnectionTensor hk hg hu ht h' ht' hτ v) hZ hXZ hYZ
    (mdifferentiableAt_conformalConnectionTensor_apply hg hk hux hZx hX)
    (mdifferentiableAt_conformalConnectionTensor_apply hg hk hux hZx hY),
    h.cov_conformalConnectionTensor hg hk hux hZx hY,
    h.cov_conformalConnectionTensor hg hk hux hZx hX,
    ← cov.isTorsionFree_iff.1 ht hX hY, ← hG_def,
    h.apply_inverse_mvfderiv_comm ht hg hk hux (Y x) (X x)]
  -- What remains is algebra in the tangent space at `x`.
  have hGx (w : TangentSpace I x) : g x (G x) w = mvfderiv I u x w := hg.apply_inverse_apply x _ w
  have hinv : (g x).inverse (mvfderiv I u x) = G x := rfl
  simp only [conformalConnectionTensor_apply, hinv, map_add, map_sub, map_smul, add_apply,
    sub_apply, smul_apply, hGx, g.apply_comm x (Z x) (X x),
    g.apply_comm x (Z x) (Y x), g.apply_comm x (Y x) (X x)]
  module

/-! ### The curvature tensor and its contractions -/

section Tensor

variable [FiniteDimensional ℝ E] [T2Space M] [ContMDiffCovariantDerivative cov 1]
  [ContMDiffCovariantDerivative cov' 1]

/-- **The curvature tensor under a conformal change**, at every signature. For Levi-Civita
connections of `g` and `ĝ = e^{2u} g`,

`R^ĝ(v, w)z = R(v, w)z + Hess u(v, z) w - Hess u(w, z) v + g(v, z) ∇_w grad u - g(w, z) ∇_v grad u`
`  + du(w) du(z) v - du(v) du(z) w + (du(v) g(w, z) - du(w) g(v, z)) grad u`
`  - g(grad u, grad u) (g(w, z) v - g(v, z) w)`,

where `Hess u(v, z) = g(∇_v grad u, z)` and `∇`, `grad` are those of `g`. -/
theorem IsLeviCivitaConnection.curvatureTensor_conformal (h : g.IsLeviCivitaConnection cov)
    (h' : (g.conformal u hu).IsLeviCivitaConnection cov') (hk : 2 ≤ k) (x : M)
    (v w z : TangentSpace I x) :
    cov'.curvatureTensor x v w z =
      cov.curvatureTensor x v w z +
        g x (cov (g.gradient u) x v) z • w - g x (cov (g.gradient u) x w) z • v +
        g x v z • cov (g.gradient u) x w - g x w z • cov (g.gradient u) x v +
        (mvfderiv I u x w * mvfderiv I u x z) • v - (mvfderiv I u x v * mvfderiv I u x z) • w +
        (mvfderiv I u x v * g x w z - mvfderiv I u x w * g x v z) • g.gradient u x -
        g x (g.gradient u x) (g.gradient u x) • (g x w z • v - g x v z • w) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  have hd {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) (y : M) : MDiffAt (T% W) y :=
    hW.mdifferentiable (by simp) y
  have hcov {V W : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W)) :
      MDiffAt (T% (fun y ↦ cov W y (V y))) x :=
    cov.mdifferentiable_apply (hV.of_le (by simp)) (hW.of_le (by simp)) x
  rw [cov'.curvatureTensor_apply x hX hY hZ, cov.curvatureTensor_apply x hX hY hZ,
    h.isMetricCompatible.curvatureOperator_conformal h.isTorsionFree g.isStrong
      (one_le_two.trans hk) h'.isMetricCompatible h'.isTorsionFree (hu.of_le hk x) (hd hX x)
      (hd hY x) (.of_forall (hd hZ)) (hcov hX hZ) (hcov hY hZ)]
  simp only [g.inverse_mvfderiv, apply_gradient_left]

/-- **The Ricci tensor under a conformal change**, at every signature. In dimension `d`, for
Levi-Civita connections of `g` and `ĝ = e^{2u} g`,

`Ric^ĝ = Ric - (d - 2) (Hess u - du ⊗ du) - (Δu + (d - 2) g(grad u, grad u)) g`,

where `Hess u(v, w) = g(∇_v grad u, w)` and `Δu = tr(v ↦ ∇_v grad u)`. -/
theorem IsLeviCivitaConnection.ricciTensor_conformal (h : g.IsLeviCivitaConnection cov)
    (h' : (g.conformal u hu).IsLeviCivitaConnection cov') (hk : 2 ≤ k) (x : M)
    (v w : TangentSpace I x) :
    cov'.ricciTensor x v w =
      cov.ricciTensor x v w -
        (finrank ℝ E - 2) *
          (g x (cov (g.gradient u) x v) w - mvfderiv I u x v * mvfderiv I u x w) -
        (LinearMap.trace ℝ (TangentSpace I x) (cov (g.gradient u) x) +
          (finrank ℝ E - 2) * g x (g.gradient u x) (g.gradient u x)) * g x v w := by
  rw [ricciTensor_apply, ricciTensor_apply, g.apply_gradient_left,
    ← TauCeti.finrank_tangentSpace (I := I) x]
  exact trace_eq_of_conformal (B := (g x).toBilinForm)
    (S := (cov (g.gradient u) x : TangentSpace I x →ₗ[ℝ] TangentSpace I x))
    (φ := (mvfderiv I u x : TangentSpace I x →ₗ[ℝ] ℝ)) (g.apply_gradient_left u x) v w fun z ↦ by
      simpa only [LinearMap.flip_apply, apply_gradient_left, ContinuousLinearMap.toBilinForm_apply,
        ContinuousLinearMap.coe_coe] using
        h.curvatureTensor_conformal h' hk x z v w

/-- **The scalar curvature under a conformal change**, at every signature. In dimension `d`, for
Levi-Civita connections of `g` and `ĝ = e^{2u} g`,

`S^ĝ = e^{-2u} (S - 2 (d - 1) Δu - (d - 1) (d - 2) g(grad u, grad u))`,

where `Δu = tr(v ↦ ∇_v grad u)`. -/
theorem IsLeviCivitaConnection.scalarCurvature_conformal (h : g.IsLeviCivitaConnection cov)
    (h' : (g.conformal u hu).IsLeviCivitaConnection cov') (hk : 2 ≤ k) (x : M) :
    (g.conformal u hu).scalarCurvature cov' x =
      (Real.exp (2 * u x))⁻¹ * (g.scalarCurvature cov x -
        2 * (finrank ℝ E - 1) * LinearMap.trace ℝ (TangentSpace I x) (cov (g.gradient u) x) -
        (finrank ℝ E - 1) * (finrank ℝ E - 2) * g x (g.gradient u x) (g.gradient u x)) := by
  rw [conformal_eq_rescale, scalarCurvature_rescale, scalarCurvature_def, scalarCurvature_def,
    g.apply_gradient_left, ← TauCeti.finrank_tangentSpace (I := I) x]
  congr 1
  refine traceOf_eq_of_conformal (B := (g x).toBilinForm)
    (S := (cov (g.gradient u) x : TangentSpace I x →ₗ[ℝ] TangentSpace I x))
    (φ := (mvfderiv I u x : TangentSpace I x →ₗ[ℝ] ℝ)) (a := g.gradient u x) (g.nondegenerate x)
    (g.apply_gradient_left u x) fun v w ↦ ?_
  simpa only [apply_gradient_left, TauCeti.finrank_tangentSpace,
    ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe] using
    h.ricciTensor_conformal h' hk x v w

/-- **The Einstein tensor under a conformal change**, at every signature. In dimension `d`, for
Levi-Civita connections of `g` and `ĝ = e^{2u} g`,

`G^ĝ = G - (d - 2) (Hess u - du ⊗ du) + (d - 2) (Δu + (d - 3) / 2 g(grad u, grad u)) g`,

where `Hess u(v, w) = g(∇_v grad u, w)` and `Δu = tr(v ↦ ∇_v grad u)`. In dimension two the
Einstein tensors agree. -/
theorem IsLeviCivitaConnection.einsteinTensor_conformal (h : g.IsLeviCivitaConnection cov)
    (h' : (g.conformal u hu).IsLeviCivitaConnection cov') (hk : 2 ≤ k) (x : M)
    (v w : TangentSpace I x) :
    (g.conformal u hu).einsteinTensor cov' x v w =
      g.einsteinTensor cov x v w -
        (finrank ℝ E - 2) *
          (g x (cov (g.gradient u) x v) w - mvfderiv I u x v * mvfderiv I u x w) +
        (finrank ℝ E - 2) * (LinearMap.trace ℝ (TangentSpace I x) (cov (g.gradient u) x) +
          (finrank ℝ E - 3) / 2 * g x (g.gradient u x) (g.gradient u x)) * g x v w := by
  have hexp : Real.exp (2 * u x) ≠ 0 := (Real.exp_pos _).ne'
  rw [einsteinTensor_apply, einsteinTensor_apply, h.scalarCurvature_conformal h' hk,
    h.ricciTensor_conformal h' hk, conformal_apply]
  field_simp
  ring

/-- **Sectional curvature under a conformal change**, at every signature. For Levi-Civita
connections of `g` and `ĝ = e^{2u} g` and a pair `v`, `w` that spans a nondegenerate plane, with
Gram determinant `D = g(v, v) g(w, w) - g(v, w)²` and `Hess u(v, w) = g(∇_v grad u, w)`,

`K^ĝ(v, w) = e^{-2u} (K(v, w) + Q / D - g(grad u, grad u))`, where
`Q = 2 g(v, w) Hess u(v, w) - g(v, v) Hess u(w, w) - g(w, w) Hess u(v, v)`
`  + g(v, v) du(w)² + g(w, w) du(v)² - 2 g(v, w) du(v) du(w)`.

The planes are nondegenerate for both metrics or for neither; on the other pairs both sectional
curvatures are `0` by convention. -/
theorem IsLeviCivitaConnection.sectionalCurvature_conformal (h : g.IsLeviCivitaConnection cov)
    (h' : (g.conformal u hu).IsLeviCivitaConnection cov') (hk : 2 ≤ k) {x : M}
    {v w : TangentSpace I x} (hvw : (g x).toBilinForm.gramDet ![v, w] ≠ 0) :
    (g.conformal u hu).sectionalCurvature cov' x v w =
      (Real.exp (2 * u x))⁻¹ * (g.sectionalCurvature cov x v w +
        (2 * g x v w * g x (cov (g.gradient u) x v) w - g x v v * g x (cov (g.gradient u) x w) w -
          g x w w * g x (cov (g.gradient u) x v) v + g x v v * mvfderiv I u x w ^ 2 +
          g x w w * mvfderiv I u x v ^ 2 -
          2 * g x v w * mvfderiv I u x v * mvfderiv I u x w) /
            (g x).toBilinForm.gramDet ![v, w] -
        g x (g.gradient u x) (g.gradient u x)) := by
  rw [conformal_eq_rescale, sectionalCurvature_rescale, sectionalCurvature_apply,
    sectionalCurvature_apply, h.curvatureTensor_conformal h' hk, div_eq_inv_mul]
  rw [gramDet_toBilinForm_pair] at hvw ⊢
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
    apply_gradient_left, g.apply_comm x w v,
    h.apply_gradient_comm (one_le_two.trans hk) (hu.of_le hk x) w v]
  field_simp
  ring

end Tensor

end TauCeti.Manifold.ContMDiffNondegenerateMetric
