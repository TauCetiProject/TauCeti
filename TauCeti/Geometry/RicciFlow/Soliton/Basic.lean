/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# The gradient Ricci soliton equation

The native soliton equation is `Ric + Hess f = c g`. Potential regularity is supplied separately
when constructing its flow. Adding a constant to the potential leaves the equation unchanged;
a constant potential gives the Einstein equation. Tracing the equation gives
`R + Δf = n c`, with no regularity assumption on the potential.

## References

* P. Topping, *Lectures on the Ricci flow*, §1.2.
* The public formalizations https://github.com/frenzymath/lean-eval-submissions and
  https://github.com/frenzymath/PoincareConjecture.
-/

public section

noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The gradient Ricci soliton equation `Ric + Hess f = c g` for the ambient metric. -/
def SatisfiesGradientRicciSolitonEquation (f : M → ℝ) (c : ℝ) : Prop :=
  ∀ (x : M) (v w : TangentSpace I x),
    (leviCivitaConnection I M).ricciTensor x v w + hessian I f x v w = c * inner ℝ v w

/-- Characterize a gradient Ricci soliton by its bilinear metric equation. -/
theorem satisfiesGradientRicciSolitonEquation_iff {f : M → ℝ} {c : ℝ} :
    SatisfiesGradientRicciSolitonEquation (I := I) f c ↔ ∀ (x : M) (v w : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x v w + hessian I f x v w = c * inner ℝ v w := by
  rfl

/-- Adding a constant to a potential does not change the soliton equation. -/
theorem satisfiesGradientRicciSolitonEquation_add_const_iff (f : M → ℝ) (a c : ℝ) :
    SatisfiesGradientRicciSolitonEquation (I := I) (fun x ↦ f x + a) c ↔
      SatisfiesGradientRicciSolitonEquation (I := I) f c := by
  simp only [satisfiesGradientRicciSolitonEquation_iff,
    I.hessian_eq_inner_leviCivitaConnection_mgradient, mgradient_add_const]

/-- A constant potential gives exactly the Einstein equation for the ambient metric. -/
@[simp]
theorem satisfiesGradientRicciSolitonEquation_const_iff (a c : ℝ) :
    SatisfiesGradientRicciSolitonEquation (I := I) (fun _ : M ↦ a) c ↔
      ∀ (x : M) (v w : TangentSpace I x),
        (leviCivitaConnection I M).ricciTensor x v w = c * inner ℝ v w := by
  simp only [satisfiesGradientRicciSolitonEquation_iff, hessian_const, add_zero]

namespace SatisfiesGradientRicciSolitonEquation

local notation "∇" => leviCivitaConnection I M

variable {f : M → ℝ} {c : ℝ} (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)

include hsol

/-- The soliton equation expresses the covariant derivative of the gradient as the
soliton constant times the metric minus the Ricci tensor. -/
theorem inner_covariantDerivative_mgradient (x : M) (u v : TangentSpace I x) :
    inner ℝ (∇ (mgradient I f) x u) v = c * inner ℝ u v - ∇.ricciTensor x u v := by
  rw [← I.hessian_eq_inner_leviCivitaConnection_mgradient]
  linarith only [(satisfiesGradientRicciSolitonEquation_iff.mp hsol) x u v]

/-- Contracting the soliton equation with Ricci gives `Ric(v, ∇_u grad f) = c Ric(u,v) - Ric²(u,v)`,
where the square is expanded in an orthonormal basis. -/
theorem ricciTensor_covariantDerivative_mgradient
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    ∇.ricciTensor x v (∇ (mgradient I f) x u) =
      c * ∇.ricciTensor x u v - ∑ i, ∇.ricciTensor x u (b i) * ∇.ricciTensor x (b i) v := by
  have hr (w z : TangentSpace I x) := (isMetricCompatible_leviCivitaConnection I)
    |>.ricciTensor_comm (cov := ∇) (torsion_leviCivitaConnection_eq_zero I) x w z
  have hcoeff (j : ι) :
      inner ℝ (b j) (∇ (mgradient I f) x u) = c * inner ℝ (b j) u - ∇.ricciTensor x u (b j) := by
    rw [real_inner_comm (∇ (mgradient I f) x u) (b j), hsol.inner_covariantDerivative_mgradient,
      real_inner_comm (b j) u]
  have hsum (w : TangentSpace I x) :
      ∑ i, ∇.ricciTensor x (b i) v * inner ℝ (b i) w = ∇.ricciTensor x w v := by
    simpa only [LinearMap.flip_apply] using b.sum_apply_mul_inner ((∇.ricciTensor x).flip v) w
  rw [hr v, ← hsum (∇ (mgradient I f) x u)]
  simp only [hcoeff, mul_sub, mul_left_comm _ c, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Tracing the soliton equation gives `R + Δf = n c`. -/
theorem scalarCurvature_add_laplaceBeltrami (x : M) :
    ∇.scalarCurvature x + laplaceBeltrami I f x = (Module.finrank ℝ E : ℝ) * c := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hs := satisfiesGradientRicciSolitonEquation_iff.mp hsol
  rw [∇.scalarCurvature_eq_sum x b, laplaceBeltrami_eq_sum_hessian I f x b,
    ← Finset.sum_add_distrib]
  simp only [hs, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    TauCeti.finrank_tangentSpace]

end SatisfiesGradientRicciSolitonEquation

end TauCeti.Manifold
