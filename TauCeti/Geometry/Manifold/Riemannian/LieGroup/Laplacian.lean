/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.InvariantVectorField.Deriv
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.BiInvariant

/-!
# The Hessian and the Laplace–Beltrami operator of a bi-invariant metric

Let `G` be a Lie group with an *ad-invariant left-invariant* metric: the left-invariant vector
fields `X_a = mulInvariantVectorField a` have constant inner products, and the inner product at the
identity satisfies `⟪⁅a, b⁆, c⟫ = -⟪b, ⁅a, c⁆⟫`. Every bi-invariant metric is of this kind. Write
`R_a f` for the derivative of `f` along `X_a`, which is
`TauCeti.frameDeriv I mulInvariantVectorField a f`. The Levi-Civita connection is
`∇_{X_a} X_b = ½ X_⁅a, b⁆`, so at every point where `f` is `C²`

`Hess f (X_a, X_b) = R_a (R_b f) - ½ R_⁅a, b⁆ f`.

The correction term vanishes for `a = b`. Hence the Laplace–Beltrami operator `div grad`, the trace
of the Hessian, is the sum of squares `∑ᵢ R_{bᵢ} (R_{bᵢ} f)` for every orthonormal basis `(bᵢ)` of
the Lie algebra.

## Main results

* `TauCeti.Manifold.hessian_mulInvariantVectorField`: the Hessian on left-invariant fields.
* `TauCeti.Manifold.hessian_mulInvariantVectorField_self`: on the diagonal it is `R_a (R_a f)`.
* `TauCeti.Manifold.laplaceBeltrami_eq_sum_frameDeriv_mulInvariantVectorField`: the
  Laplace–Beltrami operator is the sum of squares of an orthonormal basis of the Lie algebra.

## References

* M. Liao, *Lévy Processes in Lie Groups*, Cambridge Tracts in Mathematics 162, Cambridge
  University Press, 2004, Chapter 2.
* J. Milnor, *Curvatures of left invariant metrics on Lie groups*, Advances in Math. 21 (1976),
  293–329.
-/

public section

open Bundle CovariantDerivative Manifold
open scoped ContDiff Manifold

noncomputable section

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 3 G]
  [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I 1 E (fun g : G ↦ TangentSpace I g)]

variable
  (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
    inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
  (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
    (innerₗ (TangentSpace I (1 : G))))
  {f : G → ℝ} {g : G}

include hL had

/-- The Hessian of a function for an ad-invariant left-invariant metric on a Lie group, on
left-invariant fields: `Hess f (X_a, X_b) = R_a (R_b f) - ½ R_⁅a, b⁆ f`, at every point where `f`
is `C²`. -/
theorem hessian_mulInvariantVectorField (hf : ContMDiffAt I 𝓘(ℝ) 2 f g)
    (a b : TangentSpace I (1 : G)) :
    hessian I f g (mulInvariantVectorField a g) (mulInvariantVectorField b g) =
      frameDeriv I mulInvariantVectorField a (frameDeriv I mulInvariantVectorField b f) g -
        (2 : ℝ)⁻¹ * frameDeriv I mulInvariantVectorField ⁅a, b⁆ f g := by
  have hb : frameDeriv I mulInvariantVectorField b f =
      fun y ↦ mvfderiv I f y (mulInvariantVectorField b y) :=
    funext (frameDeriv_apply _ b f)
  have hab : mvfderiv I f g (mulInvariantVectorField ((2 : ℝ)⁻¹ • ⁅a, b⁆) g) =
      (2 : ℝ)⁻¹ * frameDeriv I mulInvariantVectorField ⁅a, b⁆ f g := by
    rw [← frameDeriv_apply mulInvariantVectorField ((2 : ℝ)⁻¹ • ⁅a, b⁆) f g,
      frameDeriv_mulInvariantVectorField_smul, Pi.smul_apply, smul_eq_mul]
  rw [hessian_apply_eq_mvfderiv_sub g hf _ _ (mdifferentiableAt_mulInvariantVectorField b),
    (isLeviCivitaConnection_leviCivitaConnection (M := G) I).apply_mulInvariantVectorField
      hL had a b g, hab, hb, frameDeriv_apply _ a]

/-- For an ad-invariant left-invariant metric on a Lie group, the Hessian of `f` on the diagonal is
the second derivative along a left-invariant field: `Hess f (X_a, X_a) = R_a (R_a f)`. -/
theorem hessian_mulInvariantVectorField_self (hf : ContMDiffAt I 𝓘(ℝ) 2 f g)
    (a : TangentSpace I (1 : G)) :
    hessian I f g (mulInvariantVectorField a g) (mulInvariantVectorField a g) =
      frameDeriv I mulInvariantVectorField a (frameDeriv I mulInvariantVectorField a f) g := by
  rw [hessian_mulInvariantVectorField hL had hf, lie_self, frameDeriv_apply _ (0 : _),
    mulInvariantVectorField_zero, Pi.zero_apply, map_zero, mul_zero, sub_zero]

/-- **The Laplace–Beltrami operator of a bi-invariant metric is a sum of squares.** For an
ad-invariant left-invariant metric on a Lie group and an orthonormal basis `(bᵢ)` of the Lie
algebra, `div grad f = ∑ᵢ R_{bᵢ} (R_{bᵢ} f)` at every point where `f` is `C²`. -/
theorem laplaceBeltrami_eq_sum_frameDeriv_mulInvariantVectorField {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I (1 : G))) (hf : ContMDiffAt I 𝓘(ℝ) 2 f g) :
    laplaceBeltrami I f g =
      ∑ i, frameDeriv I mulInvariantVectorField (b i)
        (frameDeriv I mulInvariantVectorField (b i) f) g := by
  have : ContMDiffMul I 1 G := .of_le (n := 3) (by norm_num)
  let e : TangentSpace I (1 : G) ≃ₗᵢ[ℝ] TangentSpace I g :=
    (mulInvariantVectorFieldEquiv I g).toLinearEquiv.isometryOfInner fun a c ↦ by
      simpa using hL g a c
  have he (a : TangentSpace I (1 : G)) : e a = mulInvariantVectorField a g :=
    mulInvariantVectorFieldEquiv_apply g a
  rw [laplaceBeltrami_eq_sum_hessian I f g (b.map e)]
  simp only [OrthonormalBasis.map_apply, he, hessian_mulInvariantVectorField_self hL had hf]

end TauCeti.Manifold
