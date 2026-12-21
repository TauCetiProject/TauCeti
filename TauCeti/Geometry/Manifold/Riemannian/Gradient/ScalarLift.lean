/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Lift
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Unit

/-!
# Hessian pairing of real gradient lifts

The covariant derivative of the real gradient lift, paired with a tangent to the level,
is the Hessian scaled by the lift's scalar coefficient.

## References

* <https://github.com/frenzymath/lean-eval-submissions>
* <https://github.com/frenzymath/PoincareConjecture>
-/

public noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {x : M}

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The covariant derivative of a real gradient lift pairs with a level tangent as the Hessian
scaled by `r / ‖∇f‖²`. -/
theorem inner_leviCivitaConnection_gradientLift_real
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hx : mgradient I f x ≠ 0)
    (r : ℝ) (v w : TangentSpace I x) (hw : mvfderiv I f x w = 0) :
    ⟪leviCivitaConnection I M (fun y ↦ gradientLift I f r y) x v, w⟫_ℝ =
      (r * (‖mgradient I f x‖ ^ 2)⁻¹) * hessian I f x v w := by
  have : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have ha := (contMDiffAt_const (c := r)).mul
    (((contMDiffAt_norm_mgradient (n := 1) hf hx).pow 2).inv₀
      (pow_ne_zero _ (norm_ne_zero_iff.2 hx)))
  have hEq : (fun y ↦ gradientLift I f r y) =
      (fun y ↦ r * (‖mgradient I f y‖ ^ 2)⁻¹) • mgradient I f :=
    funext fun _ ↦ gradientLift_real_eq_smul r
  rw [hEq]
  exact inner_leviCivitaConnection_smul_mgradient_of_mvfderiv_eq_zero hf
    (ha.mdifferentiableAt (by simp)) v w hw

end TauCeti.Manifold
