/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Second
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative.Hom

/-!
# Lowering an index of covariant derivatives

For a metric-compatible connection, lowering the output of an endomorphism field
with the fibre inner product commutes with one and two covariant derivatives.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle FiberBundle
open scoped ContDiff InnerProductSpace Manifold Topology

namespace CovariantDerivative.IsMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]
  [IsContMDiffRiemannianBundle I 1 F V]
  {cov : CovariantDerivative I F V}
  {A : Π y : M, V y →L[ℝ] V y} {B : Π y : M, V y →L[ℝ] V y →L[ℝ] ℝ}

/-- Lowering the output of the covariant derivative of an endomorphism gives the derivative
of its lowered bilinear form. The two fields need only be related near the evaluation point. -/
theorem inner_hom_eq_derivBilinearTensor (hcov : cov.IsMetricCompatible) {x : M}
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (A y)) x)
    (hpair : ∀ᶠ y in 𝓝 x, ∀ u v, inner ℝ (A y u) v = B y u v)
    (a : TangentSpace I x) (u v : V x) :
    inner ℝ (cov.hom cov A x a u) v = cov.derivBilinearTensor B x u v a := by
  have hU := mdifferentiableAt_extend I F u
  have hV := mdifferentiableAt_extend I F v
  have hp ⦃σ τ : Π y : M, V y⦄ (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x :=
    ((hA.clm_bundle_apply hσ).inner_bundle hτ).congr_of_eventuallyEq
      (hpair.mono fun y hy ↦ (hy (σ y) (τ y)).symm)
  have heq : (fun y ↦ inner ℝ (A y (extend F u y)) (extend F v y)) =ᶠ[𝓝 x]
      fun y ↦ B y (extend F u y) (extend F v y) := hpair.mono fun y hy ↦ hy _ _
  have hd := hcov.mvfderiv_inner_eq (fun _ ↦ a) (hA.clm_bundle_apply hU) hV
  rw [heq.mvfderiv_eq] at hd
  rw [hom_apply_eq_extend cov cov hA a u, cov.derivBilinearTensor_apply_eq_extend hp u v a]
  simp only [inner_sub_left, extend_apply_self, hpair.self_of_nhds] at hd ⊢
  linarith only [hd]

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffCovariantDerivative cov ∞]

/-- Lowering the output commutes with the second covariant derivative. The connection on
the tangent directions may differ from the metric connection on the endomorphism bundle. -/
theorem inner_secondCovariantDerivative_hom_eq_secondCovariantDerivative_bilinear
    (hcov : cov.IsMetricCompatible) (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) y (A y)))
    (hB : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) y (B y)))
    (hpair : ∀ y u v, inner ℝ (A y u) v = B y u v)
    (x : M) (a b : TangentSpace I x) (u v : V x) :
    inner ℝ ((cov.hom cov).secondCovariantDerivative covT A x a b u) v =
      cov.bilinear.secondCovariantDerivative covT B x a b u v := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  have hU := mdifferentiableAt_extend I F u
  have hV := mdifferentiableAt_extend I F v
  have hD := (cov.hom cov).contMDiff_apply hY hA
  have hfirst (y : M) (c : TangentSpace I y) (p q : V y) :
      inner ℝ (cov.hom cov A y c p) q = cov.bilinear B y c p q := by
    rw [hcov.inner_hom_eq_derivBilinearTensor (hA.mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall hpair), cov.bilinear_apply (hB.mdifferentiableAt (by simp))]
  have hd := hcov.mvfderiv_inner_eq (fun _ ↦ a)
    ((hD.mdifferentiableAt (by simp)).clm_bundle_apply hU) hV
  have heq := cov.secondCovariantDerivative_hom_apply covT cov hA hY hU a
  have hleft := congrArg (fun z : V x ↦ inner ℝ z v) heq
  have hbur := cov.secondCovariantDerivative_bilinear_apply covT hB x
    (hY.mdifferentiableAt (by simp)) hU hV a
  simp only [extend_apply_self, hfirst] at hd hbur
  simp only [inner_sub_left, hfirst, extend_apply_self] at hleft
  linarith only [hd, hbur, hleft]

end CovariantDerivative.IsMetricCompatible
