/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Second
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.SecondDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Second derivatives of the lowered curvature tensor

The Ricci identity for the lowered curvature, differentiated contracted Bianchi identity,
and the resulting trace formula for the rough Laplacian.

## References

* P. Topping, *Lectures on the Ricci Flow*, Cambridge University Press (2006), Section 2.4,
  Proposition 2.4.1.
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
-/

public noncomputable section

open Bundle FiberBundle TauCeti
open scoped ContDiff InnerProductSpace Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞] [RiemannianBundle (TangentSpace I : M → Type _)]

variable {cov} in
/-- At a point where torsion vanishes, the commutator of the second derivatives of the lowered
curvature is the negative of the four curvature slot actions. The last two inputs follow the
native curvature four-tensor convention. -/
theorem IsMetricCompatible.inner_secondCovariantDerivativeCurvatureTensor_sub_swap
    [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hcov : IsMetricCompatible (V := (TangentSpace I : M → Type _)) cov)
    (x : M) (ht : cov.torsion x = 0) (a b u v z w : TangentSpace I x) :
    inner ℝ (cov.secondCovariantDerivativeCurvatureTensor cov x a b u v w) z -
      inner ℝ (cov.secondCovariantDerivativeCurvatureTensor cov x b a u v w) z =
        -(cov.curvatureFourTensor x).endomorphismSlotSum
          (cov.curvatureTensor x a b).toContinuousLinearMap ![u, v, z, w] := by
  rw [← inner_sub_left, cov.secondCovariantDerivativeCurvatureTensor_sub_swap cov x ht]
  simp only [FourTensor.endomorphismSlotSum_apply_vec, LinearMap.coe_toContinuousLinearMap',
    curvatureFourTensor_apply, inner_sub_left]
  rw [hcov.inner_curvatureTensor_eq_neg x a b]
  abel

section Divergence

private def derivCurvaturePairing (y : M) (u v w : TangentSpace I y) :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
  ((cov.derivCurvatureTensor cov y).compr₂
    ((innerₗ _).flip w ∘ₗ LinearMap.applyₗ v ∘ₗ LinearMap.applyₗ u)).toContinuousBilinearMap

private theorem derivCurvaturePairing_apply (y : M) (u v w p q : TangentSpace I y) :
    cov.derivCurvaturePairing y u v w p q =
      inner ℝ (cov.derivCurvatureTensorCLM cov y p q u v) w := by
  simp only [derivCurvaturePairing, derivCurvatureTensorCLM_apply,
    LinearMap.toContinuousBilinearMap_apply, LinearMap.compr₂_apply, LinearMap.comp_apply,
    LinearMap.applyₗ_apply_apply, LinearMap.flip_apply, innerₗ_apply_apply]

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

private theorem mdifferentiableAt_derivCurvaturePairing_apply
    {x : M} {U V W P Q : ∀ y : M, TangentSpace I y}
    (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (hP : MDiffAt (T% P) x) (hQ : MDiffAt (T% Q) x) :
    MDiffAt (fun y ↦ cov.derivCurvaturePairing y (U y) (V y) (W y) (P y) (Q y)) x := by
  simpa only [derivCurvaturePairing_apply] using
    TauCeti.Manifold.mdifferentiableAt_inner
      (cov.mdifferentiableAt_derivCurvatureTensorCLM_apply cov hP hQ hU hV) hW

private theorem IsMetricCompatible.derivBilinearTensor_derivCurvaturePairing_apply
    (hcov : IsMetricCompatible (V := (TangentSpace I : M → Type _)) cov)
    {x : M} {U V W : ∀ y : M, TangentSpace I y}
    (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (a p q : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ cov.derivCurvaturePairing y (U y) (V y) (W y)) x p q a =
      inner ℝ (cov.secondCovariantDerivativeCurvatureTensor cov x a p q (U x) (V x)) (W x) +
        cov.derivCurvaturePairing x (cov U x a) (V x) (W x) p q +
        cov.derivCurvaturePairing x (U x) (cov V x a) (W x) p q +
        cov.derivCurvaturePairing x (U x) (V x) (cov W x a) p q := by
  obtain ⟨P, hP, rfl⟩ := exists_contMDiff_section_eq I E ∞ p
  obtain ⟨Q, hQ, rfl⟩ := exists_contMDiff_section_eq I E ∞ q
  have hPx := hP.mdifferentiableAt (x := x) (by simp)
  have hQx := hQ.mdifferentiableAt (x := x) (by simp)
  rw [cov.derivBilinearTensor_apply (fun _ _ h₁ h₂ ↦
    cov.mdifferentiableAt_derivCurvaturePairing_apply hU hV hW h₁ h₂) hPx hQx a]
  simp only [derivCurvaturePairing_apply]
  have h := hcov.mvfderiv_inner_eq (fun _ ↦ a)
    (cov.mdifferentiableAt_derivCurvatureTensorCLM_apply cov hPx hQx hU hV) hW
  rw [h, cov.secondCovariantDerivativeCurvatureTensor_apply cov hPx hQx hU hV]
  simp only [inner_sub_left]
  ring

private theorem derivCurvaturePairing_metricTrace
    (hcov : IsMetricCompatible (V := (TangentSpace I : M → Type _)) cov) (ht : cov.torsion = 0)
    (x : M) (u v w : TangentSpace I x) :
    LinearMap.BilinMap.metricTrace (cov.derivCurvaturePairing x u v w).toLinearMap₁₂ =
      cov.derivRicciTensor x u v w - cov.derivRicciTensor x u w v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [LinearMap.BilinMap.metricTrace_eq_sum _ b]
  simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, derivCurvaturePairing_apply,
    derivCurvatureTensorCLM_apply] using
      hcov.sum_inner_derivCurvatureTensor_self_eq_sub ht x b u v w

variable {cov} in
/-- The covariant derivative of the divergence of lowered curvature is the difference
of the two second Ricci derivatives given by the contracted second Bianchi identity for a
globally torsion-free, metric-compatible tangent connection. -/
theorem IsMetricCompatible.sum_inner_secondCovariantDerivativeCurvatureTensor_self_eq_sub
    (hcov : IsMetricCompatible (V := (TangentSpace I : M → Type _)) cov) (ht : cov.torsion = 0)
    (x : M) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (a u v w : TangentSpace I x) :
    (∑ i, inner ℝ (cov.secondCovariantDerivativeCurvatureTensor cov x a (e i) (e i) u v) w) =
      cov.secondCovariantDerivativeRicciTensor x a w u v -
        cov.secondCovariantDerivativeRicciTensor x a v u w := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hUx := hU.mdifferentiableAt (x := x) (by simp)
  have hVx := hV.mdifferentiableAt (x := x) (by simp)
  have hWx := hW.mdifferentiableAt (x := x) (by simp)
  let B := fun y ↦ cov.derivCurvaturePairing y (U y) (V y) (W y)
  have hpair ⦃P Q : ∀ y : M, TangentSpace I y⦄ (hP : MDiffAt (T% P) x)
      (hQ : MDiffAt (T% Q) x) : MDiffAt (fun y ↦ B y (P y) (Q y)) x :=
    cov.mdifferentiableAt_derivCurvaturePairing_apply hUx hVx hWx hP hQ
  have htrace := hcov.mvfderiv_metricTrace_apply_eq_sum hpair e a
  dsimp only [B] at htrace
  simp_rw [cov.derivCurvaturePairing_metricTrace hcov ht] at htrace
  rw [mvfderiv_fun_sub (cov.mdifferentiableAt_derivRicciTensor_apply hWx hUx hVx)
    (cov.mdifferentiableAt_derivRicciTensor_apply hVx hUx hWx), sub_apply,
    cov.mvfderiv_derivRicciTensor_apply hWx hUx hVx,
    cov.mvfderiv_derivRicciTensor_apply hVx hUx hWx] at htrace
  simp_rw [hcov.derivBilinearTensor_derivCurvaturePairing_apply cov hUx hVx hWx,
    Finset.sum_add_distrib, derivCurvaturePairing_apply, derivCurvatureTensorCLM_apply,
    hcov.sum_inner_derivCurvatureTensor_self_eq_sub ht] at htrace
  linarith only [htrace]

end Divergence

/-- The rough Laplacian of curvature, paired with the lowering vector, is the negative trace
of the lowered second covariant derivative of curvature. -/
theorem inner_roughLaplacian_curvatureTensorCLM
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (x : M) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v z w : TangentSpace I x) :
    inner ℝ ((cov.hom (cov.hom (cov.hom cov))).roughLaplacian cov cov.curvatureTensorCLM
      x u v w) z =
      -(∑ i, inner ℝ (cov.secondCovariantDerivativeCurvatureTensor cov x (e i) (e i) u v w) z) := by
  rw [roughLaplacian_eq_sum _ _ _ _ e]
  simp only [neg_apply, sum_apply, inner_neg_left, sum_inner,
    secondCovariantDerivativeCurvatureTensor_def]

section Laplacian

variable {cov}
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- For a Levi-Civita connection, the negative lowered rough Laplacian of curvature
is the alternating combination of second Ricci derivatives and traced curvature actions. -/
theorem IsLeviCivitaConnection.neg_inner_roughLaplacian_curvatureTensorCLM_eq
    (hLC : cov.IsLeviCivitaConnection I)
    (x : M) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v z w : TangentSpace I x) :
    let D := cov.secondCovariantDerivativeRicciTensor x
    (-inner ℝ ((cov.hom (cov.hom (cov.hom cov))).roughLaplacian cov cov.curvatureTensorCLM
      x u v w) z =
      D u z v w - D u w v z - D v z u w + D v w u z +
        ∑ i, ((cov.curvatureFourTensor x).endomorphismSlotSum
          (cov.curvatureTensor x u (e i)).toContinuousLinearMap ![e i, v, z, w] -
          (cov.curvatureFourTensor x).endomorphismSlotSum
            (cov.curvatureTensor x v (e i)).toContinuousLinearMap ![e i, u, z, w])) := by
  let T (a b p q : TangentSpace I x) :=
    inner ℝ (cov.secondCovariantDerivativeCurvatureTensor cov x a b p q w) z
  let D := cov.secondCovariantDerivativeRicciTensor x
  have hdiv (p q : TangentSpace I x) :
      (∑ i, T p (e i) (e i) q) = D p z q w - D p w q z :=
    hLC.isMetricCompatible.sum_inner_secondCovariantDerivativeCurvatureTensor_self_eq_sub
      hLC.torsion x e p q w z
  have hcomm (p q : TangentSpace I x) :
      (∑ i, T p (e i) (e i) q) - (∑ i, T (e i) p (e i) q) =
        -(∑ i, (cov.curvatureFourTensor x).endomorphismSlotSum
          (cov.curvatureTensor x p (e i)).toContinuousLinearMap ![e i, q, z, w]) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      hLC.isMetricCompatible.inner_secondCovariantDerivativeCurvatureTensor_sub_swap
        x (congrFun hLC.torsion x) p (e i) (e i) q z w
  have hcyc : (∑ i, T (e i) (e i) u v) - (∑ i, T (e i) u (e i) v) +
      (∑ i, T (e i) v (e i) u) = 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h := cov.secondCovariantDerivativeCurvatureTensor_cyclic_eq_zero
      cov x (Filter.Eventually.of_forall (congrFun hLC.torsion)) (e i) (e i) u v w
    rw [cov.secondCovariantDerivativeCurvatureTensor_antisymm cov x (e i) u v (e i) w] at h
    have hp := congrArg (fun a : TangentSpace I x ↦ inner ℝ a z) h
    simpa only [T, inner_add_left, inner_neg_left, inner_zero_left, sub_eq_add_neg] using hp
  have hu := hcomm u v
  have hv := hcomm v u
  rw [hdiv] at hu hv
  dsimp only
  rw [cov.inner_roughLaplacian_curvatureTensorCLM x e, neg_neg, Finset.sum_sub_distrib]
  dsimp only [T, D] at hcyc hu hv
  linarith only [hcyc, hu, hv]

end Laplacian

end CovariantDerivative
