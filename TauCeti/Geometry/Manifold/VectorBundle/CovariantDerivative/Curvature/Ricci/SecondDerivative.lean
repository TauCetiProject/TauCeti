/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Second
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Contraction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric

/-!
# Differentiating the Ricci contractions

`secondCovariantDerivativeRicciTensor` evaluates the second covariant derivative of Ricci
on two derivative directions and two Ricci inputs.
The pointwise Ricci identity gives the derivative commutator for a torsion-free connection.
Its Ricci slots are symmetric for a metric-compatible torsion-free connection. The two Hessian
contractions come from the metric trace of Ricci and the twice contracted Bianchi identity.
`sum_secondCovariantDerivativeRicciTensor_commutator_eq_sum_sub_sum` gives the contracted
derivative commutator, and `sum_palatini_secondCovariantDerivativeRicciTensor_eq_sum_add_sub`
combines the contractions in the Palatini formula.

## References

* P. Topping, *Lectures on the Ricci Flow*, CUP (2006), §§2.3–2.5.
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- The second covariant derivative of Ricci, evaluated on two derivative directions followed
by the two inputs of the Ricci tensor. -/
def secondCovariantDerivativeRicciTensor
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (a b u v : TangentSpace I x) : ℝ :=
  cov.bilinear.secondCovariantDerivative cov
    (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x a b u v

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The second derivative of Ricci is the second bilinear covariant derivative of
the Ricci tensor, evaluated on the given directions and tensor inputs. -/
theorem secondCovariantDerivativeRicciTensor_def
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (a b u v : TangentSpace I x) :
    cov.secondCovariantDerivativeRicciTensor x a b u v =
      cov.bilinear.secondCovariantDerivative cov
        (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x a b u v :=
  (rfl)

/-- The second covariant derivative of Ricci is symmetric in its two Ricci inputs,
with both derivative directions fixed. -/
theorem IsMetricCompatible.secondCovariantDerivativeRicciTensor_tensor_slots_comm
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov) (ht : cov.torsion = 0)
    (x : M) (a b u v : TangentSpace I x) :
    cov.secondCovariantDerivativeRicciTensor x a b u v =
      cov.secondCovariantDerivativeRicciTensor x a b v u := by
  simp only [secondCovariantDerivativeRicciTensor_def]
  apply cov.secondCovariantDerivative_bilinear_apply_tensor_slots_comm cov
  intro y p q
  simpa only [LinearMap.toContinuousBilinearMap_apply] using
    IsMetricCompatible.ricciTensor_comm (cov := cov) hcov ht y p q

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Differentiating the first Ricci derivative on sections gives the second Ricci
derivative and one term for each differentiated input. -/
theorem mvfderiv_derivRicciTensor_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    {U V W : ∀ y : M, TangentSpace I y} {x : M}
    (hW : MDiffAt (T% W) x) (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x)
    (a : TangentSpace I x) :
    mvfderiv I (fun y ↦ cov.derivRicciTensor y (U y) (V y) (W y)) x a =
      cov.secondCovariantDerivativeRicciTensor x a (W x) (U x) (V x) +
        cov.derivRicciTensor x (cov U x a) (V x) (W x) +
        cov.derivRicciTensor x (U x) (cov V x a) (W x) +
        cov.derivRicciTensor x (U x) (V x) (cov W x a) := by
  have h := cov.secondCovariantDerivative_bilinear_apply cov
    cov.contMDiff_ricciTensor x hW hU hV a
  simp only [← secondCovariantDerivativeRicciTensor_def, bilinear_ricciTensor_apply] at h
  linarith only [h]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Where torsion vanishes, commuting the second Ricci derivatives gives the negative of
the curvature action on both Ricci inputs. -/
theorem secondCovariantDerivativeRicciTensor_sub_swap
    (x : M) (ht : cov.torsion x = 0) (u v w z : TangentSpace I x) :
    cov.secondCovariantDerivativeRicciTensor x u v w z -
      cov.secondCovariantDerivativeRicciTensor x v u w z =
      -(cov.ricciTensor x (cov.curvatureTensor x u v w) z +
        cov.ricciTensor x w (cov.curvatureTensor x u v z)) := by
  have h := cov.bilinear.secondCovariantDerivative_sub_swap_of_torsion_eq_zero cov ht
    cov.contMDiff_ricciTensor u v
  have h' := congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ B w z) h
  simpa only [secondCovariantDerivativeRicciTensor_def, sub_apply,
    curvatureTensor_bilinear_apply, LinearMap.toContinuousBilinearMap_apply] using h'

section Hessian

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Differentiating the Ricci metric trace gives the scalar Hessian, with the two
derivative directions kept outside the trace. -/
theorem IsMetricCompatible.sum_secondCovariantDerivativeRicciTensor_self_eq_hessian
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov) (ht : cov.torsion = 0)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (a c : TangentSpace I x) :
    ∑ i, cov.secondCovariantDerivativeRicciTensor x a c (b i) (b i) =
      hessian I cov.scalarCurvature x a c := by
  have hRic := cov.contMDiff_ricciTensor
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  let B := fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap
  let D := fun y ↦ cov.bilinear B y (Y y)
  have hD := contMDiff_apply cov.bilinear hY (by simpa using hRic)
  have hpair ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x)
      (hτ : MDiffAt (T% τ) x) : MDiffAt (fun y ↦ D y (σ y) (τ y)) x :=
    (hD.mdifferentiableAt (by simp)).clm_bundle_apply₂_trivial hσ hτ
  have htrace (y : M) :
      LinearMap.BilinMap.metricTrace (D y).toLinearMap₁₂ =
        mvfderiv I cov.scalarCurvature y (Y y) := by
    rw [LinearMap.BilinMap.metricTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I y))]
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, D, B,
      bilinear_ricciTensor_apply]
    exact hcov.sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature y
      (stdOrthonormalBasis ℝ (TangentSpace I y)) (Y y)
  have hd := hcov.mvfderiv_metricTrace_apply_eq_sum hpair b a
  simp_rw [htrace] at hd
  have hh := hessian_apply_eq_mvfderiv_sub_of_isLeviCivitaConnection ⟨hcov, ht⟩
    (((cov.contMDiff_scalarCurvature (n := ⊤)) x).of_le (by simp)) a Y
    (hY.mdifferentiableAt (by simp))
  have hterm (i : ι) :
      cov.bilinear.secondCovariantDerivative cov B x a (Y x) (b i) (b i) =
        cov.derivBilinearTensor D x (b i) (b i) a -
          cov.derivRicciTensor x (b i) (b i) (cov Y x a) := by
    rw [secondCovariantDerivative_apply _ _ hRic x hY]
    simp only [sub_apply, D]
    rw [cov.bilinear_apply (hD.mdifferentiableAt (by simp)),
      cov.bilinear_apply (hRic.mdifferentiableAt (by simp)), ← derivRicciTensor_def]
  have heq : (∑ i, cov.bilinear.secondCovariantDerivative cov B x a (Y x) (b i) (b i)) =
      (∑ i, cov.derivBilinearTensor D x (b i) (b i) a) -
        mvfderiv I cov.scalarCurvature x (cov Y x a) := by
    calc
      _ = ∑ i, (cov.derivBilinearTensor D x (b i) (b i) a -
          cov.derivRicciTensor x (b i) (b i) (cov Y x a)) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = _ := by
        rw [Finset.sum_sub_distrib,
          hcov.sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature]
  simpa only [secondCovariantDerivativeRicciTensor_def, B] using
    heq.trans (by linarith)

/-- Differentiating twice contracted Bianchi gives half the scalar Hessian. The trace
contains the inner derivative direction and the first Ricci input. -/
theorem IsMetricCompatible.two_mul_sum_secondCovariantDerivativeRicciTensor_eq_hessian
    (hcov : CovariantDerivative.IsMetricCompatible
      (V := fun y : M ↦ TangentSpace I y) cov) (ht : cov.torsion = 0)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (a c : TangentSpace I x) :
    2 * ∑ i, cov.secondCovariantDerivativeRicciTensor x a (b i) (b i) c =
      hessian I cov.scalarCurvature x a c := by
  have hRic := cov.contMDiff_ricciTensor
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  let B := fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap
  let D := cov.bilinearDerivativeApplyRight B W
  have hpair ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x)
      (hτ : MDiffAt (T% τ) x) : MDiffAt (fun y ↦ D y (σ y) (τ y)) x :=
    cov.mdifferentiableAt_bilinearDerivativeApplyRight_apply hRic
      (hW.mdifferentiableAt (by simp)) hσ hτ
  have htrace (y : M) : LinearMap.BilinMap.metricTrace (D y).toLinearMap₁₂ =
      (1 / 2 : ℝ) * mvfderiv I cov.scalarCurvature y (W y) := by
    rw [LinearMap.BilinMap.metricTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I y))]
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, D, B,
      bilinearDerivativeApplyRight_apply, bilinear_ricciTensor_apply]
    have h := hcov.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht y
      (stdOrthonormalBasis ℝ (TangentSpace I y)) (W y)
    linarith
  have hd := hcov.mvfderiv_metricTrace_apply_eq_sum hpair b a
  simp_rw [htrace] at hd
  have hR : ContMDiff I 𝓘(ℝ) ∞ cov.scalarCurvature := cov.contMDiff_scalarCurvature
  have hdf : MDiffAt (fun y ↦ mvfderiv I cov.scalarCurvature y (W y)) x := by
    have hsection := hR.contMDiff_totalSpaceMk_mvfderiv.clm_bundle_apply hW
    exact Bundle.Trivial.mdifferentiableAt_section_iff.mp
      (hsection.mdifferentiableAt (by simp))
  rw [mvfderiv_fun_mul mdifferentiableAt_const hdf] at hd
  simp only [mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul] at hd
  have hh := hessian_apply_eq_mvfderiv_sub_of_isLeviCivitaConnection ⟨hcov, ht⟩
    ((hR x).of_le (by simp)) a W (hW.mdifferentiableAt (by simp))
  have hterm := cov.derivBilinearTensor_bilinearDerivativeApplyRight_apply hRic x
    (hW.mdifferentiableAt (by simp)) a
  simp_rw [D, B, hterm] at hd
  rw [Finset.sum_add_distrib] at hd
  have hdiv : 2 * ∑ i, cov.bilinear B x (b i) (b i) (cov W x a) =
      mvfderiv I cov.scalarCurvature x (cov W x a) := by
    simp only [B, bilinear_ricciTensor_apply]
    exact hcov.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht x b (cov W x a)
  simp only [secondCovariantDerivativeRicciTensor_def]
  linarith

end Hessian

/-- Commuting the two derivative directions under the Ricci contraction produces the
Ricci square minus the curvature–Ricci term. -/
theorem IsLeviCivitaConnection.sum_secondCovariantDerivativeRicciTensor_commutator_eq_sum_sub_sum
    [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
    (hLC : CovariantDerivative.IsLeviCivitaConnection I cov)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (a c : TangentSpace I x) :
    (∑ i : ι, (cov.secondCovariantDerivativeRicciTensor x (b i) a c (b i) -
      cov.secondCovariantDerivativeRicciTensor x a (b i) c (b i))) =
      (∑ i, cov.ricciTensor x a (b i) * cov.ricciTensor x (b i) c) -
        ∑ i, ∑ j, cov.ricciTensor x (b i) (b j) *
          inner ℝ (cov.curvatureTensor x a (b i) (b j)) c := by
  let H := cov.secondCovariantDerivativeRicciTensor x
  have hpoint (i : ι) : H (b i) a c (b i) - H a (b i) c (b i) =
      cov.ricciTensor x (cov.curvatureTensor x a (b i) c) (b i) +
        cov.ricciTensor x (cov.curvatureTensor x a (b i) (b i)) c := by
    have h := cov.secondCovariantDerivativeRicciTensor_sub_swap
      x (congrFun hLC.torsion x) (b i) a c (b i)
    rw [cov.curvatureTensor_antisymm x (b i) a] at h
    simp only [LinearMap.neg_apply, map_neg] at h
    rw [IsMetricCompatible.ricciTensor_comm (cov := cov) hLC.isMetricCompatible hLC.torsion x c
      (cov.curvatureTensor x a (b i) (b i))] at h
    simpa only [H, neg_add_rev, neg_neg, add_comm] using h
  have hsum : (∑ i, (H (b i) a c (b i) - H a (b i) c (b i))) =
      ∑ i, (cov.ricciTensor x (cov.curvatureTensor x a (b i) c) (b i) +
        cov.ricciTensor x (cov.curvatureTensor x a (b i) (b i)) c) :=
    Finset.sum_congr rfl (fun i _ ↦ hpoint i)
  dsimp only [H] at hsum
  have hfirst := hLC.isMetricCompatible.sum_apply_curvatureTensor_eq_neg_sum_mul_inner
    x b (cov.ricciTensor x) a c
  rw [hsum, Finset.sum_add_distrib, hfirst,
    hLC.isMetricCompatible.sum_apply_curvatureTensor_last_two_diag_eq_sum_mul
      hLC.torsion x b (cov.ricciTensor x) a c]
  rw [neg_add_eq_sub]
  simp only [IsMetricCompatible.ricciTensor_comm (cov := cov) hLC.isMetricCompatible hLC.torsion x]

/-- The contracted Palatini combination reduces to the rough Ricci trace and
twice the curvature–Ricci contraction minus twice the Ricci square. -/
theorem IsLeviCivitaConnection.sum_palatini_secondCovariantDerivativeRicciTensor_eq_sum_add_sub
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hLC : CovariantDerivative.IsLeviCivitaConnection I cov)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    (∑ i, (cov.secondCovariantDerivativeRicciTensor x (b i) (b i) u v -
      cov.secondCovariantDerivativeRicciTensor x (b i) u v (b i) -
      cov.secondCovariantDerivativeRicciTensor x (b i) v u (b i) +
      cov.secondCovariantDerivativeRicciTensor x u v (b i) (b i))) =
      (∑ i, cov.secondCovariantDerivativeRicciTensor x (b i) (b i) u v) +
        2 * (∑ i, ∑ j, cov.ricciTensor x (b i) (b j) *
          inner ℝ (cov.curvatureTensor x u (b i) (b j)) v) -
        2 * ∑ i, cov.ricciTensor x u (b i) * cov.ricciTensor x (b i) v := by
  let H := cov.secondCovariantDerivativeRicciTensor x
  let Q (a c : TangentSpace I x) :=
    ∑ i, cov.ricciTensor x a (b i) * cov.ricciTensor x (b i) c
  let S (a c : TangentSpace I x) := ∑ i, ∑ j, cov.ricciTensor x (b i) (b j) *
    inner ℝ (cov.curvatureTensor x a (b i) (b j)) c
  have hm := hLC.isMetricCompatible
  have hHsym (a c p q : TangentSpace I x) : H a c p q = H a c q p :=
    hm.secondCovariantDerivativeRicciTensor_tensor_slots_comm hLC.torsion x a c p q
  have hcomm (a c : TangentSpace I x) :
      (∑ i, H (b i) a c (b i)) = (∑ i, H a (b i) (b i) c) + Q a c - S a c := by
    have h := hLC.sum_secondCovariantDerivativeRicciTensor_commutator_eq_sum_sub_sum x b a c
    simp only [Finset.sum_sub_distrib] at h
    have hs : (∑ i, H a (b i) c (b i)) = ∑ i, H a (b i) (b i) c :=
      Finset.sum_congr rfl fun i _ ↦ hHsym a (b i) c (b i)
    rw [hs] at h
    linarith
  have hdiv (a c : TangentSpace I x) :
      2 * (∑ i, H a (b i) (b i) c) = hessian I cov.scalarCurvature x a c :=
    hm.two_mul_sum_secondCovariantDerivativeRicciTensor_eq_hessian hLC.torsion x b a c
  have htrace : (∑ i, H u v (b i) (b i)) = hessian I cov.scalarCurvature x u v :=
    hm.sum_secondCovariantDerivativeRicciTensor_self_eq_hessian hLC.torsion x b u v
  have hsym := hessian_symm x (cov.contMDiff_scalarCurvature (n := 2)).contMDiffAt v u
  have hQ := hm.sum_ricciTensor_mul_comm hLC.torsion x b v u
  have hS := hm.sum_mul_inner_curvatureTensor_comm hLC.torsion x b (cov.ricciTensor x)
    (IsMetricCompatible.ricciTensor_comm (cov := cov) hm hLC.torsion x) v u
  -- Contracted Bianchi cancels the Hessians after commuting both derivative pairs.
  dsimp only [H] at hcomm htrace hdiv
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcomm u v, hcomm v u, htrace]
  dsimp only [Q, S]
  linarith only [hdiv u v, hdiv v u, hsym, hQ, hS]

end CovariantDerivative
