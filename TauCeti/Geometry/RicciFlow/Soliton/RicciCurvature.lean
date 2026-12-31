/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Soliton.Conservation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.FourTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism.SecondDerivative
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Geometry.RicciFlow.Soliton.Scalar.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Contraction
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Ricci curvature of gradient Ricci solitons

On a gradient soliton, the antisymmetrized covariant derivative of Ricci is
`(∇_u Ric)(v,w) - (∇_v Ric)(u,w) = -⟪R(u,v) grad f, w⟫`. The drifted
Laplacians of Ricci and scalar curvature are their soliton scale terms minus
the corresponding contractions of the curvature reaction tensor.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {f : M → ℝ} {c : ℝ} (hsol : SatisfiesGradientRicciSolitonEquation (I := I) f c)

local notation "∇" => leviCivitaConnection I M

include hsol

/-- On a gradient soliton the antisymmetrized derivative of Ricci is minus the curvature
action on the gradient of its potential. -/
theorem derivRicciTensor_sub_swap (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) (u v w : TangentSpace I x) :
    ∇.derivRicciTensor x v w u - ∇.derivRicciTensor x u w v =
      -inner ℝ (∇.curvatureTensor x u v (mgradient I f x)) w := by
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient (by simpa using hf)
  have h := ∇.secondCovariantDerivative_sub_swap_of_torsion_eq_zero ∇
    (congrFun (torsion_leviCivitaConnection_eq_zero I) x) hG u v
  have hp := congrArg (fun z : TangentSpace I x ↦ inner ℝ z w) h
  simp only [inner_sub_left, hsol.inner_secondCovariantDerivative_mgradient hf] at hp
  linarith only [hp]

private theorem secondCovariantDerivativeRicciTensor_sub_swap_derivative (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) (a u v w : TangentSpace I x) :
    ∇.secondCovariantDerivativeRicciTensor x a u v w -
      ∇.secondCovariantDerivativeRicciTensor x a v u w =
      -inner ℝ (∇.derivCurvatureTensor ∇ x a u v (mgradient I f x)) w -
        inner ℝ (∇.curvatureTensor x u v (∇ (mgradient I f) x a)) w := by
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hUd : MDiffAt (T% U) x := hU.mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hWd : MDiffAt (T% W) x := hW.mdifferentiableAt (by simp)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient (by simpa using hf)
  let R := curvatureOperator ∇ U V (mgradient I f)
  have hRd : MDiffAt (T% R) x :=
    (contMDiff_curvatureOperator ∇ hU hV hG).mdifferentiableAt (by simp)
  have hR (y : M) : R y = ∇.curvatureTensor y (U y) (V y) (mgradient I f y) :=
    (curvatureTensor_apply ∇ y hU hV hG).symm
  have hc : (fun y ↦ ∇.derivRicciTensor y (V y) (W y) (U y) -
      ∇.derivRicciTensor y (U y) (W y) (V y)) =
      fun y ↦ -inner ℝ (R y) (W y) := by
    funext y
    rw [hR, hsol.derivRicciTensor_sub_swap hf]
  have hd := congrArg (fun F : M → ℝ ↦ mvfderiv I F x a) hc
  rw [mvfderiv_fun_sub (∇.mdifferentiableAt_derivRicciTensor_apply hUd hVd hWd)
    (∇.mdifferentiableAt_derivRicciTensor_apply hVd hUd hWd)] at hd
  simp only [sub_apply, ∇.mvfderiv_derivRicciTensor_apply hUd hVd hWd,
    ∇.mvfderiv_derivRicciTensor_apply hVd hUd hWd] at hd
  have hneg : mvfderiv I (fun y ↦ -inner ℝ (R y) (W y)) x a =
      -mvfderiv I (fun y ↦ inner ℝ (R y) (W y)) x a := by
    rw [mvfderiv_fun_neg, neg_apply]
  rw [hneg] at hd
  have hm := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (FiberBundle.extend E a) hRd hWd
  simp only [FiberBundle.extend_apply_self] at hm
  rw [hm, hR] at hd
  have hR' := derivCurvatureTensor_apply ∇ ∇ x a hU hV hG
  have he := congrArg (fun z : TangentSpace I x ↦ inner ℝ z (W x)) hR'
  simp only [inner_sub_left] at he
  linarith only [hd, he,
    hsol.derivRicciTensor_sub_swap hf x (∇ U x a) (V x) (W x),
    hsol.derivRicciTensor_sub_swap hf x (U x) (∇ V x a) (W x),
    hsol.derivRicciTensor_sub_swap hf x (U x) (V x) (∇ W x a)]

private theorem sum_inner_curvatureTensor_covariantDerivative_mgradient
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    (∑ i, inner ℝ (∇.curvatureTensor x (b i) u (∇ (mgradient I f) x (b i))) v) =
      -c * ∇.ricciTensor x u v + ∑ i, ∑ j, ∇.ricciTensor x (b i) (b j) *
        inner ℝ (∇.curvatureTensor x u (b i) (b j)) v := by
  have hterm (i : ι) :
      inner ℝ (∇.curvatureTensor x (b i) u (∇ (mgradient I f) x (b i))) v =
        -c * inner ℝ (∇.curvatureTensor x u (b i) (b i)) v +
          ∑ j, ∇.ricciTensor x (b i) (b j) * inner ℝ (∇.curvatureTensor x u (b i) (b j)) v := by
    have hcoeff (j : ι) : inner ℝ (b j) (∇ (mgradient I f) x (b i)) =
        c * inner ℝ (b j) (b i) - ∇.ricciTensor x (b i) (b j) := by
      rw [real_inner_comm (∇ (mgradient I f) x (b i)) (b j),
        hsol.inner_covariantDerivative_mgradient, real_inner_comm (b j) (b i)]
    let L := (innerₗ (TangentSpace I x) v) ∘ₗ ∇.curvatureTensor x u (b i)
    have hL (w : TangentSpace I x) : L w = inner ℝ (∇.curvatureTensor x u (b i) w) v := by
      simpa only [L, LinearMap.comp_apply, innerₗ_apply_apply] using
        real_inner_comm (∇.curvatureTensor x u (b i) w) v
    rw [∇.curvatureTensor_antisymm x (b i) u, LinearMap.neg_apply, inner_neg_left, ← hL,
      ← b.sum_apply_mul_inner L]
    have hsplit (j : ι) : L (b j) * inner ℝ (b j) (∇ (mgradient I f) x (b i)) =
        c * (L (b j) * inner ℝ (b j) (b i)) - ∇.ricciTensor x (b i) (b j) * L (b j) := by
      rw [hcoeff]
      ring
    simp only [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, b.sum_apply_mul_inner, neg_sub]
    simp only [hL]
    ring
  have hm := isMetricCompatible_leviCivitaConnection I (M := M)
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    hm.sum_inner_curvatureTensor_last_two_diag_eq_ricciTensor]

private theorem sum_secondCovariantDerivativeRicciTensor_sub_derivRicciTensor
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    (∑ i, ∇.secondCovariantDerivativeRicciTensor x (b i) (b i) u v) -
      ∇.derivRicciTensor x u v (mgradient I f x) =
        2 * c * ∇.ricciTensor x u v - 2 * ∑ i, ∑ j, ∇.ricciTensor x (b i) (b j) *
          inner ℝ (∇.curvatureTensor x u (b i) (b j)) v := by
  have hLC := isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  have hm := hLC.isMetricCompatible
  have hswap (i : ι) := hsol.secondCovariantDerivativeRicciTensor_sub_swap_derivative
    hf x (b i) (b i) u v
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ) (fun i _ ↦ hswap i)
  simp only [neg_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    hm.sum_inner_derivCurvatureTensor_self_eq_sub ht,
    hsol.sum_inner_curvatureTensor_covariantDerivative_mgradient] at hsum
  have hcomm := hLC.sum_secondCovariantDerivativeRicciTensor_commutator_eq_sum_sub_sum x b u v
  simp only [Finset.sum_sub_distrib, hm.secondCovariantDerivativeRicciTensor_tensor_slots_comm ht
    x _ _ v (b _)] at hcomm
  have hdiv := hm.two_mul_sum_secondCovariantDerivativeRicciTensor_eq_hessian ht x b u v
  rw [hsol.hessian_scalarCurvature_apply hf,
    hsol.ricciTensor_covariantDerivative_mgradient x b] at hdiv
  have hswap' := hsol.derivRicciTensor_sub_swap hf x u v (mgradient I f x)
  rw [hm.inner_curvatureTensor_self_eq_zero x u v (mgradient I f x)] at hswap'
  linarith only [hsum, hcomm, hdiv, hswap']

/-- On a smooth gradient soliton the drifted Ricci Laplacian equals `2 c Ric` minus the
Ricci contraction of the curvature reaction tensor. The rough Laplacian has negative
trace convention. -/
theorem neg_inner_roughLaplacian_ricciEndomorphism_sub_derivRicciTensor
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (u v : TangentSpace I x) :
    -inner ℝ ((∇.hom ∇).roughLaplacian ∇ (∇.ricciEndomorphism
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)) x u) v -
      ∇.derivRicciTensor x u v (mgradient I f x) =
        2 * c * ∇.ricciTensor x u v -
          FourTensor.ricci (FourTensor.reactionTensor (∇.curvatureFourTensor x)) u v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hLC := isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)
  have hm := hLC.isMetricCompatible
  have hr := hm.isAlgebraicCurvature_curvatureFourTensor (cov := ∇)
    (torsion_leviCivitaConnection_eq_zero I) x
  rw [hLC.neg_inner_roughLaplacian_ricciEndomorphism_eq_sum x b,
    hsol.sum_secondCovariantDerivativeRicciTensor_sub_derivRicciTensor hf x b,
    hr.ricci_reactionTensor_apply_orthonormalBasis b]
  simp only [ricci_curvatureFourTensor, curvatureFourTensor_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [∇.curvatureTensor_antisymm x (b i) u, LinearMap.neg_apply, inner_neg_left,
    hm.inner_curvatureTensor_eq_neg x u (b i) v (b j), neg_neg, real_inner_comm v]

/-- On a smooth gradient soliton the drifted scalar Laplacian equals `2 c R` minus the
scalar contraction of the curvature reaction tensor. -/
theorem laplaceBeltrami_scalarCurvature_sub_mvfderiv_eq_reaction
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    laplaceBeltrami I ∇.scalarCurvature x -
      mvfderiv I ∇.scalarCurvature x (mgradient I f x) =
        2 * c * ∇.scalarCurvature x -
          FourTensor.scalar (FourTensor.reactionTensor (∇.curvatureFourTensor x)) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hm := isMetricCompatible_leviCivitaConnection I (M := M)
  have hr := hm.isAlgebraicCurvature_curvatureFourTensor (cov := ∇)
    (torsion_leviCivitaConnection_eq_zero I) x
  rw [hsol.laplaceBeltrami_scalarCurvature_sub_mvfderiv hf x b,
    hr.scalar_reactionTensor_apply_orthonormalBasis b, ricci_curvatureFourTensor]

end TauCeti.Manifold.SatisfiesGradientRicciSolitonEquation
