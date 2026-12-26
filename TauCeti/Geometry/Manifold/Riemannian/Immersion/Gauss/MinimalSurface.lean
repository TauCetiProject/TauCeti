/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Gauss.Manifold
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Minimal
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.TangentialTrace
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import Mathlib.Data.Fin.Tuple.Reflection
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Sectional
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Tangential Ricci curvature of minimal surfaces

For a minimal isometric surface immersion into a three-manifold, the tangential trace of
ambient Ricci curvature bounds half the sum of the ambient and intrinsic scalar curvatures.
The Gauss correction has a sign because the second fundamental form has trace zero.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Claim 18.12.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]
  [IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle J 1 F (TangentSpace J : N → Type _)]
  [IsContMDiffRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle J 2 F (TangentSpace J : N → Type _)]
  {covM : CovariantDerivative I E (TangentSpace I : M → Type _)}
  {covN : CovariantDerivative J F (TangentSpace J : N → Type _)}
  [ContMDiffCovariantDerivative covM ∞] [ContMDiffCovariantDerivative covN ∞]
  {f : M → N}

/-- At a minimal point of an isometric surface immersion in dimension three, the trace of
ambient Ricci on the immersed tangent plane bounds the mean of the scalar curvatures. -/
theorem
  add_div_two_le_sum_ricciTensor_of_immersionMeanCurvatureVector_eq_zero
    (hM : covM.IsLeviCivitaConnection) (hN : covN.IsLeviCivitaConnection)
    {x : M} {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) (hf : ContMDiffOn I J 3 f U)
    (hisom : ∀ y ∈ U, ∀ u v : TangentSpace I y,
      inner ℝ u v = inner ℝ (mfderiv I J f y u) (mfderiv I J f y v))
    (hF : Module.finrank ℝ F = 3)
    (hmin : immersionMeanCurvatureVector (I := I) covN f x = 0)
    (b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x)) :
    (covN.scalarCurvature (f x) + covM.scalarCurvature x) / 2 ≤
      ∑ i, covN.ricciTensor (f x) (mfderiv I J f x (b i)) (mfderiv I J f x (b i)) := by
  have hb : ![b 0, b 1] = ⇑b := FinVec.etaExpand_eq _
  have hbN : Orthonormal ℝ ![mfderiv I J f x (b 0), mfderiv I J f x (b 1)] := by
    have hmap : ![mfderiv I J f x (b 0), mfderiv I J f x (b 1)] =
        fun i ↦ mfderiv I J f x (b i) :=
      FinVec.etaExpand_eq (fun i : Fin 2 ↦ mfderiv I J f x (b i))
    rw [hmap, orthonormal_iff_ite]
    intro i j
    rw [← hisom x hxU]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hdim : Module.finrank ℝ (TangentSpace I x) = 2 := by
    simpa using Module.finrank_eq_card_basis b.toBasis
  have hE : Module.finrank ℝ E = 2 := (finrank_tangentSpace x).symm.trans hdim
  have horth : Orthonormal ℝ ![b 0, b 1] := hb ▸ b.orthonormal
  have hsec := (covM.hasSectionalCurvatureAt_scalarCurvature_div_two
    hM.isMetricCompatible hdim).sectionalCurvature_eq _ _ horth.linearIndependent
  have hGauss := sectionalCurvature_eq_sectionalCurvature_add hM hN.isMetricCompatible
    (covN.isTorsionFree_iff_torsion_eq_zero.mpr hN.torsion) hU hxU hf hisom (b 0) (b 1)
  have hB := hmin
  rw [immersionMeanCurvatureVector_eq_sum b, hE, Fin.sum_univ_two] at hB
  have hsum : immersionSecondFundamentalFormAt covN f x (b 0) (b 0) +
      immersionSecondFundamentalFormAt covN f x (b 1) (b 1) = 0 :=
    (smul_eq_zero.mp hB).resolve_left (by norm_num)
  have hneg : immersionSecondFundamentalFormAt covN f x (b 1) (b 1) =
      -immersionSecondFundamentalFormAt covN f x (b 0) (b 0) := eq_neg_of_add_eq_zero_right hsum
  have hgauss_le : covM.sectionalCurvature hM.isMetricCompatible x (b 0) (b 1) ≤
      covN.sectionalCurvature hN.isMetricCompatible (f x)
        (mfderiv I J f x (b 0)) (mfderiv I J f x (b 1)) := by
    rw [hGauss, hneg]
    simp only [Matrix.gram_eq_one_iff_orthonormal.mpr horth, Matrix.det_one, div_one,
      inner_neg_right, real_inner_self_eq_norm_sq]
    linarith only [sq_nonneg ‖immersionSecondFundamentalFormAt covN f x (b 0) (b 0)‖,
      sq_nonneg ‖immersionSecondFundamentalFormAt covN f x (b 0) (b 1)‖]
  have hdimN : Module.finrank ℝ (TangentSpace J (f x)) = 3 :=
    (finrank_tangentSpace (f x)).trans hF
  have hsecN :=
   sectionalCurvature_eq_ricciTensor_add_ricciTensor_sub_scalarCurvature_div_two_of_finrank_eq_three
      covN hN.isMetricCompatible (f x) hdimN _ _ hbN
  rw [hsec, hsecN] at hgauss_le
  rw [Fin.sum_univ_two]
  linarith

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
  {f : M → N}

/-- For a smooth surface immersion into a three-manifold that is minimal at `x`, half the sum
of the ambient and induced scalar curvatures is at most the tangential trace of ambient Ricci
curvature. -/
theorem
  add_div_two_le_metricTracePullback_ricciTensor_of_immersionMeanCurvatureVector_eq_zero
    (g : ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _))
    (hf : ContMDiff I J ∞ f) (hinj : ∀ y, Function.Injective (mfderiv I J f y))
    (hE : Module.finrank ℝ E = 2) (hF : Module.finrank ℝ F = 3) (x : M)
    (hmin : letI : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g.toRiemannianMetric⟩
      letI : RiemannianBundle (TangentSpace I : M → Type _) :=
        ⟨(g.pullback f (by simpa using hf) hinj).toRiemannianMetric⟩
      immersionMeanCurvatureVector (I := I)
        (CovariantDerivative.leviCivitaConnection J N) f x = 0) :
    (g.scalarCurvature (f x) + (g.pullback f (by simpa using hf) hinj).scalarCurvature x) / 2 ≤
      g.toRiemannianMetric.metricTracePullback f hinj g.ricciTensor x := by
  let m := g.pullback f (by simpa using hf) hinj
  let : RiemannianBundle (TangentSpace J : N → Type _) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨m.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle J ∞ F (TangentSpace J : N → Type _) :=
    ⟨g.inner, g.contMDiff, g.inner_eq⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨m.inner, m.contMDiff, m.inner_eq⟩
  have hdim : Module.finrank ℝ (TangentSpace I x) = 2 := (finrank_tangentSpace x).trans hE
  let b := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim)
  have hisom (y : M) (u v : TangentSpace I y) :
      Inner.inner ℝ u v = Inner.inner ℝ (mfderiv I J f y u) (mfderiv I J f y v) := by
    rw [m.inner_eq, g.inner_eq, g.pullback_inner f (by simpa using hf) hinj]
  -- Name the smooth pullback metric to apply its scalar curvature formula.
  change (g.scalarCurvature (f x) + m.scalarCurvature x) / 2 ≤ _
  rw [g.metricTracePullback_eq_sum_pullback f (by simpa using hf) hinj g.ricciTensor x b]
  simp only [g.ricciTensor_def, g.scalarCurvature_def, m.scalarCurvature_def]
  apply
    add_div_two_le_sum_ricciTensor_of_immersionMeanCurvatureVector_eq_zero
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M))
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := J) (M := N))
    isOpen_univ (mem_univ x) (hf.contMDiffOn.of_le (by simp)) (fun y _ ↦ hisom y) hF hmin b

end Bundle.ContMDiffRiemannianMetric
