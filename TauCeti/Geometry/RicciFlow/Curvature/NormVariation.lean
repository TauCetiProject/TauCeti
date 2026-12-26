/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Variation
public import TauCeti.Geometry.RicciFlow.Equation

/-!
# Variation of the squared Riemann curvature norm under Ricci flow

For a basis fixed in time and orthonormal at the time of differentiation, the Ricci
flow equation gives the derivative of the squared curvature norm from the derivatives
of the lowered curvature coefficients and one twice-Ricci correction in each slot.
This is a time derivative ingredient for localized Shi estimates.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorems 3.27–3.29.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold Kronecker

namespace TauCeti

variable {ι : Type*} [Fintype ι] {t : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

variable {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- Within the time domain of a Ricci flow, the squared curvature norm derivative is twice
the coefficient pairing plus a twice-Ricci correction for each of the four tensor slots.
This applies at included time endpoints if the lowered coefficients have derivatives within
the same time set. -/
theorem IsRicciFlowOn.hasDerivWithinAt_riemannCurvatureNorm_sq {S : Set ℝ}
    (hf : IsRicciFlowOn r S) (ht : t ∈ S) (x : M)
    (b : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (P : (Fin 4 → ι) → ℝ) :
    let C (s : ℝ) (a : Fin 4 → ι) :=
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r s).toRiemannianMetric⟩
      (CovariantDerivative.leviCivitaConnection I M).riemannCurvatureTensor x
        (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3))
    (∀ a, HasDerivWithinAt (fun s ↦ C s a) (P a) S t) →
    HasDerivWithinAt (fun s ↦ (r s).riemannCurvatureNorm x ^ 2)
      (2 * (∑ a, C t a * P a) + ∑ j : Fin 4, ∑ a : Fin 4 → ι, ∑ l : ι,
        (2 * (r t).ricciTensor x (b (a j)) (b l)) * C t a * C t (Function.update a j l)) S t := by
  intro C hTime
  simpa only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add] using
    TauCeti.hasDerivWithinAt_riemannCurvatureNorm_sq x b
      (fun i j ↦ hf.hasDerivWithinAt t ht x (b i) (b j)) P hTime

/-- Fix a time-independent basis orthonormal for `r t` and assume each lowered curvature
coefficient in this basis has time derivative `P a` at `t`. Along Ricci flow, the time
derivative of the squared curvature norm is `2 ∑ C P` plus a `2 Ric` correction in each slot. -/
theorem IsRicciFlowAt.hasDerivAt_riemannCurvatureNorm_sq (hf : IsRicciFlowAt r t) (x : M)
    (b : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    (P : (Fin 4 → ι) → ℝ) :
    let C (s : ℝ) (a : Fin 4 → ι) :=
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r s).toRiemannianMetric⟩
      (CovariantDerivative.leviCivitaConnection I M).riemannCurvatureTensor x
        (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3))
    (∀ a, HasDerivAt (fun s ↦ C s a) (P a) t) →
    HasDerivAt (fun s ↦ (r s).riemannCurvatureNorm x ^ 2)
      (2 * (∑ a, C t a * P a) + ∑ j : Fin 4, ∑ a : Fin 4 → ι, ∑ l : ι,
        (2 * (r t).ricciTensor x (b (a j)) (b l)) * C t a * C t (Function.update a j l)) t := by
  intro C hTime
  simpa only [hasDerivWithinAt_univ, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add] using
    hasDerivWithinAt_riemannCurvatureNorm_sq x b (S := Set.univ)
      (fun i j ↦ (hf.hasDerivAt x (b i) (b j)).hasDerivWithinAt) P
      (fun a ↦ (hTime a).hasDerivWithinAt)

end TauCeti
