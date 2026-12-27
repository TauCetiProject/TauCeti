/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Basic
import TauCeti.Analysis.Calculus.Deriv.TensorContraction
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Gram
import TauCeti.Topology.VectorBundle.Riemannian.PairingVariation

/-!
# First variation of the squared Riemann curvature norm

In a basis fixed in time and orthonormal at the time of differentiation, the first
variation of the squared curvature norm has a coefficient derivative term minus one
metric velocity contraction in each of the four slots. The derivatives of the lowered
curvature coefficients and the metric pairings on the basis are taken within the same time set.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorems 3.27–3.29,
  for the derivative estimates to which this metric variation contributes.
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
  {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- In a fixed basis orthonormal for `r t`, assume the lowered curvature coefficients
and the metric pairings on the basis have derivatives `P` and `D` within `S`.
The within-set derivative of the squared curvature norm is the coefficient term
minus one metric velocity contraction for each of the four slots. -/
theorem hasDerivWithinAt_riemannCurvatureNorm_sq {S : Set ℝ} (x : M)
    (b : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace I x))
    {D : ι → ι → ℝ}
    (hg : ∀ i j, HasDerivWithinAt (fun s ↦ (r s).inner x (b i) (b j)) (D i j) S t)
    (P : (Fin 4 → ι) → ℝ) :
    let C (s : ℝ) (a : Fin 4 → ι) :=
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r s).toRiemannianMetric⟩
      (CovariantDerivative.leviCivitaConnection I M).riemannCurvatureTensor x
        (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3))
    (∀ a, HasDerivWithinAt (fun s ↦ C s a) (P a) S t) →
    HasDerivWithinAt (fun s ↦ (r s).riemannCurvatureNorm x ^ 2)
      (2 * (∑ a, C t a * P a) - ∑ j : Fin 4, ∑ a : Fin 4 → ι, ∑ l : ι,
        D (a j) l * C t a * C t (Function.update a j l)) S t := by
  classical
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  let G (s : ℝ) : Matrix ι ι ℝ := Matrix.of fun i j ↦ (r s).inner x (b i) (b j)
  have hGt : G t = 1 := by
    dsimp only [G]
    rw [← (r t).gram_eq_matrix_inner x b]
    exact Matrix.gram_eq_one_iff_orthonormal.2 b.orthonormal
  have hInv (i j : ι) : HasDerivWithinAt (fun s ↦ (G s)⁻¹ i j) (-D i j) S t := by
    simpa only [G, ContMDiffRiemannianMetric.toRiemannianMetric_inner] using
      hasDerivWithinAt_inv_matrix_inner (r := fun s ↦ (r s).toRiemannianMetric)
        x b.orthonormal (fun k l ↦ by
          simpa only [ContMDiffRiemannianMetric.toRiemannianMetric_inner] using hg k l) i j
  have hInvt : Matrix.of (fun i j ↦ (G t)⁻¹ i j) = 1 := by
    ext i j
    rw [Matrix.of_apply, hGt, inv_one]
  intro C hTime
  have hd := hasDerivWithinAt_sum_sum_mul_mul_prod_of_eq_one
    C (fun s i j ↦ (G s)⁻¹ i j) P (fun i j ↦ -D i j) hTime hInv hInvt
  let B := b.toBasis
  have hb : (B : ι → TangentSpace I x) = b := OrthonormalBasis.coe_toBasis b
  have hnorm (s : ℝ) : (r s).riemannCurvatureNorm x ^ 2 = ∑ a, ∑ a',
      C s a * C s a' * ∏ j, (G s)⁻¹ (a j) (a' j) := by
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r s).toRiemannianMetric⟩
    have hgram : Matrix.gram ℝ B = G s := by
      simpa only [hb, G] using (r s).gram_eq_matrix_inner x B
    have heq := (leviCivitaConnection I M).riemannCurvatureNorm_sq_eq_sum_prod_inv_gram x B
    dsimp only at heq
    rw [hgram] at heq
    simpa only [hb, C, ContMDiffRiemannianMetric.riemannCurvatureNorm_def] using heq
  rw [funext hnorm]
  simpa only [neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg] using hd

end TauCeti
