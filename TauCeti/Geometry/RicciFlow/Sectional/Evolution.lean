/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.RicciFlow.RiemannEvolution
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Analysis.Calculus.Deriv.Matrix

/-!
# Evolution of sectional curvature on a fixed plane

At an interior time of a Ricci flow, the sectional quotient of a fixed pair that is
orthonormal at that time is differentiable. The derivative includes a Ricci term
from the time variation of the Gram determinant.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 4.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace TauCeti.IsRicciFlowOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- The derivative of sectional curvature on a fixed pair which is orthonormal at the
evaluation time. The last term differentiates the Gram determinant of the pair. -/
theorem hasDerivAt_sectionalCurvature_of_orthonormal {s : Set ℝ} (hf : IsRicciFlowOn r s)
    {t : ℝ} (ht : t ∈ interior s) (x : M) (u v : TangentSpace I x) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    let c := leviCivitaConnection I M
    let R := c.curvatureFourTensor x
    let A := FourTensor.ricciEndomorphism R
    Orthonormal ℝ ![u, v] →
    HasDerivAt (fun q ↦
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r q).toRiemannianMetric⟩
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u v)
      (-inner ℝ ((c.hom (c.hom (c.hom c))).roughLaplacian c c.curvatureTensorCLM x u v v) u +
        FourTensor.reactionTensor R ![u, v, u, v] -
        R.endomorphismSlotSum (LinearMap.toContinuousLinearMap A) ![u, v, u, v] +
        2 * R ![u, v, u, v] * ((r t).ricciTensor x u u + (r t).ricciTensor x v v)) t := by
  dsimp only
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  intro huv
  let w : Fin 2 → TangentSpace I x := ![u, v]
  let G (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (r q).inner x (w i) (w j)
  have hG (q : ℝ) :
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r q).toRiemannianMetric⟩
      Matrix.gram ℝ ![u, v] = G q := by
    intro
    ext i j
    simp only [G, w, Matrix.gram_apply, Matrix.of_apply, (r q).inner_eq]
  have hGt : G t = 1 := (hG t).symm.trans (Matrix.gram_eq_one_iff_orthonormal.mpr huv)
  have hdet : (G t).det = 1 := by rw [hGt, Matrix.det_one]
  have hdt := (hf.isRicciFlowAt ht).hasDerivAt
  let G' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ -2 * (r t).ricciTensor x (w i) (w j)
  have hdG : HasDerivAt (fun q ↦ (G q).det)
      (-2 * ((r t).ricciTensor x u u + (r t).ricciTensor x v v)) t := by
    refine (Matrix.hasDerivAt_det_of_entries_adjugate (A := G) (A' := G')
      fun i j ↦ hdt x (w i) (w j)).congr_deriv ?_
    rw [hGt, Matrix.adjugate_one, one_mul, Matrix.trace_fin_two]
    -- Read the two diagonal entries of the Ricci variation matrix.
    change -2 * (r t).ricciTensor x u u + -2 * (r t).ricciTensor x v v =
      -2 * ((r t).ricciTensor x u u + (r t).ricciTensor x v v)
    ring
  have hd := (hf.hasDerivAt_inner_curvatureTensor ht x u v u v).div hdG (hdet ▸ one_ne_zero)
  simp only [CovariantDerivative.sectionalCurvature_apply, hG]
  convert hd using 1
  · funext q
    simp only [Pi.div_apply, (r q).inner_eq]
  · rw [hdet]
    simp only [one_pow, div_one, mul_one, CovariantDerivative.curvatureFourTensor_apply,
      (r t).inner_eq]
    ring

end TauCeti.IsRicciFlowOn
