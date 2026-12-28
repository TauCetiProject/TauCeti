/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Sectional.Evolution
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Sectional
import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Sectional
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Diffusion

/-!
# The sectional-curvature derivative at a spatial minimum

In dimension three an orthonormal plane attaining the local spatial minimum `k` has a
fixed-plane derivative bounded below by `k * (Scal - 2 * k)`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 4.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture in Lean](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Module Set TauCeti.FourTensor TauCeti.Manifold
open scoped ContDiff Manifold Matrix RealInnerProductSpace Topology

namespace TauCeti.IsRicciFlowOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- At an interior time `t` of a three-dimensional Ricci flow, suppose `x` is a local spatial
minimum of the least sectional curvature `k` and `(u, v)` is a `g(t)`-orthonormal pair attaining
it at `x`. The time derivative of sectional curvature for this fixed pair is at least
`k * (Scal - 2 * k)`. -/
theorem exists_hasDerivAt_sectionalCurvature_ge_of_isLocalMin {s : Set ℝ} (hf : IsRicciFlowOn r s)
    (hE : finrank ℝ E = 3) {t : ℝ} (ht : t ∈ interior s) (x : M) (u v : TangentSpace I x) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
    let R := (leviCivitaConnection I M).curvatureFourTensor
    let k := sectionalMin (R x)
    Orthonormal ℝ ![u, v] → R x ![u, v, u, v] = k →
    IsLocalMin (fun y ↦ sectionalMin (R y)) x →
    ∃ d, k * ((r t).scalarCurvature x - 2 * k) ≤ d ∧ HasDerivAt (fun q ↦
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r q).toRiemannianMetric⟩
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u v) d t := by
  dsimp only
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(r t).toRiemannianMetric⟩
  intro huv hk hmin
  let c := leviCivitaConnection I M
  let R := c.curvatureFourTensor
  let k := sectionalMin (R x)
  have hA (y : M) : IsAlgebraicCurvature (R y) :=
    (isMetricCompatible_leviCivitaConnection I).isAlgebraicCurvature_curvatureFourTensor c
      (torsion_leviCivitaConnection_eq_zero I) y
  have hdim : finrank ℝ (TangentSpace I x) = 3 := by rwa [TauCeti.finrank_tangentSpace]
  have hnear : ∀ᶠ y in 𝓝 x, ∀ p q : TangentSpace I y,
      k * constantCurvature (TangentSpace I y) ![p, q, p, q] ≤ R y ![p, q, p, q] := by
    filter_upwards [hmin] with y hy p q
    rw [constantCurvature_apply_self_eq_det_gram]
    have hpos : 0 ≤ (Matrix.gram ℝ ![p, q]).det := by
      simpa using (Matrix.re_det_gram_nonneg (𝕜 := ℝ) ![p, q])
    exact (mul_le_mul_of_nonneg_right hy hpos).trans
      ((hA y).sectionalMin_mul_det_gram_le_and_le_sectionalMax p q).1
  have hd := hf.hasDerivAt_sectionalCurvature_of_orthonormal ht x u v huv
  have hdiff := huv.neg_inner_roughLaplacian_curvatureTensorCLM_nonneg_of_eventually_le hnear hk
  have hreact := (hA x).reactionTensor_apply_sectional_ge_of_eq_sectionalMin hdim huv hk
  have hslot := huv.endomorphismSlotSum_apply_sectional_of_lower_bound hnear.self_of_nhds hk
    (LinearMap.toContinuousLinearMap (ricciEndomorphism (R x)))
  have hRic (p q : TangentSpace I x) : ricci (R x) p q = (r t).ricciTensor x p q := by
    rw [c.ricci_curvatureFourTensor, (r t).ricciTensor_eq_ricciTensor_leviCivitaConnection rfl]
  have hSc : scalar (R x) = (r t).scalarCurvature x := by
    rw [c.scalar_curvatureFourTensor, (r t).scalarCurvature_def]
  simp only [LinearMap.coe_toContinuousLinearMap', inner_ricciEndomorphism_left, hRic] at hslot
  rw [hSc] at hreact
  refine ⟨_, ?_, hd⟩
  -- Evaluate the bound at the sectional minimum k.
  change k * ((r t).scalarCurvature x - 2 * k) ≤ _
  rw [show c.curvatureFourTensor x ![u, v, u, v] = k from hk, hslot]
  linarith only [hdiff, hreact]

end TauCeti.IsRicciFlowOn
