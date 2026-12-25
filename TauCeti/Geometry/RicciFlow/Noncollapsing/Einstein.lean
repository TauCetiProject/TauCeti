/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Einstein
public import TauCeti.Geometry.RicciFlow.Noncollapsing.Homothetic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Ricci

/-!
# Noncollapse for compact Einstein families

On a compact manifold of positive dimension, a nonzero Einstein constant gives a
positive uniform lower bound for the reference curvature norm. The positive-scale
Einstein family therefore satisfies all-scale noncollapse on its entire regular time
interval. Metrics with nonzero constant sectional curvature in dimension at least two
are a special case.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 8–9.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Module
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Positive constant rescalings in an Einstein family of a compact reference metric with
nonzero Einstein constant have a common noncollapse constant at every scale. The family
parameter `c` controls the rescaling, while `e` is the Einstein constant of the reference metric. -/
theorem exists_pos_isKappaNoncollapsedOn_einsteinFlow_of_ricciTensor_eq_smul_inner
    {g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)} {c e : ℝ}
    (hRic : ∀ x : M, letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x = e • innerₗ (TangentSpace I x))
    (he : e ≠ 0) (hd : 0 < finrank ℝ E) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ < ⊤ ∧
      TauCeti.Manifold.IsKappaNoncollapsedOn (g.einsteinFlow c) {t | 2 * c * t < 1} κ ⊤ := by
  have hd' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hd
  have hbound (x : M) : |e| / finrank ℝ E ≤ g.riemannCurvatureNorm x := by
    have h := g.abs_scalarCurvature_le_finrank_sq_mul_riemannCurvatureNorm x
    rw [scalarCurvature_eq_of_inner_eq_smul_of_ricciTensor_eq_smul_inner (g' := g) (a := 1)
      (fun _ ↦ (one_smul ℝ _).symm) (hRic x), div_one, abs_mul, abs_of_pos hd'] at h
    rw [div_le_iff₀ hd']
    apply le_of_mul_le_mul_left _ hd'
    convert h using 1
    ring
  exact g.exists_pos_isKappaNoncollapsedOn_of_rescale_const (a := fun t ↦ 1 - 2 * c * t)
    (fun _ ht ↦ sub_pos.2 ht) (fun _ ht ↦ einsteinFlow_of_lt (g₀ := g) ht)
    (div_pos (abs_pos.2 he) hd') hbound

/-- The Einstein family of a compact reference metric with nonzero constant sectional
curvature has one noncollapse constant at all scales on its regular time interval. -/
theorem exists_pos_isKappaNoncollapsedOn_einsteinFlow_of_isConstantCurvatureTensor
    {g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)} {c k : ℝ}
    (hk : g.IsConstantCurvatureTensor k) (hk₀ : k ≠ 0) (hd : 2 ≤ finrank ℝ E) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ < ⊤ ∧
      TauCeti.Manifold.IsKappaNoncollapsedOn (g.einsteinFlow c) {t | 2 * c * t < 1} κ ⊤ := by
  have hd' : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  exact exists_pos_isKappaNoncollapsedOn_einsteinFlow_of_ricciTensor_eq_smul_inner
    hk.ricciTensor_eq_smul_inner
    (mul_ne_zero (by linarith) hk₀) (by omega)

end Bundle.ContMDiffRiemannianMetric
