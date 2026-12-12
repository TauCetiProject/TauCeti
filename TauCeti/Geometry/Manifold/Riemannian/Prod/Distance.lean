/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Intrinsic distance in a Riemannian product

The two projections decrease extended distance, and a slice with one coordinate fixed
preserves the distance of the other factor.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Manifold
open scoped ContDiff ENNReal Manifold NNReal TauCeti

namespace TauCeti.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [RiemannianBundle (TangentSpace J : N → Type _)]

/-- Projection to the first factor decreases intrinsic extended distance. -/
theorem riemannianEDist_fst_le_prod (p q : M × N) :
    riemannianEDist I p.1 q.1 ≤ riemannianEDist (I.prod J) p q := by
  have h (x : M × N) (v : TangentSpace (I.prod J) x) :
      ‖mfderiv (I.prod J) I Prod.fst x v‖ ≤ (1 : ℝ≥0) * ‖v‖ := by
    simp only [NNReal.coe_one, one_mul]
    simpa only [tangentSpaceProdEquiv_apply, mfderiv_fst_apply] using
      norm_tangentSpaceProdEquiv_fst_le x v
  simpa using riemannianEDist_le_mul (I := I.prod J) (J := I) contMDiff_fst one_ne_zero h p q

/-- Projection to the second factor decreases intrinsic extended distance. -/
theorem riemannianEDist_snd_le_prod (p q : M × N) :
    riemannianEDist J p.2 q.2 ≤ riemannianEDist (I.prod J) p q := by
  have h (x : M × N) (v : TangentSpace (I.prod J) x) :
      ‖mfderiv (I.prod J) J Prod.snd x v‖ ≤ (1 : ℝ≥0) * ‖v‖ := by
    simp only [NNReal.coe_one, one_mul]
    simpa only [tangentSpaceProdEquiv_apply, mfderiv_snd_apply] using
      norm_tangentSpaceProdEquiv_snd_le x v
  simpa using riemannianEDist_le_mul (I := I.prod J) (J := J) contMDiff_snd one_ne_zero h p q

/-- A slice with fixed second coordinate preserves the distance of the first factor. -/
@[simp]
theorem riemannianEDist_prod_same_right (x y : M) (z : N) :
    riemannianEDist (I.prod J) (x, z) (y, z) = riemannianEDist I x y := by
  apply le_antisymm _ (riemannianEDist_fst_le_prod (x, z) (y, z))
  have h (a : M) (v : TangentSpace I a) :
      ‖mfderiv I (I.prod J) (fun x : M ↦ (id x, z)) a v‖ ≤ (1 : ℝ≥0) * ‖v‖ := by
    simp only [NNReal.coe_one, one_mul]
    have hf : MDifferentiableAt I I id a := mdifferentiableAt_id
    have hg : MDifferentiableAt I J (fun _ : M ↦ z) a := mdifferentiableAt_const
    have hd : mfderiv I (I.prod J) (fun x : M ↦ (id x, z)) a v =
        (tangentSpaceProdEquiv (a, z)).symm (v, 0) := by
      rw [mfderiv_prodMk hf hg, mfderiv_id, mfderiv_const]
      exact (tangentSpaceProdEquiv_symm_apply (I := I) (J := J) (a, z) (v, 0)).symm
    rw [hd, norm_tangentSpaceProdEquiv_symm_mk_zero]
  simpa using riemannianEDist_le_mul (I := I) (J := I.prod J)
    (contMDiff_id.prodMk contMDiff_const) one_ne_zero h x y

/-- A slice with fixed first coordinate preserves the distance of the second factor. -/
@[simp]
theorem riemannianEDist_prod_same_left (x : M) (y z : N) :
    riemannianEDist (I.prod J) (x, y) (x, z) = riemannianEDist J y z := by
  apply le_antisymm _ (riemannianEDist_snd_le_prod (x, y) (x, z))
  have h (a : N) (v : TangentSpace J a) :
      ‖mfderiv J (I.prod J) (fun y : N ↦ (x, id y)) a v‖ ≤ (1 : ℝ≥0) * ‖v‖ := by
    simp only [NNReal.coe_one, one_mul]
    have hf : MDifferentiableAt J I (fun _ : N ↦ x) a := mdifferentiableAt_const
    have hg : MDifferentiableAt J J id a := mdifferentiableAt_id
    have hd : mfderiv J (I.prod J) (fun y : N ↦ (x, id y)) a v =
        (tangentSpaceProdEquiv (x, a)).symm (0, v) := by
      rw [mfderiv_prodMk hf hg, mfderiv_const, mfderiv_id]
      exact (tangentSpaceProdEquiv_symm_apply (I := I) (J := J) (x, a) (0, v)).symm
    rw [hd, norm_tangentSpaceProdEquiv_symm_zero_mk]
  simpa using riemannianEDist_le_mul (I := J) (J := I.prod J)
    (contMDiff_const.prodMk contMDiff_id) one_ne_zero h y z

/-- The product distance is bounded above by the sum of the two factor distances. -/
theorem riemannianEDist_prod_le_add (p q : M × N) :
    riemannianEDist (I.prod J) p q ≤ riemannianEDist I p.1 q.1 + riemannianEDist J p.2 q.2 := by
  have h := riemannianEDist_triangle (I := I.prod J) (x := p) (y := (q.1, p.2)) (z := q)
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simpa only [riemannianEDist_prod_same_right, riemannianEDist_prod_same_left] using h

end TauCeti.Manifold
