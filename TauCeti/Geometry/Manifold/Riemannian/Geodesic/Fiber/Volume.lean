/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Fiber.Multiplicity
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.RadialLift
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Image.Multiplicity

/-!
# The volume bound from exponential fiber multiplicity

Distinct center preimages with a common radial margin propagate across an intrinsic ball.
The area formula charges their multiplicity against the volume of the tangent ball.
When the volume rules out a finite orbit of distinct preimages, a short return instead
gives a fixed-point-free radial motion with a local period.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- The smooth tangent metric supplies the continuous bundle used by Riemannian volume. -/
local instance instIsContinuousRiemannianBundleFiberVolume :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- A family of `N` distinct center preimages with radial margin `r` gives a volume bound
on the intrinsic ball of radius `r`, provided the exponential differential is bounded on the
larger tangent ball. -/
theorem mul_riemannianVolume_eball_le_of_injective_riemannianExp_fiber {p : M}
    [MeasurableSpace (TangentSpace I p)] [BorelSpace (TangentSpace I p)]
    {r R C : ℝ} {N : ℕ} {y : Fin N → TangentSpace I p} (hy : Injective y)
    (hproj : ∀ i, riemannianExp I M p (y i) = p) (hmargin : ∀ i, ‖y i‖ + r < R)
    (hinj : ∀ v ∈ ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v))
    (hC : ∀ v ∈ ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤ C * ‖w‖) :
    (N : ℝ≥0∞) * riemannianVolume I M (eball p (ENNReal.ofReal r)) ≤
      ENNReal.ofReal (C ^ Module.finrank ℝ E) * volume (ball (0 : TangentSpace I p) R) := by
  let B := ball (0 : TangentSpace I p) R
  let T := eball p (ENNReal.ofReal r)
  let f := riemannianExp I M p
  have hdim := (tangentSpaceCastModel I p).toLinearEquiv.finrank_eq
  have hlocal :=
    Metric.isOpen_ball.isLocalDiffeomorphOn_riemannianExp (I := I) (p := p) hinj
  refine mul_riemannianVolume_le_of_norm_mfderiv_le_of_le_encard_fiber hdim
    (f := f) (s := B) (t := T) measurableSet_ball.nullMeasurableSet
    measurableSet_eball.nullMeasurableSet
    (fun v hv ↦ (hlocal ⟨v, hv⟩).contMDiffAt.mdifferentiableAt one_ne_zero) ?_ ?_ ?_
  · intro v hv
    obtain ⟨s, hs, hfs⟩ := (hlocal ⟨v, hv⟩).exists_mem_nhds_injOn
    exact ⟨s, hs, hfs.mono inter_subset_right⟩
  · exact (ae_restrict_mem measurableSet_ball).mono hC
  · refine (ae_restrict_mem measurableSet_eball).mono fun x hx ↦ ?_
    obtain ⟨z, hz, hzx⟩ :=
      exists_injective_riemannianExp_fiber_of_mem_eball hx hinj hy hproj hmargin
    have hd := ENNReal.toReal_lt_of_lt_ofReal (mem_eball'.mp hx)
    have hmem (i : Fin N) : z i ∈ B ∩ f ⁻¹' {x} := by
      exact ⟨mem_ball_zero_iff.mpr ((hzx i).1.trans_lt
        ((add_lt_add_right hd _).trans (hmargin i))), (hzx i).2⟩
    exact_mod_cast (le_encard_iff_exists_fin_injective _ N).mpr ⟨z, hmem, hz⟩

/-- A nonzero short return produces a local period if `N + 1` distinct preimages would
violate the volume bound. The motion preserves the exponential and is fixed-point-free.
Each controlled iterate moves the norm up by at most `‖u‖` per step. -/
theorem exists_radial_lift_riemannianExp_period_of_riemannianVolume_eball_gt {p : M}
    [MeasurableSpace (TangentSpace I p)] [BorelSpace (TangentSpace I p)]
    {r R C : ℝ} {N : ℕ} {u : TangentSpace I p} (hu : riemannianExp I M p u = p)
    (hu₀ : u ≠ 0)
    (hmargin : (N : ℝ) * ‖u‖ + r < R)
    (hinj : ∀ v ∈ ball (0 : TangentSpace I p) R,
      Injective (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v))
    (hC : ∀ v ∈ ball (0 : TangentSpace I p) R, ∀ w : TangentSpace I p,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ ≤ C * ‖w‖)
    (hvol : ENNReal.ofReal (C ^ Module.finrank ℝ E) * volume (ball (0 : TangentSpace I p) R) <
      ((N + 1 : ℕ) : ℝ≥0∞) * riemannianVolume I M (eball p (ENNReal.ofReal r))) :
    ∃ d : TangentSpace I p → TangentSpace I p, d 0 = u ∧
      (∀ v ∈ ball 0 (R - ‖u‖), d v ≠ v) ∧
      (∀ i ≤ N, ContinuousOn (d^[i]) (ball 0 (R - (N : ℝ) * ‖u‖)) ∧
        EqOn (riemannianExp I M p ∘ d^[i]) (riemannianExp I M p)
          (ball 0 (R - (N : ℝ) * ‖u‖)) ∧
        ∀ v ∈ ball 0 (R - (N : ℝ) * ‖u‖), ‖d^[i] v‖ ≤ (i : ℝ) * ‖u‖ + ‖v‖) ∧
      ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ EqOn (d^[k]) id (ball 0 (R - (N : ℝ) * ‖u‖)) := by
  have hr : 0 < r := by
    by_contra! h
    simp [ENNReal.ofReal_of_nonpos h] at hvol
  have hN := (lt_add_of_pos_right ((N : ℝ) * ‖u‖) hr).trans hmargin
  apply (exists_radial_lift_riemannianExp_period_or_fiber hu hu₀ hN hinj).resolve_right
  rintro ⟨y, hy, hbound⟩
  have hymargin (i : Fin (N + 1)) : ‖y i‖ + r < R := by
    have hi : (i.val : ℝ) ≤ N := Nat.cast_le.mpr (by omega)
    exact (add_le_add_left ((hbound i).2.trans
      (mul_le_mul_of_nonneg_right hi (norm_nonneg u))) r).trans_lt hmargin
  apply hvol.not_ge (mul_riemannianVolume_eball_le_of_injective_riemannianExp_fiber hy
    (fun i ↦ (hbound i).1) hymargin hinj hC)

end TauCeti.Manifold
