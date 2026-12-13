/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ArcLength

/-!
# Bounded-speed reparametrization

A curve on the unit interval can be reparametrized so its speed is bounded by any
number strictly greater than its length. Adding a positive constant to the speed
before integrating gives an invertible parameter even where the curve stops.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

/-- A curve of length strictly below `C` on `[0, 1]` has a forward `C¹` reparametrization
on `[0, 1]` with speed at most `C`. The curve may have zero velocity. -/
theorem exists_reparametrization_norm_curveVelocityWithin_le {γ : ℝ → M} {C : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1))
    (hC : pathELength I γ 0 1 < ENNReal.ofReal C) :
    ∃ ψ : ℝ → ℝ, StrictMono ψ ∧ ContDiff ℝ 1 ψ ∧ MapsTo ψ (Icc 0 1) (Icc 0 1) ∧
      ψ 0 = 0 ∧ ψ 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖curveVelocityWithin I (γ ∘ ψ) (Icc 0 1) t‖ ≤ C := by
  let speed t := ‖curveVelocityWithin I γ (Icc 0 1) t‖
  let L := ∫ t in (0 : ℝ)..1, speed t
  have hU := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hspeed : ContinuousOn speed (Icc 0 1) :=
    hγ.continuousOn_norm_curveVelocityWithin hU.uniqueMDiffOn
  have hCpos : 0 < C := ENNReal.ofReal_pos.mp (zero_le.trans_lt hC)
  have hLC : L < C := by
    apply (ENNReal.ofReal_lt_ofReal_iff hCpos).mp
    rwa [← hγ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin Subset.rfl]
  let w t := (speed t + (C - L)) / C
  have hw : ContinuousOn w (Icc 0 1) := (hspeed.add continuousOn_const).div_const C
  have hwpos (t : ℝ) : 0 < w t :=
    div_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) (sub_pos.mpr hLC)) hCpos
  have htotal : ∫ t in (0 : ℝ)..1, w t = 1 := by
    dsimp only [w]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (hspeed.intervalIntegrable_of_Icc zero_le_one)
        intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    -- Read the integral of the original speed as the local length `L`.
    change (L + (C - L)) / C = 1
    rw [show L + (C - L) = C by ring, div_self hCpos.ne']
  obtain ⟨ψ, hmono, hψ, hinv, hderiv⟩ :=
    exists_contDiff_inverse_intervalIntegral zero_le_one hw fun t _ ↦ hwpos t
  rw [htotal] at hderiv
  have hmap : MapsTo ψ (Icc 0 1) (Icc 0 1) := fun t ht ↦ (hderiv t ht).1
  have hψ₁ : ψ 1 = 1 := by simpa only [htotal] using hinv 1 (by simp)
  refine ⟨ψ, hmono, hψ, hmap, by simpa using hinv 0 (by simp),
    hψ₁, fun t ht ↦ ?_⟩
  rw [curveVelocityWithin_comp (hderiv t ht).2.2.hasDerivWithinAt hmap
      (hγ.mdifferentiableOn one_ne_zero _ (hmap ht)) (hU t ht),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hwpos _).le)]
  apply (inv_mul_le_iff₀ (hwpos _)).mpr
  dsimp [w, speed]
  rw [div_mul_cancel₀ _ hCpos.ne']
  exact le_add_of_nonneg_right (sub_nonneg.mpr hLC.le)

end TauCeti.Manifold
