/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.FDeriv.Remainder

/-!
# The radii polynomial form of the Newton–Kantorovich theorem

Computer-assisted proofs locate a zero of a map `F : X → Y` between Banach spaces near a
numerical approximation `x₀` by choosing an injective approximate inverse `A : Y → X` of
`DF(x₀)` and showing that the Newton-like operator `T x = x - A F(x)` is a contraction of a
closed ball `B_r(x₀)` into itself. Zeros of `F` are exactly the fixed points of `T`.

The general form bounds the derivative of `T` by a nondecreasing function of the distance to
`x₀`: if `‖T x₀ - x₀‖ ≤ Y₀`, `‖DT(x)‖ ≤ g(‖x - x₀‖)` on `B_r(x₀)`,
`Y₀ + ∫₀^r g ≤ r` and `g(r) < 1`, then `T` has a unique fixed point in `B_r(x₀)`. The integral
appears because `‖T x - T x₀‖ ≤ ∫₀^‖x - x₀‖ g` (`TauCeti.norm_add_sub_sub_le_integral`), which
is sharper than the Lipschitz bound `g(r) ‖x - x₀‖` used for the contraction.

The radii polynomial theorem is the case `g(s) = Z₁ + Z₂ s`, where `Z₁` bounds
`‖I - A DF(x₀)‖` and `Z₂` is a Lipschitz constant for `A DF` at `x₀`: the conditions become
`Y₀ + Z₁ r + Z₂ r² / 2 ≤ r` and `Z₁ + Z₂ r < 1`.

## Main results

* `TauCeti.existsUnique_fixedPoint_of_norm_fderiv_le`: the fixed point theorem for `T` with a
  nondecreasing derivative bound `g`.
* `ContinuousLinearMap.existsUnique_eq_zero_of_norm_id_sub_comp_fderiv_le`: the corresponding
  zero-finding theorem for `F` and an injective `A`.
* `ContinuousLinearMap.existsUnique_eq_zero_of_radii_polynomial`: the radii polynomial form of the
  Newton–Kantorovich theorem.

## Implementation notes

All balls are closed. The zero-finding theorems do not assume that `F` is differentiable, let
alone `C¹`: since `fderiv` is `0` where `F` is not differentiable, the bound
`‖I - A DF(x)‖ < 1` already forces differentiability on `B_r(x₀)`. A bound on
`A (DF(x) - DF(x₀))` over a larger ball `B_R(x₀)`, `r ≤ R`, restricts to `B_r(x₀)`, and the
radius may be `0`.

The contraction argument in `TauCeti.existsUnique_fixedPoint_of_norm_fderiv_le` is adapted from
B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>), file
`NASC/VerifiedComputation/Enclosures.lean`, through the existence proof of Plum's theorem in
`TauCeti.Analysis.Calculus.Plum.Enclosure`.

## References

* J. B. van den Berg and J.-P. Lessard, *Rigorous numerics in dynamics*, Notices Amer. Math. Soc.
  62 (2015), 1057–1061.
* S. Day, J.-P. Lessard and K. Mischaikow, *Validated continuation for equilibria of PDEs*,
  SIAM J. Numer. Anal. 45 (2007), 1398–1424.
-/

public section

open Metric Set

namespace TauCeti

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **A fixed point theorem with a derivative bound.** Let `T` be differentiable on the closed
ball of radius `r ≥ 0` about `x₀`, with `‖T x₀ - x₀‖ ≤ Y₀` and `‖DT(x)‖ ≤ g(‖x - x₀‖)` there,
where `g` is nondecreasing on `[0, r]`. If `Y₀ + ∫₀^r g ≤ r` and `g(r) < 1`, then `T` has a
unique fixed point in that ball. -/
theorem existsUnique_fixedPoint_of_norm_fderiv_le [CompleteSpace X] {T : X → X} {x₀ : X}
    {r Y₀ : ℝ} {g : ℝ → ℝ} (hr : 0 ≤ r) (hg : MonotoneOn g (Icc 0 r))
    (hT : ∀ x ∈ closedBall x₀ r, DifferentiableAt ℝ T x) (hY₀ : ‖T x₀ - x₀‖ ≤ Y₀)
    (hZ : ∀ x ∈ closedBall x₀ r, ‖fderiv ℝ T x‖ ≤ g ‖x - x₀‖)
    (hrad : Y₀ + ∫ t in (0 : ℝ)..r, g t ≤ r) (hcontr : g r < 1) :
    ∃! x, x ∈ closedBall x₀ r ∧ T x = x := by
  -- `g` is nonnegative on `[0, r]`, since `0 ≤ ‖DT(x₀)‖ ≤ g(0)`.
  have hg0 {t : ℝ} (ht : t ∈ Icc 0 r) : 0 ≤ g t :=
    (norm_nonneg _).trans ((hZ x₀ (mem_closedBall_self hr)).trans
      (by simpa using hg ⟨le_rfl, hr⟩ ht ht.1))
  have hbound {x : X} (hx : x ∈ closedBall x₀ r) : ‖fderiv ℝ T x‖ ≤ g r := by
    have hxr := mem_closedBall_iff_norm.1 hx
    exact (hZ x hx).trans (hg ⟨norm_nonneg _, hxr⟩ ⟨hr, le_rfl⟩ hxr)
  -- `T` maps the ball into itself.
  have hmaps : MapsTo T (closedBall x₀ r) (closedBall x₀ r) := by
    intro x hx
    have hxr := mem_closedBall_iff_norm.1 hx
    have hinc := norm_add_sub_sub_le_integral x₀ (x - x₀) 0
      (fun w hw ↦ hT _
        (mem_closedBall_iff_norm.2 (by rw [add_sub_cancel_left]; exact hw.trans hxr)))
      (hg.mono (Icc_subset_Icc_right hxr)) fun w hw ↦ by
        simpa using hZ (x₀ + w) (mem_closedBall_iff_norm.2 (by simpa using hw.trans hxr))
    rw [add_sub_cancel, zero_apply, sub_zero] at hinc
    have hint : ∫ t in (0 : ℝ)..‖x - x₀‖, g t ≤ ∫ t in (0 : ℝ)..r, g t :=
      intervalIntegral.integral_mono_interval le_rfl (norm_nonneg _) hxr
        ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
          hg0 ⟨ht.1.le, ht.2⟩) (hg.mono (uIcc_of_le hr).le).intervalIntegrable
    rw [mem_closedBall_iff_norm]
    calc ‖T x - x₀‖ = ‖(T x - T x₀) + (T x₀ - x₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖T x - T x₀‖ + ‖T x₀ - x₀‖ := norm_add_le _ _
      _ ≤ r := by linarith
  -- `T` is a contraction of the ball with constant `g(r)`.
  set q : NNReal := ⟨g r, hg0 ⟨hr, le_rfl⟩⟩
  have hq : (q : ℝ) = g r := rfl
  have hlip : LipschitzOnWith q T (closedBall x₀ r) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le hT
        (fun _ hz ↦ hbound hz) hy hx
  obtain ⟨x, hx, hfix, -⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps
    ⟨by rwa [← NNReal.coe_lt_coe, NNReal.coe_one], hlip.mapsToRestrict hmaps⟩
    (mem_closedBall_self hr) (edist_ne_top _ _)
  refine ⟨x, ⟨hx, hfix.eq⟩, fun y ⟨hy, hTy⟩ ↦ ?_⟩
  -- Two fixed points `x, y` satisfy `‖y - x‖ = ‖T y - T x‖ ≤ g(r) ‖y - x‖` with `g(r) < 1`.
  have h := hlip.dist_le_mul y hy x hx
  rw [hTy, hfix.eq, dist_eq_norm] at h
  have : ‖y - x‖ ≤ 0 := by nlinarith [norm_nonneg (y - x), hq]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end TauCeti

namespace ContinuousLinearMap

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **The Newton–Kantorovich theorem with a derivative bound.** Let `A` be an injective continuous
linear map with `‖A F(x₀)‖ ≤ Y₀` and `‖I - A DF(x)‖ ≤ g(‖x - x₀‖)` on the closed ball of radius
`r ≥ 0` about `x₀`, where `g` is nondecreasing on `[0, r]`. If `Y₀ + ∫₀^r g ≤ r` and `g(r) < 1`,
then `F` has a unique zero in that ball. Differentiability of `F` on the ball is not assumed: it
follows from `g(r) < 1`, since `fderiv` is `0` at a point where `F` is not differentiable. -/
theorem existsUnique_eq_zero_of_norm_id_sub_comp_fderiv_le [CompleteSpace X] {F : X → Y}
    (A : Y →L[ℝ] X) (hA : Function.Injective A) {x₀ : X} {r Y₀ : ℝ} {g : ℝ → ℝ} (hr : 0 ≤ r)
    (hg : MonotoneOn g (Icc 0 r)) (hY₀ : ‖A (F x₀)‖ ≤ Y₀)
    (hZ : ∀ x ∈ closedBall x₀ r,
      ‖ContinuousLinearMap.id ℝ X - A ∘L fderiv ℝ F x‖ ≤ g ‖x - x₀‖)
    (hrad : Y₀ + ∫ t in (0 : ℝ)..r, g t ≤ r) (hcontr : g r < 1) :
    ∃! x, x ∈ closedBall x₀ r ∧ F x = 0 := by
  have hF (x : X) (hx : x ∈ closedBall x₀ r) : DifferentiableAt ℝ F x := by
    rcases subsingleton_or_nontrivial X with hX | hX
    · exact (differentiableAt_const (F x)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by rw [Subsingleton.elim y x])
    by_contra hd
    have h := hZ x hx
    rw [fderiv_zero_of_not_differentiableAt hd, ContinuousLinearMap.comp_zero, sub_zero,
      ContinuousLinearMap.norm_id] at h
    have hxr := mem_closedBall_iff_norm.1 hx
    linarith [hg ⟨norm_nonneg _, hxr⟩ ⟨hr, le_rfl⟩ hxr]
  -- The zeros of `F` are the fixed points of `T x = x - A F(x)`.
  set T : X → X := fun x ↦ x - A (F x)
  have hTd {x : X} (hx : x ∈ closedBall x₀ r) :
      HasFDerivAt T (ContinuousLinearMap.id ℝ X - A ∘L fderiv ℝ F x) x :=
    (hasFDerivAt_id x).sub (A.hasFDerivAt.comp x (hF x hx).hasFDerivAt)
  have hfix (x : X) : T x = x ↔ F x = 0 := by
    simp only [T, sub_eq_self, map_eq_zero_iff A hA]
  have h := TauCeti.existsUnique_fixedPoint_of_norm_fderiv_le hr hg
    (fun x hx ↦ (hTd hx).differentiableAt) (by simpa [T] using hY₀)
    (fun x hx ↦ by rw [(hTd hx).fderiv]; exact hZ x hx) hrad hcontr
  simpa only [hfix] using h

/-- **The radii polynomial form of the Newton–Kantorovich theorem.** Let `A` be an injective
continuous linear map with `‖A F(x₀)‖ ≤ Y₀`, `‖I - A DF(x₀)‖ ≤ Z₁` and
`‖A (DF(x) - DF(x₀))‖ ≤ Z₂ ‖x - x₀‖` on the closed ball of radius `r ≥ 0` about `x₀`. If
`Y₀ + Z₁ r + Z₂ r² / 2 ≤ r` and `Z₁ + Z₂ r < 1`, then `F` has a unique zero in that ball. -/
theorem existsUnique_eq_zero_of_radii_polynomial [CompleteSpace X] {F : X → Y}
    (A : Y →L[ℝ] X) (hA : Function.Injective A) {x₀ : X} {r Y₀ Z₁ Z₂ : ℝ} (hr : 0 ≤ r)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀)
    (hZ₁ : ‖ContinuousLinearMap.id ℝ X - A ∘L fderiv ℝ F x₀‖ ≤ Z₁)
    (hZ₂ : ∀ x ∈ closedBall x₀ r, ‖A ∘L (fderiv ℝ F x - fderiv ℝ F x₀)‖ ≤ Z₂ * ‖x - x₀‖)
    (hrad : Y₀ + Z₁ * r + Z₂ / 2 * r ^ 2 ≤ r) (hcontr : Z₁ + Z₂ * r < 1) :
    ∃! x, x ∈ closedBall x₀ r ∧ F x = 0 := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · -- A trivial `X` forces a trivial `Y`, since `A` is injective, so `x₀` is the zero.
    have hY : Subsingleton Y := hA.subsingleton
    exact ⟨x₀, ⟨mem_closedBall_self hr, Subsingleton.elim _ _⟩,
      fun _ _ ↦ Subsingleton.elim _ _⟩
  rcases hr.eq_or_lt with rfl | hr
  · -- For `r = 0` the radii condition forces `A F(x₀) = 0`, so `x₀` is the zero.
    have hFx₀ : F x₀ = 0 := (map_eq_zero_iff A hA).1 <| norm_le_zero_iff.1 <|
      hY₀.trans (by simpa using hrad)
    exact ⟨x₀, ⟨mem_closedBall_self le_rfl, hFx₀⟩,
      fun y hy ↦ by simpa using hy.1⟩
  -- `Z₂ ≥ 0`, as seen at a point at distance `r` from `x₀`.
  have hZ₂0 : 0 ≤ Z₂ := by
    obtain ⟨v, hv⟩ := exists_norm_eq X hr.le
    have h := (norm_nonneg _).trans
      (hZ₂ (x₀ + v) (mem_closedBall_iff_norm.2 (by simp [hv])))
    rw [add_sub_cancel_left, hv] at h
    exact nonneg_of_mul_nonneg_left h hr
  refine existsUnique_eq_zero_of_norm_id_sub_comp_fderiv_le A hA hr.le
    (g := fun t ↦ Z₁ + Z₂ * t) (fun s _ t _ hst ↦ by dsimp; gcongr) hY₀
    (fun x hx ↦ ?_) ?_ hcontr
  · -- `I - A DF(x) = (I - A DF(x₀)) - A (DF(x) - DF(x₀))`.
    calc _ = ‖(ContinuousLinearMap.id ℝ X - A ∘L fderiv ℝ F x₀) -
          A ∘L (fderiv ℝ F x - fderiv ℝ F x₀)‖ := by
          rw [ContinuousLinearMap.comp_sub]; congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hZ₁ (hZ₂ x hx))
  · have : ∫ t in (0 : ℝ)..r, (Z₁ + Z₂ * t) = Z₁ * r + Z₂ / 2 * r ^ 2 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ ↦ Z₂ * t).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_id]
      simp
      ring
    rw [this]
    linarith

end ContinuousLinearMap
