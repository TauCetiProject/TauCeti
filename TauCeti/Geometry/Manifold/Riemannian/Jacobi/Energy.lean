/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Basic
import TauCeti.Analysis.InnerProductSpace.Young
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric

/-!
# Jacobi energy

The metric product rule gives the derivative of the squared norm of a Jacobi field. The Jacobi
equation then gives the derivative of the energy `‖J‖² + ‖DJ‖²`. A curvature norm bound controls
this energy from any reference time in a closed interval by Grönwall's inequality.

## Main declarations

* `TauCeti.Manifold.IsJacobiFieldOn.hasDerivWithinAt_norm_sq`: the derivative of `‖J‖²`.
* `TauCeti.Manifold.IsJacobiFieldOn.hasDerivWithinAt_norm_sq_add_norm_sq`: the energy identity.
* `TauCeti.Manifold.IsJacobiFieldOn.norm_sq_add_norm_sq_le_of_riemannCurvatureNorm_le`:
  the energy bound from a reference time.
-/

open Bundle CovariantDerivative Real Set
open scoped ContDiff InnerProductSpace Manifold

public noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section

variable {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {t : ℝ}

/-- The derivative of the squared norm of a Jacobi field is twice its metric pairing with
its covariant derivative. -/
theorem IsJacobiFieldOn.hasDerivWithinAt_norm_sq (h : IsJacobiFieldOn I γ V s)
    (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ ‖V r‖ ^ 2)
      (2 * inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V s t) (V t)) s t := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hd := hm.hasDerivWithinAt_inner_alongCurveWithin (h.isGeodesicCurveOn.mdifferentiableOn t ht)
    (h.differentiableWithinAt_sectionCoord ht) (h.differentiableWithinAt_sectionCoord ht)
  simpa only [real_inner_self_eq_norm_sq, real_inner_comm (V t), two_mul] using hd

/-- **The energy identity for Jacobi fields.** The energy `‖J‖² + ‖DJ‖²` of a Jacobi field has
derivative `2⟨DJ, J⟩ - 2⟨R(J, γ')γ', DJ⟩`. -/
theorem IsJacobiFieldOn.hasDerivWithinAt_norm_sq_add_norm_sq (h : IsJacobiFieldOn I γ V s)
    (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ ‖V r‖ ^ 2 +
        ‖alongCurveWithin (leviCivitaConnection I M) γ V s r‖ ^ 2)
      (2 * inner ℝ (alongCurveWithin (leviCivitaConnection I M) γ V s t) (V t) -
        2 * inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) (V t)
          (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t))
          (alongCurveWithin (leviCivitaConnection I M) γ V s t)) s t := by
  set D := alongCurveWithin (leviCivitaConnection I M) γ V s
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hγ := h.isGeodesicCurveOn.mdifferentiableOn t ht
  have hV := h.hasDerivWithinAt_norm_sq ht
  have hD := hm.hasDerivWithinAt_inner_alongCurveWithin hγ
    (h.differentiableWithinAt_sectionCoord_alongCurveWithin ht)
    (h.differentiableWithinAt_sectionCoord_alongCurveWithin ht)
  simp only [real_inner_self_eq_norm_sq] at hD
  refine (hV.add hD).congr_deriv ?_
  rw [h.alongCurveWithin_alongCurveWithin_eq ht, inner_neg_left, inner_neg_right,
    real_inner_comm (D t)]
  ring

end

/-- Bound the energy at `t` by the energy at any reference time `t₀` in the same interval,
using the curvature and speed bounds on that interval. -/
theorem IsJacobiFieldOn.norm_sq_add_norm_sq_le_of_riemannCurvatureNorm_le
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {a b t₀ t c K : ℝ}
    (h : IsJacobiFieldOn I γ V s) (hsub : Icc a b ⊆ s) (ht₀ : t₀ ∈ Icc a b)
    (ht : t ∈ Icc a b)
    (hc : ∀ u ∈ Icc a b, ‖curveVelocityWithin I γ s u‖ ≤ c)
    (hK : ∀ u ∈ Icc a b, (leviCivitaConnection I M).riemannCurvatureNorm (γ u) ≤ K) :
    ‖V t‖ ^ 2 + ‖alongCurveWithin (leviCivitaConnection I M) γ V s t‖ ^ 2 ≤
      (‖V t₀‖ ^ 2 + ‖alongCurveWithin (leviCivitaConnection I M) γ V s t₀‖ ^ 2) *
        Real.exp ((1 + K * c ^ 2) * |t - t₀|) := by
  let cov := leviCivitaConnection I M
  let D := alongCurveWithin cov γ V s
  let W := curveVelocityWithin I γ s
  let R := fun u ↦ cov.curvatureTensor (γ u) (V u) (W u) (W u)
  let f := fun u ↦ ‖V u‖ ^ 2 + ‖D u‖ ^ 2
  let f' := fun u ↦ 2 * inner ℝ (D u) (V u) - 2 * inner ℝ (R u) (D u)
  have hder u (hu : u ∈ Icc a b) : HasDerivWithinAt f (f' u) (Icc a b) u :=
    (h.hasDerivWithinAt_norm_sq_add_norm_sq (hsub hu)).mono hsub
  have hnonneg : 0 ≤ K := (cov.riemannCurvatureNorm_nonneg (γ t₀)).trans (hK t₀ ht₀)
  have hc₀ : 0 ≤ c := (norm_nonneg _).trans (hc t₀ ht₀)
  have hbound u (hu : u ∈ Icc a b) : ‖f' u‖ ≤ (1 + K * c ^ 2) * ‖f u‖ := by
    have hR₀ : 0 ≤ cov.riemannCurvatureNorm (γ u) := cov.riemannCurvatureNorm_nonneg (γ u)
    have hR := cov.abs_riemannCurvatureTensor_le (γ u) (V u) (W u) (W u) (D u)
    rw [CovariantDerivative.riemannCurvatureTensor_apply] at hR
    have hR' : |inner ℝ (R u) (D u)| ≤ K * (‖V u‖ * c * c * ‖D u‖) := by
      calc
        _ ≤ cov.riemannCurvatureNorm (γ u) * ‖V u‖ * ‖W u‖ * ‖W u‖ * ‖D u‖ := hR
        _ ≤ cov.riemannCurvatureNorm (γ u) * ‖V u‖ * c * c * ‖D u‖ := by
          gcongr <;> exact hc u hu
        _ = cov.riemannCurvatureNorm (γ u) * (‖V u‖ * c * c * ‖D u‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hK u hu) (by positivity)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f u by dsimp [f]; positivity)]
    refine abs_two_mul_inner_sub_two_mul_inner_le
      (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity))
      (hR'.trans_eq ?_)
    ring
  have hg := norm_le_gronwallBound_of_norm_derivWithin_le ht₀ hder
    (δ := ‖f t₀‖) (ε := 0) le_rfl
    (fun u hu ↦ (hbound u hu).trans_eq (add_zero _).symm) t ht
  have hf u : 0 ≤ f u := by dsimp [f]; positivity
  simpa only [gronwallBound_ε0, Real.norm_eq_abs, abs_of_nonneg (hf t₀),
    abs_of_nonneg (hf t)] using hg

end TauCeti.Manifold
