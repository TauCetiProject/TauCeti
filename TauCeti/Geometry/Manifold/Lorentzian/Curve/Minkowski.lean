/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Piecewise
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Future-directed curves in Minkowski space

A piecewise `C¹` curve `γ = (t, x)` in Minkowski space `ℝ × E`, time oriented by `∂_t`, is
future-directed timelike exactly when its one-sided derivatives satisfy `‖x'‖ < t'`, and
future-directed causal exactly when they satisfy `‖x'‖ ≤ t'` and do not vanish. In particular the
affine segment `s ↦ p + s • v` is future-directed timelike or causal exactly when `v` is.

The examples at the end of the file show that a corner at which the time direction flips, and a zero
of the velocity, are both excluded.

## Main results

* `TauCeti.Manifold.isFutureTimelikeCurve_minkowskiTimeOrientation_iff` and
  `TauCeti.Manifold.isFutureCausalPiecewiseC1Curve_minkowskiTimeOrientation_iff`: the
  characterizations by one-sided derivatives.
* `TauCeti.Manifold.isFutureTimelikeCurve_minkowskiTimeOrientation_add_smul_iff` and
  `TauCeti.Manifold.isFutureCausalPiecewiseC1Curve_minkowskiTimeOrientation_add_smul_iff`:
  affine segments.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

open LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω} {γ : ℝ → ℝ × E} {a b : ℝ}

/-- **Future-directed timelike curves in Minkowski space** are the piecewise `C¹` curves whose
one-sided derivatives `(t', x')` satisfy `‖x'‖ < t'`. -/
theorem isFutureTimelikeCurve_minkowskiTimeOrientation_iff :
    (minkowskiTimeOrientation E k).IsFutureTimelikeCurve γ a b ↔
      IsPiecewiseContMDiffOn 𝓘(ℝ, ℝ × E) 1 γ a b ∧
        (∀ t ∈ Ico a b, ‖(derivWithin γ (Icc t b) t).2‖ < (derivWithin γ (Icc t b) t).1) ∧
          ∀ t ∈ Ioc a b, ‖(derivWithin γ (Icc a t) t).2‖ < (derivWithin γ (Icc a t) t).1 := by
  rw [isFutureTimelikeCurve_iff]
  simp only [curveVelocityWithin_eq_derivWithin]
  exact and_congr_right' <| and_congr
    (forall₂_congr fun _ _ ↦ isFutureTimelike_minkowskiTimeOrientation_iff _)
    (forall₂_congr fun _ _ ↦ isFutureTimelike_minkowskiTimeOrientation_iff _)

/-- **Future-directed causal piecewise `C¹` curves in Minkowski space** are the piecewise `C¹`
curves whose one-sided derivatives `(t', x')` are nonzero and satisfy `‖x'‖ ≤ t'`. -/
theorem isFutureCausalPiecewiseC1Curve_minkowskiTimeOrientation_iff :
    (minkowskiTimeOrientation E k).IsFutureCausalPiecewiseC1Curve γ a b ↔
      IsPiecewiseContMDiffOn 𝓘(ℝ, ℝ × E) 1 γ a b ∧
        (∀ t ∈ Ico a b, ‖(derivWithin γ (Icc t b) t).2‖ ≤ (derivWithin γ (Icc t b) t).1 ∧
          derivWithin γ (Icc t b) t ≠ 0) ∧
          ∀ t ∈ Ioc a b, ‖(derivWithin γ (Icc a t) t).2‖ ≤ (derivWithin γ (Icc a t) t).1 ∧
            derivWithin γ (Icc a t) t ≠ 0 := by
  rw [isFutureCausalPiecewiseC1Curve_iff]
  simp only [curveVelocityWithin_eq_derivWithin]
  exact and_congr_right' <| and_congr
    (forall₂_congr fun _ _ ↦ isFutureCausal_minkowskiTimeOrientation_iff _)
    (forall₂_congr fun _ _ ↦ isFutureCausal_minkowskiTimeOrientation_iff _)

omit [FiniteDimensional ℝ E] in
/-- The affine segment `s ↦ p + s • v` on `[a, b]`, `a < b`, has its one-sided velocities in a set
`C` of tangent vectors iff `C` contains the vector `v` at each point of the segment. -/
private theorem isPiecewiseC1CurveWithVelocityIn_add_smul_iff
    {C : Set (TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E))} (hab : a < b) (p v : ℝ × E) :
    IsPiecewiseC1CurveWithVelocityIn C (fun s ↦ p + s • v) a b ↔
      ∀ t ∈ Icc a b, (⟨p + t • v, v⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × E)) ∈ C := by
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ ↦ p + r • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  refine ⟨fun h t ht ↦ ?_, fun h ↦ .of_contMDiffOn hab
    (by fun_prop : ContDiff ℝ 1 fun r : ℝ ↦ p + r • v).contMDiff.contMDiffOn fun t ht ↦ ?_⟩
  · have hmem := h.curveVelocityLift_mem ht (hd t).differentiableAt.mdifferentiableAt
    rwa [curveVelocityLift_apply, curveVelocity_eq_deriv, (hd t).deriv] at hmem
  · rw [curveVelocityLiftWithin_apply, curveVelocityWithin_eq_derivWithin,
      (hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)]
    exact h t ht

/-- The affine segment `s ↦ p + s • v` on `[a, b]`, `a < b`, is a future-directed timelike curve in
Minkowski space iff `v = (t, x)` satisfies `‖x‖ < t`. -/
theorem isFutureTimelikeCurve_minkowskiTimeOrientation_add_smul_iff (hab : a < b) (p v : ℝ × E) :
    (minkowskiTimeOrientation E k).IsFutureTimelikeCurve (fun s ↦ p + s • v) a b ↔
      ‖v.2‖ < v.1 := by
  rw [isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn,
    isPiecewiseC1CurveWithVelocityIn_add_smul_iff hab]
  simp only [mem_ofPred_eq, isFutureTimelike_minkowskiTimeOrientation_iff]
  exact ⟨fun h ↦ h a (left_mem_Icc.2 hab.le), fun h _ _ ↦ h⟩

/-- The affine segment `s ↦ p + s • v` on `[a, b]`, `a < b`, is a future-directed causal curve in
Minkowski space iff `v = (t, x)` is nonzero and satisfies `‖x‖ ≤ t`. -/
theorem isFutureCausalPiecewiseC1Curve_minkowskiTimeOrientation_add_smul_iff (hab : a < b)
    (p v : ℝ × E) :
    (minkowskiTimeOrientation E k).IsFutureCausalPiecewiseC1Curve (fun s ↦ p + s • v) a b ↔
      ‖v.2‖ ≤ v.1 ∧ v ≠ 0 := by
  rw [isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn,
    isPiecewiseC1CurveWithVelocityIn_add_smul_iff hab]
  simp only [mem_ofPred_eq, isFutureCausal_minkowskiTimeOrientation_iff]
  exact ⟨fun h ↦ h a (left_mem_Icc.2 hab.le), fun h _ _ ↦ h⟩

/-! ### Checks in `ℝ^{1+1}` -/

/-- The null line `s ↦ (s, s)` is future-directed causal but not timelike. -/
example : (minkowskiTimeOrientation ℝ k).IsFutureCausalPiecewiseC1Curve (fun s ↦ (s, s)) 0 1 ∧
    ¬ (minkowskiTimeOrientation ℝ k).IsFutureTimelikeCurve (fun s ↦ (s, s)) 0 1 := by
  have h : (fun s : ℝ ↦ (s, s)) = fun s ↦ (0 : ℝ × ℝ) + s • ((1, 1) : ℝ × ℝ) := by
    ext s <;> simp
  rw [h, isFutureCausalPiecewiseC1Curve_minkowskiTimeOrientation_add_smul_iff one_pos,
    isFutureTimelikeCurve_minkowskiTimeOrientation_add_smul_iff one_pos]
  simp

/-- The curve `s ↦ (|s|, 0)` on `[-1, 1]` is piecewise `C¹` with timelike velocities, but it is not
future-directed causal: its velocity is past-directed for `s < 0`. -/
example : ¬ (minkowskiTimeOrientation ℝ k).IsFutureCausalPiecewiseC1Curve
    (fun s ↦ (|s|, 0)) (-1) 1 := by
  intro h
  have h' : (minkowskiTimeOrientation ℝ k).IsFutureCausalPiecewiseC1Curve
      (fun s ↦ (0 : ℝ × ℝ) + s • ((-1, 0) : ℝ × ℝ)) (-1) 0 :=
    (h.mono le_rfl (by norm_num) zero_le_one).congr fun s hs ↦ by simp [abs_of_nonpos hs.2]
  rw [isFutureCausalPiecewiseC1Curve_minkowskiTimeOrientation_add_smul_iff (by norm_num)] at h'
  norm_num at h'

/-- Increasing `C¹` changes of parameter whose derivative vanishes somewhere do not preserve
future-directed curves: `s ↦ (s, 0)` is future-directed timelike on `[-1, 1]`, and
`s ↦ (s ^ 3, 0)` is not even causal, since its velocity vanishes at `0`. -/
example : (minkowskiTimeOrientation ℝ k).IsFutureTimelikeCurve (fun s ↦ (s, 0)) (-1) 1 ∧
    ¬ (minkowskiTimeOrientation ℝ k).IsFutureCausalPiecewiseC1Curve
      (fun s ↦ (s ^ 3, 0)) (-1) 1 := by
  constructor
  · have h : (fun s : ℝ ↦ (s, (0 : ℝ))) = fun s ↦ (0 : ℝ × ℝ) + s • ((1, 0) : ℝ × ℝ) := by
      ext s <;> simp
    rw [h, isFutureTimelikeCurve_minkowskiTimeOrientation_add_smul_iff (by norm_num)]
    simp
  · intro h
    have hd : HasDerivAt (fun s : ℝ ↦ (s ^ 3, (0 : ℝ))) (0, 0) 0 := by
      simpa using (hasDerivAt_pow 3 (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ))
    refine ((isFutureCausalPiecewiseC1Curve_minkowskiTimeOrientation_iff.1 h).2.1 0
      (by norm_num)).2 ?_
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos 0 (by simp))

end TauCeti.Manifold
