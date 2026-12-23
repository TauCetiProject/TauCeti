/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Inextendible.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski
import TauCeti.Geometry.Manifold.Curve.Endpoint.Prod
import TauCeti.Geometry.Manifold.Lorentzian.Curve.Lipschitz.Graph
import TauCeti.Geometry.Manifold.Lorentzian.Curve.Lipschitz.Minkowski
import TauCeti.Geometry.Manifold.Lorentzian.Curve.Minkowski

/-!
# Inextendible causal curves in Minkowski space

Along a future-directed causal or timelike curve `s ↦ (t(s), x(s))` in Minkowski space `ℝ × E`, the
displacement in space is at most the displacement in time, `‖x(d) - x(c)‖ ≤ t(d) - t(c)` for
`c ≤ d`. If the time coordinate is bounded above, the curve is therefore Cauchy towards its upper
end and has a future endpoint, since `ℝ × E` is complete. So such a curve is future inextendible iff
its time coordinate is unbounded above, and past inextendible iff it is unbounded below. In
particular every inextendible causal curve meets every slice `{t = c}`.

An affine line `s ↦ p + s • v` with `v` future-directed timelike or causal is inextendible on `ℝ`,
and none of its restrictions to a bounded open interval is.

## Main results

In the namespace `TauCeti.Manifold`:

* `isFutureInextendible_iff_not_bddAbove_of_isFutureCausalCurveOn_minkowskiTimeOrientation` and
  its variants for past inextendibility and timelike curves: the criterion by the time coordinate.
* `exists_fst_eq_of_isInextendibleCausalCurve_minkowskiTimeOrientation`: inextendible causal
  curves meet every time slice.
* `isInextendibleTimelikeCurve_minkowskiTimeOrientation_add_smul_iff` and
  `isInextendibleCausalCurve_minkowskiTimeOrientation_add_smul_iff`: affine lines.
* `LipschitzWith.isInextendibleCausalCurve_graph`: entire graphs of `1`-Lipschitz functions.
-/

public section

open Set
open scoped ContDiff Manifold NNReal

namespace TauCeti.Manifold

open LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω} {γ : ℝ → ℝ × E} {a b c : ℝ} {s : Set ℝ}

/-! ### Inextendibility -/

/-- **A future-directed causal curve in Minkowski space is future inextendible iff its time
coordinate is unbounded above.** -/
theorem isFutureInextendible_iff_not_bddAbove_of_isFutureCausalCurveOn_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsFutureCausalCurveOn γ s) :
    IsFutureInextendible γ s ↔ ¬BddAbove ((fun x ↦ (γ x).1) '' s) :=
  isFutureInextendible_iff_not_bddAbove_of_dist_snd_le fun _ hc _ hd hcd ↦
    (dist_eq_norm _ _).trans_le <|
      norm_snd_sub_le_of_isFutureCausalCurveOn_minkowskiTimeOrientation h hc hd hcd

/-- **A future-directed causal curve in Minkowski space is past inextendible iff its time
coordinate is unbounded below.** -/
theorem isPastInextendible_iff_not_bddBelow_of_isFutureCausalCurveOn_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsFutureCausalCurveOn γ s) :
    IsPastInextendible γ s ↔ ¬BddBelow ((fun x ↦ (γ x).1) '' s) :=
  isPastInextendible_iff_not_bddBelow_of_dist_snd_le fun _ hc _ hd hcd ↦
    (dist_eq_norm _ _).trans_le <|
      norm_snd_sub_le_of_isFutureCausalCurveOn_minkowskiTimeOrientation h hc hd hcd

/-- **A future-directed timelike curve in Minkowski space is future inextendible iff its time
coordinate is unbounded above.** -/
theorem isFutureInextendible_iff_not_bddAbove_of_isFutureTimelikeCurveOn_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsFutureTimelikeCurveOn γ s) :
    IsFutureInextendible γ s ↔ ¬BddAbove ((fun x ↦ (γ x).1) '' s) :=
  isFutureInextendible_iff_not_bddAbove_of_isFutureCausalCurveOn_minkowskiTimeOrientation
    h.isFutureCausalCurveOn

/-- **A future-directed timelike curve in Minkowski space is past inextendible iff its time
coordinate is unbounded below.** -/
theorem isPastInextendible_iff_not_bddBelow_of_isFutureTimelikeCurveOn_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsFutureTimelikeCurveOn γ s) :
    IsPastInextendible γ s ↔ ¬BddBelow ((fun x ↦ (γ x).1) '' s) :=
  isPastInextendible_iff_not_bddBelow_of_isFutureCausalCurveOn_minkowskiTimeOrientation
    h.isFutureCausalCurveOn

/-- **Inextendible causal curves in Minkowski space meet every time slice** `{t = c}`. -/
theorem exists_fst_eq_of_isInextendibleCausalCurve_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsInextendibleCausalCurve γ s) (c : ℝ) :
    ∃ x ∈ s, (γ x).1 = c := by
  have himage : (fun x ↦ (γ x).1) '' s = univ :=
    (h.ordConnected.isPreconnected.image _
      (continuous_fst.comp_continuousOn h.isFutureCausalCurveOn.continuousOn)).eq_univ_of_unbounded
      ((isPastInextendible_iff_not_bddBelow_of_isFutureCausalCurveOn_minkowskiTimeOrientation
        h.isFutureCausalCurveOn).1
        h.isPastInextendible)
      ((isFutureInextendible_iff_not_bddAbove_of_isFutureCausalCurveOn_minkowskiTimeOrientation
        h.isFutureCausalCurveOn).1
        h.isFutureInextendible)
  exact himage.symm.subset (mem_univ c)

/-- **Inextendible timelike curves in Minkowski space meet every time slice** `{t = c}`. -/
theorem exists_fst_eq_of_isInextendibleTimelikeCurve_minkowskiTimeOrientation
    (h : (minkowskiTimeOrientation E k).IsInextendibleTimelikeCurve γ s) (c : ℝ) :
    ∃ x ∈ s, (γ x).1 = c :=
  exists_fst_eq_of_isInextendibleCausalCurve_minkowskiTimeOrientation h.isInextendibleCausalCurve c

/-! ### Affine lines and graphs -/

/-- The affine line `s ↦ p + s • v`, `s ∈ ℝ`, is an inextendible causal curve in Minkowski space
iff `v = (t, x)` is nonzero and satisfies `‖x‖ ≤ t`. -/
theorem isInextendibleCausalCurve_minkowskiTimeOrientation_add_smul_iff (p v : ℝ × E) :
    (minkowskiTimeOrientation E k).IsInextendibleCausalCurve (fun s ↦ p + s • v) univ ↔
      ‖v.2‖ ≤ v.1 ∧ v ≠ 0 := by
  refine ⟨fun h ↦ (isFutureCausalCurve_minkowskiTimeOrientation_add_smul_iff one_pos p v).1 <|
    isFutureCausalCurveOn_iff.1 h.isFutureCausalCurveOn 0 trivial 1 trivial one_pos,
    fun hv ↦ ?_⟩
  have hv₁ : v.1 ≠ 0 := fun h ↦ hv.2 (Prod.ext h (norm_le_zero_iff.1 (hv.1.trans_eq h)))
  -- the time coordinate takes every value
  have himage : (fun s : ℝ ↦ (p + s • v).1) '' univ = univ :=
    image_univ_of_surjective fun y ↦ ⟨(y - p.1) / v.1, by simp [hv₁]⟩
  have h : (minkowskiTimeOrientation E k).IsFutureCausalCurveOn (fun s ↦ p + s • v) univ :=
    isFutureCausalCurveOn_iff.2 fun c _ d _ hcd ↦
      (isFutureCausalCurve_minkowskiTimeOrientation_add_smul_iff hcd p v).2 hv
  exact ⟨ordConnected_univ, h,
    (isFutureInextendible_iff_not_bddAbove_of_isFutureCausalCurveOn_minkowskiTimeOrientation h).2
      (by rw [himage]; simp),
    (isPastInextendible_iff_not_bddBelow_of_isFutureCausalCurveOn_minkowskiTimeOrientation h).2
      (by rw [himage]; simp)⟩

/-- The affine line `s ↦ p + s • v`, `s ∈ ℝ`, is an inextendible timelike curve in Minkowski space
iff `v = (t, x)` satisfies `‖x‖ < t`. -/
theorem isInextendibleTimelikeCurve_minkowskiTimeOrientation_add_smul_iff (p v : ℝ × E) :
    (minkowskiTimeOrientation E k).IsInextendibleTimelikeCurve (fun s ↦ p + s • v) univ ↔
      ‖v.2‖ < v.1 := by
  refine ⟨fun h ↦ (isFutureTimelikeCurve_minkowskiTimeOrientation_add_smul_iff one_pos p v).1 <|
    isFutureTimelikeCurveOn_iff.1 h.isFutureTimelikeCurveOn 0 trivial 1 trivial one_pos,
    fun hv ↦ ?_⟩
  have h := (isInextendibleCausalCurve_minkowskiTimeOrientation_add_smul_iff (k := k) p v).2
    ⟨hv.le, fun h ↦ by simp [h] at hv⟩
  exact ⟨h.ordConnected, isFutureTimelikeCurveOn_iff.2 fun c _ d _ hcd ↦
      (isFutureTimelikeCurve_minkowskiTimeOrientation_add_smul_iff hcd p v).2 hv,
    h.isFutureInextendible, h.isPastInextendible⟩

/-- **Entire graphs.** The graph `s ↦ (s, f s)`, `s ∈ ℝ`, of a function that is Lipschitz with
constant at most `1` is an inextendible causal curve in Minkowski space. -/
theorem _root_.LipschitzWith.isInextendibleCausalCurve_graph {f : ℝ → E} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hK : K ≤ 1) :
    (minkowskiTimeOrientation E k).IsInextendibleCausalCurve (fun s ↦ (s, f s)) univ := by
  have h : (minkowskiTimeOrientation E k).IsFutureCausalCurveOn (fun s ↦ (s, f s)) univ :=
    isFutureCausalCurveOn_iff.2 fun c _ d _ hcd ↦
      hf.lipschitzOnWith.isFutureCausalCurve_graph hcd hK
  exact ⟨ordConnected_univ, h,
    (isFutureInextendible_iff_not_bddAbove_of_isFutureCausalCurveOn_minkowskiTimeOrientation h).2
      (by simp),
    (isPastInextendible_iff_not_bddBelow_of_isFutureCausalCurveOn_minkowskiTimeOrientation h).2
      (by simp)⟩

/-! ### Checks -/

/-- An affine line is not inextendible at either end of a bounded open interval: its values at `a`
and `b` are endpoints. -/
example (p v : ℝ × E) (hab : a < b) :
    ¬IsFutureInextendible (fun s : ℝ ↦ p + s • v) (Ioo a b) ∧
      ¬IsPastInextendible (fun s : ℝ ↦ p + s • v) (Ioo a b) := by
  have h : Continuous fun s : ℝ ↦ p + s • v := by fun_prop
  exact ⟨(hasFutureEndpoint_of_continuousWithinAt (isLUB_Ioo hab)
      h.continuousWithinAt).not_isFutureInextendible,
    (hasPastEndpoint_of_continuousWithinAt (isGLB_Ioo hab)
      h.continuousWithinAt).not_isPastInextendible⟩

/-- The empty interval `(a, a)` is not the parameter interval of an inextendible curve. -/
example : ¬(minkowskiTimeOrientation E k).IsInextendibleTimelikeCurve γ (Ioo a a) := fun h ↦ by
  simpa using h.nonempty

/-- The null line `s ↦ (s, s)` in `ℝ^{1+1}` is an inextendible causal curve and is not timelike. -/
example : (minkowskiTimeOrientation ℝ k).IsInextendibleCausalCurve (fun s ↦ (s, s)) univ ∧
    ¬(minkowskiTimeOrientation ℝ k).IsInextendibleTimelikeCurve (fun s ↦ (s, s)) univ := by
  have h : (fun s : ℝ ↦ (s, s)) = fun s ↦ (0 : ℝ × ℝ) + s • ((1, 1) : ℝ × ℝ) := by
    ext s <;> simp
  rw [h, isInextendibleCausalCurve_minkowskiTimeOrientation_add_smul_iff,
    isInextendibleTimelikeCurve_minkowskiTimeOrientation_add_smul_iff]
  simp

end TauCeti.Manifold
