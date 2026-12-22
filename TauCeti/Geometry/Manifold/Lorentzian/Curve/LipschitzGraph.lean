/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Lipschitz
public import TauCeti.Geometry.Manifold.Lorentzian.Minkowski
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Causal curves in Minkowski space parametrized by time

In Minkowski space `ℝ × E`, time oriented by `∂_t`, the graph `s ↦ (s, f s)` of a Lipschitz function
`f` with constant `1` is a future-directed causal curve, and it is a timelike Lipschitz curve when
the constant is less than `1`. No further regularity of `f` is needed, so these curves need not be
piecewise `C¹`.

An affine segment `s ↦ p + s • v` is a future-directed causal curve only if `v` is future-directed
causal. It follows that `s ↦ (|s|, 0)`, which runs into the past for `s < 0`, is not a causal curve
on `[-1, 1]`, although all its one-sided velocities are timelike.

## Main results

* `LipschitzOnWith.isFutureCausalCurve_graph` and
  `LipschitzOnWith.isFutureTimelikeLipschitzCurve_graph`: graphs of Lipschitz functions.
* `TauCeti.Manifold.isFutureCausalCurve_minkowskiTimeOrientation_add_smul_iff`: affine segments.
-/

public section

open MeasureTheory Set
open scoped ContDiff Manifold NNReal

namespace TauCeti.Manifold

open LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω} {f : ℝ → E} {K : ℝ≥0} {a b : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The graph of a Lipschitz function is a locally Lipschitz curve. -/
private theorem isLocallyLipschitzCurveOn_graph (hf : LipschitzOnWith K f (Icc a b)) :
    IsLocallyLipschitzCurveOn 𝓘(ℝ, ℝ × E) (fun s ↦ (s, f s)) (Icc a b) :=
  isLocallyLipschitzCurveOn_modelSpace_iff.2 fun _ _ ↦
    ⟨max 1 K, _, self_mem_nhdsWithin, LipschitzWith.id.lipschitzOnWith.prodMk hf⟩

/-- Almost every velocity of the graph of a `K`-Lipschitz function is `(1, v)` with `‖v‖ ≤ K`. -/
private theorem ae_deriv_graph (hf : LipschitzOnWith K f (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      ∃ v : E, ‖v‖ ≤ K ∧ deriv (fun s ↦ (s, f s)) t = ((1, v) : ℝ × E) := by
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hf.ae_differentiableWithinAt_of_mem (μ := volume)] with t ht hmem
  have hnhds := Icc_mem_nhds hmem.1 hmem.2
  have hd := ((ht (Ioo_subset_Icc_self hmem)).differentiableAt hnhds).hasDerivAt
  exact ⟨deriv f t, norm_deriv_le_of_lipschitzOn hnhds hf, ((hasDerivAt_id t).prodMk hd).deriv⟩

/-- **Graphs of `1`-Lipschitz functions are causal curves**: if `f` is Lipschitz on `[a, b]`,
`a < b`, with constant at most `1`, then `s ↦ (s, f s)` is a future-directed causal curve in
Minkowski space. -/
theorem _root_.LipschitzOnWith.isFutureCausalCurve_graph (hf : LipschitzOnWith K f (Icc a b))
    (hab : a < b) (hK : K ≤ 1) :
    (minkowskiTimeOrientation E k).IsFutureCausalCurve (fun s ↦ (s, f s)) a b := by
  refine isFutureCausalCurve_iff.2 ⟨hab, isLocallyLipschitzCurveOn_graph hf, ?_⟩
  filter_upwards [ae_deriv_graph hf] with t ⟨v, hv, ht⟩
  rw [curveVelocity_eq_deriv, ht]
  exact (isFutureCausal_minkowskiTimeOrientation_iff (E := E) ((1, v) : ℝ × E)).2
    ⟨hv.trans (mod_cast hK), fun h ↦ one_ne_zero (congrArg Prod.fst h)⟩

/-- **Graphs of functions with Lipschitz constant less than `1` are timelike Lipschitz curves** in
Minkowski space. -/
theorem _root_.LipschitzOnWith.isFutureTimelikeLipschitzCurve_graph
    (hf : LipschitzOnWith K f (Icc a b)) (hab : a < b) (hK : K < 1) :
    (minkowskiTimeOrientation E k).IsFutureTimelikeLipschitzCurve (fun s ↦ (s, f s)) a b := by
  refine isFutureTimelikeLipschitzCurve_iff.2 ⟨hab, isLocallyLipschitzCurveOn_graph hf, ?_⟩
  filter_upwards [ae_deriv_graph hf] with t ⟨v, hv, ht⟩
  rw [curveVelocity_eq_deriv, ht]
  exact (isFutureTimelike_minkowskiTimeOrientation_iff (E := E) ((1, v) : ℝ × E)).2
    (hv.trans_lt (mod_cast hK))

/-- The affine segment `s ↦ p + s • v` on `[a, b]`, `a < b`, is a future-directed causal curve in
Minkowski space iff `v = (t, x)` is nonzero and satisfies `‖x‖ ≤ t`. -/
theorem isFutureCausalCurve_minkowskiTimeOrientation_add_smul_iff (hab : a < b) (p v : ℝ × E) :
    (minkowskiTimeOrientation E k).IsFutureCausalCurve (fun s ↦ p + s • v) a b ↔
      ‖v.2‖ ≤ v.1 ∧ v ≠ 0 := by
  have hderiv : ∀ t : ℝ, deriv (fun s : ℝ ↦ p + s • v) t = v := fun t ↦ by
    simpa using (((hasDerivAt_id t).smul_const v).const_add p).deriv
  have hvel : ∀ t : ℝ, (minkowskiTimeOrientation E k).IsFutureCausal
      (curveVelocity 𝓘(ℝ, ℝ × E) (fun s : ℝ ↦ p + s • v) t) ↔ ‖v.2‖ ≤ v.1 ∧ v ≠ 0 := fun t ↦ by
    rw [curveVelocity_eq_deriv, hderiv]
    exact isFutureCausal_minkowskiTimeOrientation_iff _
  rw [isFutureCausalCurve_iff]
  simp only [hvel]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hab, ?_, .of_forall fun _ ↦ h⟩⟩
  · have : NeZero (volume.restrict (Icc a b)) := ⟨by simp [Measure.restrict_eq_zero, hab]⟩
    exact h.2.2.exists.choose_spec
  · exact (by fun_prop : ContDiff ℝ 1 fun s : ℝ ↦ p + s • v).contMDiff.contMDiffOn
      |>.isLocallyLipschitzCurveOn (convex_Icc a b)

/-! ### Checks in `ℝ^{1+1}` -/

/-- The curve `s ↦ (|s|, 0)` is not future-directed causal on `[-1, 1]`: its velocity is
past-directed for `s < 0`. -/
example : ¬ (minkowskiTimeOrientation ℝ k).IsFutureCausalCurve (fun s ↦ (|s|, 0)) (-1) 1 := by
  intro h
  have h' : (minkowskiTimeOrientation ℝ k).IsFutureCausalCurve
      (fun s ↦ (0 : ℝ × ℝ) + s • ((-1, 0) : ℝ × ℝ)) (-1) 0 :=
    (h.mono le_rfl (by norm_num) zero_le_one).congr fun s hs ↦ by simp [abs_of_nonpos hs.2]
  rw [isFutureCausalCurve_minkowskiTimeOrientation_add_smul_iff (by norm_num)] at h'
  norm_num at h'

/-- The graph of a `1/2`-Lipschitz function is a future-directed timelike Lipschitz curve, whether
or not the function is piecewise `C¹`. -/
example {f : ℝ → ℝ} (hf : LipschitzWith (1 / 2) f) :
    (minkowskiTimeOrientation ℝ k).IsFutureTimelikeLipschitzCurve (fun s ↦ (s, f s)) (-1) 1 :=
  hf.lipschitzOnWith.isFutureTimelikeLipschitzCurve_graph (by norm_num)
    (NNReal.half_lt_self one_ne_zero)

end TauCeti.Manifold
