/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Curve.AbsolutelyContinuous
public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Lipschitz.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Piecewise
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.Topology.Order.Interval.Basic

/-!
# Timelike and causal curves on arbitrary parameter intervals

Let `τ` be a time orientation of a Lorentzian metric. A curve `γ` is future-directed timelike, or
causal, *on a parameter interval* `s`, open, closed or half-open, bounded or not, if it is so on
every closed interval `[c, d]` with `c < d` in `s`. On `s = [a, b]` with `a < b` this is the notion
for closed intervals.

Timelike curves on an interval are causal, and causal curves are continuous there. Both classes are
closed under restriction and concatenation, and are exchanged with the past-directed curves by
reversal. Timelike curves are invariant under changes of parameter that are, on closed subintervals,
piecewise `C¹` with positive one-sided derivatives, and causal curves under those that are, on
closed subintervals, increasing and bi-Lipschitz. A `C¹` map that preserves the metric, with
invertible differentials, maps the curves of either class for the pulled back time orientation to
curves of the same class.

## Main definitions

In the namespace `TauCeti.Manifold.LorentzianMetric.TimeOrientation`:

* `IsFutureTimelikeCurveOn` and `IsFutureCausalCurveOn`: curves on an arbitrary interval.

## Main results

* `IsFutureTimelikeCurve.isFutureCausalCurve` and
  `IsFutureTimelikeCurveOn.isFutureCausalCurveOn`: timelike curves are causal, on closed and on
  arbitrary intervals.
* `IsFutureTimelikeCurveOn.continuousOn` and `IsFutureCausalCurveOn.continuousOn`: continuity.
* `IsFutureCausalCurveOn.isLocallyAbsolutelyContinuousCurveOn`,
  `IsFutureCausalCurveOn.ae_isFutureCausal_curveVelocity` and
  `IsFutureCausalCurveOn.ae_mdifferentiableAt`: causal curves are locally absolutely continuous and
  differentiable with causal velocity at almost every parameter.
* `IsFutureTimelikeCurveOn.if_le` and `IsFutureCausalCurveOn.if_le`: concatenation.
* `isFutureTimelikeCurveOn_comp_iff` and `isFutureCausalCurveOn_comp_iff`: changes of parameter.
* `isFutureTimelikeCurveOn_neg_comp_neg_iff` and `isFutureCausalCurveOn_neg_comp_neg_iff`: reversal.
* `IsFutureTimelikeCurveOn.map` and `IsFutureCausalCurveOn.map`: images under maps preserving the
  metric.
-/

public section

open MeasureTheory Set
open scoped ContDiff Manifold Pointwise

namespace TauCeti.Manifold.LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  {g : LorentzianMetric I M k} {τ : g.TimeOrientation} {γ δ : ℝ → M} {φ : ℝ → ℝ}
  {a b : ℝ} {s t : Set ℝ}

/-- **Future-directed timelike curves are future-directed causal curves**: a future-directed
timelike curve on `[a, b]`, which is piecewise `C¹`, is a future-directed causal curve there in the
locally Lipschitz sense. -/
theorem IsFutureTimelikeCurve.isFutureCausalCurve (h : τ.IsFutureTimelikeCurve γ a b) :
    τ.IsFutureCausalCurve γ a b := by
  refine isFutureCausalCurve_iff.2
    ⟨h.lt, h.isPiecewiseContMDiffOn.isLocallyLipschitzCurveOn, ?_⟩
  filter_upwards [h.isPiecewiseContMDiffOn.ae_mdifferentiableAt one_ne_zero,
    ae_restrict_mem measurableSet_Icc] with t ht hmem
  exact (h.isFutureTimelike_curveVelocity hmem ht).isFutureCausal

/-- `γ` is a *future-directed timelike curve on the interval* `s` if it is one on `[c, d]` for all
`c < d` in `s`. -/
def IsFutureTimelikeCurveOn (τ : g.TimeOrientation) (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ c ∈ s, ∀ d ∈ s, c < d → τ.IsFutureTimelikeCurve γ c d

/-- `γ` is a *future-directed causal curve on the interval* `s` if it is one on `[c, d]` for all
`c < d` in `s`. -/
def IsFutureCausalCurveOn (τ : g.TimeOrientation) (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ c ∈ s, ∀ d ∈ s, c < d → τ.IsFutureCausalCurve γ c d

/-- Unfolding of the definition of a future-directed timelike curve on an interval. -/
theorem isFutureTimelikeCurveOn_iff :
    τ.IsFutureTimelikeCurveOn γ s ↔ ∀ c ∈ s, ∀ d ∈ s, c < d → τ.IsFutureTimelikeCurve γ c d :=
  Iff.rfl

/-- Unfolding of the definition of a future-directed causal curve on an interval. -/
theorem isFutureCausalCurveOn_iff :
    τ.IsFutureCausalCurveOn γ s ↔ ∀ c ∈ s, ∀ d ∈ s, c < d → τ.IsFutureCausalCurve γ c d :=
  Iff.rfl

/-- On `[a, b]`, `a < b`, a curve is future-directed timelike in the sense of arbitrary intervals
iff it is a future-directed timelike curve. -/
theorem isFutureTimelikeCurveOn_Icc_iff (hab : a < b) :
    τ.IsFutureTimelikeCurveOn γ (Icc a b) ↔ τ.IsFutureTimelikeCurve γ a b :=
  ⟨fun h ↦ h a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le) hab,
    fun h _ hc _ hd hcd ↦ h.mono hc.1 hcd hd.2⟩

/-- On `[a, b]`, `a < b`, a curve is future-directed causal in the sense of arbitrary intervals iff
it is a future-directed causal curve. -/
theorem isFutureCausalCurveOn_Icc_iff (hab : a < b) :
    τ.IsFutureCausalCurveOn γ (Icc a b) ↔ τ.IsFutureCausalCurve γ a b :=
  ⟨fun h ↦ h a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le) hab,
    fun h _ hc _ hd hcd ↦ h.mono hc.1 hcd hd.2⟩

/-- Restriction of a future-directed timelike curve to a smaller parameter set. -/
theorem IsFutureTimelikeCurveOn.mono (h : τ.IsFutureTimelikeCurveOn γ s) (hts : t ⊆ s) :
    τ.IsFutureTimelikeCurveOn γ t :=
  fun c hc d hd ↦ h c (hts hc) d (hts hd)

/-- Restriction of a future-directed causal curve to a smaller parameter set. -/
theorem IsFutureCausalCurveOn.mono (h : τ.IsFutureCausalCurveOn γ s) (hts : t ⊆ s) :
    τ.IsFutureCausalCurveOn γ t :=
  fun c hc d hd ↦ h c (hts hc) d (hts hd)

/-- Being future-directed timelike on an interval only depends on the values of the curve there. -/
theorem IsFutureTimelikeCurveOn.congr (h : τ.IsFutureTimelikeCurveOn γ s) (hs : s.OrdConnected)
    (he : EqOn δ γ s) : τ.IsFutureTimelikeCurveOn δ s :=
  fun c hc d hd hcd ↦ (h c hc d hd hcd).congr (he.mono (hs.out hc hd))

/-- Being future-directed causal on an interval only depends on the values of the curve there. -/
theorem IsFutureCausalCurveOn.congr (h : τ.IsFutureCausalCurveOn γ s) (hs : s.OrdConnected)
    (he : EqOn δ γ s) : τ.IsFutureCausalCurveOn δ s :=
  fun c hc d hd hcd ↦ (h c hc d hd hcd).congr (he.mono (hs.out hc hd))

/-- **Future-directed timelike curves on an interval are future-directed causal curves.** -/
theorem IsFutureTimelikeCurveOn.isFutureCausalCurveOn (h : τ.IsFutureTimelikeCurveOn γ s) :
    τ.IsFutureCausalCurveOn γ s :=
  fun c hc d hd hcd ↦ (h c hc d hd hcd).isFutureCausalCurve

/-- A future-directed causal curve is continuous on its parameter interval. -/
theorem IsFutureCausalCurveOn.continuousOn (h : τ.IsFutureCausalCurveOn γ s) : ContinuousOn γ s :=
  continuousOn_of_forall_Icc fun c hc d hd hcd ↦
    (h c hc d hd hcd).isLocallyLipschitzCurveOn.continuousOn

/-- A future-directed causal curve on a parameter set is locally absolutely continuous there. -/
theorem IsFutureCausalCurveOn.isLocallyAbsolutelyContinuousCurveOn
    (h : τ.IsFutureCausalCurveOn γ s) : IsLocallyAbsolutelyContinuousCurveOn I γ s :=
  .of_forall_Icc fun a ha b hb hab ↦
    (isFutureCausalCurveOn_iff.1 h a ha b hb hab).isLocallyLipschitzCurveOn
      |>.isLocallyAbsolutelyContinuousCurveOn

/-- Almost all velocities of a future-directed causal curve on a parameter set are future-directed
causal. -/
theorem IsFutureCausalCurveOn.ae_isFutureCausal_curveVelocity (h : τ.IsFutureCausalCurveOn γ s) :
    ∀ᵐ t, t ∈ s → τ.IsFutureCausal (curveVelocity I γ t) :=
  ae_of_mem_of_ae_of_mem_inter_Ioo fun a b ha hb hab ↦
    ((ae_restrict_iff' measurableSet_Icc).1
      (isFutureCausalCurve_iff.1 (isFutureCausalCurveOn_iff.1 h a ha b hb hab)).2.2).mono
      fun _ ht hmem ↦ ht (Ioo_subset_Icc_self hmem.2)

/-- A future-directed causal curve on a parameter set is differentiable at almost every parameter,
because its velocity is nonzero there. -/
theorem IsFutureCausalCurveOn.ae_mdifferentiableAt (h : τ.IsFutureCausalCurveOn γ s) :
    ∀ᵐ t, t ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
  h.ae_isFutureCausal_curveVelocity.mono fun _ ht hts ↦
    mdifferentiableAt_of_curveVelocity_ne_zero (ht hts).ne_zero

/-- A future-directed timelike curve is continuous on its parameter interval. -/
theorem IsFutureTimelikeCurveOn.continuousOn (h : τ.IsFutureTimelikeCurveOn γ s) :
    ContinuousOn γ s :=
  h.isFutureCausalCurveOn.continuousOn

omit [TopologicalSpace M] in
/-- Concatenation on arbitrary intervals, for a property of curves on closed intervals that depends
only on the values there and is preserved by concatenation. -/
private theorem forall_if_le {P : (ℝ → M) → ℝ → ℝ → Prop}
    (hcongr : ∀ {γ δ : ℝ → M} {c d : ℝ}, P γ c d → EqOn δ γ (Icc c d) → P δ c d)
    (hif : ∀ {γ δ : ℝ → M} {a b c : ℝ}, P γ a b → P δ b c → γ b = δ b →
      P (fun x ↦ if x ≤ b then γ x else δ x) a c)
    (hγ : ∀ c ∈ s, ∀ d ∈ s, c < d → P γ c d) (hδ : ∀ c ∈ t, ∀ d ∈ t, c < d → P δ c d)
    (hs : IsGreatest s b) (ht : IsLeast t b) (hb : γ b = δ b) :
    ∀ c ∈ s ∪ t, ∀ d ∈ s ∪ t, c < d → P (fun x ↦ if x ≤ b then γ x else δ x) c d := by
  have hmem_s : ∀ x ∈ s ∪ t, x ≤ b → x ∈ s := fun x hx hxb ↦
    hx.elim id fun hxt ↦ le_antisymm hxb (ht.2 hxt) ▸ hs.1
  have hmem_t : ∀ x ∈ s ∪ t, b ≤ x → x ∈ t := fun x hx hbx ↦
    hx.elim (fun hxs ↦ le_antisymm hbx (hs.2 hxs) ▸ ht.1) id
  intro c hc d hd hcd
  rcases le_or_gt d b with hdb | hbd
  · exact hcongr (hγ c (hmem_s c hc (hcd.le.trans hdb)) d (hmem_s d hd hdb) hcd)
      fun x hx ↦ ite_eq_left (hx.2.trans hdb)
  rcases le_or_gt b c with hbc | hcb
  · refine hcongr (hδ c (hmem_t c hc hbc) d (hmem_t d hd hbd.le) hcd) fun x hx ↦ ?_
    rcases (hbc.trans hx.1).eq_or_lt with rfl | hbx
    · simpa using hb
    · exact ite_eq_right hbx.not_ge
  · exact hif (hγ c (hmem_s c hc hcb.le) b hs.1 hcb) (hδ b ht.1 d (hmem_t d hd hbd.le) hbd) hb

/-- **Concatenation** of a future-directed timelike curve on an interval ending at `b` with one on
an interval beginning at `b`. -/
theorem IsFutureTimelikeCurveOn.if_le (hγ : τ.IsFutureTimelikeCurveOn γ s)
    (hδ : τ.IsFutureTimelikeCurveOn δ t) (hs : IsGreatest s b) (ht : IsLeast t b)
    (hb : γ b = δ b) :
    τ.IsFutureTimelikeCurveOn (fun x ↦ if x ≤ b then γ x else δ x) (s ∪ t) :=
  forall_if_le (fun h he ↦ h.congr he) (fun h h' hb ↦ h.if_le h' hb) hγ hδ hs ht hb

/-- **Concatenation** of a future-directed causal curve on an interval ending at `b` with one on an
interval beginning at `b`. -/
theorem IsFutureCausalCurveOn.if_le (hγ : τ.IsFutureCausalCurveOn γ s)
    (hδ : τ.IsFutureCausalCurveOn δ t) (hs : IsGreatest s b) (ht : IsLeast t b)
    (hb : γ b = δ b) :
    τ.IsFutureCausalCurveOn (fun x ↦ if x ≤ b then γ x else δ x) (s ∪ t) :=
  forall_if_le (fun h he ↦ h.congr he) (fun h h' hb ↦ h.if_le h' hb) hγ hδ hs ht hb

/-- **Change of parameter** of a future-directed timelike curve on an interval, by a function that
is a piecewise `C¹` change of parameter on every closed subinterval. -/
theorem isFutureTimelikeCurveOn_comp_iff
    (hφ : ∀ c ∈ t, ∀ d ∈ t, c < d → IsPiecewiseC1Reparam φ c d) :
    τ.IsFutureTimelikeCurveOn (γ ∘ φ) t ↔ τ.IsFutureTimelikeCurveOn γ (φ '' t) := by
  have hmono := strictMonoOn_of_forall_bijOn_Icc fun c hc d hd hcd ↦ (hφ c hc d hd hcd).bijOn
  simp only [isFutureTimelikeCurveOn_iff, forall_mem_image]
  refine forall₂_congr fun c hc ↦ forall₂_congr fun d hd ↦ ?_
  rw [hmono.lt_iff_lt hc hd]
  exact forall_congr' fun hcd ↦ isFutureTimelikeCurve_comp_iff (hφ c hc d hd hcd)

/-- **Change of parameter** of a future-directed causal curve on an interval, by a function that is
increasing and bi-Lipschitz on every closed subinterval. -/
theorem isFutureCausalCurveOn_comp_iff
    (hφ : ∀ c ∈ t, ∀ d ∈ t, c < d → IsIncreasingBiLipschitzOn φ c d) :
    τ.IsFutureCausalCurveOn (γ ∘ φ) t ↔ τ.IsFutureCausalCurveOn γ (φ '' t) := by
  have hmono := strictMonoOn_of_forall_bijOn_Icc fun c hc d hd hcd ↦ (hφ c hc d hd hcd).bijOn
  simp only [isFutureCausalCurveOn_iff, forall_mem_image]
  refine forall₂_congr fun c hc ↦ forall₂_congr fun d hd ↦ ?_
  rw [hmono.lt_iff_lt hc hd]
  exact forall_congr' fun hcd ↦ isFutureCausalCurve_comp_iff (hφ c hc d hd hcd)

/-- Quantification over closed subintervals of the reflected parameter set. -/
private theorem forall_neg_iff {P Q : ℝ → ℝ → Prop} (h : ∀ c d, P (-d) (-c) ↔ Q c d) :
    (∀ c ∈ -s, ∀ d ∈ -s, c < d → P c d) ↔ ∀ c ∈ s, ∀ d ∈ s, c < d → Q c d := by
  refine ⟨fun hP c hc d hd hcd ↦ (h c d).1 <| hP _ (by simpa) _ (by simpa) (neg_lt_neg hcd),
    fun hQ c hc d hd hcd ↦ ?_⟩
  simpa using (h (-d) (-c)).2 (hQ _ hd _ hc (neg_lt_neg hcd))

/-- **Reversal exchanges future- and past-directed timelike curves** on intervals. -/
theorem isFutureTimelikeCurveOn_neg_comp_neg_iff :
    (-τ).IsFutureTimelikeCurveOn (fun x ↦ γ (-x)) (-s) ↔ τ.IsFutureTimelikeCurveOn γ s :=
  forall_neg_iff fun _ _ ↦ isFutureTimelikeCurve_neg_comp_neg_iff

/-- **Reversal exchanges future- and past-directed causal curves** on intervals. -/
theorem isFutureCausalCurveOn_neg_comp_neg_iff :
    (-τ).IsFutureCausalCurveOn (fun x ↦ γ (-x)) (-s) ↔ τ.IsFutureCausalCurveOn γ s :=
  forall_neg_iff fun _ _ ↦ isFutureCausalCurve_neg_comp_neg_iff

/-! ### Images under maps preserving the metric -/

section Pullback

variable [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {k' : ℕ∞ω}
  {g' : LorentzianMetric J N k'} {τ' : g'.TimeOrientation} {f : M → N}
  {hf : ContMDiff I J 1 f} {hdf : ∀ x, (mfderiv I J f x).IsInvertible}
  {hfg : ∀ x v w, g' (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g x v w}

/-- The image under `f` of a curve on an interval that is future-directed timelike for the time
orientation pulled back along `f` is future-directed timelike. -/
theorem IsFutureTimelikeCurveOn.map
    (h : (τ'.pullback hf hdf hfg).IsFutureTimelikeCurveOn γ s) :
    τ'.IsFutureTimelikeCurveOn (f ∘ γ) s :=
  fun c hc d hd hcd ↦ (h c hc d hd hcd).map

/-- The image under `f` of a curve on an interval that is future-directed causal for the time
orientation pulled back along `f` is future-directed causal. -/
theorem IsFutureCausalCurveOn.map
    (h : (τ'.pullback hf hdf hfg).IsFutureCausalCurveOn γ s) :
    τ'.IsFutureCausalCurveOn (f ∘ γ) s :=
  fun c hc d hd hcd ↦ (h c hc d hd hcd).map

end Pullback

end TauCeti.Manifold.LorentzianMetric.TimeOrientation
