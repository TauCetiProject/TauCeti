/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Pullback
public import TauCeti.Geometry.Manifold.PiecewisePath.Velocity

/-!
# Future-directed timelike and causal piecewise `C¹` curves

Let `τ` be a time orientation of a Lorentzian metric. A *future-directed timelike curve* on
`[a, b]`, `a < b`, is a piecewise `C¹` curve all of whose one-sided velocities are future-directed
timelike, and a *future-directed causal piecewise `C¹` curve* is one whose one-sided velocities are
future-directed causal. The velocities on the two sides of a corner both have to be
future-directed, and none of them vanishes. The past-directed curves are the future-directed curves
of the opposite orientation `-τ`.

Both classes are closed under restriction and concatenation, are invariant under increasing
piecewise `C¹` changes of parameter with positive one-sided derivatives, and are exchanged with the
past-directed curves by reversal. They are the instances of
`TauCeti.Manifold.IsPiecewiseC1CurveWithVelocityIn` for the future-directed timelike and causal
vectors.

The metric may be of any class `C^k`, continuous metrics included.

## Main definitions

* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureTimelikeCurve`: future-directed
  timelike curves on `[a, b]`.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureCausalPiecewiseC1Curve`:
  future-directed causal piecewise `C¹` curves on `[a, b]`.

## Main results

For each of the two classes, with the names for timelike curves:

* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureTimelikeCurve_iff`: the
  characterization by one-sided velocities within the parameter interval.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureTimelikeCurve.of_contMDiffOn`: a
  `C¹` curve with future-directed timelike velocities.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureTimelikeCurve.mono`,
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureTimelikeCurve.trans` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureTimelikeCurve.if_le`: restriction and
  concatenation.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureTimelikeCurve_comp_iff`: invariance
  under changes of parameter, and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureTimelikeCurve_comp_add_right_iff`:
  under translations of the parameter.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureTimelikeCurve_neg_comp_neg_iff`:
  reversal exchanges the future-directed curves of `τ` and `-τ`.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureTimelikeCurve.map`: the image of a
  curve that is future-directed for a pulled-back time orientation.

## References

* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019).
-/

public section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold.LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  {g : LorentzianMetric I M k} {τ : g.TimeOrientation} {γ δ : ℝ → M} {φ : ℝ → ℝ}
  {a b c d t : ℝ}

/-- A *future-directed timelike curve* on `[a, b]`, `a < b`: a piecewise `C¹` curve all of whose
one-sided velocities are future-directed timelike. The past-directed timelike curves are the
future-directed timelike curves of `-τ`. -/
def IsFutureTimelikeCurve (τ : g.TimeOrientation) (γ : ℝ → M) (a b : ℝ) : Prop :=
  IsPiecewiseC1CurveWithVelocityIn {p : TangentBundle I M | τ.IsFutureTimelike p.snd} γ a b

/-- A *future-directed causal piecewise `C¹` curve* on `[a, b]`, `a < b`: a piecewise `C¹` curve all
of whose one-sided velocities are future-directed causal. The past-directed ones are the
future-directed ones of `-τ`. -/
def IsFutureCausalPiecewiseC1Curve (τ : g.TimeOrientation) (γ : ℝ → M) (a b : ℝ) : Prop :=
  IsPiecewiseC1CurveWithVelocityIn {p : TangentBundle I M | τ.IsFutureCausal p.snd} γ a b

/-- A future-directed timelike curve is a piecewise `C¹` curve with velocities in the set of
future-directed timelike vectors. -/
theorem isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn :
    τ.IsFutureTimelikeCurve γ a b ↔
      IsPiecewiseC1CurveWithVelocityIn {p : TangentBundle I M | τ.IsFutureTimelike p.snd} γ a b :=
  Iff.rfl

/-- A future-directed causal piecewise `C¹` curve is a piecewise `C¹` curve with velocities in the
set of future-directed causal vectors. -/
theorem isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn :
    τ.IsFutureCausalPiecewiseC1Curve γ a b ↔
      IsPiecewiseC1CurveWithVelocityIn {p : TangentBundle I M | τ.IsFutureCausal p.snd} γ a b :=
  Iff.rfl

/-- A curve is future-directed timelike on `[a, b]` iff it is piecewise `C¹` and its velocities
within `[t, b]` and within `[a, t]` at each parameter `t` with `t < b`, respectively `a < t`, are
future-directed timelike. -/
theorem isFutureTimelikeCurve_iff :
    τ.IsFutureTimelikeCurve γ a b ↔ IsPiecewiseContMDiffOn I 1 γ a b ∧
      (∀ t ∈ Ico a b, τ.IsFutureTimelike (curveVelocityWithin I γ (Icc t b) t)) ∧
        ∀ t ∈ Ioc a b, τ.IsFutureTimelike (curveVelocityWithin I γ (Icc a t) t) := by
  rw [isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn,
    isPiecewiseC1CurveWithVelocityIn_iff_Icc]
  simp only [curveVelocityLiftWithin_apply, mem_ofPred_eq]

/-- A curve is a future-directed causal piecewise `C¹` curve on `[a, b]` iff it is piecewise `C¹`
and its velocities within `[t, b]` and within `[a, t]` at each parameter `t` with `t < b`,
respectively `a < t`, are future-directed causal. -/
theorem isFutureCausalPiecewiseC1Curve_iff :
    τ.IsFutureCausalPiecewiseC1Curve γ a b ↔ IsPiecewiseContMDiffOn I 1 γ a b ∧
      (∀ t ∈ Ico a b, τ.IsFutureCausal (curveVelocityWithin I γ (Icc t b) t)) ∧
        ∀ t ∈ Ioc a b, τ.IsFutureCausal (curveVelocityWithin I γ (Icc a t) t) := by
  rw [isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn,
    isPiecewiseC1CurveWithVelocityIn_iff_Icc]
  simp only [curveVelocityLiftWithin_apply, mem_ofPred_eq]

namespace IsFutureTimelikeCurve

/-- The endpoints of the parameter interval of a timelike curve are strictly ordered. -/
theorem lt (h : τ.IsFutureTimelikeCurve γ a b) : a < b :=
  (isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).lt

/-- A future-directed timelike curve is piecewise `C¹`. -/
theorem isPiecewiseContMDiffOn (h : τ.IsFutureTimelikeCurve γ a b) :
    IsPiecewiseContMDiffOn I 1 γ a b :=
  (isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).isPiecewiseContMDiffOn

/-- A future-directed timelike curve is a future-directed causal piecewise `C¹` curve. -/
theorem isFutureCausalPiecewiseC1Curve (h : τ.IsFutureTimelikeCurve γ a b) :
    τ.IsFutureCausalPiecewiseC1Curve γ a b :=
  isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.2 <|
    (isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).mono_set fun _ hv ↦
      IsFutureTimelike.isFutureCausal hv

/-- At a parameter of `[a, b]` where a future-directed timelike curve is differentiable, its
velocity is future-directed timelike. -/
theorem isFutureTimelike_curveVelocity (h : τ.IsFutureTimelikeCurve γ a b) (ht : t ∈ Icc a b)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) : τ.IsFutureTimelike (curveVelocity I γ t) := by
  simpa only [curveVelocityLift_apply, mem_ofPred_eq] using
    (isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).curveVelocityLift_mem ht hγ

/-- Restriction of a future-directed timelike curve to a nondegenerate subinterval. -/
theorem mono (h : τ.IsFutureTimelikeCurve γ a b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    τ.IsFutureTimelikeCurve γ c d :=
  isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.2 <|
    (isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).mono hac hcd hdb

/-- A curve that is future-directed timelike on `[a, b]` and on `[b, c]` is so on `[a, c]`. -/
theorem trans (h : τ.IsFutureTimelikeCurve γ a b) (h' : τ.IsFutureTimelikeCurve γ b c) :
    τ.IsFutureTimelikeCurve γ a c :=
  isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.2 <|
    (isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).trans
      (isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.1 h')

/-- Being future-directed timelike on `[a, b]` only depends on the values of the curve there. -/
theorem congr (h : τ.IsFutureTimelikeCurve γ a b) (he : EqOn δ γ (Icc a b)) :
    τ.IsFutureTimelikeCurve δ a b :=
  isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.2 <|
    (isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).congr he

/-- **Concatenation of future-directed timelike curves**, the second starting where the first one
ends. -/
theorem if_le (hγ : τ.IsFutureTimelikeCurve γ a b) (hδ : τ.IsFutureTimelikeCurve δ b c)
    (hb : γ b = δ b) : τ.IsFutureTimelikeCurve (fun t ↦ if t ≤ b then γ t else δ t) a c :=
  isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.2 <|
    (isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.1 hγ).if_le
      (isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.1 hδ) hb

/-- A `C¹` curve on `[a, b]`, `a < b`, whose velocities within `[a, b]` are future-directed
timelike is a future-directed timelike curve. -/
theorem of_contMDiffOn (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hv : ∀ t ∈ Icc a b, τ.IsFutureTimelike (curveVelocityWithin I γ (Icc a b) t)) :
    τ.IsFutureTimelikeCurve γ a b :=
  isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.2 <|
    .of_contMDiffOn hab hγ fun t ht ↦ by
      simpa only [curveVelocityLiftWithin_apply, mem_ofPred_eq] using hv t ht

end IsFutureTimelikeCurve

namespace IsFutureCausalPiecewiseC1Curve

/-- The endpoints of the parameter interval of a causal curve are strictly ordered. -/
theorem lt (h : τ.IsFutureCausalPiecewiseC1Curve γ a b) : a < b :=
  (isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).lt

/-- A future-directed causal piecewise `C¹` curve is piecewise `C¹`. -/
theorem isPiecewiseContMDiffOn (h : τ.IsFutureCausalPiecewiseC1Curve γ a b) :
    IsPiecewiseContMDiffOn I 1 γ a b :=
  (isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).isPiecewiseContMDiffOn

/-- At a parameter of `[a, b]` where a future-directed causal piecewise `C¹` curve is
differentiable, its velocity is future-directed causal. -/
theorem isFutureCausal_curveVelocity (h : τ.IsFutureCausalPiecewiseC1Curve γ a b)
    (ht : t ∈ Icc a b) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    τ.IsFutureCausal (curveVelocity I γ t) := by
  simpa only [curveVelocityLift_apply, mem_ofPred_eq] using
    (isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).curveVelocityLift_mem
      ht hγ

/-- Restriction of a future-directed causal piecewise `C¹` curve to a nondegenerate subinterval. -/
theorem mono (h : τ.IsFutureCausalPiecewiseC1Curve γ a b) (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) : τ.IsFutureCausalPiecewiseC1Curve γ c d :=
  isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.2 <|
    (isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).mono hac hcd hdb

/-- A curve that is future-directed causal and piecewise `C¹` on `[a, b]` and on `[b, c]` is so on
`[a, c]`. -/
theorem trans (h : τ.IsFutureCausalPiecewiseC1Curve γ a b)
    (h' : τ.IsFutureCausalPiecewiseC1Curve γ b c) : τ.IsFutureCausalPiecewiseC1Curve γ a c :=
  isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.2 <|
    (isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).trans
      (isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.1 h')

/-- Being a future-directed causal piecewise `C¹` curve on `[a, b]` only depends on the values of
the curve there. -/
theorem congr (h : τ.IsFutureCausalPiecewiseC1Curve γ a b) (he : EqOn δ γ (Icc a b)) :
    τ.IsFutureCausalPiecewiseC1Curve δ a b :=
  isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.2 <|
    (isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).congr he

/-- **Concatenation of future-directed causal piecewise `C¹` curves**, the second starting where the
first one ends. -/
theorem if_le (hγ : τ.IsFutureCausalPiecewiseC1Curve γ a b)
    (hδ : τ.IsFutureCausalPiecewiseC1Curve δ b c) (hb : γ b = δ b) :
    τ.IsFutureCausalPiecewiseC1Curve (fun t ↦ if t ≤ b then γ t else δ t) a c :=
  isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.2 <|
    (isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.1 hγ).if_le
      (isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.1 hδ) hb

/-- A `C¹` curve on `[a, b]`, `a < b`, whose velocities within `[a, b]` are future-directed causal
is a future-directed causal piecewise `C¹` curve. -/
theorem of_contMDiffOn (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hv : ∀ t ∈ Icc a b, τ.IsFutureCausal (curveVelocityWithin I γ (Icc a b) t)) :
    τ.IsFutureCausalPiecewiseC1Curve γ a b :=
  isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.2 <|
    .of_contMDiffOn hab hγ fun t ht ↦ by
      simpa only [curveVelocityLiftWithin_apply, mem_ofPred_eq] using hv t ht

end IsFutureCausalPiecewiseC1Curve

/-! ### Changes of parameter and reversal -/

/-- **Future-directed timelike curves are invariant under changes of parameter**: for an increasing
piecewise `C¹` change of parameter `φ` of `[c, d]` with positive one-sided derivatives, `γ ∘ φ` is
future-directed timelike on `[c, d]` iff `γ` is so on `[φ c, φ d]`. -/
theorem isFutureTimelikeCurve_comp_iff (hφ : IsPiecewiseC1Reparam φ c d) :
    τ.IsFutureTimelikeCurve (γ ∘ φ) c d ↔ τ.IsFutureTimelikeCurve γ (φ c) (φ d) := by
  rw [isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn,
    isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn]
  exact isPiecewiseC1CurveWithVelocityIn_comp_iff hφ fun _ _ _ hr hv ↦ IsFutureTimelike.smul hr hv

/-- **Future-directed causal piecewise `C¹` curves are invariant under changes of parameter** that
are increasing and piecewise `C¹` with positive one-sided derivatives. -/
theorem isFutureCausalPiecewiseC1Curve_comp_iff (hφ : IsPiecewiseC1Reparam φ c d) :
    τ.IsFutureCausalPiecewiseC1Curve (γ ∘ φ) c d ↔
      τ.IsFutureCausalPiecewiseC1Curve γ (φ c) (φ d) := by
  rw [isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn,
    isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn]
  exact isPiecewiseC1CurveWithVelocityIn_comp_iff hφ fun _ _ _ hr hv ↦ IsFutureCausal.smul hr hv

/-- **Reversal exchanges future- and past-directed timelike curves.** -/
theorem isFutureTimelikeCurve_neg_comp_neg_iff :
    (-τ).IsFutureTimelikeCurve (fun t ↦ γ (-t)) (-b) (-a) ↔ τ.IsFutureTimelikeCurve γ a b := by
  rw [isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn,
    isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn]
  exact isPiecewiseC1CurveWithVelocityIn_comp_neg_iff
    (fun _ _ hv ↦ isFutureTimelike_neg_iff.2 <| by rwa [neg_neg])
    fun _ _ hv ↦ isFutureTimelike_neg_iff.1 hv

/-- **Reversal exchanges future- and past-directed causal piecewise `C¹` curves.** -/
theorem isFutureCausalPiecewiseC1Curve_neg_comp_neg_iff :
    (-τ).IsFutureCausalPiecewiseC1Curve (fun t ↦ γ (-t)) (-b) (-a) ↔
      τ.IsFutureCausalPiecewiseC1Curve γ a b := by
  rw [isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn,
    isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn]
  exact isPiecewiseC1CurveWithVelocityIn_comp_neg_iff
    (fun _ _ hv ↦ isFutureCausal_neg_iff.2 <| by rwa [neg_neg])
    fun _ _ hv ↦ isFutureCausal_neg_iff.1 hv

/-- **Future-directed timelike curves are invariant under translations of the parameter.** -/
theorem isFutureTimelikeCurve_comp_add_right_iff (c : ℝ) :
    τ.IsFutureTimelikeCurve (fun t ↦ γ (t + c)) a b ↔
      τ.IsFutureTimelikeCurve γ (a + c) (b + c) := by
  rcases lt_or_ge a b with hab | hba
  · simpa only [one_mul, Function.comp_def] using
      isFutureTimelikeCurve_comp_iff (γ := γ) (.const_mul_add_const one_pos c hab)
  · exact iff_of_false (fun h ↦ hba.not_gt h.lt) fun h ↦ hba.not_gt (by linarith [h.lt])

/-- **Future-directed causal piecewise `C¹` curves are invariant under translations of the
parameter.** -/
theorem isFutureCausalPiecewiseC1Curve_comp_add_right_iff (c : ℝ) :
    τ.IsFutureCausalPiecewiseC1Curve (fun t ↦ γ (t + c)) a b ↔
      τ.IsFutureCausalPiecewiseC1Curve γ (a + c) (b + c) := by
  rcases lt_or_ge a b with hab | hba
  · simpa only [one_mul, Function.comp_def] using
      isFutureCausalPiecewiseC1Curve_comp_iff (γ := γ) (.const_mul_add_const one_pos c hab)
  · exact iff_of_false (fun h ↦ hba.not_gt h.lt) fun h ↦ hba.not_gt (by linarith [h.lt])

/-! ### Images under maps preserving the metric -/

section Pullback

variable [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {k' : ℕ∞ω}
  {g' : LorentzianMetric J N k'} {τ' : g'.TimeOrientation} {f : M → N}
  {hf : ContMDiff I J 1 f} {hdf : ∀ x, (mfderiv I J f x).IsInvertible}
  {hfg : ∀ x v w, g' (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g x v w}

/-- The image under `f` of a curve that is future-directed timelike for the time orientation pulled
back along `f` is future-directed timelike. -/
theorem IsFutureTimelikeCurve.map
    (h : (τ'.pullback hf hdf hfg).IsFutureTimelikeCurve γ a b) :
    τ'.IsFutureTimelikeCurve (f ∘ γ) a b :=
  isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.2 <|
    (isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).map hf fun _ hv ↦
      (isFutureTimelike_pullback_iff ..).1 hv

/-- The image under `f` of a future-directed causal piecewise `C¹` curve for the time orientation
pulled back along `f` is a future-directed causal piecewise `C¹` curve. -/
theorem IsFutureCausalPiecewiseC1Curve.map
    (h : (τ'.pullback hf hdf hfg).IsFutureCausalPiecewiseC1Curve γ a b) :
    τ'.IsFutureCausalPiecewiseC1Curve (f ∘ γ) a b :=
  isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.2 <|
    (isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).map hf fun _ hv ↦
      (isFutureCausal_pullback_iff ..).1 hv

end Pullback

end TauCeti.Manifold.LorentzianMetric.TimeOrientation
