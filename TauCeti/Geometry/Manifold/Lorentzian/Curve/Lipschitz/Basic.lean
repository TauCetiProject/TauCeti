/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lipschitz.Curve.Velocity
public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Piecewise

/-!
# Future-directed causal curves

Let `τ` be a time orientation of a Lorentzian metric. A *future-directed causal curve* on `[a, b]`,
`a < b`, is a locally Lipschitz curve that is differentiable with future-directed causal velocity at
almost every parameter; these are the curves that define the causal future. A *future-directed
timelike Lipschitz curve* is one whose velocity is future-directed timelike at almost every
parameter. Zero is not a causal vector, so neither kind of curve stays constant on an interval. The
past-directed curves are the future-directed curves of the opposite orientation `-τ`.

Both classes are closed under restriction and concatenation, are invariant under increasing
bi-Lipschitz changes of parameter, and are exchanged with the past-directed curves by reversal. They
are the instances of `TauCeti.Manifold.IsLipschitzCurveWithVelocityIn` for the future-directed
causal and timelike vectors. Since these vectors are nonzero, the differentiability at almost every
parameter follows from the condition on the velocity, in any dimension (`isFutureCausalCurve_iff` in
the namespace `TauCeti.Manifold.LorentzianMetric.TimeOrientation`).

The metric may be of any class `C^k`, continuous metrics included. Timelike Lipschitz curves do not
replace piecewise `C¹` ones in the definition of the chronological future: for continuous metrics
the set of their endpoints need not be open (Grant, Kunzinger, Sämann and Steinbauer, Example 3.1).

## Main definitions

* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureCausalCurve`: future-directed causal
  curves on `[a, b]`.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureTimelikeLipschitzCurve`:
  future-directed timelike Lipschitz curves on `[a, b]`.

## Main results

* `IsFutureTimelikeLipschitzCurve.isFutureCausalCurve`, in the namespace
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation`: timelike Lipschitz curves are causal.
* `IsFutureCausalPiecewiseC1Curve.isFutureCausalCurve` and
  `IsFutureTimelikeCurve.isFutureTimelikeLipschitzCurve`, in the same namespace: piecewise `C¹`
  causal and timelike curves belong to the corresponding Lipschitz class.

For each of the two classes, with the names for causal curves:

* `isFutureCausalCurve_iff_isLipschitzCurveWithVelocityIn`, in the namespace
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation`: the comparison with
  `TauCeti.Manifold.IsLipschitzCurveWithVelocityIn`.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureCausalCurve_iff`: the
  characterization by the velocity at almost every parameter.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureCausalCurve.mono`,
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureCausalCurve.trans` and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureCausalCurve.if_le`: restriction and
  concatenation.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureCausalCurve_comp_iff`: invariance under
  changes of parameter, and
  `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureCausalCurve_comp_add_right_iff`: under
  translations of the parameter.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.isFutureCausalCurve_neg_comp_neg_iff`: reversal
  exchanges the future-directed curves of `τ` and `-τ`.
* `TauCeti.Manifold.LorentzianMetric.TimeOrientation.IsFutureCausalCurve.map`: the image of a curve
  that is future-directed for a pulled-back time orientation.

Finally, `TauCeti.Manifold.LorentzianMetric.TimeOrientation.exists_of_if_le_comp_add` turns a
property of the concatenation of two curves, the second translated to start where the first ends,
into a property of some curve between the outer endpoints.

## References

* J. D. E. Grant, M. Kunzinger, C. Sämann, R. Steinbauer, *The future is not always open*, Lett.
  Math. Phys. **110** (2020), 83–103.
* E. Minguzzi, *Lorentzian causality theory*, Living Rev. Relativ. **22** (2019).
-/

public section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold.LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  {g : LorentzianMetric I M k} {τ : g.TimeOrientation} {γ δ : ℝ → M} {φ : ℝ → ℝ}
  {a b c d : ℝ}

/-- A *future-directed causal curve* on `[a, b]`, `a < b`: a locally Lipschitz curve that is
differentiable with future-directed causal velocity at almost every parameter. The past-directed
causal curves are the future-directed causal curves of `-τ`. -/
def IsFutureCausalCurve (τ : g.TimeOrientation) (γ : ℝ → M) (a b : ℝ) : Prop :=
  IsLipschitzCurveWithVelocityIn {p : TangentBundle I M | τ.IsFutureCausal p.snd} γ a b

/-- A *future-directed timelike Lipschitz curve* on `[a, b]`, `a < b`: a locally Lipschitz curve
that is differentiable with future-directed timelike velocity at almost every parameter. The
past-directed ones are the future-directed ones of `-τ`. -/
def IsFutureTimelikeLipschitzCurve (τ : g.TimeOrientation) (γ : ℝ → M) (a b : ℝ) : Prop :=
  IsLipschitzCurveWithVelocityIn {p : TangentBundle I M | τ.IsFutureTimelike p.snd} γ a b

/-- The future-directed causal curves are the locally Lipschitz curves with velocities in the set of
future-directed causal vectors. -/
theorem isFutureCausalCurve_iff_isLipschitzCurveWithVelocityIn :
    τ.IsFutureCausalCurve γ a b ↔
      IsLipschitzCurveWithVelocityIn {p : TangentBundle I M | τ.IsFutureCausal p.snd} γ a b :=
  Iff.rfl

/-- The future-directed timelike Lipschitz curves are the locally Lipschitz curves with velocities
in the set of future-directed timelike vectors. -/
theorem isFutureTimelikeLipschitzCurve_iff_isLipschitzCurveWithVelocityIn :
    τ.IsFutureTimelikeLipschitzCurve γ a b ↔
      IsLipschitzCurveWithVelocityIn {p : TangentBundle I M | τ.IsFutureTimelike p.snd} γ a b :=
  Iff.rfl

/-- A curve is a future-directed timelike Lipschitz curve on `[a, b]` iff `a < b`, it is locally
Lipschitz on `[a, b]`, and almost all its velocities are future-directed timelike. Differentiability
at such a parameter follows, since the velocity is nonzero. -/
theorem isFutureTimelikeLipschitzCurve_iff :
    τ.IsFutureTimelikeLipschitzCurve γ a b ↔ a < b ∧ IsLocallyLipschitzCurveOn I γ (Icc a b) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), τ.IsFutureTimelike (curveVelocity I γ t) := by
  rw [isFutureTimelikeLipschitzCurve_iff_isLipschitzCurveWithVelocityIn,
    isLipschitzCurveWithVelocityIn_iff_of_ne_zero fun _ hp ↦ IsFutureTimelike.ne_zero hp]
  simp only [curveVelocityLift_apply, mem_ofPred_eq]

/-- A curve is future-directed causal on `[a, b]` iff `a < b`, it is locally Lipschitz on `[a, b]`,
and almost all its velocities are future-directed causal. Differentiability at such a parameter
follows, since the velocity is nonzero. -/
theorem isFutureCausalCurve_iff :
    τ.IsFutureCausalCurve γ a b ↔ a < b ∧ IsLocallyLipschitzCurveOn I γ (Icc a b) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), τ.IsFutureCausal (curveVelocity I γ t) := by
  rw [isFutureCausalCurve_iff_isLipschitzCurveWithVelocityIn,
    isLipschitzCurveWithVelocityIn_iff_of_ne_zero fun _ hp ↦ IsFutureCausal.ne_zero hp]
  simp only [curveVelocityLift_apply, mem_ofPred_eq]

/-- **Future-directed timelike Lipschitz curves are future-directed causal curves.** -/
theorem IsFutureTimelikeLipschitzCurve.isFutureCausalCurve
    (h : τ.IsFutureTimelikeLipschitzCurve γ a b) : τ.IsFutureCausalCurve γ a b :=
  IsLipschitzCurveWithVelocityIn.mono_set h fun _ hv ↦ IsFutureTimelike.isFutureCausal hv

/-- **Future-directed causal piecewise `C¹` curves are future-directed causal curves.** -/
theorem IsFutureCausalPiecewiseC1Curve.isFutureCausalCurve
    (h : τ.IsFutureCausalPiecewiseC1Curve γ a b) : τ.IsFutureCausalCurve γ a b :=
  isFutureCausalCurve_iff_isLipschitzCurveWithVelocityIn.2
    (isFutureCausalPiecewiseC1Curve_iff_isPiecewiseC1CurveWithVelocityIn.1
      h).isLipschitzCurveWithVelocityIn

/-- **Future-directed timelike piecewise `C¹` curves are timelike Lipschitz curves.** -/
theorem IsFutureTimelikeCurve.isFutureTimelikeLipschitzCurve
    (h : τ.IsFutureTimelikeCurve γ a b) : τ.IsFutureTimelikeLipschitzCurve γ a b :=
  isFutureTimelikeLipschitzCurve_iff_isLipschitzCurveWithVelocityIn.2
    (isFutureTimelikeCurve_iff_isPiecewiseC1CurveWithVelocityIn.1 h).isLipschitzCurveWithVelocityIn

namespace IsFutureCausalCurve

/-- The endpoints of the parameter interval of a future-directed causal curve are strictly ordered.
-/
theorem lt (h : τ.IsFutureCausalCurve γ a b) : a < b :=
  IsLipschitzCurveWithVelocityIn.lt h

/-- A future-directed causal curve is locally Lipschitz. -/
theorem isLocallyLipschitzCurveOn (h : τ.IsFutureCausalCurve γ a b) :
    IsLocallyLipschitzCurveOn I γ (Icc a b) :=
  IsLipschitzCurveWithVelocityIn.isLocallyLipschitzCurveOn h

/-- Restriction of a future-directed causal curve to a nondegenerate subinterval. -/
theorem mono (h : τ.IsFutureCausalCurve γ a b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    τ.IsFutureCausalCurve γ c d :=
  IsLipschitzCurveWithVelocityIn.mono h hac hcd hdb

/-- A future-directed causal curve on `[a, b]` that is also one on `[b, c]` is one on `[a, c]`. -/
theorem trans (h : τ.IsFutureCausalCurve γ a b) (h' : τ.IsFutureCausalCurve γ b c) :
    τ.IsFutureCausalCurve γ a c :=
  IsLipschitzCurveWithVelocityIn.trans h h'

/-- Being a future-directed causal curve on `[a, b]` only depends on the values of the curve there.
-/
theorem congr (h : τ.IsFutureCausalCurve γ a b) (he : EqOn δ γ (Icc a b)) :
    τ.IsFutureCausalCurve δ a b :=
  IsLipschitzCurveWithVelocityIn.congr h he

/-- **Concatenation** of a future-directed causal curve with another one that starts where it ends.
-/
theorem if_le (hγ : τ.IsFutureCausalCurve γ a b) (hδ : τ.IsFutureCausalCurve δ b c)
    (hb : γ b = δ b) :
    τ.IsFutureCausalCurve (fun t ↦ if t ≤ b then γ t else δ t) a c :=
  IsLipschitzCurveWithVelocityIn.if_le hγ hδ hb

end IsFutureCausalCurve

namespace IsFutureTimelikeLipschitzCurve

/-- The endpoints of the parameter interval of a future-directed timelike Lipschitz curve are
strictly ordered. -/
theorem lt (h : τ.IsFutureTimelikeLipschitzCurve γ a b) : a < b :=
  IsLipschitzCurveWithVelocityIn.lt h

/-- A future-directed timelike Lipschitz curve is locally Lipschitz. -/
theorem isLocallyLipschitzCurveOn (h : τ.IsFutureTimelikeLipschitzCurve γ a b) :
    IsLocallyLipschitzCurveOn I γ (Icc a b) :=
  IsLipschitzCurveWithVelocityIn.isLocallyLipschitzCurveOn h

/-- Restriction of a future-directed timelike Lipschitz curve to a nondegenerate subinterval. -/
theorem mono (h : τ.IsFutureTimelikeLipschitzCurve γ a b) (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) :
    τ.IsFutureTimelikeLipschitzCurve γ c d :=
  IsLipschitzCurveWithVelocityIn.mono h hac hcd hdb

/-- A future-directed timelike Lipschitz curve on `[a, b]` that is also one on `[b, c]` is one on
`[a, c]`. -/
theorem trans (h : τ.IsFutureTimelikeLipschitzCurve γ a b)
    (h' : τ.IsFutureTimelikeLipschitzCurve γ b c) :
    τ.IsFutureTimelikeLipschitzCurve γ a c :=
  IsLipschitzCurveWithVelocityIn.trans h h'

/-- Being a future-directed timelike Lipschitz curve on `[a, b]` only depends on the values of the
curve there. -/
theorem congr (h : τ.IsFutureTimelikeLipschitzCurve γ a b) (he : EqOn δ γ (Icc a b)) :
    τ.IsFutureTimelikeLipschitzCurve δ a b :=
  IsLipschitzCurveWithVelocityIn.congr h he

/-- **Concatenation** of a future-directed timelike Lipschitz curve with another one that starts
where it ends. -/
theorem if_le (hγ : τ.IsFutureTimelikeLipschitzCurve γ a b)
    (hδ : τ.IsFutureTimelikeLipschitzCurve δ b c)
    (hb : γ b = δ b) :
    τ.IsFutureTimelikeLipschitzCurve (fun t ↦ if t ≤ b then γ t else δ t) a c :=
  IsLipschitzCurveWithVelocityIn.if_le hγ hδ hb

end IsFutureTimelikeLipschitzCurve

/-! ### Changes of parameter and reversal -/

/-- **Invariance under changes of parameter**: for an increasing bi-Lipschitz change of parameter
`φ` of `[c, d]`, `γ ∘ φ` is a future-directed causal curve on `[c, d]` iff `γ` is one on
`[φ c, φ d]`. -/
theorem isFutureCausalCurve_comp_iff (hφ : IsIncreasingBiLipschitzOn φ c d) :
    τ.IsFutureCausalCurve (γ ∘ φ) c d ↔
      τ.IsFutureCausalCurve γ (φ c) (φ d) :=
  isLipschitzCurveWithVelocityIn_comp_iff hφ fun _ _ _ hr hv ↦ IsFutureCausal.smul hr hv

/-- **Reversal**: `t ↦ γ (-t)` is a future-directed causal curve for `-τ` iff `γ` is one for `τ`. -/
theorem isFutureCausalCurve_neg_comp_neg_iff :
    (-τ).IsFutureCausalCurve (fun t ↦ γ (-t)) (-b) (-a) ↔
      τ.IsFutureCausalCurve γ a b :=
  isLipschitzCurveWithVelocityIn_comp_neg_iff fun _ _ ↦ by
    simp only [mem_ofPred_eq, isFutureCausal_neg_iff, neg_neg]

/-- **Invariance under changes of parameter**: for an increasing bi-Lipschitz change of parameter
`φ` of `[c, d]`, `γ ∘ φ` is a future-directed timelike Lipschitz curve on `[c, d]` iff `γ` is one on
`[φ c, φ d]`. -/
theorem isFutureTimelikeLipschitzCurve_comp_iff (hφ : IsIncreasingBiLipschitzOn φ c d) :
    τ.IsFutureTimelikeLipschitzCurve (γ ∘ φ) c d ↔
      τ.IsFutureTimelikeLipschitzCurve γ (φ c) (φ d) :=
  isLipschitzCurveWithVelocityIn_comp_iff hφ fun _ _ _ hr hv ↦ IsFutureTimelike.smul hr hv

/-- **Reversal**: `t ↦ γ (-t)` is a future-directed timelike Lipschitz curve for `-τ` iff `γ` is one
for `τ`. -/
theorem isFutureTimelikeLipschitzCurve_neg_comp_neg_iff :
    (-τ).IsFutureTimelikeLipschitzCurve (fun t ↦ γ (-t)) (-b) (-a) ↔
      τ.IsFutureTimelikeLipschitzCurve γ a b :=
  isLipschitzCurveWithVelocityIn_comp_neg_iff fun _ _ ↦ by
    simp only [mem_ofPred_eq, isFutureTimelike_neg_iff, neg_neg]

/-- **Future-directed causal curves are invariant under translations of the parameter.** -/
theorem isFutureCausalCurve_comp_add_right_iff (c : ℝ) :
    τ.IsFutureCausalCurve (fun t ↦ γ (t + c)) a b ↔ τ.IsFutureCausalCurve γ (a + c) (b + c) :=
  isLipschitzCurveWithVelocityIn_comp_add_right_iff c

/-- **Future-directed timelike Lipschitz curves are invariant under translations of the
parameter.** -/
theorem isFutureTimelikeLipschitzCurve_comp_add_right_iff (c : ℝ) :
    τ.IsFutureTimelikeLipschitzCurve (fun t ↦ γ (t + c)) a b ↔
      τ.IsFutureTimelikeLipschitzCurve γ (a + c) (b + c) :=
  isLipschitzCurveWithVelocityIn_comp_add_right_iff c

omit [TopologicalSpace M] in
/-- Concatenating a curve `γ` on `[a, b]` with a curve `δ` on `[c, d]` whose parameter is translated
so that it starts at time `b`: if the concatenation has the property `P` on `[a, b + (d - c)]`,
then some curve with the property `P` runs from `γ a` to `δ d`. -/
theorem exists_of_if_le_comp_add {P : (ℝ → M) → ℝ → ℝ → Prop}
    (hab : a ≤ b) (hcd : c < d)
    (h : P (fun t ↦ if t ≤ b then γ t else δ (t + (c - b))) a (b + (d - c))) :
    ∃ η a' b', η a' = γ a ∧ η b' = δ d ∧ P η a' b' := by
  refine ⟨_, a, b + (d - c), ?_, ?_, h⟩
  · simp [hab]
  · simp only [show ¬b + (d - c) ≤ b by linarith, ite_false]
    exact congrArg δ (by ring)

/-! ### Images under maps preserving the metric -/

section Pullback

variable [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {k' : ℕ∞ω}
  {g' : LorentzianMetric J N k'} {τ' : g'.TimeOrientation} {f : M → N}
  {hf : ContMDiff I J 1 f} {hdf : ∀ x, (mfderiv I J f x).IsInvertible}
  {hfg : ∀ x v w, g' (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g x v w}

/-- The image under `f` of a future-directed causal curve for the time orientation pulled back along
`f` is a future-directed causal curve. -/
theorem IsFutureCausalCurve.map
    (h : (τ'.pullback hf hdf hfg).IsFutureCausalCurve γ a b) :
    τ'.IsFutureCausalCurve (f ∘ γ) a b :=
  IsLipschitzCurveWithVelocityIn.map h hf fun ⟨_, _⟩ hv ↦ by
    simpa only [mem_ofPred_eq, tangentMap_proj, tangentMap_snd] using
      (isFutureCausal_pullback_iff ..).1 hv

/-- The image under `f` of a future-directed timelike Lipschitz curve for the time orientation
pulled back along `f` is a future-directed timelike Lipschitz curve. -/
theorem IsFutureTimelikeLipschitzCurve.map
    (h : (τ'.pullback hf hdf hfg).IsFutureTimelikeLipschitzCurve γ a b) :
    τ'.IsFutureTimelikeLipschitzCurve (f ∘ γ) a b :=
  IsLipschitzCurveWithVelocityIn.map h hf fun ⟨_, _⟩ hv ↦ by
    simpa only [mem_ofPred_eq, tangentMap_proj, tangentMap_snd] using
      (isFutureTimelike_pullback_iff ..).1 hv

end Pullback

end TauCeti.Manifold.LorentzianMetric.TimeOrientation
