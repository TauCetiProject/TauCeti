/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Curve.Endpoint.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Interval
import TauCeti.Geometry.Manifold.Curve.IntervalReparametrization
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Inextendible timelike and causal curves

Let `τ` be a time orientation of a Lorentzian metric. A future-directed timelike or causal curve on
a parameter interval `s` is *inextendible* if it has neither a future nor a past endpoint in the
manifold, in the sense of `TauCeti.IsFutureInextendible` and `TauCeti.IsPastInextendible`. Its
parameter interval is then a nonempty open interval. Half-open curves inextendible at one end are
described by `IsFutureTimelikeCurveOn` or `IsFutureCausalCurveOn` together with inextendibility at
that end.

Inextendible curves are invariant under changes of parameter that are, on closed subintervals,
piecewise `C¹` with positive one-sided derivatives in the timelike case, and increasing and
bi-Lipschitz in the causal case. Every inextendible curve is related to one on `(-1, 1)` by a smooth
such change of parameter, so definitions and statements about all inextendible curves, for example
of Cauchy hypersurfaces, may use bounded parameter intervals only.

## Main definitions

In the namespace `TauCeti.Manifold.LorentzianMetric.TimeOrientation`:

* `IsInextendibleTimelikeCurve` and `IsInextendibleCausalCurve`.

## Main results

* `IsInextendibleTimelikeCurve.isInextendibleCausalCurve`: inextendible timelike curves are
  inextendible causal curves.
* `isInextendibleTimelikeCurve_Ioo_iff` and `isInextendibleCausalCurve_Ioo_iff`: the description on
  `(a, b)` by limits at `a` and `b`.
* `isInextendibleTimelikeCurve_comp_iff` and `isInextendibleCausalCurve_comp_iff`: changes of
  parameter.
* `isInextendibleTimelikeCurve_neg_comp_neg_iff` and `isInextendibleCausalCurve_neg_comp_neg_iff`:
  reversal.
* `IsInextendibleTimelikeCurve.exists_comp_Ioo` and `IsInextendibleCausalCurve.exists_comp_Ioo`:
  reduction to `(-1, 1)`.
-/

public section

open Filter Set
open scoped ContDiff Manifold Pointwise Topology

namespace TauCeti.Manifold.LorentzianMetric.TimeOrientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}
  {g : LorentzianMetric I M k} {τ : g.TimeOrientation} {γ δ : ℝ → M} {φ : ℝ → ℝ}
  {a b : ℝ} {s t : Set ℝ}

/-- An *inextendible timelike curve*: a future-directed timelike curve on an interval `s` without
future or past endpoint. The interval `s` is then nonempty and open. -/
structure IsInextendibleTimelikeCurve (τ : g.TimeOrientation) (γ : ℝ → M) (s : Set ℝ) : Prop where
  /-- The parameter set is an interval. -/
  ordConnected : s.OrdConnected
  /-- The curve is future-directed timelike. -/
  isFutureTimelikeCurveOn : τ.IsFutureTimelikeCurveOn γ s
  /-- There is no future endpoint. -/
  isFutureInextendible : IsFutureInextendible γ s
  /-- There is no past endpoint. -/
  isPastInextendible : IsPastInextendible γ s

/-- An *inextendible causal curve*: a future-directed causal curve on an interval `s` without future
or past endpoint. The interval `s` is then nonempty and open. -/
structure IsInextendibleCausalCurve (τ : g.TimeOrientation) (γ : ℝ → M) (s : Set ℝ) : Prop where
  /-- The parameter set is an interval. -/
  ordConnected : s.OrdConnected
  /-- The curve is future-directed causal. -/
  isFutureCausalCurveOn : τ.IsFutureCausalCurveOn γ s
  /-- There is no future endpoint. -/
  isFutureInextendible : IsFutureInextendible γ s
  /-- There is no past endpoint. -/
  isPastInextendible : IsPastInextendible γ s

/-! ### Conditions that do not depend on the class of curves

An inextendible curve is one of the given class whose parameter set and ends satisfy the conditions
`s.OrdConnected ∧ IsFutureInextendible γ s ∧ IsPastInextendible γ s`. -/

private theorem isInextendibleTimelikeCurve_iff_and :
    τ.IsInextendibleTimelikeCurve γ s ↔ τ.IsFutureTimelikeCurveOn γ s ∧
      s.OrdConnected ∧ IsFutureInextendible γ s ∧ IsPastInextendible γ s :=
  ⟨fun ⟨ho, h, hf, hp⟩ ↦ ⟨h, ho, hf, hp⟩, fun ⟨h, ho, hf, hp⟩ ↦ ⟨ho, h, hf, hp⟩⟩

private theorem isInextendibleCausalCurve_iff_and :
    τ.IsInextendibleCausalCurve γ s ↔ τ.IsFutureCausalCurveOn γ s ∧
      s.OrdConnected ∧ IsFutureInextendible γ s ∧ IsPastInextendible γ s :=
  ⟨fun ⟨ho, h, hf, hp⟩ ↦ ⟨h, ho, hf, hp⟩, fun ⟨h, ho, hf, hp⟩ ↦ ⟨ho, h, hf, hp⟩⟩

/-- Quantification over the closed subintervals of `(a, b)`. -/
private theorem forall_mem_Ioo_iff {P : ℝ → ℝ → Prop} :
    (∀ c ∈ Ioo a b, ∀ d ∈ Ioo a b, c < d → P c d) ↔ ∀ c d, a < c → d < b → c < d → P c d :=
  ⟨fun h c d hac hdb hcd ↦ h c ⟨hac, hcd.trans hdb⟩ d ⟨hac.trans hcd, hdb⟩ hcd,
    fun h c hc d hd ↦ h c d hc.1 hd.2⟩

private theorem inextendible_Ioo_iff :
    ((Ioo a b).OrdConnected ∧ IsFutureInextendible γ (Ioo a b) ∧ IsPastInextendible γ (Ioo a b)) ↔
      a < b ∧ (¬∃ p, Tendsto γ (𝓝[>] a) (𝓝 p)) ∧ ¬∃ p, Tendsto γ (𝓝[<] b) (𝓝 p) := by
  refine ⟨fun ⟨_, hf, hp⟩ ↦ ?_, fun ⟨hab, hp, hf⟩ ↦ ⟨ordConnected_Ioo,
    (isFutureInextendible_Ioo_iff hab).2 hf, (isPastInextendible_Ioo_iff hab).2 hp⟩⟩
  have hab : a < b := nonempty_Ioo.1 hf.nonempty
  exact ⟨hab, (isPastInextendible_Ioo_iff hab).1 hp, (isFutureInextendible_Ioo_iff hab).1 hf⟩

private theorem inextendible_comp_iff (hφ : StrictMonoOn φ t)
    (hb : ∀ c ∈ t, ∀ d ∈ t, c < d → BijOn φ (Icc c d) (Icc (φ c) (φ d))) :
    (t.OrdConnected ∧ IsFutureInextendible (γ ∘ φ) t ∧ IsPastInextendible (γ ∘ φ) t) ↔
      (φ '' t).OrdConnected ∧ IsFutureInextendible γ (φ '' t) ∧ IsPastInextendible γ (φ '' t) :=
  and_congr (hφ.ordConnected_image_iff_of_forall_bijOn_Icc hb).symm <|
    and_congr hφ.monotoneOn.isFutureInextendible_comp_iff hφ.monotoneOn.isPastInextendible_comp_iff

private theorem inextendible_comp_neg_iff :
    ((-s).OrdConnected ∧ IsFutureInextendible (fun x ↦ γ (-x)) (-s) ∧
        IsPastInextendible (fun x ↦ γ (-x)) (-s)) ↔
      s.OrdConnected ∧ IsFutureInextendible γ s ∧ IsPastInextendible γ s := by
  have hneg : ∀ {s : Set ℝ}, s.OrdConnected → (-s).OrdConnected := fun h ↦
    h.preimage_anti fun _ _ ↦ neg_le_neg
  exact and_congr ⟨fun h ↦ by simpa using hneg h, hneg⟩ <|
    (and_congr isFutureInextendible_comp_neg_iff isPastInextendible_comp_neg_iff).trans and_comm

/-! ### Basic properties -/

/-- **Inextendible timelike curves are inextendible causal curves.** -/
theorem IsInextendibleTimelikeCurve.isInextendibleCausalCurve
    (h : τ.IsInextendibleTimelikeCurve γ s) : τ.IsInextendibleCausalCurve γ s :=
  ⟨h.ordConnected, h.isFutureTimelikeCurveOn.isFutureCausalCurveOn, h.isFutureInextendible,
    h.isPastInextendible⟩

/-- Being an inextendible timelike curve on an interval only depends on the values of the curve
there. -/
theorem IsInextendibleTimelikeCurve.congr (h : τ.IsInextendibleTimelikeCurve γ s)
    (he : EqOn δ γ s) : τ.IsInextendibleTimelikeCurve δ s :=
  ⟨h.ordConnected, h.isFutureTimelikeCurveOn.congr h.ordConnected he,
    he.isFutureInextendible_iff.2 h.isFutureInextendible,
    he.isPastInextendible_iff.2 h.isPastInextendible⟩

/-- Being an inextendible causal curve on an interval only depends on the values of the curve
there. -/
theorem IsInextendibleCausalCurve.congr (h : τ.IsInextendibleCausalCurve γ s) (he : EqOn δ γ s) :
    τ.IsInextendibleCausalCurve δ s :=
  ⟨h.ordConnected, h.isFutureCausalCurveOn.congr h.ordConnected he,
    he.isFutureInextendible_iff.2 h.isFutureInextendible,
    he.isPastInextendible_iff.2 h.isPastInextendible⟩

/-- The parameter interval of an inextendible timelike curve is nonempty. -/
theorem IsInextendibleTimelikeCurve.nonempty (h : τ.IsInextendibleTimelikeCurve γ s) :
    s.Nonempty :=
  h.isFutureInextendible.nonempty

/-- The parameter interval of an inextendible causal curve is nonempty. -/
theorem IsInextendibleCausalCurve.nonempty (h : τ.IsInextendibleCausalCurve γ s) : s.Nonempty :=
  h.isFutureInextendible.nonempty

/-- The parameter interval of an inextendible timelike curve is open. -/
theorem IsInextendibleTimelikeCurve.isOpen (h : τ.IsInextendibleTimelikeCurve γ s) : IsOpen s :=
  h.isFutureInextendible.isOpen h.isPastInextendible h.ordConnected

/-- The parameter interval of an inextendible causal curve is open. -/
theorem IsInextendibleCausalCurve.isOpen (h : τ.IsInextendibleCausalCurve γ s) : IsOpen s :=
  h.isFutureInextendible.isOpen h.isPastInextendible h.ordConnected

/-- **Bounded parameter intervals.** On `(a, b)` a curve is inextendible timelike iff `a < b`, it is
future-directed timelike on every closed subinterval, and it has no limit at `a` or `b` from within
the interval. -/
theorem isInextendibleTimelikeCurve_Ioo_iff :
    τ.IsInextendibleTimelikeCurve γ (Ioo a b) ↔
      a < b ∧ (∀ c d, a < c → d < b → c < d → τ.IsFutureTimelikeCurve γ c d) ∧
        (¬∃ p, Tendsto γ (𝓝[>] a) (𝓝 p)) ∧ ¬∃ p, Tendsto γ (𝓝[<] b) (𝓝 p) := by
  rw [isInextendibleTimelikeCurve_iff_and, inextendible_Ioo_iff, isFutureTimelikeCurveOn_iff,
    forall_mem_Ioo_iff]
  exact and_left_comm

/-- **Bounded parameter intervals.** On `(a, b)` a curve is inextendible causal iff `a < b`, it is
future-directed causal on every closed subinterval, and it has no limit at `a` or `b` from within
the interval. -/
theorem isInextendibleCausalCurve_Ioo_iff :
    τ.IsInextendibleCausalCurve γ (Ioo a b) ↔
      a < b ∧ (∀ c d, a < c → d < b → c < d → τ.IsFutureCausalCurve γ c d) ∧
        (¬∃ p, Tendsto γ (𝓝[>] a) (𝓝 p)) ∧ ¬∃ p, Tendsto γ (𝓝[<] b) (𝓝 p) := by
  rw [isInextendibleCausalCurve_iff_and, inextendible_Ioo_iff, isFutureCausalCurveOn_iff,
    forall_mem_Ioo_iff]
  exact and_left_comm

/-- **Inextendible timelike curves are invariant under changes of parameter** that are piecewise
`C¹` with positive one-sided derivatives on every closed subinterval. -/
theorem isInextendibleTimelikeCurve_comp_iff
    (hφ : ∀ c ∈ t, ∀ d ∈ t, c < d → IsPiecewiseC1Reparam φ c d) :
    τ.IsInextendibleTimelikeCurve (γ ∘ φ) t ↔ τ.IsInextendibleTimelikeCurve γ (φ '' t) := by
  rw [isInextendibleTimelikeCurve_iff_and, isInextendibleTimelikeCurve_iff_and,
    isFutureTimelikeCurveOn_comp_iff hφ,
    inextendible_comp_iff (strictMonoOn_of_forall_isPiecewiseC1Reparam hφ)
      fun c hc d hd hcd ↦ (hφ c hc d hd hcd).bijOn]

/-- **Inextendible causal curves are invariant under changes of parameter** that are increasing and
bi-Lipschitz on every closed subinterval. -/
theorem isInextendibleCausalCurve_comp_iff
    (hφ : ∀ c ∈ t, ∀ d ∈ t, c < d → IsIncreasingBiLipschitzOn φ c d) :
    τ.IsInextendibleCausalCurve (γ ∘ φ) t ↔ τ.IsInextendibleCausalCurve γ (φ '' t) := by
  rw [isInextendibleCausalCurve_iff_and, isInextendibleCausalCurve_iff_and,
    isFutureCausalCurveOn_comp_iff hφ,
    inextendible_comp_iff (strictMonoOn_of_forall_isIncreasingBiLipschitzOn hφ)
      fun c hc d hd hcd ↦ (hφ c hc d hd hcd).bijOn]

/-- **Reversal** exchanges the inextendible timelike curves of `τ` and `-τ`. -/
theorem isInextendibleTimelikeCurve_neg_comp_neg_iff :
    (-τ).IsInextendibleTimelikeCurve (fun x ↦ γ (-x)) (-s) ↔ τ.IsInextendibleTimelikeCurve γ s := by
  rw [isInextendibleTimelikeCurve_iff_and, isInextendibleTimelikeCurve_iff_and,
    isFutureTimelikeCurveOn_neg_comp_neg_iff, inextendible_comp_neg_iff]

/-- **Reversal** exchanges the inextendible causal curves of `τ` and `-τ`. -/
theorem isInextendibleCausalCurve_neg_comp_neg_iff :
    (-τ).IsInextendibleCausalCurve (fun x ↦ γ (-x)) (-s) ↔ τ.IsInextendibleCausalCurve γ s := by
  rw [isInextendibleCausalCurve_iff_and, isInextendibleCausalCurve_iff_and,
    isFutureCausalCurveOn_neg_comp_neg_iff, inextendible_comp_neg_iff]

/-- **Reduction to a bounded interval.** Every inextendible timelike curve becomes one on `(-1, 1)`
after a smooth change of parameter with positive derivative. -/
theorem IsInextendibleTimelikeCurve.exists_comp_Ioo (h : τ.IsInextendibleTimelikeCurve γ s) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Ioo (-1) 1) ∧ φ '' Ioo (-1) 1 = s ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, 0 < deriv φ x) ∧
        τ.IsInextendibleTimelikeCurve (γ ∘ φ) (Ioo (-1) 1) := by
  obtain ⟨φ, hφ, rfl, hpos, hr⟩ :=
    exists_contDiffOn_isPiecewiseC1Reparam_Ioo h.ordConnected h.isOpen h.nonempty
  exact ⟨φ, hφ, rfl, hpos, (isInextendibleTimelikeCurve_comp_iff hr).2 h⟩

/-- **Reduction to a bounded interval.** Every inextendible causal curve becomes one on `(-1, 1)`
after a smooth change of parameter with positive derivative. -/
theorem IsInextendibleCausalCurve.exists_comp_Ioo (h : τ.IsInextendibleCausalCurve γ s) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Ioo (-1) 1) ∧ φ '' Ioo (-1) 1 = s ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, 0 < deriv φ x) ∧
        τ.IsInextendibleCausalCurve (γ ∘ φ) (Ioo (-1) 1) := by
  obtain ⟨φ, hφ, rfl, hpos, hr⟩ :=
    exists_contDiffOn_isPiecewiseC1Reparam_Ioo h.ordConnected h.isOpen h.nonempty
  exact ⟨φ, hφ, rfl, hpos, (isInextendibleCausalCurve_comp_iff (fun c hc d hd hcd ↦
    (hr c hc d hd hcd).isIncreasingBiLipschitzOn)).2 h⟩

end TauCeti.Manifold.LorentzianMetric.TimeOrientation
