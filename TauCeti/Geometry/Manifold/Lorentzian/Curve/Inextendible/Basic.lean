/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Curve.Endpoint
public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Lipschitz.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Curve.Piecewise
import TauCeti.Geometry.Manifold.Curve.IntervalReparametrization

/-!
# Inextendible timelike and causal curves

Let `τ` be a time orientation of a Lorentzian metric. A curve `γ` is future-directed timelike, or
causal, *on a parameter interval* `s`, open, closed or half-open, bounded or not, if it is so on
every closed interval `[c, d]` with `c < d` in `s`. On `s = [a, b]` with `a < b` this is the notion
for closed intervals.

Such a curve is *inextendible* if it has neither a future nor a past endpoint in the manifold, in
the sense of `TauCeti.IsFutureInextendible` and `TauCeti.IsPastInextendible`. Its parameter interval
is then a nonempty open interval. Half-open curves inextendible at one end are described by
`IsFutureTimelikeCurveOn` or `IsFutureCausalCurveOn` together with inextendibility at that end.

Inextendible curves are invariant under changes of parameter that are, on closed subintervals,
piecewise `C¹` with positive one-sided derivatives in the timelike case and bi-Lipschitz in the
causal case. Every inextendible curve is related to one on `(-1, 1)` by a smooth such change of
parameter, so definitions and statements about all inextendible curves, for example of Cauchy
hypersurfaces, may use bounded parameter intervals only.

## Main definitions

In the namespace `TauCeti.Manifold.LorentzianMetric.TimeOrientation`:

* `IsFutureTimelikeCurveOn` and `IsFutureCausalCurveOn`: curves on an arbitrary interval.
* `IsInextendibleTimelikeCurve` and `IsInextendibleCausalCurve`.

## Main results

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

/-! ### Curves on arbitrary intervals -/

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
  have hmono : StrictMonoOn φ t := fun c hc d hd hcd ↦
    (hφ c hc d hd hcd).strictMonoOn (left_mem_Icc.2 hcd.le) (right_mem_Icc.2 hcd.le) hcd
  simp only [isFutureTimelikeCurveOn_iff, forall_mem_image]
  refine forall₂_congr fun c hc ↦ forall₂_congr fun d hd ↦ ?_
  rw [hmono.lt_iff_lt hc hd]
  exact forall_congr' fun hcd ↦ isFutureTimelikeCurve_comp_iff (hφ c hc d hd hcd)

/-- **Change of parameter** of a future-directed causal curve on an interval, by a function that is
a bi-Lipschitz change of parameter on every closed subinterval. -/
theorem isFutureCausalCurveOn_comp_iff
    (hφ : ∀ c ∈ t, ∀ d ∈ t, c < d → IsIncreasingBiLipschitzOn φ c d) :
    τ.IsFutureCausalCurveOn (γ ∘ φ) t ↔ τ.IsFutureCausalCurveOn γ (φ '' t) := by
  have hmono : StrictMonoOn φ t := fun c hc d hd hcd ↦
    (hφ c hc d hd hcd).strictMonoOn (left_mem_Icc.2 hcd.le) (right_mem_Icc.2 hcd.le) hcd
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

/-! ### Inextendible curves -/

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
  refine ⟨fun h ↦ ?_, fun ⟨hab, h, hp, hf⟩ ↦ ⟨ordConnected_Ioo,
    fun c hc d hd hcd ↦ h c d hc.1 hd.2 hcd, (isFutureInextendible_Ioo_iff hab).2 hf,
    (isPastInextendible_Ioo_iff hab).2 hp⟩⟩
  have hab : a < b := nonempty_Ioo.1 h.nonempty
  exact ⟨hab, fun c d hac hdb hcd ↦
    h.isFutureTimelikeCurveOn c ⟨hac, hcd.trans hdb⟩ d ⟨hac.trans hcd, hdb⟩ hcd,
    (isPastInextendible_Ioo_iff hab).1 h.isPastInextendible,
    (isFutureInextendible_Ioo_iff hab).1 h.isFutureInextendible⟩

/-- **Bounded parameter intervals.** On `(a, b)` a curve is inextendible causal iff `a < b`, it is
future-directed causal on every closed subinterval, and it has no limit at `a` or `b` from within
the interval. -/
theorem isInextendibleCausalCurve_Ioo_iff :
    τ.IsInextendibleCausalCurve γ (Ioo a b) ↔
      a < b ∧ (∀ c d, a < c → d < b → c < d → τ.IsFutureCausalCurve γ c d) ∧
        (¬∃ p, Tendsto γ (𝓝[>] a) (𝓝 p)) ∧ ¬∃ p, Tendsto γ (𝓝[<] b) (𝓝 p) := by
  refine ⟨fun h ↦ ?_, fun ⟨hab, h, hp, hf⟩ ↦ ⟨ordConnected_Ioo,
    fun c hc d hd hcd ↦ h c d hc.1 hd.2 hcd, (isFutureInextendible_Ioo_iff hab).2 hf,
    (isPastInextendible_Ioo_iff hab).2 hp⟩⟩
  have hab : a < b := nonempty_Ioo.1 h.nonempty
  exact ⟨hab, fun c d hac hdb hcd ↦
    h.isFutureCausalCurveOn c ⟨hac, hcd.trans hdb⟩ d ⟨hac.trans hcd, hdb⟩ hcd,
    (isPastInextendible_Ioo_iff hab).1 h.isPastInextendible,
    (isFutureInextendible_Ioo_iff hab).1 h.isFutureInextendible⟩

/-- **Inextendible timelike curves are invariant under changes of parameter** that are piecewise
`C¹` with positive one-sided derivatives on every closed subinterval. -/
theorem isInextendibleTimelikeCurve_comp_iff
    (hφ : ∀ c ∈ t, ∀ d ∈ t, c < d → IsPiecewiseC1Reparam φ c d) (ht : t.OrdConnected) :
    τ.IsInextendibleTimelikeCurve (γ ∘ φ) t ↔ τ.IsInextendibleTimelikeCurve γ (φ '' t) := by
  have hmono : StrictMonoOn φ t := fun c hc d hd hcd ↦
    (hφ c hc d hd hcd).strictMonoOn (left_mem_Icc.2 hcd.le) (right_mem_Icc.2 hcd.le) hcd
  have himage := ordConnected_image_of_forall_surjOn_Icc hmono
    (fun c hc d hd hcd ↦ (hφ c hc d hd hcd).bijOn.surjOn) ht
  exact ⟨fun ⟨_, h, hf, hp⟩ ↦ ⟨himage, (isFutureTimelikeCurveOn_comp_iff hφ).1 h,
      hmono.isFutureInextendible_comp_iff.1 hf, hmono.isPastInextendible_comp_iff.1 hp⟩,
    fun ⟨_, h, hf, hp⟩ ↦ ⟨ht, (isFutureTimelikeCurveOn_comp_iff hφ).2 h,
      hmono.isFutureInextendible_comp_iff.2 hf, hmono.isPastInextendible_comp_iff.2 hp⟩⟩

/-- **Inextendible causal curves are invariant under changes of parameter** that are increasing and
bi-Lipschitz on every closed subinterval. -/
theorem isInextendibleCausalCurve_comp_iff
    (hφ : ∀ c ∈ t, ∀ d ∈ t, c < d → IsIncreasingBiLipschitzOn φ c d) (ht : t.OrdConnected) :
    τ.IsInextendibleCausalCurve (γ ∘ φ) t ↔ τ.IsInextendibleCausalCurve γ (φ '' t) := by
  have hmono : StrictMonoOn φ t := fun c hc d hd hcd ↦
    (hφ c hc d hd hcd).strictMonoOn (left_mem_Icc.2 hcd.le) (right_mem_Icc.2 hcd.le) hcd
  have himage := ordConnected_image_of_forall_surjOn_Icc hmono
    (fun c hc d hd hcd ↦ (hφ c hc d hd hcd).bijOn.surjOn) ht
  exact ⟨fun ⟨_, h, hf, hp⟩ ↦ ⟨himage, (isFutureCausalCurveOn_comp_iff hφ).1 h,
      hmono.isFutureInextendible_comp_iff.1 hf, hmono.isPastInextendible_comp_iff.1 hp⟩,
    fun ⟨_, h, hf, hp⟩ ↦ ⟨ht, (isFutureCausalCurveOn_comp_iff hφ).2 h,
      hmono.isFutureInextendible_comp_iff.2 hf, hmono.isPastInextendible_comp_iff.2 hp⟩⟩

/-- **Reversal** exchanges the inextendible timelike curves of `τ` and `-τ`. -/
theorem isInextendibleTimelikeCurve_neg_comp_neg_iff :
    (-τ).IsInextendibleTimelikeCurve (fun x ↦ γ (-x)) (-s) ↔ τ.IsInextendibleTimelikeCurve γ s := by
  have key : ∀ {τ : g.TimeOrientation} {γ : ℝ → M} {s : Set ℝ},
      τ.IsInextendibleTimelikeCurve γ s →
        (-τ).IsInextendibleTimelikeCurve (fun x ↦ γ (-x)) (-s) := fun h ↦
    ⟨h.ordConnected.preimage_anti fun _ _ ↦ neg_le_neg,
      isFutureTimelikeCurveOn_neg_comp_neg_iff.2 h.isFutureTimelikeCurveOn,
      isFutureInextendible_comp_neg_iff.2 h.isPastInextendible,
      isPastInextendible_comp_neg_iff.2 h.isFutureInextendible⟩
  exact ⟨fun h ↦ by simpa using key h, key⟩

/-- **Reversal** exchanges the inextendible causal curves of `τ` and `-τ`. -/
theorem isInextendibleCausalCurve_neg_comp_neg_iff :
    (-τ).IsInextendibleCausalCurve (fun x ↦ γ (-x)) (-s) ↔ τ.IsInextendibleCausalCurve γ s := by
  have key : ∀ {τ : g.TimeOrientation} {γ : ℝ → M} {s : Set ℝ},
      τ.IsInextendibleCausalCurve γ s →
        (-τ).IsInextendibleCausalCurve (fun x ↦ γ (-x)) (-s) := fun h ↦
    ⟨h.ordConnected.preimage_anti fun _ _ ↦ neg_le_neg,
      isFutureCausalCurveOn_neg_comp_neg_iff.2 h.isFutureCausalCurveOn,
      isFutureInextendible_comp_neg_iff.2 h.isPastInextendible,
      isPastInextendible_comp_neg_iff.2 h.isFutureInextendible⟩
  exact ⟨fun h ↦ by simpa using key h, key⟩

/-- **Reduction to a bounded interval.** Every inextendible timelike curve becomes one on `(-1, 1)`
after a smooth change of parameter with positive derivative. -/
theorem IsInextendibleTimelikeCurve.exists_comp_Ioo (h : τ.IsInextendibleTimelikeCurve γ s) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Ioo (-1) 1) ∧ φ '' Ioo (-1) 1 = s ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, 0 < deriv φ x) ∧
        τ.IsInextendibleTimelikeCurve (γ ∘ φ) (Ioo (-1) 1) := by
  obtain ⟨φ, hφ, rfl, hpos, hr⟩ :=
    exists_contDiffOn_isPiecewiseC1Reparam_Ioo h.ordConnected h.isOpen h.nonempty
  exact ⟨φ, hφ, rfl, hpos, (isInextendibleTimelikeCurve_comp_iff hr ordConnected_Ioo).2 h⟩

/-- **Reduction to a bounded interval.** Every inextendible causal curve becomes one on `(-1, 1)`
after a smooth change of parameter with positive derivative. -/
theorem IsInextendibleCausalCurve.exists_comp_Ioo (h : τ.IsInextendibleCausalCurve γ s) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Ioo (-1) 1) ∧ φ '' Ioo (-1) 1 = s ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, 0 < deriv φ x) ∧
        τ.IsInextendibleCausalCurve (γ ∘ φ) (Ioo (-1) 1) := by
  obtain ⟨φ, hφ, rfl, hpos, hr⟩ :=
    exists_contDiffOn_isPiecewiseC1Reparam_Ioo h.ordConnected h.isOpen h.nonempty
  exact ⟨φ, hφ, rfl, hpos, (isInextendibleCausalCurve_comp_iff (fun c hc d hd hcd ↦
    (hr c hc d hd hcd).isIncreasingBiLipschitzOn) ordConnected_Ioo).2 h⟩

end TauCeti.Manifold.LorentzianMetric.TimeOrientation
