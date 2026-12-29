/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MongeAmpere.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.MongeAmpere.Convergence
import TauCeti.Analysis.Convex.MongeAmpere.Section
import TauCeti.Analysis.Convex.Quasiconvex
import TauCeti.Analysis.Convex.Separation
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Convex.Topology
import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The Monge–Ampère subsolution envelope

For a reference measure `μ`, a data measure `ν` and boundary data `g`, the supremum of the
convex subsolutions with boundary values at most `g` is the Perron candidate for the Monge–Ampère
Dirichlet problem `MA_u = ν` in `Ω`, `u = g` on `frontier Ω`. Let `Ω` be a bounded open convex set
in positive dimension and let `g` be bounded above on the frontier. The measure `μ` is arbitrary
in the first three items below, finite on compact sets in the fourth, and a Haar measure in the
last.

* The maximum principle for convex functions (`QuasiconvexOn.le_of_forall_frontier_le`) bounds
  every subsolution by an upper bound of `g`. The envelope is therefore finite and convex on the
  closure, and continuous in the open domain. If the class is empty, the real supremum convention
  gives the zero function, for which the same conclusions hold.
* The maximum of two subsolutions is a subsolution
  (`TauCeti.sup_mem_dirichletSubsolutions`), so the class is directed.
* Suppose that `g` is continuous on the frontier and that at each frontier point the values of the
  subsolutions come arbitrarily close to `g`. Then the envelope is continuous on the closure and
  equals `g` on the frontier (`TauCeti.continuousOn_closure_dirichletSubsolutionEnvelope`,
  `TauCeti.eqOn_frontier_dirichletSubsolutionEnvelope`). The subsolutions give
  lower semicontinuity at the frontier, which suffices for a convex function with continuous
  frontier values (`ConvexOn.continuousOn_of_continuousOn_frontier`).
* If `ν` is inner regular, the class is nonempty and the envelope is continuous on the closure,
  then the envelope is itself a subsolution
  (`TauCeti.dirichletSubsolutionEnvelope_mem_dirichletSubsolutions`): by compactness it is a
  uniform limit of subsolutions, and the bound `ν ≤ MA` passes to the limit on compact sets.
* On a compact strictly convex set, the envelope for zero measure extends arbitrary continuous
  boundary data. The extension theorem holds in any finite-dimensional real normed space
  (`TauCeti.exists_convexOn_continuousOn_eqOn_frontier`).
* A solution of the Dirichlet problem, if there is one, is the envelope
  (`TauCeti.eqOn_closure_dirichletSubsolutionEnvelope_of_mongeAmpereMeasure_eq`). Existence is
  proved in `TauCeti.Analysis.Convex.MongeAmpere.Dirichlet.Existence`.

Quadratic subsolutions exist when
`ν ≤ μ.restrict Ω` and `g` is bounded below on the frontier, in any dimension.

## Formalization provenance

The zero-boundary envelope construction is adapted from the
[KLS formalization](https://github.com/human-ai-mathematics/kls-lean/blob/e60bc39b18ef691263c66e2dba8d64726f18060d/formalization/FunctionalInequalities/Analysis/Convex/Dirichlet/Envelope.lean).
The maximal-subsolution properties (`sup_mem_dirichletSubsolutions` and
`dirichletSubsolutionEnvelope_mem_dirichletSubsolutions`) adapt G. Chazareix's SexionDasso
formalization at revision `6b54877` (`RP3/Regularity/DirichletAtomicMaximal.lean`).

## References

* D. Hartenstine, *The Dirichlet problem for the Monge–Ampère equation in convex (but not strictly
  convex) domains*, Electron. J. Differential Equations 2006 (2006), no. 138, Theorem 2.1 and its
  proof (convex extension of continuous boundary data on strictly convex domains).
* C. E. Gutiérrez, *The Monge–Ampère Equation*, Progress in Nonlinear Differential Equations and
  their Applications 44, Birkhäuser, 2001, Theorem 1.6.2 (convex extension of continuous boundary
  data).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ ν : Measure E) (g : E → ℝ)

/-- Convex potentials continuous on the closed domain, with boundary values at most `g` and
Aleksandrov measure at least the data measure `ν`. -/
def dirichletSubsolutions (Ω : Set E) [DecidablePred (· ∈ Ω)] : Set (E → ℝ) :=
  {w | ConvexOn ℝ (closure Ω) w ∧ ContinuousOn w (closure Ω) ∧
    (∀ z ∈ frontier Ω, w z ≤ g z) ∧
    ν ≤ mongeAmpereMeasure μ (fun x => if x ∈ Ω then (w x : EReal) else ⊤)}

/-- The pointwise supremum of the subsolution class for datum `ν` and boundary values `g`.
It is the zero function if the class is empty, by the real supremum convention. -/
def dirichletSubsolutionEnvelope (Ω : Set E) [DecidablePred (· ∈ Ω)] : E → ℝ :=
  fun x => sSup ((fun w => w x) '' dirichletSubsolutions μ ν g Ω)

variable {Ω : Set E} [DecidablePred (· ∈ Ω)]

/-- Characterize subsolutions by convexity, continuity, boundary values and measure. -/
@[simp] theorem mem_dirichletSubsolutions {w : E → ℝ} :
    w ∈ dirichletSubsolutions μ ν g Ω ↔
      ConvexOn ℝ (closure Ω) w ∧ ContinuousOn w (closure Ω) ∧
        (∀ z ∈ frontier Ω, w z ≤ g z) ∧
        ν ≤ mongeAmpereMeasure μ (fun x => if x ∈ Ω then (w x : EReal) else ⊤) :=
  Iff.rfl

/-- Evaluate the subsolution envelope as a pointwise supremum. -/
theorem dirichletSubsolutionEnvelope_apply (x : E) :
    dirichletSubsolutionEnvelope μ ν g Ω x =
      sSup ((fun w => w x) '' dirichletSubsolutions μ ν g Ω) := by
  rw [dirichletSubsolutionEnvelope]

/-- The envelope of an empty subsolution class is the zero function, by the real supremum
convention. -/
theorem dirichletSubsolutionEnvelope_of_eq_empty (h : dirichletSubsolutions μ ν g Ω = ∅) :
    dirichletSubsolutionEnvelope μ ν g Ω = 0 := by
  funext x
  simp only [dirichletSubsolutionEnvelope_apply, h, image_empty, Real.sSup_empty, Pi.zero_apply]

variable {g}

/-- For a nonempty subsolution class, any common upper bound also bounds its envelope. -/
theorem dirichletSubsolutionEnvelope_le {x : E} {c : ℝ}
    (hne : (dirichletSubsolutions μ ν g Ω).Nonempty)
    (h : ∀ w ∈ dirichletSubsolutions μ ν g Ω, w x ≤ c) :
    dirichletSubsolutionEnvelope μ ν g Ω x ≤ c := by
  rw [dirichletSubsolutionEnvelope_apply]
  apply csSup_le (hne.image _)
  rintro _ ⟨w, hw, rfl⟩
  exact h w hw

/-- If the values of the subsolutions come arbitrarily close to the boundary data at each frontier
point, the envelope takes the boundary data on the frontier. -/
theorem eqOn_frontier_dirichletSubsolutionEnvelope
    (h : ∀ z ∈ frontier Ω, ∀ c < g z, ∃ w ∈ dirichletSubsolutions μ ν g Ω, c < w z) :
    EqOn (dirichletSubsolutionEnvelope μ ν g Ω) g (frontier Ω) := fun z hz => by
  obtain ⟨w₀, hw₀, -⟩ := h z hz _ (sub_one_lt (g z))
  refine le_antisymm (dirichletSubsolutionEnvelope_le μ ν ⟨w₀, hw₀⟩ fun w hw => hw.2.2.1 z hz)
    (le_of_forall_lt fun c hc => ?_)
  obtain ⟨w, hw, hcw⟩ := h z hz c hc
  rw [dirichletSubsolutionEnvelope_apply]
  refine hcw.trans_le (le_csSup ⟨g z, ?_⟩ ⟨w, hw, rfl⟩)
  rintro _ ⟨v, hv, rfl⟩
  exact hv.2.2.1 z hz

/-- The pointwise maximum of two subsolutions is a subsolution. -/
theorem sup_mem_dirichletSubsolutions (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) {v w : E → ℝ}
    (hv : v ∈ dirichletSubsolutions μ ν g Ω) (hw : w ∈ dirichletSubsolutions μ ν g Ω) :
    v ⊔ w ∈ dirichletSubsolutions μ ν g Ω := by
  rw [mem_dirichletSubsolutions] at hv hw ⊢
  have hv' := hv.1.subset subset_closure hΩc
  have hw' := hw.1.subset subset_closure hΩc
  refine ⟨hv.1.sup hw.1, hv.2.1.sup hw.2.1, fun z hz => sup_le (hv.2.2.1 z hz) (hw.2.2.1 z hz),
    Measure.le_iff.2 fun s hs => ?_⟩
  -- The maximum is `w` on the open subset of `Ω` where `v < w`, and `v` on the rest of `Ω`.
  have hB : MeasurableSet (Ω ∩ {x | 0 < w x - v x}) :=
    (((hw.2.1.sub hv.2.1).mono subset_closure).isOpen_inter_preimage hΩ isOpen_Ioi).measurableSet
  rw [← measure_inter_add_sdiff s hB, ← measure_inter_add_sdiff s hB]
  refine add_le_add ((hw.2.2.2 _).trans ?_) ((hv.2.2.2 _).trans ?_)
  · exact mongeAmpereMeasure_ite_le_of_le_of_eqOn μ hΩ (hv'.sup hw')
      (fun x _ => le_sup_right) (hs.inter hB)
      fun x hx => (sup_eq_right.2 (sub_pos.1 hx.1.2.2).le).symm
  · exact mongeAmpereMeasure_ite_le_of_le_of_eqOn μ hΩ (hv'.sup hw')
      (fun x _ => le_sup_left) (hs.diff hB)
      fun x hx => (sup_eq_left.2 (not_lt.1 fun h => hx.1.2 ⟨hx.2, sub_pos.2 h⟩)).symm

/-- An envelope that is continuous on the closure is a uniform limit of subsolutions there. -/
private theorem exists_mem_dirichletSubsolutions_forall_sub_lt (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) (hne : (dirichletSubsolutions μ ν g Ω).Nonempty)
    (hc : ContinuousOn (dirichletSubsolutionEnvelope μ ν g Ω) (closure Ω)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ dirichletSubsolutions μ ν g Ω, ∀ x ∈ closure Ω,
      dirichletSubsolutionEnvelope μ ν g Ω x - ε < w x := by
  refine hb.isCompact_closure.induction_on (p := fun s => ∃ w ∈ dirichletSubsolutions μ ν g Ω,
    ∀ x ∈ s, dirichletSubsolutionEnvelope μ ν g Ω x - ε < w x) ?_ ?_ ?_ fun x hx => ?_
  · exact hne.imp fun w hw => ⟨hw, by simp⟩
  · rintro s t hst ⟨w, hw, h⟩
    exact ⟨w, hw, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨v, hv, hs⟩ ⟨w, hw, ht⟩
    refine ⟨v ⊔ w, sup_mem_dirichletSubsolutions μ ν hΩ hΩc hv hw, fun x hx => ?_⟩
    exact hx.elim (fun h => (hs x h).trans_le le_sup_left) fun h => (ht x h).trans_le le_sup_right
  · have hlt : dirichletSubsolutionEnvelope μ ν g Ω x - ε <
        sSup ((fun w => w x) '' dirichletSubsolutions μ ν g Ω) := by
      rw [← dirichletSubsolutionEnvelope_apply]
      exact sub_lt_self _ hε
    obtain ⟨_, ⟨w, hw, rfl⟩, hwx⟩ := exists_lt_of_lt_csSup (hne.image _) hlt
    exact ⟨_, ((hc x hx).sub continuousWithinAt_const).eventually_lt (hw.2.1 x hx) hwx, w, hw,
      fun _ h => h⟩

section Nontrivial

variable [Nontrivial E]

/-- An upper bound of the boundary data bounds every subsolution on the closure of a bounded set, by
the maximum principle for convex functions. -/
theorem le_of_mem_dirichletSubsolutions (hb : Bornology.IsBounded Ω) {c : ℝ}
    (hg : ∀ z ∈ frontier Ω, g z ≤ c) {w : E → ℝ} (hw : w ∈ dirichletSubsolutions μ ν g Ω) {x : E}
    (hx : x ∈ closure Ω) : w x ≤ c :=
  hw.1.quasiconvexOn.le_of_forall_frontier_le hb (fun z hz => (hw.2.2.1 z hz).trans (hg z hz)) hx

/-- The values of all subsolutions at a point in the closure are bounded above. -/
theorem bddAbove_image_dirichletSubsolutions (hb : Bornology.IsBounded Ω)
    (hg : BddAbove (g '' frontier Ω)) {x : E} (hx : x ∈ closure Ω) :
    BddAbove ((fun w => w x) '' dirichletSubsolutions μ ν g Ω) := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨c, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact le_of_mem_dirichletSubsolutions μ ν hb (fun z hz => hc (mem_image_of_mem g hz)) hw hx

/-- Every subsolution lies below the envelope on the closure. -/
theorem le_dirichletSubsolutionEnvelope (hb : Bornology.IsBounded Ω)
    (hg : BddAbove (g '' frontier Ω)) {w : E → ℝ}
    (hw : w ∈ dirichletSubsolutions μ ν g Ω) {x : E} (hx : x ∈ closure Ω) :
    w x ≤ dirichletSubsolutionEnvelope μ ν g Ω x := by
  rw [dirichletSubsolutionEnvelope_apply]
  exact le_csSup (bddAbove_image_dirichletSubsolutions μ ν hb hg hx) ⟨w, hw, rfl⟩

/-- At a point of the closure, the envelope of a nonempty class is at most `c` exactly when
every subsolution's value is at most `c`. -/
theorem dirichletSubsolutionEnvelope_le_iff (hb : Bornology.IsBounded Ω)
    (hg : BddAbove (g '' frontier Ω))
    (hne : (dirichletSubsolutions μ ν g Ω).Nonempty) {x : E} (hx : x ∈ closure Ω) {c : ℝ} :
    dirichletSubsolutionEnvelope μ ν g Ω x ≤ c ↔
      ∀ w ∈ dirichletSubsolutions μ ν g Ω, w x ≤ c :=
  ⟨fun h _ hw => (le_dirichletSubsolutionEnvelope μ ν hb hg hw hx).trans h,
    dirichletSubsolutionEnvelope_le μ ν hne⟩

/-- The subsolution envelope of nonpositive boundary data is nonpositive on the closure. -/
theorem dirichletSubsolutionEnvelope_nonpos (hb : Bornology.IsBounded Ω)
    (hg : ∀ z ∈ frontier Ω, g z ≤ 0) {x : E} (hx : x ∈ closure Ω) :
    dirichletSubsolutionEnvelope μ ν g Ω x ≤ 0 := by
  rw [dirichletSubsolutionEnvelope_apply]
  apply Real.sSup_nonpos
  rintro _ ⟨w, hw, rfl⟩
  exact le_of_mem_dirichletSubsolutions μ ν hb hg hw hx

/-- The pointwise subsolution envelope is convex on the closure of the domain. -/
theorem convexOn_dirichletSubsolutionEnvelope (hΩc : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) (hg : BddAbove (g '' frontier Ω)) :
    ConvexOn ℝ (closure Ω) (dirichletSubsolutionEnvelope μ ν g Ω) := by
  classical
  obtain hempty | hne := (dirichletSubsolutions μ ν g Ω).eq_empty_or_nonempty
  · rw [dirichletSubsolutionEnvelope_of_eq_empty μ ν g hempty]
    exact convexOn_const 0 hΩc.closure
  · refine ⟨hΩc.closure, ?_⟩
    intro x hx y hy a b ha hbb hab
    apply dirichletSubsolutionEnvelope_le μ ν hne
    intro w hw
    exact (hw.1.2 hx hy ha hbb hab).trans <|
      add_le_add (smul_le_smul_of_nonneg_left
        (le_dirichletSubsolutionEnvelope μ ν hb hg hw hx) ha)
        (smul_le_smul_of_nonneg_left
          (le_dirichletSubsolutionEnvelope μ ν hb hg hw hy) hbb)

/-- The convex subsolution envelope is continuous in the open domain. -/
theorem continuousOn_dirichletSubsolutionEnvelope (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) (hg : BddAbove (g '' frontier Ω)) :
    ContinuousOn (dirichletSubsolutionEnvelope μ ν g Ω) Ω :=
  ((convexOn_dirichletSubsolutionEnvelope μ ν hΩc hb hg).subset subset_closure
    hΩc).continuousOn hΩ

/-- If the boundary data are continuous on the frontier and the values of the subsolutions come
arbitrarily close to them at each frontier point, the envelope is continuous on the closure. -/
theorem continuousOn_closure_dirichletSubsolutionEnvelope (hΩc : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) (hg : ContinuousOn g (frontier Ω))
    (h : ∀ z ∈ frontier Ω, ∀ c < g z, ∃ w ∈ dirichletSubsolutions μ ν g Ω, c < w z) :
    ContinuousOn (dirichletSubsolutionEnvelope μ ν g Ω) (closure Ω) := by
  have hgb : BddAbove (g '' frontier Ω) := hb.isCompact_frontier.bddAbove_image hg
  have heq := eqOn_frontier_dirichletSubsolutionEnvelope μ ν h
  refine ConvexOn.continuousOn_of_continuousOn_frontier
    (convexOn_dirichletSubsolutionEnvelope μ ν hΩc hb hgb) isClosed_closure
    ((hg.congr heq).mono frontier_closure_subset)
    fun z hz c (hc : c < dirichletSubsolutionEnvelope μ ν g Ω z) => ?_
  have hzf := frontier_closure_subset hz
  rw [heq hzf] at hc
  obtain ⟨w, hw, hcw⟩ := h z hzf c hc
  filter_upwards [(hw.2.1 z (frontier_subset_closure hzf)).eventually_const_lt hcw,
    self_mem_nhdsWithin] with x hx hxΩ
  exact hx.trans_le (le_dirichletSubsolutionEnvelope μ ν hb hgb hw hxΩ)

/-- **The envelope is a subsolution.** Let `μ` be finite on compact sets. If the datum `ν` is
inner regular, for instance finite, the class is nonempty and the envelope is continuous on the
closure, then the envelope belongs to the subsolution class. -/
theorem dirichletSubsolutionEnvelope_mem_dirichletSubsolutions [IsFiniteMeasureOnCompacts μ]
    [ν.InnerRegular] (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : Bornology.IsBounded Ω)
    (hg : BddAbove (g '' frontier Ω))
    (hne : (dirichletSubsolutions μ ν g Ω).Nonempty)
    (hc : ContinuousOn (dirichletSubsolutionEnvelope μ ν g Ω) (closure Ω)) :
    dirichletSubsolutionEnvelope μ ν g Ω ∈ dirichletSubsolutions μ ν g Ω := by
  refine (mem_dirichletSubsolutions _ _ _).2
    ⟨convexOn_dirichletSubsolutionEnvelope μ ν hΩc hb hg, hc,
      fun z hz => dirichletSubsolutionEnvelope_le μ ν hne fun w hw => hw.2.2.1 z hz, ?_⟩
  by_cases hμ : μ ≪ (Measure.addHaar : Measure E)
  swap
  · -- Every Monge–Ampère measure is zero, hence so is `ν`.
    obtain ⟨w, hw⟩ := hne
    simpa only [mongeAmpereMeasure_eq_zero_of_not_absolutelyContinuous μ hμ] using hw.2.2.2
  choose w hw hlt using fun n : ℕ =>
    exists_mem_dirichletSubsolutions_forall_sub_lt μ ν hΩ hΩc hb hne hc
      (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hlim : TendstoUniformlyOn w (dirichletSubsolutionEnvelope μ ν g Ω) atTop Ω := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn x hx
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2
      (le_dirichletSubsolutionEnvelope μ ν hb hg (hw n) (subset_closure hx)))]
    linarith [hlt n x (subset_closure hx)]
  have hνΩ : ν Ωᶜ = 0 := by
    refine le_antisymm (((hw 0).2.2.2 _).trans (le_of_eq ?_)) zero_le
    simpa only [setOf_ite_ne_top, hΩ.interior_eq] using mongeAmpereMeasure_compl_interior μ
      (f := fun x => if x ∈ Ω then (w 0 x : EReal) else ⊤)
  refine Measure.le_of_forall_isCompact_subset hνΩ fun K hKΩ hK => ?_
  calc ν K = limsup (fun _ : ℕ => ν K) atTop := limsup_const _ |>.symm
    _ ≤ _ := limsup_le_limsup (Eventually.of_forall fun n => (hw n).2.2.2 K)
    _ ≤ _ := limsup_mongeAmpereMeasure_le μ hμ hΩ
      (Eventually.of_forall fun n => (hw n).1.subset subset_closure hΩc)
      hlim.tendstoLocallyUniformlyOn hK hKΩ

end Nontrivial

variable [μ.IsAddHaarMeasure]

/-- If the datum is bounded by the reference measure on the domain and `g` is bounded below on the
frontier, a sufficiently far downward translate of the unit quadratic belongs to the subsolution
class, in every dimension. -/
theorem exists_quadratic_mem_dirichletSubsolutions (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) (hg : BddBelow (g '' frontier Ω)) (hν : ν ≤ μ.restrict Ω) :
    ∃ c : ℝ, (fun x : E => (1 / 2 : ℝ) * ‖x‖ ^ 2 + c) ∈ dirichletSubsolutions μ ν g Ω := by
  obtain ⟨R, -, hbound⟩ := hb.closure.exists_pos_norm_le
  obtain ⟨m, hm⟩ := hg
  refine ⟨m - R ^ 2 / 2, (mem_dirichletSubsolutions _ _ _).2
    ⟨convexOn_mul_norm_sq_add hΩc.closure (a := 1) zero_le_one _, ?_, fun z hz => ?_, ?_⟩⟩
  · have hc : Continuous (fun x : E => (1 / 2 : ℝ) * ‖x‖ ^ 2 + (m - R ^ 2 / 2)) := by fun_prop
    exact hc.continuousOn
  · have hzbound := hbound z (frontier_subset_closure hz)
    have hzm := hm (mem_image_of_mem g hz)
    nlinarith [norm_nonneg z]
  · rw [mongeAmpereMeasure_ite_mul_norm_sq_add μ hΩ hΩc (a := 1) zero_le_one,
      one_pow, ENNReal.ofReal_one, one_smul]
    exact hν

/-- The shifted unit quadratic supplies a subsolution for any datum at most `μ.restrict Ω` and
boundary data bounded below, on a bounded open convex set, in every dimension. -/
theorem dirichletSubsolutions_nonempty_of_le_restrict (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hb : Bornology.IsBounded Ω) (hg : BddBelow (g '' frontier Ω)) (hν : ν ≤ μ.restrict Ω) :
    (dirichletSubsolutions μ ν g Ω).Nonempty :=
  (exists_quadratic_mem_dirichletSubsolutions μ ν hΩ hΩc hb hg hν).imp' _ fun _ h => h

variable [Nontrivial E]

/-- **The envelope is the solution.** Let `Ω` be a bounded open set. If `u` is convex on `Ω` and
continuous on the closure, with boundary values `g` and Monge–Ampère measure `ν`, then the envelope
for the data `ν` and `g` equals `u` on the closure: by comparison `u` is the largest subsolution. -/
theorem eqOn_closure_dirichletSubsolutionEnvelope_of_mongeAmpereMeasure_eq (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u : E → ℝ} (hu : ConvexOn ℝ Ω u)
    (huc : ContinuousOn u (closure Ω)) (hug : EqOn u g (frontier Ω))
    (hν : mongeAmpereMeasure μ (fun x => if x ∈ Ω then (u x : EReal) else ⊤) = ν) :
    EqOn (dirichletSubsolutionEnvelope μ ν g Ω) u (closure Ω) := fun x hx => by
  have hgb : BddAbove (g '' frontier Ω) := by
    rw [← hug.image_eq]
    exact (hb.isCompact_closure.bddAbove_image huc).mono (image_mono frontier_subset_closure)
  have hmem : u ∈ dirichletSubsolutions μ ν g Ω := (mem_dirichletSubsolutions _ _ _).2
    ⟨hu.closure_of_continuousOn huc, huc, fun z hz => (hug hz).le, hν.ge⟩
  refine le_antisymm (dirichletSubsolutionEnvelope_le μ ν ⟨u, hmem⟩ fun w hw => ?_)
    (le_dirichletSubsolutionEnvelope μ ν hb hgb hmem hx)
  rw [mem_dirichletSubsolutions] at hw
  have hfr (z : E) (hz : z ∈ frontier Ω) : w z ≤ u z := (hw.2.2.1 z hz).trans (hug hz).ge
  by_cases hxΩ : x ∈ Ω
  · exact le_of_mongeAmpereMeasure_le_of_le_frontier μ hΩ hb hu
      (hw.1.subset subset_closure hu.1) huc hw.2.1 (hν.trans_le hw.2.2.2) hfr hxΩ
  · exact hfr x (hΩ.frontier_eq.symm ▸ ⟨hx, hxΩ⟩)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- The convex extension of boundary data in an inner product space: the envelope of the convex
functions with boundary values at most `g`. -/
private theorem exists_convexOn_continuousOn_eqOn_frontier_of_innerProductSpace {K : Set E}
    (hK : IsCompact K) (hKs : StrictConvex ℝ K) (hg : ContinuousOn g (frontier K)) :
    ∃ G : E → ℝ, ConvexOn ℝ K G ∧ ContinuousOn G K ∧ EqOn G g (frontier K) := by
  classical
  rcases K.subsingleton_or_nontrivial with hKn | hKn
  · rcases K.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨0, convexOn_const _ convex_empty, continuousOn_empty _, by simp⟩
    · exact ⟨fun _ => g a, convexOn_const _ hKs.convex, continuousOn_const,
        fun z hz => congrArg g (hKn ha (hK.isClosed.frontier_subset hz))⟩
  have := nontrivial_of_nontrivial hKn
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hKn
  have hcl : closure (interior K) = K := by
    rw [hKs.convex.closure_interior_eq_closure_of_nonempty_interior
      ⟨_, hKs hx₁ hx₂ hne one_half_pos one_half_pos (add_halves 1)⟩, hK.isClosed.closure_eq]
  have hfr : frontier (interior K) = frontier K := by
    rw [← hKs.convex.interior.frontier_closure, hcl]
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hc := hKs.convex.interior
  have hb := hK.isBounded.subset interior_subset
  rw [← hfr] at hg
  have h (z : E) (hz : z ∈ frontier (interior K)) (c : ℝ) (hcz : c < g z) :
      ∃ w ∈ dirichletSubsolutions Measure.addHaar 0 g (interior K), c < w z := by
    obtain ⟨f, b, hf, hcf⟩ := exists_affine_le_of_strictConvex hK hKs
      (hfr ▸ hg.lowerSemicontinuousOn) (hfr ▸ hz) hcz
    exact ⟨fun y => f y + b, (mem_dirichletSubsolutions _ _ _).2
      ⟨(f.toLinearMap.convexOn hc.closure).add_const b, by fun_prop, hfr ▸ hf,
        Measure.zero_le _⟩, hcf⟩
  refine ⟨dirichletSubsolutionEnvelope Measure.addHaar 0 g (interior K), ?_, ?_,
    hfr ▸ eqOn_frontier_dirichletSubsolutionEnvelope Measure.addHaar 0 h⟩
  · simpa only [hcl] using convexOn_dirichletSubsolutionEnvelope Measure.addHaar 0 hc hb
      (hb.isCompact_frontier.bddAbove_image hg)
  · simpa only [hcl] using
      continuousOn_closure_dirichletSubsolutionEnvelope Measure.addHaar 0 hc hb hg h

/-- **Convex extension of boundary data.** On a compact strictly convex subset of a
finite-dimensional real normed space, every function continuous on the frontier extends to a
function convex and continuous on the whole set (Hartenstine 2006, proof of Theorem 2.1; Gutiérrez,
Theorem 1.6.2). -/
theorem exists_convexOn_continuousOn_eqOn_frontier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} {g : E → ℝ} (hK : IsCompact K)
    (hKs : StrictConvex ℝ K) (hg : ContinuousOn g (frontier K)) :
    ∃ G : E → ℝ, ConvexOn ℝ K G ∧ ContinuousOn G K ∧ EqOn G g (frontier K) := by
  -- Transport the data to a Euclidean space of the same dimension.
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E := toEuclidean.symm
  have hfr : e ⁻¹' frontier K = frontier (e ⁻¹' K) := e.toHomeomorph.preimage_frontier K
  obtain ⟨G, hG, hGc, hGg⟩ := exists_convexOn_continuousOn_eqOn_frontier_of_innerProductSpace
    (K := e ⁻¹' K) (g := g ∘ e) (e.toHomeomorph.isCompact_preimage.2 hK)
    (hKs.linear_preimage e.toLinearMap e.continuous e.injective)
    (hfr ▸ hg.comp e.continuous.continuousOn (mapsTo_preimage e _))
  rw [← hfr] at hGg
  have hmaps {s : Set E} : MapsTo e.symm s (e ⁻¹' s) := fun x hx => by simpa using hx
  refine ⟨G ∘ e.symm, (hG.comp_linearMap e.symm.toLinearMap).subset hmaps hKs.convex,
    hGc.comp e.symm.continuous.continuousOn hmaps, fun x hx => ?_⟩
  simpa using hGg (hmaps hx)

end TauCeti
