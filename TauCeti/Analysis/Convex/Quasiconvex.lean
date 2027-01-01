/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Order.Filter.Extr
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.LocallyConvex.Basic
import TauCeti.Analysis.Convex.Intrinsic.Closure
import TauCeti.Analysis.Convex.Segment.Basic
import TauCeti.Analysis.Normed.Module.DiamFrontier

/-!
# Quasiconvex and quasiconcave functions

A function quasiconvex on `s` is bounded on each segment between two points of `s` by the larger
of its values at the endpoints (`QuasiconvexOn.le_max_of_mem_segment`), and in a linearly ordered
field likewise on each interval `[x, z]` with `x, z ∈ s` (`QuasiconvexOn.le_max_of_mem_Icc`).
These are the quasiconvex counterparts of Mathlib's `ConvexOn.le_max_of_mem_segment` and
`ConvexOn.le_max_of_mem_Icc`.

A function quasiconvex on the closure of a bounded set in a nontrivial real normed space is at most
`c` there as soon as it is at most `c` on the frontier (`QuasiconvexOn.le_of_forall_frontier_le`).
For a convex function, apply this to `ConvexOn.quasiconvexOn`.

On the nonnegative half of a symmetric domain in a linearly ordered field, an even quasiconvex
function is nondecreasing (`QuasiconvexOn.monotoneOn_of_even`) and an even quasiconcave function is
nonincreasing (`QuasiconcaveOn.antitoneOn_of_even`). For the domain `(-w, w)` the latter is stated
on `[0, w)` (`QuasiconcaveOn.antitoneOn_Ico_of_even`).

For a codirected target, quasiconcavity forces the domain to be convex, so it fails on every
finite set with at least two points (`Set.Nontrivial.not_quasiconcaveOn_of_finite`). The feasible
maximizers of a quasiconcave payoff form a convex set (`QuasiconcaveOn.convex_argmaxCorr`).
-/

public section

/-- A quasiconvex function is bounded on a segment by the larger of its values at the
endpoints. -/
theorem QuasiconvexOn.le_max_of_mem_segment {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder β] {s : Set E} {f : E → β} {x y z : E}
    (hf : QuasiconvexOn 𝕜 s f) (hx : x ∈ s) (hz : z ∈ s) (hy : y ∈ segment 𝕜 x z) :
    f y ≤ max (f x) (f z) :=
  ((hf (max (f x) (f z))).segment_subset ⟨hx, le_max_left _ _⟩ ⟨hz, le_max_right _ _⟩ hy).2

/-- A function quasiconvex on a set `s` of a linearly ordered field is bounded on an interval
`[x, z]` with `x, z ∈ s` by the larger of its values at the endpoints. -/
theorem QuasiconvexOn.le_max_of_mem_Icc {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [LinearOrder β] {s : Set 𝕜} {f : 𝕜 → β} {x y z : 𝕜}
    (hf : QuasiconvexOn 𝕜 s f) (hx : x ∈ s) (hz : z ∈ s) (hy : y ∈ Set.Icc x z) :
    f y ≤ max (f x) (f z) :=
  hf.le_max_of_mem_segment hx hz (Icc_subset_segment hy)

/-- An even function quasiconvex on a symmetric subset of a linearly ordered field is nondecreasing
on the nonnegative part of that set. -/
theorem QuasiconvexOn.monotoneOn_of_even {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Preorder β] {s : Set 𝕜} {f : 𝕜 → β} (hf : QuasiconvexOn 𝕜 s f)
    (hs : ∀ x ∈ s, -x ∈ s) (heven : ∀ x ∈ s, f (-x) = f x) : MonotoneOn f (s ∩ Set.Ici 0) :=
  fun _ hx y hy hxy ↦ ((hf (f y)).segment_subset ⟨hs y hy.1, (heven y hy.1).le⟩ ⟨hy.1, le_rfl⟩
    (Icc_subset_segment ⟨(neg_nonpos.2 hy.2).trans hx.2, hxy⟩)).2

/-- An even function quasiconcave on a symmetric subset of a linearly ordered field is nonincreasing
on the nonnegative part of that set. -/
theorem QuasiconcaveOn.antitoneOn_of_even {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Preorder β] {s : Set 𝕜} {f : 𝕜 → β} (hf : QuasiconcaveOn 𝕜 s f)
    (hs : ∀ x ∈ s, -x ∈ s) (heven : ∀ x ∈ s, f (-x) = f x) : AntitoneOn f (s ∩ Set.Ici 0) :=
  QuasiconvexOn.monotoneOn_of_even (β := βᵒᵈ) hf hs heven

/-- An even function quasiconcave on an interval `(-w, w)` of a linearly ordered field is
nonincreasing on `[0, w)`. -/
theorem QuasiconcaveOn.antitoneOn_Ico_of_even {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Preorder β] {w : 𝕜} {f : 𝕜 → β}
    (hf : QuasiconcaveOn 𝕜 (Set.Ioo (-w) w) f) (heven : ∀ x ∈ Set.Ioo (-w) w, f (-x) = f x) :
    AntitoneOn f (Set.Ico 0 w) :=
  (hf.antitoneOn_of_even (fun _ hx ↦ ⟨neg_lt_neg hx.2, neg_lt.1 hx.1⟩) heven).mono fun _ hx ↦
    ⟨⟨(neg_lt_zero.2 (hx.1.trans_lt hx.2)).trans_le hx.1, hx.2⟩, hx.1⟩

/-- **The maximum principle for quasiconvex functions.** On the closure of a bounded subset of a
nontrivial real normed space, a quasiconvex function is at most any bound of its values on the
frontier. No continuity is assumed. -/
theorem QuasiconvexOn.le_of_forall_frontier_le {E β : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] [LE β] {s : Set E} {f : E → β} {c : β}
    (hf : QuasiconvexOn ℝ (closure s) f) (hs : Bornology.IsBounded s)
    (h : ∀ z ∈ frontier s, f z ≤ c) {x : E} (hx : x ∈ closure s) : f x ≤ c := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  -- The line through `x` with direction `v` meets the frontier on both sides of `x`.
  have key (w : E) (hw : w ≠ 0) : ∃ t : ℝ, 0 ≤ t ∧ x + t • w ∈ {y ∈ closure s | f y ≤ c} := by
    obtain ⟨t, ht, hz⟩ := hs.closure.exists_add_smul_mem_frontier hx hw
    have hz' := frontier_closure_subset hz
    exact ⟨t, ht, frontier_subset_closure hz', h _ hz'⟩
  obtain ⟨a, ha, hya⟩ := key v hv
  obtain ⟨b, hb, hyb⟩ := key (-v) (neg_ne_zero.2 hv)
  refine ((hf c).segment_subset hya hyb (mem_segment_iff_sameRay.2 ?_)).2
  simpa using ((SameRay.refl v).nonneg_smul_left ha).nonneg_smul_right hb

/-- The feasible maximizers of a payoff that is quasiconcave on the feasible set form a convex
set. -/
theorem QuasiconcaveOn.convex_argmaxCorr {α 𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [Preorder β] {φ : α → Set E} {f : α → E → β} {x : α}
    (hf : QuasiconcaveOn 𝕜 (φ x) (f x)) : Convex 𝕜 (TauCeti.argmaxCorr φ f x) := by
  rw [TauCeti.argmaxCorr_def]
  intro y hy z hz a b ha hb hab
  -- The combination lies in the superlevel set at the payoff of each feasible point.
  have h (t : E) (ht : t ∈ φ x) := hf _ ⟨hy.1, hy.2 t ht⟩ ⟨hz.1, hz.2 t ht⟩ ha hb hab
  exact ⟨(h y hy.1).1, fun t ht ↦ (h t ht).2⟩

/-- No function into a codirected order is quasiconcave on a finite set with at least two points
of a vector space. -/
theorem Set.Nontrivial.not_quasiconcaveOn_of_finite {𝕜 E β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [LE β] [IsCodirectedOrder β]
    {s : Set E} (hs : s.Nontrivial) (hfin : s.Finite) (f : E → β) : ¬ QuasiconcaveOn 𝕜 s f :=
  fun hf ↦ hf.convex.infinite_of_nontrivial hs hfin

namespace TauCeti

/-- Taking the supremum along open radial segments preserves evenness. -/
theorem iSup_smul_neg {E β : Type*} [AddCommGroup E] [Module ℝ E] [CompleteLattice β]
    {ℓ : E → β} (hsymm : ∀ x, ℓ (-x) = ℓ x) (x : E) :
    (⨆ r : Set.Ioo (0 : ℝ) 1, ℓ (r.val • -x)) = ⨆ r : Set.Ioo (0 : ℝ) 1, ℓ (r.val • x) := by
  simp only [smul_neg, hsymm]

/-- Taking the supremum along open radial segments preserves convexity of sublevel sets. -/
theorem convex_sublevel_iSup_smul {E β : Type*} [AddCommGroup E] [Module ℝ E] [CompleteLattice β]
    {ℓ : E → β} (hconv : ∀ c, Convex ℝ {x | ℓ x ≤ c}) (c : β) :
    Convex ℝ {x | (⨆ r : Set.Ioo (0 : ℝ) 1, ℓ (r.val • x)) ≤ c} := by
  simp only [iSup_le_iff, Set.ofPred_forall]
  exact convex_iInter fun r ↦ (hconv c).smul_preimage r.val

/-- An even function with convex sublevel sets dominates its radial regularization. -/
theorem iSup_smul_le_of_even {E β : Type*} [AddCommGroup E] [Module ℝ E] [CompleteLattice β]
    {ℓ : E → β} (hsymm : ∀ x, ℓ (-x) = ℓ x) (hconv : ∀ c, Convex ℝ {x | ℓ x ≤ c}) (x : E) :
    (⨆ r : Set.Ioo (0 : ℝ) 1, ℓ (r.val • x)) ≤ ℓ x := by
  have hb := (balanced_iff_neg_mem (hconv (ℓ x))).mpr fun y hy ↦ (hsymm y).trans_le hy
  exact iSup_le fun r ↦ hb.smul_mem
    (by rw [Real.norm_eq_abs, abs_of_pos r.property.1]; exact r.property.2.le : ‖r.val‖ ≤ 1)
    (show x ∈ {y | ℓ y ≤ ℓ x} from le_rfl)

/-- For a function `ℓ` with convex sublevel sets symmetric about `0`, the function
`x ↦ ⨆ r ∈ (0, 1), ℓ (r x)` is lower semicontinuous. -/
theorem lowerSemicontinuous_iSup_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {β : Type*} [CompleteLinearOrder β] {ℓ : E → β}
    (hsymm : ∀ x, ℓ (-x) = ℓ x) (hconv : ∀ c, Convex ℝ {x | ℓ x ≤ c}) :
    LowerSemicontinuous fun x ↦ ⨆ r : Set.Ioo (0 : ℝ) 1, ℓ (r.val • x) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c ↦ isClosed_of_closure_subset ?_
  intro x hx
  refine Set.mem_preimage.2 (Set.mem_Iic.2 (iSup_le fun r ↦ ?_))
  -- Choose `s` with `r < s < 1`; then `s • x` is in the closure of the sublevel set.
  obtain ⟨s, hrs, hs⟩ := exists_between r.property.2
  have hs₀ : 0 < s := r.property.1.trans hrs
  have hsx : s • x ∈ closure {x | ℓ x ≤ c} := by
    refine map_mem_closure (continuous_const_smul s) hx fun y hy ↦ ?_
    exact (le_iSup (fun r : Set.Ioo (0 : ℝ) 1 ↦ ℓ (r.val • y)) ⟨s, hs₀, hs⟩).trans hy
  have := (hconv c).smul_mem_of_mem_closure (fun y hy ↦ (hsymm y).trans_le hy) hsx
    (abs_lt.2 ⟨neg_one_lt_zero.trans (div_pos r.property.1 hs₀), (div_lt_one hs₀).2 hrs⟩)
  rwa [smul_smul, div_mul_cancel₀ _ hs₀.ne'] at this

end TauCeti
