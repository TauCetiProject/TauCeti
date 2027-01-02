/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Order.Filter.Extr
import Mathlib.Analysis.LocallyConvex.Basic
import TauCeti.Algebra.Order.Group.EvenFunction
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

The value at `x + a • v`, for `|a| ≤ |b|`, is at most the larger of the values at `x ± b • v`
(`QuasiconvexOn.apply_add_smul_le_max`).

An even quasiconvex function increases along rays from the origin
(`QuasiconvexOn.apply_smul_le_apply_smul`), so it is smallest there
(`QuasiconvexOn.apply_zero_le_apply`).
On a linearly ordered field, an even function that is nondecreasing on `[0, ∞)` is quasiconvex
(`Function.Even.quasiconvexOn_univ`).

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
@[to_dual (dont_translate := 𝕜) min_le_of_mem_segment
/-- A quasiconcave function is bounded below on a segment by the smaller of its values at the
endpoints. -/]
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

/-- An even function on a linearly ordered field that is nondecreasing on `[0, ∞)` is
quasiconvex. -/
theorem Function.Even.quasiconvexOn_univ {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [LinearOrder β] {f : 𝕜 → β} (hf : f.Even)
    (hmono : MonotoneOn f (Set.Ici 0)) : QuasiconvexOn 𝕜 Set.univ f := by
  refine quasiconvexOn_iff_le_max.2 ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [← hf.apply_abs x, ← hf.apply_abs y, ← hmono.map_max (abs_nonneg x) (abs_nonneg y),
    ← hf.apply_abs]
  refine hmono (abs_nonneg _) ((abs_nonneg x).trans (le_max_left _ _)) ?_
  calc |a • x + b • y| ≤ a * |x| + b * |y| := by
        simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
          abs_add_le (a • x) (b • y)
    _ ≤ a * max |x| |y| + b * max |x| |y| := by gcongr <;> simp
    _ = max |x| |y| := by rw [← add_mul, hab, one_mul]

/-- For `|a| ≤ |b|`, the value of a quasiconvex function at `x + a • v` is at most the larger of its
values at `x - b • v` and `x + b • v`. -/
@[to_dual (dont_translate := 𝕜) min_le_apply_add_smul
/-- For `|a| ≤ |b|`, the value of a quasiconcave function at `x + a • v` is at least the smaller of
its values at `x - b • v` and `x + b • v`. -/]
theorem QuasiconvexOn.apply_add_smul_le_max {𝕜 E β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [LinearOrder β] {f : E → β}
    (hf : QuasiconvexOn 𝕜 Set.univ f) {a b : 𝕜} (hab : |a| ≤ |b|) (x v : E) :
    f (x + a • v) ≤ max (f (x + -b • v)) (f (x + b • v)) := by
  refine hf.le_max_of_mem_segment (Set.mem_univ _) (Set.mem_univ _)
    (TauCeti.add_smul_mem_segment (Set.mem_uIcc.2 ?_))
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb] at hab
    exact .inl (abs_le.1 hab)
  · rw [abs_of_nonpos hb, abs_le, neg_neg] at hab
    exact .inr hab

/-- **An even quasiconvex function increases along rays from the origin.** Its value at `a • x` is
at most its value at `b • x` when `|a| ≤ |b|`. -/
@[to_dual (dont_translate := 𝕜)
/-- **An even quasiconcave function decreases along rays from the origin.** Its value at `b • x` is
at most its value at `a • x` when `|a| ≤ |b|`. -/]
theorem QuasiconvexOn.apply_smul_le_apply_smul {𝕜 E β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [LinearOrder β] {f : E → β}
    (hf : QuasiconvexOn 𝕜 Set.univ f) (hfe : f.Even) {a b : 𝕜} (hab : |a| ≤ |b|) (x : E) :
    f (a • x) ≤ f (b • x) := by
  simpa only [zero_add, neg_smul, hfe (b • x), max_self] using
    hf.apply_add_smul_le_max hab 0 x

/-- An even quasiconvex function is smallest at the origin. -/
@[to_dual (dont_translate := 𝕜) apply_le_apply_zero
/-- An even quasiconcave function is largest at the origin. -/]
theorem QuasiconvexOn.apply_zero_le_apply {𝕜 E β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [LinearOrder β] {f : E → β}
    (hf : QuasiconvexOn 𝕜 Set.univ f) (hfe : f.Even) (x : E) : f 0 ≤ f x := by
  simpa using hf.apply_smul_le_apply_smul hfe (a := 0) (b := 1) (by simp) x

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
theorem iSup_smul_neg {E β : Type*} [AddCommGroup E] [Module ℝ E] [SupSet β]
    {ℓ : E → β} (hsymm : ∀ x, ℓ (-x) = ℓ x) (x : E) :
    (⨆ r : Set.Ioo (0 : ℝ) 1, ℓ (r.val • -x)) = ⨆ r : Set.Ioo (0 : ℝ) 1, ℓ (r.val • x) := by
  simp only [smul_neg, hsymm]

/-- Taking the supremum along open radial segments preserves convexity of sublevel sets. -/
theorem convex_sublevel_iSup_smul {E β : Type*} [AddCommGroup E] [Module ℝ E] [CompleteLattice β]
    {ℓ : E → β} (c : β) (hconv : Convex ℝ {x | ℓ x ≤ c}) :
    Convex ℝ {x | (⨆ r : Set.Ioo (0 : ℝ) 1, ℓ (r.val • x)) ≤ c} := by
  simp only [iSup_le_iff, Set.ofPred_forall]
  exact convex_iInter fun r ↦ hconv.smul_preimage r.val

private theorem radial_le {E β : Type*} [AddCommGroup E] [Module ℝ E] [Preorder β]
    {ℓ : E → β} (hsymm : ∀ x, ℓ (-x) = ℓ x) (hconv : ∀ c, Convex ℝ {x | ℓ x ≤ c})
    (x : E) (r : Set.Ioo (0 : ℝ) 1) : ℓ (r.val • x) ≤ ℓ x := by
  have hb := (balanced_iff_neg_mem (hconv (ℓ x))).mpr fun y hy ↦ (hsymm y).trans_le hy
  exact hb.smul_mem
    (by rw [Real.norm_eq_abs, abs_of_pos r.property.1]; exact r.property.2.le : ‖r.val‖ ≤ 1)
    (show x ∈ {y | ℓ y ≤ ℓ x} from le_rfl)

/-- An even function with convex sublevel sets dominates its radial regularization. -/
theorem iSup_smul_le_of_even {E β : Type*} [AddCommGroup E] [Module ℝ E]
    [ConditionallyCompleteLattice β]
    {ℓ : E → β} (hsymm : ∀ x, ℓ (-x) = ℓ x) (hconv : ∀ c, Convex ℝ {x | ℓ x ≤ c}) (x : E) :
    (⨆ r : Set.Ioo (0 : ℝ) 1, ℓ (r.val • x)) ≤ ℓ x := by
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := Set.nonempty_Ioo_subtype zero_lt_one
  exact ciSup_le (radial_le hsymm hconv x)

/-- On a finite-dimensional real normed space, if the sublevel sets of `ℓ` are convex and
symmetric about `0`, then `x ↦ ⨆ r ∈ (0, 1), ℓ (r x)` is lower semicontinuous. -/
theorem lowerSemicontinuous_iSup_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {β : Type*} [ConditionallyCompleteLinearOrder β] {ℓ : E → β}
    (hsymm : ∀ x, ℓ (-x) = ℓ x) (hconv : ∀ c, Convex ℝ {x | ℓ x ≤ c}) :
    LowerSemicontinuous fun x ↦ ⨆ r : Set.Ioo (0 : ℝ) 1, ℓ (r.val • x) := by
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := Set.nonempty_Ioo_subtype zero_lt_one
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c ↦ isClosed_of_closure_subset ?_
  intro x hx
  refine Set.mem_preimage.2 (Set.mem_Iic.2 (ciSup_le fun r ↦ ?_))
  -- Choose `s` with `r < s < 1`; then `s • x` is in the closure of the sublevel set.
  obtain ⟨s, hrs, hs⟩ := exists_between r.property.2
  have hs₀ : 0 < s := r.property.1.trans hrs
  have hsx : s • x ∈ closure {x | ℓ x ≤ c} := by
    refine map_mem_closure (continuous_const_smul s) hx fun y hy ↦ ?_
    have hb : BddAbove (Set.range fun r : Set.Ioo (0 : ℝ) 1 ↦ ℓ (r.val • y)) :=
      ⟨ℓ y, Set.forall_mem_range.2 (radial_le hsymm hconv y)⟩
    exact (le_ciSup hb ⟨s, hs₀, hs⟩).trans hy
  have := (hconv c).smul_mem_of_mem_closure (fun y hy ↦ (hsymm y).trans_le hy) hsx
    (abs_lt.2 ⟨neg_one_lt_zero.trans (div_pos r.property.1 hs₀), (div_lt_one hs₀).2 hrs⟩)
  rwa [smul_smul, div_mul_cancel₀ _ hs₀.ne'] at this

end TauCeti
