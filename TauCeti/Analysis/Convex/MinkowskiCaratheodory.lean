/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Convex.Extreme
public import TauCeti.Analysis.Convex.Recession.Basic
-- Proof-only: Carathéodory's theorem, nontrivial support, closed salient cones, rays to the
-- relative frontier, and the dimension drop for convex subsets of the relative frontier.
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Cone.Salient
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Separation

/-!
# Minkowski's theorem and the Minkowski–Carathéodory theorem

A closed convex set in a finite-dimensional real normed space that contains no line is the convex
hull of its extreme points and extreme rays (`Convex.convexHull_extremePoints_union_extremeRays`),
and it is the Minkowski sum of the convex hull of its extreme points and its recession cone
(`Convex.convexHull_extremePoints_add_recessionCone`). In particular a nonempty closed convex set
has an extreme point exactly when it contains no line (`Convex.extremePoints_nonempty_iff`).

A compact set contains no line and no half-line, so a compact convex set `K` is the convex hull of
its extreme points (`IsCompact.convexHull_extremePoints`). In finite dimension this removes the
closure from the Krein–Milman theorem (`closure_convexHull_extremePoints`). Every point of `K` is a
convex combination of at most `dim K + 1` extreme points, where `dim K` is the dimension of the
vector span of `K` (`IsCompact.exists_finset_subset_extremePoints_card_le_mem_convexHull`).

## Main results

* `Convex.exists_add_smul_mem_intrinsicFrontier`: from an intrinsic interior point of a closed
  convex set, a half-line within its affine span whose direction is not a recession direction
  meets the intrinsic frontier.
* `Convex.exists_isExposed_mem_finrank_vectorSpan_lt`: a point of a convex set outside its
  intrinsic interior lies in an exposed face of strictly smaller dimension.
* `Convex.convexHull_extremePoints_union_extremeRays`: a closed convex set without lines in finite
  dimension is the convex hull of its extreme points and extreme rays.
* `Convex.convexHull_extremePoints_add_recessionCone`: such a set is the sum of the convex hull of
  its extreme points and its recession cone.
* `Convex.extremePoints_nonempty_iff`: a nonempty closed convex set in finite dimension has an
  extreme point if and only if it contains no line.
* `IsCompact.convexHull_extremePoints`: a compact convex set in finite dimension is the convex hull
  of its extreme points.
* `IsCompact.exists_finset_subset_extremePoints_card_le_mem_convexHull`: each of its points is in
  the convex hull of at most `dim K + 1` extreme points.

## References

* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Encyclopedia of Mathematics and its
  Applications 44, Cambridge University Press, 1993, Theorem 1.4.3.
* B. Simon, *Convexity: An Analytic Viewpoint*, Cambridge Tracts in Mathematics 187, 2011,
  Theorem 8.11.
* J.-B. Hiriart-Urruty and C. Lemaréchal, *Convex Analysis and Minimization Algorithms I*,
  Springer, 1993, Chapter III, Theorem 2.3.4.
* J. M. Borwein and A. S. Lewis, *Convex Analysis and Nonlinear Optimization*, second edition,
  Springer, 2006, Theorem 4.1.8.
-/

public section

open Set Module
open scoped Pointwise

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] {K : Set E} {x w : E}

/-- Let `x` be an intrinsic interior point of a closed convex set `K`, and let `w` be a vector of
the vector span of `K` that is not a recession direction of `K`. Then the open half-line from `x` in
the direction `w` meets the intrinsic frontier of `K`. -/
theorem Convex.exists_add_smul_mem_intrinsicFrontier (hK : Convex ℝ K) (hKc : IsClosed K)
    (hx : x ∈ intrinsicInterior ℝ K) (hw : w ∈ vectorSpan ℝ K) (hwr : w ∉ recessionCone ℝ K) :
    ∃ t : ℝ, 0 < t ∧ x + t • w ∈ intrinsicFrontier ℝ K := by
  have hxK : x ∈ K := intrinsicInterior_subset hx
  -- the half-line from `x` leaves `K` at some parameter `r`
  obtain ⟨r, hr, hrK⟩ : ∃ r : ℝ, 0 ≤ r ∧ x + r • w ∉ K := by
    by_contra! h
    rw [← SetLike.mem_coe, hK.recessionCone_eq_asymptoticCone hKc ⟨x, hxK⟩] at hwr
    exact hwr (TauCeti.mem_asymptoticCone_of_forall_add_smul_mem h)
  -- start from a point `x + ε • -w` of `K` a little behind `x`
  have hw' : -w ∈ (affineSpan ℝ K).direction := by
    rw [direction_affineSpan]
    exact neg_mem hw
  obtain ⟨ε, hεK, hε⟩ := (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx hw')
    |>.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  replace hε : 0 < ε := hε
  have hline (t : ℝ) : AffineMap.lineMap (x + ε • -w) x t = x + ((t - 1) * ε) • w := by
    rw [AffineMap.lineMap_apply_module']
    module
  have hb : BddAbove {t : ℝ | AffineMap.lineMap (x + ε • -w) x t ∈ K} := by
    refine ⟨1 + r / ε, fun t ht ↦ ?_⟩
    rw [mem_ofPred_eq, hline] at ht
    by_contra! hlt
    have hrt : r < (t - 1) * ε := (div_lt_iff₀ hε).1 (by linarith)
    have hpos : 0 < (t - 1) * ε := hr.trans_lt hrt
    have := hK.add_smul_mem hxK ht ⟨div_nonneg hr hpos.le, (div_le_one hpos).2 hrt.le⟩
    rw [smul_smul, div_mul_cancel₀ _ hpos.ne'] at this
    exact hrK this
  obtain ⟨T, hT, hTf⟩ := hKc.exists_lineMap_mem_intrinsicFrontier hεK hxK hb
  rw [hline] at hTf
  refine ⟨(T - 1) * ε, mul_pos (sub_pos.2 (hT.lt_of_ne' ?_)) hε, hTf⟩
  rintro rfl
  rw [← hKc.sdiff_intrinsicInterior] at hTf
  exact hTf.2 (by simpa using hx)

/-- Let `x` be an intrinsic interior point of a closed convex set `K` that contains no line, and
suppose that `w` or `-w` is a recession direction of `K` for every `w` in the vector span of `K`.
Then `K` is `{x}` or a closed half-line. -/
private theorem Convex.eq_singleton_or_mem_extremeRays (hK : Convex ℝ K) (hKc : IsClosed K)
    (hline : ∀ x v : E, (∀ t : ℝ, x + t • v ∈ K) → v = 0) (hx : x ∈ intrinsicInterior ℝ K)
    (h : ∀ w ∈ vectorSpan ℝ K, w ∈ recessionCone ℝ K ∨ -w ∈ recessionCone ℝ K) :
    K = {x} ∨ K ∈ K.extremeRays ℝ := by
  have hxK : x ∈ K := intrinsicInterior_subset hx
  have hsal := (hK.salient_recessionCone_iff hKc ⟨x, hxK⟩).2 hline
  -- the vector span is spanned by one vector `v`
  have hrank : Module.rank ℝ (vectorSpan ℝ K) ≤ 1 := by
    refine PointedCone.rank_le_one_of_forall_mem_or_neg_mem
      (C := (recessionCone ℝ K).comap (vectorSpan ℝ K).subtype)
      ((isClosed_recessionCone hKc).preimage continuous_subtypeVal)
      (fun w hw hw0 hnw ↦ hsal w hw (by simpa using hw0) hnw) fun w ↦ h w w.property
  obtain ⟨v, hvK, hspan⟩ := (rank_submodule_le_one_iff _).1 hrank
  have hsub (y : E) (hy : y ∈ K) (z : E) (hz : z ∈ K) : ∃ s : ℝ, s • v = y - z :=
    Submodule.mem_span_singleton.1 (hspan (vsub_mem_vectorSpan ℝ hy hz))
  clear hspan
  rcases eq_or_ne v 0 with rfl | hv
  · refine .inl (Subset.antisymm (fun y hy ↦ ?_) (singleton_subset_iff.2 hxK))
    obtain ⟨s, hs⟩ := hsub y hy x hxK
    exact sub_eq_zero.1 (by simpa using hs.symm)
  right
  -- replacing `v` by `-v`, we may assume that `v` is a recession direction
  wlog hvr : v ∈ recessionCone ℝ K generalizing v
  · refine this (-v) (neg_mem hvK) (fun y hy z hz ↦ ?_) (neg_ne_zero.2 hv)
      ((h v hvK).resolve_left hvr)
    obtain ⟨s, hs⟩ := hsub y hy z hz
    exact ⟨-s, by simpa using hs⟩
  -- the half-line from `x` in the direction `-v` leaves `K` at `a`
  obtain ⟨t, ht, ha⟩ := hK.exists_add_smul_mem_intrinsicFrontier hKc hx (neg_mem hvK)
    (hsal v hvr hv)
  rw [← hKc.sdiff_intrinsicInterior] at ha
  refine mem_extremeRays.2 ⟨.refl ℝ K, x + t • -v, v, hv, Subset.antisymm (fun y hy ↦ ?_) ?_⟩
  · obtain ⟨s, hs⟩ := hsub y hy _ ha.1
    refine ⟨s, le_of_not_gt fun hs0 ↦ ha.2 ?_, by simp [hs]⟩
    -- a point of `K` beyond `a` would put `a` in the intrinsic interior
    refine hK.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
      (subset_intrinsicClosure hy) (mem_openSegment_iff_div.2 ⟨-s, t, neg_pos.2 hs0, ht, ?_⟩)
    have hne : -s + t ≠ 0 := by linarith
    rw [eq_add_of_sub_eq hs.symm]
    match_scalars <;> field_simp
    ring
  · rintro _ ⟨s, hs, rfl⟩
    exact mem_recessionCone.1 hvr _ ha.1 s hs

end TopologicalVectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A point `x` of a convex set `C` in a finite-dimensional real normed space which is not in the
intrinsic interior of `C` lies in an exposed face `F` of `C` whose vector span has strictly
smaller dimension than that of `C`. -/
theorem Convex.exists_isExposed_mem_finrank_vectorSpan_lt {C : Set V} (hC : Convex ℝ C) {x : V}
    (hx : x ∈ C) (hxi : x ∉ intrinsicInterior ℝ C) :
    ∃ F, IsExposed ℝ C F ∧ x ∈ F ∧ finrank ℝ (vectorSpan ℝ F) < finrank ℝ (vectorSpan ℝ C) := by
  obtain ⟨l, hle, c, hc, hlt⟩ :=
    hC.exists_strongDual_forall_le_and_exists_lt_of_notMem_intrinsicInterior ⟨x, hx⟩ hxi
  have hF : IsExposed ℝ C (l.toExposed C) := ContinuousLinearMap.toExposed.isExposed
  have hxF : x ∈ l.toExposed C := ⟨hx, hle⟩
  -- the exposed face misses `c`, so it lies in the intrinsic frontier of `C`
  have hne : l.toExposed C ≠ C := fun h => hlt.not_ge ((h.symm ▸ hc : c ∈ l.toExposed C).2 x hx)
  refine ⟨_, hF, hxF, TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior (hF.convex hC)
    ⟨x, hxF⟩ hF.subset ?_⟩
  exact Disjoint.mono_left (intrinsicInterior_subset.trans (hF.subset_intrinsicFrontier hne))
    (by rw [← intrinsicClosure_sdiff_intrinsicInterior]; exact disjoint_sdiff_left)

/-- **Minkowski's theorem for closed convex sets** (Schneider, Theorem 1.4.3). A closed convex set
in a finite-dimensional real normed space that contains no line is the convex hull of its extreme
points and extreme rays. -/
theorem Convex.convexHull_extremePoints_union_extremeRays {K : Set V} (hK : Convex ℝ K)
    (hKc : IsClosed K) (hline : ∀ x v : V, (∀ t : ℝ, x + t • v ∈ K) → v = 0) :
    convexHull ℝ (K.extremePoints ℝ ∪ ⋃₀ K.extremeRays ℝ) = K := by
  refine (convexHull_min (union_subset extremePoints_subset sUnion_extremeRays_subset)
    hK).antisymm ?_
  induction hn : finrank ℝ (vectorSpan ℝ K) using Nat.strong_induction_on generalizing K with
  | _ n ih =>
  -- a point outside the intrinsic interior lies in an exposed face of smaller dimension
  have hfront (x : V) (hx : x ∈ intrinsicFrontier ℝ K) :
      x ∈ convexHull ℝ (K.extremePoints ℝ ∪ ⋃₀ K.extremeRays ℝ) := by
    rw [← hKc.sdiff_intrinsicInterior] at hx
    obtain ⟨F, hF, hxF, hlt⟩ := hK.exists_isExposed_mem_finrank_vectorSpan_lt hx.1 hx.2
    refine convexHull_mono (union_subset_union hF.isExtreme.extremePoints_subset_extremePoints
      (sUnion_subset_sUnion hF.isExtreme.extremeRays_subset_extremeRays)) ?_
    exact ih _ (hn ▸ hlt) (hF.convex hK) (hF.isClosed hKc)
      (fun y v h ↦ hline y v fun t ↦ hF.subset (h t)) rfl hxF
  intro x hx
  by_cases hxi : x ∈ intrinsicInterior ℝ K
  swap
  · refine hfront x ?_
    rw [← hKc.sdiff_intrinsicInterior]
    exact ⟨hx, hxi⟩
  by_cases h : ∀ w ∈ vectorSpan ℝ K, w ∈ recessionCone ℝ K ∨ -w ∈ recessionCone ℝ K
  · rcases hK.eq_singleton_or_mem_extremeRays hKc hline hxi h with h | h
    · exact subset_convexHull ℝ _ (.inl (by simp [h]))
    · exact subset_convexHull ℝ _ (.inr ⟨K, h, hx⟩)
  -- otherwise some line through `x` leaves `K` in both directions
  push Not at h
  obtain ⟨w, hw, hwr, hnwr⟩ := h
  obtain ⟨s, hs, hsf⟩ := hK.exists_add_smul_mem_intrinsicFrontier hKc hxi hw hwr
  obtain ⟨t, ht, htf⟩ := hK.exists_add_smul_mem_intrinsicFrontier hKc hxi (neg_mem hw) hnwr
  refine (convex_convexHull ℝ _).openSegment_subset (hfront _ hsf) (hfront _ htf)
    (mem_openSegment_iff_div.2 ⟨t, s, ht, hs, ?_⟩)
  have hne : t + s ≠ 0 := by positivity
  match_scalars <;> field_simp
  ring

/-- A closed convex set in a finite-dimensional real normed space that contains no line is the
Minkowski sum of the convex hull of its extreme points and its recession cone. -/
theorem Convex.convexHull_extremePoints_add_recessionCone {K : Set V} (hK : Convex ℝ K)
    (hKc : IsClosed K) (hline : ∀ x v : V, (∀ t : ℝ, x + t • v ∈ K) → v = 0) :
    convexHull ℝ (K.extremePoints ℝ) + (recessionCone ℝ K : Set V) = K := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, v, hv, rfl⟩
    simpa using mem_recessionCone.1 hv x (convexHull_min extremePoints_subset hK hx) 1 zero_le_one
  · nth_rw 1 [← hK.convexHull_extremePoints_union_extremeRays hKc hline]
    refine convexHull_min (union_subset (fun x hx ↦ ?_) (sUnion_subset fun R hR ↦ ?_))
      ((convex_convexHull ℝ _).add (recessionCone ℝ K).convex)
    · exact ⟨x, subset_convexHull ℝ _ hx, 0, zero_mem _, add_zero x⟩
    · obtain ⟨p, hp, v, -, rfl⟩ := exists_mem_extremePoints_of_mem_extremeRays hR
      have hv : v ∈ (recessionCone ℝ K : Set V) := by
        rw [hK.recessionCone_eq_asymptoticCone hKc ⟨p, hp.1⟩]
        exact TauCeti.mem_asymptoticCone_of_forall_add_smul_mem
          fun t ht ↦ sUnion_extremeRays_subset ⟨_, hR, mem_image_of_mem _ ht⟩
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨p, subset_convexHull ℝ _ hp, t • v, PointedCone.smul_mem _ ht hv, rfl⟩

/-- A nonempty closed convex set in a finite-dimensional real normed space has an extreme point if
and only if it contains no line. -/
theorem Convex.extremePoints_nonempty_iff {K : Set V} (hK : Convex ℝ K) (hKc : IsClosed K)
    (hne : K.Nonempty) :
    (K.extremePoints ℝ).Nonempty ↔ ∀ x v : V, (∀ t : ℝ, x + t • v ∈ K) → v = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    rw [← hK.salient_recessionCone_iff hKc hne]
    intro v hv hv0 hnv
    -- `p` is the midpoint of `p + v` and `p - v`
    have h (w : V) (hw : w ∈ recessionCone ℝ K) : p + w ∈ K := by
      simpa using mem_recessionCone.1 hw p hp.1 1 zero_le_one
    refine hv0 (add_eq_left.1 (hp.2 (h v hv) (h (-v) hnv)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩))
  · intro hline
    rw [← hK.convexHull_extremePoints_add_recessionCone hKc hline] at hne
    exact convexHull_nonempty_iff.1 hne.of_add_left

/-- **Minkowski's theorem** (Simon, Theorem 8.11; Hiriart-Urruty–Lemaréchal I, Chapter III,
Theorem 2.3.4; Borwein–Lewis, Theorem 4.1.8). A compact convex set in a finite-dimensional real
normed space is the convex hull of its extreme points; no closure is needed, unlike in the
Krein–Milman theorem `closure_convexHull_extremePoints`. -/
theorem IsCompact.convexHull_extremePoints {K : Set V} (hK : IsCompact K) (hKc : Convex ℝ K) :
    convexHull ℝ (K.extremePoints ℝ) = K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hrec := hK.isBounded.recessionCone_eq_bot hne
  have hline := (hKc.salient_recessionCone_iff hK.isClosed hne).1 (by
    rw [hrec]
    exact fun v hv hv0 ↦ (hv0 hv).elim)
  simpa [hrec] using hKc.convexHull_extremePoints_add_recessionCone hK.isClosed hline

/-- **The Minkowski–Carathéodory theorem** (Simon, Theorem 8.11; Hiriart-Urruty–Lemaréchal I,
Chapter III, Theorem 2.3.4). Every point of a compact convex set `K` in a finite-dimensional real
normed space is in the convex hull of at most `dim K + 1` extreme points of `K`, where `dim K` is
the dimension of the vector span of `K`. -/
theorem IsCompact.exists_finset_subset_extremePoints_card_le_mem_convexHull {K : Set V}
    (hK : IsCompact K) (hKc : Convex ℝ K) {x : V} (hx : x ∈ K) :
    ∃ t : Finset V, (t : Set V) ⊆ K.extremePoints ℝ ∧
      t.card ≤ finrank ℝ (vectorSpan ℝ K) + 1 ∧ x ∈ convexHull ℝ (t : Set V) := by
  rw [← hK.convexHull_extremePoints hKc, convexHull_eq_union] at hx
  simp only [mem_iUnion] at hx
  obtain ⟨t, hts, hti, hxt⟩ := hx
  refine ⟨t, hts, ?_, hxt⟩
  have := hti.card_le_finrank_succ
  rw [Fintype.card_coe, Subtype.range_coe_subtype, Finset.setOfPred_mem] at this
  exact this.trans (Nat.add_le_add_right (Submodule.finrank_mono
    (vectorSpan_mono ℝ (hts.trans extremePoints_subset))) 1)
