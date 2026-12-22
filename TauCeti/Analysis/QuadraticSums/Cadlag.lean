/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Group.InfiniteSum
import TauCeti.Topology.EMetricSpace.BoundedVariation.Jumps
import TauCeti.Topology.Order.Cadlag.Jumps

/-!
# Sums over the cells of a grid along a càdlàg path

Let `f` be a càdlàg path and let `r x y` be a function of two points which is small compared to
a nonnegative weight `w x y` when `x` and `y` are close. This file proves that the sums
`∑ i, r (f (u i)) (f (u (i + 1)))` over finer and finer grids `a = u 0 ≤ ⋯ ≤ u N = b` converge to
the sum `∑' s, r (f s⁻) (f s)` over the jumps of `f` in `(a, b]`, provided that the sums of `w`
over the grids stay bounded. Two weights matter for change-of-variables formulas:

* `w x y = dist x y ^ 2`, for the remainder of a second-order Taylor expansion along a path with
  bounded quadratic sums (`IsCadlag.tendsto_sum_of_isLittleO`);
* the increments of a path `g` of bounded variation, which gives the convergence of
  `∑ i, B (f (u (i + 1)) - f (u i)) (g (u (i + 1)) - g (u i))` to the sum of the `B (Δf s) (Δg s)`,
  the covariation of `f` and `g` (`IsCadlag.tendsto_sum_apply_sub_of_boundedVariationOn`).

## Conventions

The time set is any conditionally complete linear order with a bottom element. It may have gaps, as
`ℕ` does, so the left value of `f` at `s` has to be the value at the predecessor of `s` when there
is one. Both cases are covered by the limit of `f` along `atTop` on `Iio s`. The
statements take a function `f'` with `Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))` on `(a, b]`;
it exists by `IsCadlag.exists_tendsto_coe_Iio_atTop`.

The grids `u k` are monotone on `{0, …, N k}` and may have repeated points. They become fine in the
sense that every `[c, d)` with `a ≤ c < d ≤ b` eventually contains a grid point. This holds for
grids with vanishing mesh (`TauCeti.eventually_exists_mem_Ico_of_dist_le`), and for the finite sets
which exhaust a countable dense set containing the points isolated from the right.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §27.1.

## Provenance

The little-o statements follow those of the brownian-motion project
(<https://github.com/RemyDegenne/brownian-motion>, Apache 2.0, © 2026 Rémy Degenne), file
`BrownianMotion/Ito/Pathwise.lean`. The general weight, the general grids and the proofs are
different.
-/

public section

open Filter Function Set
open scoped Topology

variable {κ X : Type*} [ConditionallyCompleteLinearOrderBot X]

section Cells

variable {N : ℕ} {u : ℕ → X} {a b s t : X}

/-- The index `i` of the cell `(u i, u (i + 1)]` of the grid `u 0 ≤ ⋯ ≤ u N` which contains `s`. -/
private noncomputable def cellIndex (u : ℕ → X) (N : ℕ) (s : X) : ℕ :=
  Nat.findGreatest (u · < s) N

private theorem cellIndex_spec (hs : s ∈ Ioc (u 0) (u N)) :
    cellIndex u N s < N ∧ u (cellIndex u N s) < s ∧ s ≤ u (cellIndex u N s + 1) := by
  have hlt : u (cellIndex u N s) < s := Nat.findGreatest_spec (P := (u · < s)) N.zero_le hs.1
  have hN : cellIndex u N s < N :=
    (Nat.findGreatest_le N).lt_of_ne fun h ↦ (hlt.trans_le hs.2).ne (congrArg u h)
  exact ⟨hN, hlt, not_lt.1 (Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hN)⟩

private theorem eq_cellIndex (hu : MonotoneOn u (Iic N)) {i : ℕ} (hi : i < N)
    (hs : s ∈ Ioc (u i) (u (i + 1))) : i = cellIndex u N s := by
  refine (Nat.le_findGreatest hi.le hs.1).eq_of_not_lt fun h ↦ ?_
  have hlt : u (cellIndex u N s) < s := Nat.findGreatest_spec (P := (u · < s)) hi.le hs.1
  exact (hs.2.trans (hu (mem_Iic.2 hi) (mem_Iic.2 (Nat.findGreatest_le N)) h)).not_gt hlt

/-- Two times separated by a grid point lie in different cells. -/
private theorem cellIndex_ne (hu : MonotoneOn u (Iic N)) (hs : s ∈ Ioc (u 0) (u N)) {i : ℕ}
    (hi : i ≤ N) (hsi : u i ∈ Ico s t) : cellIndex u N s ≠ cellIndex u N t := by
  obtain ⟨hN, hlt, -⟩ := cellIndex_spec hs
  have h1 : cellIndex u N s < i := not_le.1 fun h ↦
    (hsi.1.trans (hu (mem_Iic.2 hi) (mem_Iic.2 hN.le) h)).not_gt hlt
  exact (h1.trans_le (Nat.le_findGreatest hi hsi.2)).ne

/-- Finitely many times eventually lie in different cells. -/
private theorem eventually_injOn_cellIndex {l : Filter κ} {N : κ → ℕ} {u : κ → ℕ → X}
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (F : Finset (Ioc a b)) :
    ∀ᶠ k in l, InjOn (fun s : Ioc a b ↦ cellIndex (u k) (N k) s) F := by
  have h (s t : Ioc a b) (hst : s < t) :
      ∀ᶠ k in l, cellIndex (u k) (N k) s ≠ cellIndex (u k) (N k) t := by
    filter_upwards [hfine s t s.property.1.le hst t.property.2] with k ⟨i, hi, hik⟩
    exact cellIndex_ne (hu k) (by rw [h0, hN]; exact s.property) hi hik
  have hall : ∀ᶠ k in l, ∀ s ∈ F, ∀ t ∈ F, s < t →
      cellIndex (u k) (N k) s ≠ cellIndex (u k) (N k) t :=
    (Finset.eventually_all F).2 fun s _ ↦ (Finset.eventually_all F).2 fun t _ ↦
      eventually_imp_distrib_left.2 (h s t)
  filter_upwards [hall] with k hk s hs t ht hst
  by_contra hne
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ hk s hs t ht h hst) fun h ↦ hk t ht s hs h hst.symm

/-- The cells which contain no time of `F` contribute little to a sum over a grid. -/
private theorem norm_sum_sub_sum_cellIndex_le {E G : Type*} [SeminormedAddCommGroup G]
    {f : X → E} {r : E → E → G} {w : E → E → ℝ} (hu : MonotoneOn u (Iic N))
    (h0 : u 0 = a) (hN : u N = b) {F : Finset (Ioc a b)} {η : ℝ}
    (hinj : InjOn (fun s : Ioc a b ↦ cellIndex u N s) F) (hw0 : ∀ x y, 0 ≤ w x y) (hη : 0 ≤ η)
    (hr : ∀ i < N, (∀ s ∈ F, (s : X) ∉ Ioc (u i) (u (i + 1))) →
      ‖r (f (u i)) (f (u (i + 1)))‖ ≤ η * w (f (u i)) (f (u (i + 1)))) :
    ‖∑ i ∈ Finset.range N, r (f (u i)) (f (u (i + 1))) -
        ∑ s ∈ F, r (f (u (cellIndex u N s))) (f (u (cellIndex u N s + 1)))‖ ≤
      η * ∑ i ∈ Finset.range N, w (f (u i)) (f (u (i + 1))) := by
  have hspec (s : Ioc a b) :=
    cellIndex_spec (u := u) (N := N) (s := s) (by rw [h0, hN]; exact s.property)
  have hsub : F.image (fun s : Ioc a b ↦ cellIndex u N s) ⊆ Finset.range N :=
    Finset.image_subset_iff.2 fun s _ ↦ Finset.mem_range.2 (hspec s).1
  rw [← Finset.sum_image (f := fun i ↦ r (f (u i)) (f (u (i + 1)))) hinj,
    ← Finset.sum_sdiff_eq_sub hsub, Finset.mul_sum]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i hi ↦ ?_).trans <|
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ ↦ mul_nonneg hη (hw0 _ _)
  obtain ⟨hiN, hi⟩ := Finset.mem_sdiff.1 hi
  refine hr i (Finset.mem_range.1 hiN) fun s hs hsi ↦ hi (Finset.mem_image.2 ⟨s, hs, ?_⟩)
  exact (eq_cellIndex hu (Finset.mem_range.1 hiN) hsi).symm

/-- The left values and the values of a function on `(a, b]` are in the closure of its image of
`[a, b]`. -/
private theorem leftValue_mem_closure {E : Type*} [TopologicalSpace E] {f f' : X → E}
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) (s : Ioc a b) :
    f' s ∈ closure (f '' Icc a b) ∧ f s ∈ closure (f '' Icc a b) := by
  have : Nonempty (Iio (s : X)) := ⟨⟨a, s.property.1⟩⟩
  refine ⟨mem_closure_of_tendsto (hf' s s.property) ?_,
    subset_closure (mem_image_of_mem f (Ioc_subset_Icc_self s.property))⟩
  filter_upwards [eventually_ge_atTop (⟨a, s.property.1⟩ : Iio (s : X))] with x hx
  exact mem_image_of_mem f ⟨hx, (le_of_lt x.property).trans s.property.2⟩

end Cells

/-- Grids of `[a, b]` whose mesh tends to `0`, for a distance defining the order topology, become
fine: every interval `[c, d)` with `a ≤ c < d ≤ b` eventually contains a grid point. -/
theorem TauCeti.eventually_exists_mem_Ico_of_dist_le {X : Type*}
    [ConditionallyCompleteLinearOrderBot X] [PseudoMetricSpace X] [OrderTopology X] {l : Filter κ}
    {N : κ → ℕ} {u : κ → ℕ → X} {a b : X} {δ : κ → ℝ}
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hmesh : ∀ k, ∀ i < N k, dist (u k i) (u k (i + 1)) ≤ δ k) (hδ : Tendsto δ l (𝓝 0))
    {c d : X} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d := by
  -- A cell jumping over `[c, d)` has length at least the distance `m` from `[a, c]` to `[d, b]`.
  obtain ⟨p, ⟨hp1, hp2⟩, hp⟩ := ((isCompact_Icc (a := a) (b := c)).prod
    (isCompact_Icc (a := d) (b := b))).exists_isMinOn
      ⟨(a, b), left_mem_Icc.2 hac, right_mem_Icc.2 hdb⟩ continuous_dist.continuousOn
  have hm : 0 < dist p.1 p.2 := dist_nonneg.lt_of_ne fun h ↦
    ((hp1.2.trans_lt hcd).trans_le hp2.1).ne (Metric.inseparable_iff.2 h.symm).eq
  filter_upwards [hδ.eventually (gt_mem_nhds hm)] with k hk
  by_contra! hno
  obtain ⟨hj, hlt, hle⟩ :=
    cellIndex_spec (u := u k) (N := N k) (s := d) (by rw [h0, hN]; exact ⟨hac.trans_lt hcd, hdb⟩)
  set j := cellIndex (u k) (N k) d
  have hjc : u k j ≤ c := le_of_not_ge fun h ↦ hno j hj.le ⟨h, hlt⟩
  refine (hk.trans_le ?_).not_ge (hmesh k j hj)
  refine hp (a := (u k j, u k (j + 1))) ⟨⟨?_, hjc⟩, hle, ?_⟩
  · exact h0 k ▸ hu k (mem_Iic.2 (N k).zero_le) (mem_Iic.2 hj.le) j.zero_le
  · exact hN k ▸ hu k (mem_Iic.2 hj) (mem_Iic.2 le_rfl) hj

variable [TopologicalSpace X] [OrderTopology X] {l : Filter κ} {N : κ → ℕ} {u : κ → ℕ → X}
  {a b : X}

section Limits

variable {E : Type*} [TopologicalSpace E] {f : X → E} {y : E} {s : X}

omit [TopologicalSpace X] [OrderTopology X] in
/-- The values of `f` at the left ends of the cells containing `s` converge to the left value. -/
private theorem tendsto_cellIndex (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (hs : s ∈ Ioc a b) (hy : Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 y)) :
    Tendsto (fun k ↦ f (u k (cellIndex (u k) (N k) s))) l (𝓝 y) := by
  refine fun U hU ↦ mem_map.2 ?_
  have : Nonempty (Iio s) := ⟨⟨a, hs.1⟩⟩
  obtain ⟨c, hc⟩ := mem_atTop_sets.1 (hy hU)
  filter_upwards [hfine (max a c) s (le_max_left _ _) (max_lt hs.1 c.property) hs.2]
    with k ⟨i, hi, hic⟩
  obtain ⟨hlt, hlts, -⟩ := cellIndex_spec (u := u k) (N := N k) (by rwa [h0, hN])
  exact hc ⟨_, hlts⟩ (((le_max_right _ _).trans hic.1).trans
    (hu k (mem_Iic.2 hi) (mem_Iic.2 hlt.le) (Nat.le_findGreatest hi hic.2)))

/-- The values of `f` at the right ends of the cells containing `s` converge to `f s`. -/
private theorem tendsto_cellIndex_add_one (hu : ∀ k, MonotoneOn (u k) (Iic (N k)))
    (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (hs : s ∈ Ioc a b) (hf : IsRightContinuous f) :
    Tendsto (fun k ↦ f (u k (cellIndex (u k) (N k) s + 1))) l (𝓝 (f s)) := by
  have hspec (k : κ) := cellIndex_spec (u := u k) (N := N k) (s := s) (by rwa [h0, hN])
  obtain rfl | hsb := hs.2.eq_or_lt
  · refine tendsto_const_nhds.congr fun k ↦ congrArg f ((hspec k).2.2.antisymm ?_)
    exact (hu k (mem_Iic.2 (hspec k).1) (mem_Iic.2 le_rfl) (hspec k).1).trans_eq (hN k)
  refine fun U hU ↦ mem_map.2 ?_
  obtain ⟨d, hd, hdU⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hsb).1
    (continuousWithinAt_Ioi_iff_Ici.1 (hf s) hU)
  filter_upwards [hfine s (min d b) hs.1.le (lt_min hd hsb) (min_le_right _ _)]
    with k ⟨i, hi, hid⟩
  refine hdU ⟨(hspec k).2.2, lt_of_le_of_lt ?_ (hid.2.trans_le (min_le_left _ _))⟩
  refine hu k (mem_Iic.2 (hspec k).1) (mem_Iic.2 hi) (Nat.succ_le_of_lt ?_)
  exact not_le.1 fun h ↦ (hid.1.trans
    (hu k (mem_Iic.2 hi) (mem_Iic.2 (hspec k).1.le) h)).not_gt (hspec k).2.1

end Limits

namespace IsCadlag

section General

variable {E G : Type*} [PseudoMetricSpace E] [SeminormedAddCommGroup G] {f f' : X → E}
  {r : E → E → G} {w : E → E → ℝ}

/-- If the sums of a nonnegative continuous weight `w` over the cells of finer and finer grids stay
bounded along a càdlàg path, then the values of `w` at the jumps of the path are summable. -/
theorem summable_of_isBoundedUnder [l.NeBot] (hf : IsCadlag f)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (hw : Continuous (uncurry w)) (hw0 : ∀ x y, 0 ≤ w x y)
    (hbdd : l.IsBoundedUnder (· ≤ ·) fun k ↦
      ∑ i ∈ Finset.range (N k), w (f (u k i)) (f (u k (i + 1)))) :
    Summable fun s : Ioc a b ↦ w (f' s) (f s) := by
  obtain ⟨C, hC⟩ := hbdd
  refine summable_of_sum_le (c := C) (fun s ↦ hw0 _ _) fun F ↦ ?_
  refine le_of_tendsto (tendsto_finsetSum F fun s _ ↦ (hw.tendsto (f' s, f s)).comp
    ((tendsto_cellIndex hu h0 hN hfine s.property (hf' s s.property)).prodMk_nhds
      (tendsto_cellIndex_add_one hu h0 hN hfine s.property hf.isRightContinuous))) ?_
  filter_upwards [eventually_map.1 hC, eventually_injOn_cellIndex hu h0 hN hfine F] with k hk hinj
  refine le_trans ?_ hk
  simp only [comp_apply, uncurry_apply_pair]
  rw [← Finset.sum_image (f := fun i ↦ w (f (u k i)) (f (u k (i + 1)))) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 fun s _ ↦ ?_)
    fun i _ _ ↦ hw0 _ _
  exact Finset.mem_range.2 (cellIndex_spec (by rw [h0, hN]; exact s.property)).1

/-- For `δ > 0`, outside a finite set of times of `(a, b]` the jumps of a càdlàg path are at most
`δ`, and so is its increment over each cell of a grid which contains none of these times. -/
private theorem exists_finset_dist_le (hf : IsCadlag f)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (Ioc a b), (∀ s ∉ F, dist (f' s) (f s) ≤ δ) ∧
      ∀ x y, a ≤ x → x ≤ y → y ≤ b → (∀ s ∈ F, (s : X) ∉ Ioc x y) → dist (f x) (f y) ≤ δ := by
  obtain ⟨J, hJ⟩ := hf.exists_finset_forall_dist_lt hδ b
  refine ⟨J.subtype (· ∈ Ioc a b), fun s hs ↦ ?_, fun x y hax hxy hyb hF ↦ ?_⟩
  · have : Nonempty (Iio (s : X)) := ⟨⟨a, s.property.1⟩⟩
    refine le_of_tendsto ((hf' s s.property).dist tendsto_const_nhds) ?_
    have hev : ∀ᶠ x : Iio (s : X) in atTop, ∀ p ∈ J, p ∉ Ioc (x : X) s := by
      refine (Finset.eventually_all J).2 fun p hp ↦ ?_
      obtain hps | rfl | hps := lt_trichotomy p s
      · filter_upwards [eventually_ge_atTop (⟨p, hps⟩ : Iio (s : X))] with x hx hpx
        exact hpx.1.not_ge hx
      · exact absurd (Finset.mem_subtype.2 hp) hs
      · exact Eventually.of_forall fun x hpx ↦ hpx.2.not_gt hps
    filter_upwards [hev] with x hx
    exact (hJ x s (le_of_lt x.property) s.property.2 hx).le
  · refine (hJ x y hxy hyb fun s hs hsxy ↦ ?_).le
    exact hF ⟨s, hax.trans_lt hsxy.1, hsxy.2.trans hyb⟩ (Finset.mem_subtype.2 hs) hsxy

variable (hf : IsCadlag f)
  (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
include hf hf'

/-- If `‖r x y‖` is at most a multiple of `w x y` for `x` and `y` close to each other, and the
values of `w` at the jumps of a càdlàg path are summable, then the values of `r` at the jumps are
absolutely summable. -/
theorem summable_norm_of_forall_norm_le_mul {C δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ x ∈ closure (f '' Icc a b), ∀ y ∈ closure (f '' Icc a b), dist x y < δ →
      ‖r x y‖ ≤ C * w x y)
    (hw : Summable fun s : Ioc a b ↦ w (f' s) (f s)) :
    Summable fun s : Ioc a b ↦ ‖r (f' s) (f s)‖ := by
  obtain ⟨F, hF, -⟩ := exists_finset_dist_le hf hf' (half_pos hδ)
  refine (hw.mul_left C).of_norm_bounded_eventually ?_
  filter_upwards [F.eventually_cofinite_notMem] with s hs
  obtain ⟨h1, h2⟩ := leftValue_mem_closure hf' s
  simpa using hr _ h1 _ h2 ((hF s hs).trans_lt (half_lt_self hδ))

/-- **Sums along grids converge to the sum over the jumps.** Let `r` be a continuous function of
two points which is small compared to a nonnegative continuous weight `w` for nearby points. If the
sums of `w` over the cells of finer and finer grids of `[a, b]` stay bounded along a càdlàg path
`f`, then the sums of `r` converge to the sum of the values of `r` at the jumps of `f` in
`(a, b]`. -/
theorem tendsto_sum_of_forall_norm_le_mul [CompleteSpace G]
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (hr : Continuous (uncurry r)) (hw : Continuous (uncurry w)) (hw0 : ∀ x y, 0 ≤ w x y)
    (hrw : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ closure (f '' Icc a b), ∀ y ∈ closure (f '' Icc a b),
      dist x y < δ → ‖r x y‖ ≤ ε * w x y)
    (hbdd : l.IsBoundedUnder (· ≤ ·) fun k ↦
      ∑ i ∈ Finset.range (N k), w (f (u k i)) (f (u k (i + 1)))) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), r (f (u k i)) (f (u k (i + 1)))) l
      (𝓝 (∑' s : Ioc a b, r (f' s) (f s))) := by
  obtain rfl | _ := l.eq_or_neBot
  · exact tendsto_bot
  have hsw := hf.summable_of_isBoundedUnder hf' hu h0 hN hfine hw hw0 hbdd
  have hsr : Summable fun s : Ioc a b ↦ r (f' s) (f s) := by
    obtain ⟨δ, hδ, h⟩ := hrw 1 one_pos
    exact (hf.summable_norm_of_forall_norm_le_mul hf' hδ h hsw).of_norm
  obtain ⟨C, hC⟩ := hbdd
  set W := ∑' s : Ioc a b, w (f' s) (f s)
  have hW : 0 ≤ W := tsum_nonneg fun s ↦ hw0 _ _
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- Choose `η` so small that the weights, multiplied by `η`, contribute less than `ε / 2`.
  obtain ⟨η, hη, hηε⟩ : ∃ η > 0, η * (C + W) < ε / 2 := by
    refine ⟨ε / 2 / (|C| + W + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith [le_abs_self C]) (half_pos hε)
  obtain ⟨δ, hδ, hrδ⟩ := hrw η hη
  -- Outside the finite set `F`, jumps and increments are so small that `‖r‖ ≤ η * w`.
  obtain ⟨F, hFjump, hFcell⟩ := exists_finset_dist_le hf hf' (half_pos hδ)
  have hjumps := hsr.hasSum.norm_sub_sum_le_of_bounded (hsw.hasSum.mul_left η)
    (fun _ ↦ mul_nonneg hη.le (hw0 _ _)) fun s hs ↦
      hrδ _ (leftValue_mem_closure hf' s).1 _ (leftValue_mem_closure hf' s).2
        ((hFjump s hs).trans_lt (half_lt_self hδ))
  -- On the cells which meet `F`, the sums converge term by term.
  have hF := tendsto_finsetSum F fun s _ ↦ (hr.tendsto (f' s, f s)).comp
    ((tendsto_cellIndex hu h0 hN hfine s.property (hf' s s.property)).prodMk_nhds
      (tendsto_cellIndex_add_one hu h0 hN hfine s.property hf.isRightContinuous))
  filter_upwards [Metric.tendsto_nhds.1 hF _ (half_pos hε), eventually_map.1 hC,
    eventually_injOn_cellIndex hu h0 hN hfine F] with k hk hCk hinj
  have hmem {i : ℕ} (hi : i ≤ N k) : u k i ∈ Icc a b :=
    ⟨h0 k ▸ hu k (mem_Iic.2 (N k).zero_le) (mem_Iic.2 hi) i.zero_le,
      hN k ▸ hu k (mem_Iic.2 hi) (mem_Iic.2 le_rfl) hi⟩
  have hcells := norm_sum_sub_sum_cellIndex_le (f := f) (r := r) (hu k) (h0 k) (hN k) hinj hw0
    hη.le fun i hi hiF ↦ hrδ _ (subset_closure (mem_image_of_mem f (hmem hi.le))) _
      (subset_closure (mem_image_of_mem f (hmem hi))) <|
        (hFcell _ _ (hmem hi.le).1 (hu k (mem_Iic.2 hi.le) (mem_Iic.2 hi) i.le_succ)
          (hmem hi).2 hiF).trans_lt (half_lt_self hδ)
  have hCη := hcells.trans (mul_le_mul_of_nonneg_left hCk hη.le)
  rw [← dist_eq_norm] at hCη hjumps
  rw [dist_comm] at hjumps
  simp only [comp_apply, uncurry_apply_pair] at hk
  have h1 := dist_triangle4 (∑ i ∈ Finset.range (N k), r (f (u k i)) (f (u k (i + 1))))
    (∑ s ∈ F, r (f (u k (cellIndex (u k) (N k) s))) (f (u k (cellIndex (u k) (N k) s + 1))))
    (∑ s ∈ F, r (f' s) (f s)) (∑' s : Ioc a b, r (f' s) (f s))
  linarith

end General

section LittleO

variable {E G : Type*} [PseudoMetricSpace E] [SeminormedAddCommGroup G] {f f' : X → E}
  {r : E → E → G}

/-- Let `r x y = o(dist x y ^ 2)` uniformly on compact sets. If the squares of the jumps of a
càdlàg path in `(a, b]` are summable, then the values of `r` at these jumps are absolutely
summable. -/
theorem summable_norm_of_isLittleO (hf : IsCadlag f)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hr : ∀ K : Set E, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      ‖r x y‖ ≤ ε * dist x y ^ 2)
    (hsq : Summable fun s : Ioc a b ↦ dist (f' s) (f s) ^ 2) :
    Summable fun s : Ioc a b ↦ ‖r (f' s) (f s)‖ := by
  obtain ⟨δ, hδ, h⟩ := hr _ (hf.isCompact_closure_image isCompact_Icc) 1 one_pos
  exact hf.summable_norm_of_forall_norm_le_mul (w := fun x y ↦ dist x y ^ 2) hf' hδ h hsq

/-- **Sums of a second-order remainder along a càdlàg path** (Métivier 27.1). Let `r` be continuous
with `r x y = o(dist x y ^ 2)` uniformly on compact sets. If the sums of the squared increments of a
càdlàg path `f` over finer and finer grids of `[a, b]` stay bounded, then the sums of `r` over the
cells of these grids converge to the sum of the values of `r` at the jumps of `f` in `(a, b]`. -/
theorem tendsto_sum_of_isLittleO [CompleteSpace G] (hf : IsCadlag f)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (hr_cont : Continuous (uncurry r))
    (hr : ∀ K : Set E, IsCompact K → ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      ‖r x y‖ ≤ ε * dist x y ^ 2)
    (hbdd : l.IsBoundedUnder (· ≤ ·) fun k ↦
      ∑ i ∈ Finset.range (N k), dist (f (u k i)) (f (u k (i + 1))) ^ 2) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k), r (f (u k i)) (f (u k (i + 1)))) l
      (𝓝 (∑' s : Ioc a b, r (f' s) (f s))) :=
  hf.tendsto_sum_of_forall_norm_le_mul (w := fun x y ↦ dist x y ^ 2) hf' hu h0 hN hfine hr_cont
    (by fun_prop) (fun _ _ ↦ by positivity) (hr _ (hf.isCompact_closure_image isCompact_Icc)) hbdd

end LittleO

section Covariation

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 G] {f f' : X → E} {g g' : X → F}

/-- For nearby points, a bilinear map of the increments is small compared to the increment of the
second component. -/
private theorem exists_norm_apply_sub_le (B : E →L[𝕜] F →L[𝕜] G) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : E × F, dist x y < δ → ‖B (y.1 - x.1) (y.2 - x.2)‖ ≤ ε * dist x.2 y.2 := by
  refine ⟨ε / (‖B‖ + 1), by positivity, fun x y hxy ↦ (B.le_opNorm₂ _ _).trans ?_⟩
  rw [← dist_eq_norm y.2, dist_comm y.2]
  refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
  have h := (le_max_left _ _).trans_lt hxy
  rw [lt_div_iff₀ (by positivity), dist_comm, dist_eq_norm] at h
  linarith [norm_nonneg (y.1 - x.1)]

/-- Let `f` be a càdlàg path, `g` a path of bounded variation on `[a, b]` with left values, and `B`
a continuous bilinear map. Then the family `B (Δf s) (Δg s)`, over the times `s` of `(a, b]`, is
absolutely summable. -/
theorem summable_norm_apply_sub_of_boundedVariationOn (hf : IsCadlag f)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hg' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ g x) atTop (𝓝 (g' s)))
    (hgv : BoundedVariationOn g (Icc a b)) (B : E →L[𝕜] F →L[𝕜] G) :
    Summable fun s : Ioc a b ↦ ‖B (f s - f' s) (g s - g' s)‖ := by
  have hgs : Summable fun s : Ioc a b ↦ dist (g' s) (g s) := by
    simpa only [dist_edist] using ENNReal.summable_toReal
      (ne_top_of_le_ne_top hgv (eVariationOn.tsum_edist_le_of_tendsto hg'))
  have hbdd := (hf.isCompact_closure_image (isCompact_Icc (a := a) (b := b))).isBounded
  refine (hgs.mul_left (‖B‖ * Metric.diam (closure (f '' Icc a b)))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun s ↦ (B.le_opNorm₂ _ _).trans ?_
  obtain ⟨h1, h2⟩ := leftValue_mem_closure hf' s
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (g s)]
  gcongr
  exact Metric.dist_le_diam_of_mem hbdd h2 h1

/-- **Covariation with a path of bounded variation.** For càdlàg paths `f` and `g` with `g` of
bounded variation on `[a, b]` and a continuous bilinear map `B`, the sums of `B (Δf) (Δg)` over the
cells of finer and finer grids of `[a, b]` converge to the sum of `B (Δf s) (Δg s)` over the jumps
in `(a, b]`. -/
theorem tendsto_sum_apply_sub_of_boundedVariationOn [CompleteSpace G] (hf : IsCadlag f)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s))) (hg : IsCadlag g)
    (hg' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ g x) atTop (𝓝 (g' s)))
    (hgv : BoundedVariationOn g (Icc a b))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (B : E →L[𝕜] F →L[𝕜] G) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (N k),
      B (f (u k (i + 1)) - f (u k i)) (g (u k (i + 1)) - g (u k i))) l
      (𝓝 (∑' s : Ioc a b, B (f s - f' s) (g s - g' s))) := by
  -- Apply the general theorem to the path `(f, g)`, with the increments of `g` as weight.
  have hfg : IsCadlag fun x ↦ (f x, g x) :=
    hf.continuous_comp₂ (φ := Prod.mk) hg continuous_id
  refine hfg.tendsto_sum_of_forall_norm_le_mul
    (f' := fun s ↦ (f' s, g' s)) (r := fun x y : E × F ↦ B (y.1 - x.1) (y.2 - x.2))
    (w := fun x y ↦ dist x.2 y.2) (fun s hs ↦ (hf' s hs).prodMk_nhds (hg' s hs)) hu h0 hN hfine
    (B.continuous₂.comp (f := fun p : (E × F) × E × F ↦ (p.2.1 - p.1.1, p.2.2 - p.1.2))
      (by fun_prop)) (by fun_prop) (fun _ _ ↦ dist_nonneg)
    (fun ε hε ↦ (exists_norm_apply_sub_le B hε).imp fun _ h ↦ ⟨h.1, fun x _ y _ ↦ h.2 x y⟩) ?_
  refine isBoundedUnder_of ⟨(eVariationOn g (Icc a b)).toReal, fun k ↦ ?_⟩
  have hsum := ENNReal.toReal_mono hgv <| eVariationOn.sum_le_of_monotoneOn_Iic (f := g) (hu k)
    fun i hi ↦ ⟨h0 k ▸ hu k (mem_Iic.2 (N k).zero_le) (mem_Iic.2 hi) i.zero_le,
      hN k ▸ hu k (mem_Iic.2 hi) (mem_Iic.2 le_rfl) hi⟩
  rw [ENNReal.toReal_sum fun _ _ ↦ edist_ne_top _ _] at hsum
  simpa only [← dist_edist, dist_comm] using hsum

end Covariation

end IsCadlag
