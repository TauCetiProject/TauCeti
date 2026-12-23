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
import TauCeti.Analysis.Normed.Operator.Bilinear
import TauCeti.Order.Interval.Set.Subdivision
import TauCeti.Topology.EMetricSpace.BoundedVariation.Jumps
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.Order.Interval.Subdivision
import TauCeti.Topology.Order.LeftRightLim

/-!
# Sums over the cells of a grid along a càdlàg path

Let `f` be a càdlàg path, let `r x y` be a continuous function of two points with values in a
complete space, and let `w x y` be a nonnegative continuous weight such that `r x y` is small
compared to `w x y` when `x` and `y` are close. This file proves that the sums
`∑ i, r (f (u i)) (f (u (i + 1)))` over finer and finer grids `a = u 0 ≤ ⋯ ≤ u N = b` converge to
the sum `∑' s, r (f s⁻) (f s)` over all times `s` of `(a, b]`, provided that the sums of `w` over
the grids stay bounded (`IsCadlag.tendsto_sum_of_forall_norm_le_mul`). If `r` vanishes on the
diagonal, only the jumps of `f` contribute to the limit. Two weights matter for change-of-variables
formulas:

* `w x y = dist x y ^ 2`, for the remainder of a second-order Taylor expansion along a path with
  bounded quadratic sums (`IsCadlag.tendsto_sum_of_isLittleO`);
* the increments of a càdlàg path `g` of bounded variation, which gives the convergence of
  `∑ i, B (f (u (i + 1)) - f (u i)) (g (u (i + 1)) - g (u i))` to the sum of the `B (Δf s) (Δg s)`,
  the covariation of `f` and `g` (`IsCadlag.tendsto_sum_apply_sub_of_boundedVariationOn`).

## Conventions

The time set is any conditionally complete linear order, such as `ℝ`, `ℝ≥0` or `ℕ`. It may have
gaps, as `ℕ` does, so the left value of `f` at `s` has to be the value at the predecessor of `s`
when there is one. Both cases are covered by the limit of `f` along `atTop` on `Iio s`. The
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

/-- The cells which contain no time of `F` contribute little to a sum over a grid. Here `c s` is the
index of the cell containing `s`. -/
private theorem norm_sum_sub_sum_cell_le {X E G : Type*} [Preorder X] [SeminormedAddCommGroup G]
    {f : X → E} {r : E → E → G} {w : E → E → ℝ} {N : ℕ} {u : ℕ → X} {a b : X}
    (hu : MonotoneOn u (Iic N)) {F : Finset (Ioc a b)} {η : ℝ} {c : Ioc a b → ℕ}
    (hcN : ∀ s, c s < N) (hc : ∀ s, (s : X) ∈ Ioc (u (c s)) (u (c s + 1))) (hinj : InjOn c F)
    (hw0 : ∀ x y, 0 ≤ w x y) (hη : 0 ≤ η)
    (hr : ∀ i < N, (∀ s ∈ F, (s : X) ∉ Ioc (u i) (u (i + 1))) →
      ‖r (f (u i)) (f (u (i + 1)))‖ ≤ η * w (f (u i)) (f (u (i + 1)))) :
    ‖∑ i ∈ Finset.range N, r (f (u i)) (f (u (i + 1))) -
        ∑ s ∈ F, r (f (u (c s))) (f (u (c s + 1)))‖ ≤
      η * ∑ i ∈ Finset.range N, w (f (u i)) (f (u (i + 1))) := by
  have hsub : F.image c ⊆ Finset.range N :=
    Finset.image_subset_iff.2 fun s _ ↦ Finset.mem_range.2 (hcN s)
  rw [← Finset.sum_image (f := fun i ↦ r (f (u i)) (f (u (i + 1)))) hinj,
    ← Finset.sum_sdiff_eq_sub hsub, Finset.mul_sum]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i hi ↦ ?_).trans <|
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ ↦ mul_nonneg hη (hw0 _ _)
  obtain ⟨hiN, hi⟩ := Finset.mem_sdiff.1 hi
  refine hr i (Finset.mem_range.1 hiN) fun s hs hsi ↦ ?_
  have hne : c s ≠ i := fun h ↦ hi (Finset.mem_image.2 ⟨s, hs, h⟩)
  exact hu.notMem_Ioc_of_mem_Ioc_of_ne (hcN s) (Finset.mem_range.1 hiN) hne hsi (hc s)

section LinearOrder

variable {κ X E : Type*} [LinearOrder X] {l : Filter κ} {N : κ → ℕ} {u : κ → ℕ → X} {a b : X}

/-- Every time of `(a, b]` lies in a cell of each grid. -/
private theorem exists_cell (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b) :
    ∃ c : κ → Ioc a b → ℕ, (∀ k s, c k s < N k) ∧
      ∀ k s, (s : X) ∈ Ioc (u k (c k s)) (u k (c k s + 1)) := by
  choose c hcN hc using fun (k : κ) (s : Ioc a b) ↦
    TauCeti.exists_lt_mem_Ioc_of_mem_Ioc (τ := u k) (n := N k) (t := (s : X))
      (by rw [h0, hN]; exact s.property)
  exact ⟨c, hcN, hc⟩

variable [TopologicalSpace X] [OrderTopology X] [TopologicalSpace E] {f f' : X → E}

/-- The values of a right-continuous function at the ends of the cells containing `s` converge to
its left value and its value at `s`. -/
private theorem tendsto_cell (hf : IsRightContinuous f)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    {c : κ → Ioc a b → ℕ} (hcN : ∀ k s, c k s < N k)
    (hc : ∀ k s, (s : X) ∈ Ioc (u k (c k s)) (u k (c k s + 1))) (s : Ioc a b) :
    Tendsto (fun k ↦ (f (u k (c k s)), f (u k (c k s + 1)))) l (𝓝 (f' s, f s)) := by
  obtain ⟨s, hs⟩ := s
  refine Tendsto.prodMk_nhds ?_ ?_
  · exact (tendsto_map'_iff.2 (hf' s hs)).comp <|
      TauCeti.tendsto_map_coe_Iio_atTop_of_mem_Ioc hu hs.1
        (fun d had hds ↦ hfine d s had hds hs.2) (fun k ↦ hcN k _) fun k ↦ hc k _
  · exact (continuousWithinAt_Ioi_iff_Ici.1 (hf s)).tendsto.comp <|
      TauCeti.tendsto_nhdsGE_of_mem_Ioc hu hN hs.2 (fun d hsd hdb ↦ hfine s d hs.1.le hsd hdb)
        (fun k ↦ hcN k _) fun k ↦ hc k _

/-- If the sums of a nonnegative continuous weight `w` over the cells of finer and finer grids of
`[a, b]` stay bounded along a right-continuous path with left values `f' s`, then the family
`w (f' s) (f s)`, indexed by all times `s` of `(a, b]`, is summable. -/
theorem IsRightContinuous.summable_of_isBoundedUnder [l.NeBot] {w : E → E → ℝ}
    (hf : IsRightContinuous f)
    (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (h0 : ∀ k, u k 0 = a) (hN : ∀ k, u k (N k) = b)
    (hfine : ∀ c d, a ≤ c → c < d → d ≤ b → ∀ᶠ k in l, ∃ i ≤ N k, u k i ∈ Ico c d)
    (hw : Continuous (uncurry w)) (hw0 : ∀ x y, 0 ≤ w x y)
    (hbdd : l.IsBoundedUnder (· ≤ ·) fun k ↦
      ∑ i ∈ Finset.range (N k), w (f (u k i)) (f (u k (i + 1)))) :
    Summable fun s : Ioc a b ↦ w (f' s) (f s) := by
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨c, hcN, hc⟩ := exists_cell h0 hN
  refine summable_of_sum_le (c := C) (fun s ↦ hw0 _ _) fun F ↦ ?_
  refine le_of_tendsto (tendsto_finsetSum F fun s _ ↦ (hw.tendsto (f' s, f s)).comp
    (tendsto_cell hf hf' hu hN hfine hcN hc s)) ?_
  filter_upwards [eventually_map.1 hC, TauCeti.eventually_injOn_of_mem_Ioc hu hfine hcN hc F]
    with k hk hinj
  refine le_trans ?_ hk
  simp only [comp_apply, uncurry_apply_pair]
  rw [← Finset.sum_image (f := fun i ↦ w (f (u k i)) (f (u k (i + 1)))) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.2 fun s _ ↦ Finset.mem_range.2 (hcN k s)) fun i _ _ ↦ hw0 _ _

end LinearOrder

variable {κ X : Type*} [ConditionallyCompleteLinearOrder X] [TopologicalSpace X] [OrderTopology X]
  {l : Filter κ} {N : κ → ℕ} {u : κ → ℕ → X} {a b : X}

namespace IsCadlag

section General

variable {E G : Type*} [PseudoMetricSpace E] {f f' : X → E} {r : E → E → G} {w : E → E → ℝ}

variable (hf : IsCadlag f)
  (hf' : ∀ s ∈ Ioc a b, Tendsto (fun x : Iio s ↦ f x) atTop (𝓝 (f' s)))
include hf hf'

/-- If `‖r x y‖` is at most a multiple of `w x y` for `x` and `y` close to each other, and the
family `w (f' s) (f s)`, indexed by all times `s` of `(a, b]`, is summable along a càdlàg path `f`
with left values `f' s`, then the family `r (f' s) (f s)` over the same times is absolutely
summable. -/
theorem summable_norm_of_forall_norm_le_mul [SeminormedAddGroup G] {C δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ x ∈ closure (f '' Icc a b), ∀ y ∈ closure (f '' Icc a b), dist x y < δ →
      ‖r x y‖ ≤ C * w x y)
    (hw : Summable fun s : Ioc a b ↦ w (f' s) (f s)) :
    Summable fun s : Ioc a b ↦ ‖r (f' s) (f s)‖ := by
  obtain ⟨F, hF, -⟩ := hf.exists_finset_dist_lt hf' hδ
  refine (hw.mul_left C).of_norm_bounded_eventually ?_
  filter_upwards [F.eventually_cofinite_notMem] with s hs
  have hs' : f' s ∈ closure (f '' Icc a b) := (hf' s s.property).mem_closure_image_of_Ico_subset
    s.property.1 fun _ hx ↦ ⟨hx.1, hx.2.le.trans s.property.2⟩
  simpa using hr _ hs' _
    (subset_closure (mem_image_of_mem f (Ioc_subset_Icc_self s.property))) (hF s hs)

/-- **Sums along grids of a càdlàg path converge to a sum over all times.** Let `r` be a continuous
function of two points which is small compared to a nonnegative continuous weight `w` for nearby
points. If the sums of `w` over the cells of finer and finer grids of `[a, b]` stay bounded along a
càdlàg path `f` with left values `f' s`, then the sums of `r` converge to the sum of
`r (f' s) (f s)` over all times `s` of `(a, b]`. If `r` vanishes on the diagonal, this is a sum over
the jumps of `f`. -/
theorem tendsto_sum_of_forall_norm_le_mul [SeminormedAddCommGroup G] [CompleteSpace G]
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
  have hsw := hf.isRightContinuous.summable_of_isBoundedUnder hf' hu h0 hN hfine hw hw0 hbdd
  have hsr : Summable fun s : Ioc a b ↦ r (f' s) (f s) := by
    obtain ⟨δ, hδ, h⟩ := hrw 1 one_pos
    exact (hf.summable_norm_of_forall_norm_le_mul hf' hδ h hsw).of_norm
  obtain ⟨C, hC⟩ := hbdd
  set W := ∑' s : Ioc a b, w (f' s) (f s)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- Choose `η` so small that the weights, multiplied by `η`, contribute less than `ε / 2`.
  obtain ⟨η, hη, hηε⟩ := exists_pos_mul_lt (half_pos hε) (C + W)
  obtain ⟨δ, hδ, hrδ⟩ := hrw η hη
  -- Outside the finite set `F`, jumps and increments are so small that `‖r‖ ≤ η * w`.
  obtain ⟨F, hFjump, hFcell⟩ := hf.exists_finset_dist_lt hf' hδ
  have hjumps := hsr.hasSum.norm_sub_sum_le_of_bounded (hsw.hasSum.mul_left η)
    (fun _ ↦ mul_nonneg hη.le (hw0 _ _)) fun s hs ↦
      hrδ _ ((hf' s s.property).mem_closure_image_of_Ico_subset s.property.1
        fun _ hx ↦ ⟨hx.1, hx.2.le.trans s.property.2⟩) _
        (subset_closure (mem_image_of_mem f (Ioc_subset_Icc_self s.property))) (hFjump s hs)
  -- On the cells which meet `F`, the sums converge term by term.
  obtain ⟨c, hcN, hc⟩ := exists_cell h0 hN
  have hF := tendsto_finsetSum F fun s _ ↦ (hr.tendsto (f' s, f s)).comp
    (tendsto_cell hf.isRightContinuous hf' hu hN hfine hcN hc s)
  filter_upwards [Metric.tendsto_nhds.1 hF _ (half_pos hε), eventually_map.1 hC,
    TauCeti.eventually_injOn_of_mem_Ioc hu hfine hcN hc F] with k hk hCk hinj
  have hmem : MapsTo (u k) (Icc 0 (N k)) (Icc a b) :=
    h0 k ▸ hN k ▸ ((hu k).mono Icc_subset_Iic_self).mapsTo_Icc
  have hcells := norm_sum_sub_sum_cell_le (f := f) (r := r) (hu k) (hcN k) (hc k) hinj hw0
    hη.le fun i hi hiF ↦
      have hi0 := hmem ⟨i.zero_le, hi.le⟩
      have hi1 := hmem ⟨(i + 1).zero_le, hi⟩
      hrδ _ (subset_closure (mem_image_of_mem f hi0)) _ (subset_closure (mem_image_of_mem f hi1)) <|
        hFcell _ _ hi0.1 (hu k (mem_Iic.2 hi.le) (mem_Iic.2 hi) i.le_succ) hi1.2 hiF
  have hCη := hcells.trans (mul_le_mul_of_nonneg_left hCk hη.le)
  rw [← dist_eq_norm] at hCη hjumps
  rw [dist_comm] at hjumps
  simp only [comp_apply, uncurry_apply_pair] at hk
  have h1 := dist_triangle4 (∑ i ∈ Finset.range (N k), r (f (u k i)) (f (u k (i + 1))))
    (∑ s ∈ F, r (f (u k (c k s))) (f (u k (c k s + 1))))
    (∑ s ∈ F, r (f' s) (f s)) (∑' s : Ioc a b, r (f' s) (f s))
  linarith

end General

section LittleO

variable {E G : Type*} [PseudoMetricSpace E] {f f' : X → E} {r : E → E → G}

/-- Let `r x y = o(dist x y ^ 2)` uniformly on compact sets. If the squares of the jumps of a
càdlàg path in `(a, b]` are summable, then the values of `r` at these jumps are absolutely
summable. -/
theorem summable_norm_of_isLittleO [SeminormedAddGroup G] (hf : IsCadlag f)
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
theorem tendsto_sum_of_isLittleO [SeminormedAddCommGroup G] [CompleteSpace G] (hf : IsCadlag f)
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
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (g s)]
  gcongr
  exact Metric.dist_le_diam_of_mem hbdd
    (subset_closure (mem_image_of_mem f (Ioc_subset_Icc_self s.property)))
    ((hf' s s.property).mem_closure_image_of_Ico_subset s.property.1
      fun _ hx ↦ ⟨hx.1, hx.2.le.trans s.property.2⟩)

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
    (fun ε hε ↦ ?_) ?_
  · obtain ⟨δ, hδ, h⟩ := B.exists_forall_norm_apply_apply_le hε
    refine ⟨δ, hδ, fun x _ y _ hxy ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_comm x.1, dist_eq_norm] at hxy
    rw [dist_comm, dist_eq_norm]
    exact h _ hxy.1 _
  refine isBoundedUnder_of ⟨(eVariationOn g (Icc a b)).toReal, fun k ↦ ?_⟩
  have hmem : MapsTo (u k) (Icc 0 (N k)) (Icc a b) :=
    h0 k ▸ hN k ▸ ((hu k).mono Icc_subset_Iic_self).mapsTo_Icc
  have hsum := ENNReal.toReal_mono hgv <| eVariationOn.sum_le_of_monotoneOn_Iic (f := g) (hu k)
    fun i hi ↦ hmem ⟨i.zero_le, hi⟩
  rw [ENNReal.toReal_sum fun _ _ ↦ edist_ne_top _ _] at hsum
  simpa only [← dist_edist, dist_comm] using hsum

end Covariation

end IsCadlag
