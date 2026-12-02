/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Bifurcation.Basic

/-!
# The weighted configuration count over mutually compatible blocks of candidates

Taubes's weighted count `TauCeti.configurationCount r cls w s A` sums, over the configurations
in class `A` of pairwise compatible candidates from `s`, the products of the weights of their
components. When the candidates split into *blocks* with every candidate of one block compatible
with every candidate of every other block, a configuration is the same as a choice of one,
possibly empty, configuration in each block, and the count factors. Candidates inside one block
need not be compatible with each other. This is the situation of the localization of curves near
the closed orbits of a surface mapping torus: the curves near distinct orbits are disjoint, while
the curves in one orbit neighbourhood may intersect, and the count is assembled from the local
counts of the neighbourhoods without double counting.

* **Two blocks.** Let `s` and `t` be disjoint, with every candidate of `s` compatible, in both
  orders, with every candidate of `t`. For candidates of positive area `ω`, finitely many of area
  at most `ω A`, the count over `s ∪ t` is the convolution of the counts over `s` and over `t`
  (`TauCeti.configurationCount_union_eq_finsum`):

  `N_{s ∪ t}(A) = ∑ᶠ B, N_s(B) N_t(A - B)`.

  Only finitely many classes `B` contribute
  (`TauCeti.finite_setOf_configurationCount_ne_zero_and_ne_zero`). This is the cluster expansion
  `TauCeti.configurationCount_union` for a cluster compatible with all other candidates, with the
  term `B = 0` reinstated through `N_s(0) = 1`.
* **Generating series.** For a period `N`, positive on the candidates with finitely many below
  each cutoff, the generating series `∑_A Gr(A) e^A` of the counts
  (`TauCeti.configurationCountSeries`) over `s ∪ t` is the product of those over `s` and over `t`
  (`TauCeti.configurationCountSeries_union`). With no candidates the generating series is `1`
  (`TauCeti.configurationCountSeries_empty`), so over finitely many pairwise disjoint and mutually
  compatible blocks it is the product of the generating series of the blocks
  (`TauCeti.configurationCountSeries_biUnion`).
* **Infinitely many blocks.** Below each cutoff only finitely many blocks contain a candidate, so
  for any pairwise disjoint and mutually compatible family of blocks the generating series of the
  counts over their union is the infinite product of the generating series of the blocks, in the
  period topology (`TauCeti.hasProd_configurationCountSeries_iUnion`).

The generating series of a single candidate `c` with weights `[t ^ k] f` is its local series
`f (e ^ cls c)` (`TauCeti.configurationCountSeries_singleton`). When every block is a single
candidate, the blocks are mutually compatible exactly when the candidates are pairwise compatible,
and the product over the blocks is the product of the local series of
`TauCeti.hasProd_ofPowerSeries_configurationCountSeries`.

The blocks and their compatibility are inputs here; the localization of curves near orbits that
supplies them is separate.

## Main results

* `TauCeti.configurationCount_union_eq_finsum`: the count over two mutually compatible blocks is
  the convolution of their counts.
* `TauCeti.configurationCountSeries_union`: the generating series over two mutually compatible
  blocks is the product of their generating series.
* `TauCeti.configurationCountSeries_singleton`: the generating series of a single candidate is its
  local series.
* `TauCeti.configurationCountSeries_biUnion`: the generating series over finitely many mutually
  compatible blocks is the product of their generating series.
* `TauCeti.hasProd_configurationCountSeries_iUnion`: the generating series over any family of
  mutually compatible blocks is the infinite product of their generating series.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, §3 (the factorization of the Gromov series of a mapping torus over periodic orbits).
-/

public section

namespace TauCeti

open NovikovSeries

variable {ι H R : Type*}

section Count

variable [AddCommGroup H] [CommSemiring R] {r : ι → ι → Prop} {cls : ι → H} {w : ι → ℕ → R}
  {s t : Set ι} {A : H} {ω : H →+ ℝ}

/-- Let the candidates of `s` have positive area, finitely many of area at most `ω A`, and the
candidates of `t` nonnegative area. Then only finitely many classes `B` have both a nonzero count
over `s` in class `B` and a nonzero count over `t` in class `A - B`. -/
theorem finite_setOf_configurationCount_ne_zero_and_ne_zero (hpos : ∀ c ∈ s, 0 < ω (cls c))
    (hnonneg : ∀ c ∈ t, 0 ≤ ω (cls c)) (hfin : {c ∈ s | ω (cls c) ≤ ω A}.Finite) :
    {B | configurationCount r cls w s B ≠ 0 ∧
      configurationCount r cls w t (A - B) ≠ 0}.Finite := by
  refine ((finite_setOf_support_subset_area_le hpos hfin).image
    (Finsupp.linearCombination ℕ cls)).subset fun B ⟨hB, hAB⟩ ↦ ?_
  rw [configurationCount_def] at hB hAB
  obtain ⟨l, hl, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hB
  obtain ⟨n, hn, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hAB
  rw [mem_compatibleConfigurations] at hl
  -- The class `A - B` has a configuration of `t`, so it has nonnegative area.
  have hAB' : 0 ≤ ω (A - B) := area_nonneg_of_mem_compatibleConfigurations hnonneg hn
  rw [map_sub, sub_nonneg] at hAB'
  exact ⟨l, ⟨hl.1, hl.2.2 ▸ hAB'⟩, hl.2.2⟩

/-- **The count over two mutually compatible blocks.** Let `s` and `t` be disjoint sets of
candidates such that every candidate of `s` is compatible, in both orders, with every candidate of
`t`. If the candidates have positive area, finitely many of area at most `ω A`, then the count in
class `A` over `s ∪ t` is the convolution `∑ᶠ B, N_s(B) N_t(A - B)` of the counts over `s` and over
`t`, a sum with finitely many nonzero terms. -/
theorem configurationCount_union_eq_finsum (hst : Disjoint s t)
    (hcomp : ∀ c ∈ s, ∀ d ∈ t, r c d ∧ r d c) (hpos : ∀ c ∈ s ∪ t, 0 < ω (cls c))
    (hfin : {c ∈ s ∪ t | ω (cls c) ≤ ω A}.Finite) :
    configurationCount r cls w (s ∪ t) A =
      ∑ᶠ B, configurationCount r cls w s B * configurationCount r cls w t (A - B) := by
  have hs : ∀ c ∈ s, 0 < ω (cls c) := fun c hc ↦ hpos c (Or.inl hc)
  have hT := finite_setOf_configurationCount_ne_zero_and_ne_zero (r := r) (w := w) hs
    (fun c hc ↦ (hpos c (Or.inr hc)).le) (hfin.subset fun c hc ↦ ⟨Or.inl hc.1, hc.2⟩)
  have hsupp : ({B : H | B ≠ 0} ∩ Function.support fun B ↦
      configurationCount r cls w s B * configurationCount r cls w t (A - B)).Finite :=
    hT.subset fun B hB ↦ ⟨left_ne_zero_of_mul hB.2, right_ne_zero_of_mul hB.2⟩
  have huniv : (Set.univ : Set H) = insert 0 {B | B ≠ 0} := by
    ext B
    simp [em]
  -- The cluster expansion with `K = s` and `U = t`, and the term `B = 0` split off the sum.
  rw [configurationCount_union hst subset_rfl
      (fun k hk d hd ↦ ⟨fun _ ↦ hd, fun _ ↦ hcomp k hk d hd⟩)
      (finite_compatibleConfigurations hpos hfin),
    ← finsum_mem_univ fun B ↦ configurationCount r cls w s B * configurationCount r cls w t (A - B),
    huniv, finsum_mem_insert' _ (show (0 : H) ∉ {B : H | B ≠ 0} from fun h ↦ h rfl) hsupp,
    configurationCount_zero hs, sub_zero, one_mul]

end Count

/-! ### Generating series -/

section Series

variable [AddCommGroup H] [CommSemiring R] {N : H →+ ℝ} {r : ι → ι → Prop} {cls : ι → H}
  {w : ι → ℕ → R} {s t : Set ι}

/-- **The generating series over two mutually compatible blocks.** Let `s` and `t` be disjoint
sets of candidates such that every candidate of `s` is compatible, in both orders, with every
candidate of `t`. If the candidates have positive period `N`, finitely many below each cutoff,
then the generating series of the counts over `s ∪ t` is the product of the generating series of
the counts over `s` and over `t`. -/
theorem configurationCountSeries_union (hst : Disjoint s t)
    (hcomp : ∀ c ∈ s, ∀ d ∈ t, r c d ∧ r d c) (hpos : ∀ c ∈ s ∪ t, 0 < N (cls c))
    (hfin : ∀ C : ℝ, {c ∈ s ∪ t | N (cls c) ≤ C}.Finite) :
    configurationCountSeries r cls w hpos hfin =
      configurationCountSeries r cls w (s := s) (fun c hc ↦ hpos c (Or.inl hc))
          (fun C ↦ (hfin C).subset fun c hc ↦ ⟨Or.inl hc.1, hc.2⟩) *
        configurationCountSeries r cls w (s := t) (fun c hc ↦ hpos c (Or.inr hc))
          (fun C ↦ (hfin C).subset fun c hc ↦ ⟨Or.inr hc.1, hc.2⟩) := by
  classical
  ext A
  have hT := finite_setOf_configurationCount_ne_zero_and_ne_zero (r := r) (w := w) (A := A)
    (fun c hc ↦ hpos c (Or.inl hc)) (fun c hc ↦ (hpos c (Or.inr hc)).le)
    ((hfin (N A)).subset fun c hc ↦ ⟨Or.inl hc.1, hc.2⟩)
  rw [coeff_configurationCountSeries, configurationCount_union_eq_finsum hst hcomp hpos (hfin _),
    coeff_mul_eq_sum (s := hT.toFinset.image fun B ↦ (B, A - B)) ?_ ?_,
    Finset.sum_image fun B _ B' _ h ↦ (Prod.ext_iff.1 h).1,
    finsum_eq_sum_of_support_subset _ fun B hB ↦ hT.mem_toFinset.2
      ⟨left_ne_zero_of_mul hB, right_ne_zero_of_mul hB⟩]
  · simp only [coeff_configurationCountSeries]
  · simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    rintro _ ⟨B, -, rfl⟩
    exact add_sub_cancel B A
  · intro u v huv hu hv
    obtain rfl : v = A - u := eq_sub_of_add_eq' huv
    rw [coeff_configurationCountSeries] at hu hv
    exact Finset.mem_image_of_mem _ (hT.mem_toFinset.2 ⟨hu, hv⟩)

/-- With no candidates, the generating series of the counts is `1`, the series of the empty
configuration. -/
@[simp]
theorem configurationCountSeries_empty (hpos : ∀ c ∈ (∅ : Set ι), 0 < N (cls c))
    (hfin : ∀ C : ℝ, {c ∈ (∅ : Set ι) | N (cls c) ≤ C}.Finite) :
    configurationCountSeries r cls w hpos hfin = 1 := by
  classical
  ext A
  rw [coeff_configurationCountSeries, configurationCount_empty, coeff_one]

/-- The generating series of the counts over a single candidate `c` of positive period, with
weights `w c k = [t ^ k] f` given by a series `f` with constant term `1`, is its local series
`f (e ^ cls c)`. -/
theorem configurationCountSeries_singleton {c : ι} {f : PowerSeries R}
    (hpos : ∀ d ∈ ({c} : Set ι), 0 < N (cls d))
    (hfin : ∀ C : ℝ, {d ∈ ({c} : Set ι) | N (cls d) ≤ C}.Finite)
    (hw : ∀ k, w c k = PowerSeries.coeff k f) (hf : PowerSeries.constantCoeff f = 1) :
    configurationCountSeries r cls w hpos hfin = ofPowerSeries (cls c) (hpos c rfl) f := by
  ext A
  have h := configurationCount_eq_coeff_prod_ofPowerSeries (r := r) (cls := cls) (w := w)
    (f := fun _ ↦ f) (Set.pairwise_singleton c r) hpos (fun d hd ↦ hd ▸ hw) (fun _ _ ↦ hf)
    Finset.univ A
  rw [Finset.coe_univ, Set.image_univ, Subtype.range_coe, Finset.univ_unique,
    Finset.prod_singleton] at h
  rw [coeff_configurationCountSeries, h]
  simp only [Set.default_coe_singleton]

variable {β : Type*} {S : β → Set ι}

/-- **The generating series over finitely many blocks.** Let `S b` be pairwise disjoint sets of
candidates, mutually compatible: every candidate of `S b` is compatible with every candidate of
`S b'` for `b ≠ b'`. If the candidates have positive period `N`, finitely many below each cutoff,
then for every finite set `F` of blocks the generating series of the counts over `⋃ b ∈ F, S b` is
the product of the generating series of the counts over the blocks of `F`. -/
theorem configurationCountSeries_biUnion (hdisj : Pairwise (Function.onFun Disjoint S))
    (hcomp : Pairwise fun b b' ↦ ∀ c ∈ S b, ∀ d ∈ S b', r c d)
    (hpos : ∀ c ∈ ⋃ b, S b, 0 < N (cls c))
    (hfin : ∀ C : ℝ, {c ∈ ⋃ b, S b | N (cls c) ≤ C}.Finite) (F : Finset β) :
    configurationCountSeries r cls w (s := ⋃ b ∈ F, S b)
        (fun c hc ↦ hpos c (Set.iUnion₂_subset_iUnion _ _ hc))
        (fun C ↦ (hfin C).subset fun c hc ↦ ⟨Set.iUnion₂_subset_iUnion _ _ hc.1, hc.2⟩) =
      ∏ b ∈ F, configurationCountSeries r cls w (s := S b)
        (fun c hc ↦ hpos c (Set.mem_iUnion_of_mem b hc))
        (fun C ↦ (hfin C).subset fun c hc ↦ ⟨Set.mem_iUnion_of_mem b hc.1, hc.2⟩) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert b F hb ih =>
    rw [Finset.prod_insert hb, ← ih]
    have hsub : ⋃ b' ∈ insert b F, S b' ⊆ ⋃ b, S b := Set.iUnion₂_subset_iUnion _ _
    -- The blocks of `F` are disjoint from `S b` and compatible with it.
    have hne {b'} (hb' : b' ∈ F) : b ≠ b' := fun h ↦ hb (h ▸ hb')
    have hst : Disjoint (S b) (⋃ b' ∈ F, S b') :=
      Set.disjoint_iUnion₂_right.2 fun b' hb' ↦ hdisj (hne hb')
    have hcomp' : ∀ c ∈ S b, ∀ d ∈ ⋃ b' ∈ F, S b', r c d ∧ r d c := fun c hc d hd ↦ by
      obtain ⟨b', hb', hd⟩ := Set.mem_iUnion₂.1 hd
      exact ⟨hcomp (hne hb') c hc d hd, hcomp (hne hb').symm d hd c hc⟩
    have hU : ⋃ b' ∈ insert b F, S b' = S b ∪ ⋃ b' ∈ F, S b' := by
      rw [Finset.set_biUnion_insert]
    ext A
    rw [← configurationCountSeries_union hst hcomp' (hU ▸ fun c hc ↦ hpos c (hsub hc))
      (hU ▸ fun C ↦ (hfin C).subset fun c hc ↦ ⟨hsub hc.1, hc.2⟩),
      coeff_configurationCountSeries, coeff_configurationCountSeries, hU]

end Series

section Product

variable [AddCommGroup H] [CommRing R] {N : H →+ ℝ} {r : ι → ι → Prop} {cls : ι → H}
  {w : ι → ℕ → R} {β : Type*} {S : β → Set ι}

/-- **The generating series over mutually compatible blocks is the product over the blocks.** Let
`S b` be pairwise disjoint sets of candidates, mutually compatible: every candidate of `S b` is
compatible with every candidate of `S b'` for `b ≠ b'`, while candidates of one block need not be
compatible with each other. If the candidates have positive period `N`, finitely many below each
cutoff, then the generating series of the counts over `⋃ b, S b` is the infinite product of the
generating series of the counts over the blocks, in the period topology. -/
theorem hasProd_configurationCountSeries_iUnion (hdisj : Pairwise (Function.onFun Disjoint S))
    (hcomp : Pairwise fun b b' ↦ ∀ c ∈ S b, ∀ d ∈ S b', r c d)
    (hpos : ∀ c ∈ ⋃ b, S b, 0 < N (cls c))
    (hfin : ∀ C : ℝ, {c ∈ ⋃ b, S b | N (cls c) ≤ C}.Finite) :
    HasProd (fun b ↦ configurationCountSeries r cls w (s := S b)
        (fun c hc ↦ hpos c (Set.mem_iUnion_of_mem b hc))
        (fun C ↦ (hfin C).subset fun c hc ↦ ⟨Set.mem_iUnion_of_mem b hc.1, hc.2⟩))
      (configurationCountSeries r cls w hpos hfin) := by
  refine tendsto_nhds_iff.2 fun C ↦ ?_
  -- Below the cutoff `C`, only the finitely many blocks containing a candidate of period at most
  -- `C` matter: each candidate lies in at most one block.
  have hC : {b | ∃ c ∈ S b, N (cls c) ≤ C}.Finite := by
    refine ((hfin C).biUnion fun c _ ↦ Set.Subsingleton.finite (s := {b | c ∈ S b})
      fun b hb b' hb' ↦ by_contra fun h ↦ Set.disjoint_left.1 (hdisj h) hb hb').subset
      fun b ⟨c, hc, hcC⟩ ↦ Set.mem_iUnion₂.2 ⟨c, ⟨Set.mem_iUnion_of_mem b hc, hcC⟩, hc⟩
  filter_upwards [Filter.eventually_ge_atTop hC.toFinset] with F hF A hA
  rw [← configurationCountSeries_biUnion hdisj hcomp hpos hfin, coeff_configurationCountSeries,
    coeff_configurationCountSeries]
  refine configurationCount_eq_of_area_lt (fun c hc ↦ (hpos c hc).le)
    (Set.iUnion₂_subset_iUnion _ _) fun c hc hcF ↦ hA.trans_le (not_lt.1 fun hcC ↦ hcF ?_)
  obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hc
  exact Set.mem_iUnion₂.2 ⟨b, hF (hC.mem_toFinset.2 ⟨c, hb, hcC.le⟩), hb⟩

end Product

end TauCeti
