/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Bifurcation.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.PointConfigurationCount

/-!
# The count through points over a block of candidates carrying no points

Taubes's invariant of a class `A` with `d(A) = 2k` counts configurations of embedded
pseudoholomorphic curves through `k` generic points (`TauCeti.pointConfigurationCount`). The
square-zero tori `T` with `κ · T = 0` have index zero, so generic points avoid them, while they
may occur with any multiplicity. This file shows that such candidates split off the count through
the points: the count is the count through the points of the remaining candidates, convolved with
the count without points of the tori, which on a ray is a coefficient of the ray series.

* **Two blocks.** Let `s` and `t` be disjoint sets of candidates such that every candidate of `s`
  is compatible, in both orders, with every candidate of `t`, and let the candidates of `t` carry
  none of the points. A point configuration of `s ∪ t` is then the same as a point configuration
  of `s` together with a configuration of `t`: the components in `t` cover no point, so those in
  `s` cover all of them. For candidates of positive area `ω`, finitely many of area at most `ω A`,
  the count through the points over `s ∪ t` is the convolution
  (`TauCeti.pointConfigurationCount_union_eq_finsum`)

  `N^P_{s ∪ t}(A) = ∑ᶠ B, N^P_s(B) N_t(A - B)`.

  Without points this is `TauCeti.configurationCount_union_eq_finsum`.
* **On a ray.** If the classes of the candidates of `t` are multiples of a class `A₀` of positive
  area, only the classes `B = A - j • A₀` with `j • ω A₀ ≤ ω A` contribute, and the convolution is
  a finite sum over `j` (`TauCeti.pointConfigurationCount_union_eq_sum_range`). When `t` is a
  pairwise compatible family of tori with the four-twist weights, the count of `t` in class
  `j • A₀` is the `j`-th coefficient of its ray series `∏ f_(σ c, i c)(t ^ m c)`, so
  (`TauCeti.pointConfigurationCount_union_eq_sum_coeff_rayTorusWeightSeries`)

  `N^P_{s ∪ t}(A) = ∑_{j ≤ J} N^P_s(A - j • A₀) [t ^ j] ∏ f_(σ c, i c)(t ^ m c)`.

The candidates, their classes, point incidences, compatibility and weights are inputs here, as in
`TauCeti.Geometry.Symplectic.JHolomorphic.PointConfigurationCount`; that generic points avoid the
tori of index zero is a separate geometric theorem.

## Main results

* `TauCeti.pointConfigurationCount_union_eq_finsum`: the count through the points over a block
  carrying no points, compatible with the other candidates, is a convolution.
* `TauCeti.pointConfigurationCount_union_eq_sum_range`: the convolution for a block whose classes
  lie on a ray of positive area.
* `TauCeti.pointConfigurationCount_union_eq_sum_coeff_rayTorusWeightSeries`: the convolution with
  the coefficients of the ray series of a family of tori.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
-/

public section

open PowerSeries

namespace TauCeti

variable {ι H P R : Type*}

section Union

variable [AddCommGroup H] {r : ι → ι → Prop} {cls : ι → H} {pts : ι → Finset P} {s t : Set ι}
  {A B : H}

/-- A point configuration `m` of `s` in class `B` together with a configuration `n` of `t` in
class `A - B` is a point configuration of `s ∪ t` in class `A`, and splitting it along `s`
recovers `m` and `n`. -/
private theorem add_mem_pointConfigurations_union [DecidablePred (· ∈ s)] (hst : Disjoint s t)
    (hcomp : ∀ c ∈ s, ∀ d ∈ t, r c d ∧ r d c) {m n : ι →₀ ℕ}
    (hm : m ∈ pointConfigurations r cls pts s B)
    (hn : n ∈ compatibleConfigurations r cls t (A - B)) :
    m + n ∈ pointConfigurations r cls pts (s ∪ t) A ∧ (m + n).filter (· ∈ s) = m ∧
      (m + n).filter (· ∉ s) = n := by
  obtain ⟨hmn, hs, hns⟩ := add_mem_compatibleConfigurations_union hst subset_rfl
    (fun c hc d hd ↦ ⟨fun _ ↦ hd, fun _ ↦ hcomp c hc d hd⟩) (pointConfigurations_subset hm) hn
  refine ⟨mem_pointConfigurations.2 ⟨hmn, fun p ↦ ?_⟩, hs, hns⟩
  -- The components of `m` through the points are components of `m + n`.
  obtain ⟨c, hc, hpc⟩ := (mem_pointConfigurations.1 hm).2 p
  rw [← hs, Finsupp.support_filter, Finset.mem_filter] at hc
  exact ⟨c, hc.1, hpc⟩

/-- A point configuration of `s ∪ t`, where the candidates of `t` carry no points, splits into a
point configuration of `s` and a configuration of `t`. -/
private theorem filter_mem_pointConfigurations [DecidablePred (· ∈ s)]
    (hpts : ∀ d ∈ t, pts d = ∅) {l : ι →₀ ℕ} (hl : l ∈ pointConfigurations r cls pts (s ∪ t) A) :
    l.filter (· ∈ s) ∈ pointConfigurations r cls pts s
        (Finsupp.linearCombination ℕ cls (l.filter (· ∈ s))) ∧
      l.filter (· ∉ s) ∈ compatibleConfigurations r cls t
        (A - Finsupp.linearCombination ℕ cls (l.filter (· ∈ s))) := by
  obtain ⟨hl, hcov⟩ := mem_pointConfigurations.1 hl
  rw [mem_compatibleConfigurations] at hl
  have hsub (p : ι → Prop) [DecidablePred p] : ↑(l.filter p).support ⊆ (↑l.support : Set ι) :=
    fun d hd ↦ by
      rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hd
      exact hd.1
  refine ⟨mem_pointConfigurations.2
    ⟨mem_compatibleConfigurations.2 ⟨fun d hd ↦ ?_, hl.2.1.mono (hsub _), rfl⟩, fun p ↦ ?_⟩,
    mem_compatibleConfigurations.2 ⟨fun d hd ↦ ?_, hl.2.1.mono (hsub _), ?_⟩⟩
  · rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hd
    exact hd.2
  · -- The component through `p` lies in `s`, since the candidates of `t` carry no points.
    obtain ⟨c, hc, hpc⟩ := hcov p
    have hcs : c ∈ s := (hl.1 hc).resolve_right fun hct ↦ by simp [hpts c hct] at hpc
    exact ⟨c, by rw [Finsupp.support_filter, Finset.mem_filter]; exact ⟨hc, hcs⟩, hpc⟩
  · rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hd
    exact (hl.1 hd.1).resolve_left hd.2
  · rw [eq_sub_iff_add_eq', ← map_add, Finsupp.filter_add_filter_not, hl.2.2]

/-- Both parts of a point configuration of `s ∪ t` in class `A`, where the candidates of `t`
carry no points, have area at most `ω A`. So if the candidates have positive area, finitely many
of area at most `ω A`, the configurations of the two blocks in the classes of the parts are finite
in number. -/
private theorem finite_of_mem_pointConfigurations_union [DecidablePred (· ∈ s)] {ω : H →+ ℝ}
    (hpts : ∀ d ∈ t, pts d = ∅) (hpos : ∀ c ∈ s ∪ t, 0 < ω (cls c))
    (hfin : {c ∈ s ∪ t | ω (cls c) ≤ ω A}.Finite) {l : ι →₀ ℕ}
    (hl : l ∈ pointConfigurations r cls pts (s ∪ t) A) :
    (pointConfigurations r cls pts s
        (Finsupp.linearCombination ℕ cls (l.filter (· ∈ s)))).Finite ∧
      (compatibleConfigurations r cls t
        (A - Finsupp.linearCombination ℕ cls (l.filter (· ∈ s)))).Finite := by
  have hs : ∀ c ∈ s, 0 < ω (cls c) := fun c hc ↦ hpos c (Or.inl hc)
  have ht : ∀ c ∈ t, 0 < ω (cls c) := fun c hc ↦ hpos c (Or.inr hc)
  obtain ⟨hm, hn⟩ := filter_mem_pointConfigurations hpts hl
  have hm' := area_nonneg_of_mem_compatibleConfigurations (fun c hc ↦ (hs c hc).le)
    (pointConfigurations_subset hm)
  have hn' := area_nonneg_of_mem_compatibleConfigurations (fun c hc ↦ (ht c hc).le) hn
  rw [map_sub] at hn'
  exact ⟨finite_pointConfigurations hs (hfin.subset fun c hc ↦ ⟨Or.inl hc.1, by linarith [hc.2]⟩),
    finite_compatibleConfigurations ht
      (hfin.subset fun c hc ↦ ⟨Or.inr hc.1, by rw [map_sub] at hc; linarith [hc.2]⟩)⟩

variable [CommSemiring R] {w : ι → ℕ → R} {ω : H →+ ℝ}

/-- **The count through the points over a block carrying no points.** Let `s` and `t` be disjoint
sets of candidates such that every candidate of `s` is compatible, in both orders, with every
candidate of `t`, and such that the candidates of `t` carry none of the points. If the candidates
have positive area, finitely many of area at most `ω A`, then the count through the points in
class `A` over `s ∪ t` is the convolution `∑ᶠ B, N^P_s(B) N_t(A - B)` of the count through the
points over `s` with the count without points over `t`, a sum with finitely many nonzero terms. -/
theorem pointConfigurationCount_union_eq_finsum (hst : Disjoint s t)
    (hcomp : ∀ c ∈ s, ∀ d ∈ t, r c d ∧ r d c) (hpts : ∀ d ∈ t, pts d = ∅)
    (hpos : ∀ c ∈ s ∪ t, 0 < ω (cls c)) (hfin : {c ∈ s ∪ t | ω (cls c) ≤ ω A}.Finite) :
    pointConfigurationCount r cls pts w (s ∪ t) A =
      ∑ᶠ B, pointConfigurationCount r cls pts w s B * configurationCount r cls w t (A - B) := by
  classical
  have hF := finite_pointConfigurations (r := r) (pts := pts) hpos hfin
  -- The class of the part in `s` of a configuration.
  set κ : (ι →₀ ℕ) → H := fun l ↦ Finsupp.linearCombination ℕ cls (l.filter (· ∈ s))
  rw [pointConfigurationCount_eq_sum hF,
    ← Finset.sum_fiberwise_of_maps_to (g := κ) fun l hl ↦ Finset.mem_image_of_mem κ hl,
    finsum_eq_sum_of_support_subset (s := hF.toFinset.image κ) _ ?_]
  · -- Each fibre is in bijection with the pairs of configurations of the two blocks.
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨hsfin, htfin⟩ :=
      finite_of_mem_pointConfigurations_union hpts hpos hfin (hF.mem_toFinset.1 hl₀)
    rw [pointConfigurationCount_eq_sum hsfin, configurationCount_eq_sum htfin, Finset.sum_mul_sum,
      ← Finset.sum_product']
    refine Finset.sum_nbij' (fun l ↦ (l.filter (· ∈ s), l.filter (· ∉ s))) (fun p ↦ p.1 + p.2)
      (fun l hl ↦ ?_) (fun p hp ↦ ?_) (fun l _ ↦ Finsupp.filter_add_filter_not l _)
      (fun p hp ↦ ?_) fun l _ ↦
        (Finsupp.prod_filter_mul_prod_filter_not (f := l) (p := (· ∈ s)) w).symm
    · rw [Finset.mem_filter] at hl
      obtain ⟨hm, hn⟩ := filter_mem_pointConfigurations hpts (hF.mem_toFinset.1 hl.1)
      have hκ : Finsupp.linearCombination ℕ cls (l.filter (· ∈ s)) =
          Finsupp.linearCombination ℕ cls (l₀.filter (· ∈ s)) := hl.2
      rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, ← hκ]
      exact ⟨hm, hn⟩
    · rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp
      obtain ⟨hmn, hK, -⟩ := add_mem_pointConfigurations_union hst hcomp hp.1 hp.2
      refine Finset.mem_filter.2 ⟨hF.mem_toFinset.2 hmn, ?_⟩
      simp only [κ, hK]
      exact (mem_compatibleConfigurations.1 (pointConfigurations_subset hp.1)).2.2
    · rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hp
      obtain ⟨-, hK, hnK⟩ := add_mem_pointConfigurations_union hst hcomp hp.1 hp.2
      exact Prod.ext hK hnK
  · -- Only the classes of the parts in `s` of point configurations contribute.
    intro B hB
    rw [Function.mem_support, pointConfigurationCount_def, configurationCount_def] at hB
    obtain ⟨m, hm, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero (left_ne_zero_of_mul hB)
    obtain ⟨n, hn, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero (right_ne_zero_of_mul hB)
    obtain ⟨hmn, hK, -⟩ := add_mem_pointConfigurations_union hst hcomp hm hn
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨m + n, hF.mem_toFinset.2 hmn, ?_⟩)
    simp only [κ, hK]
    exact (mem_compatibleConfigurations.1 (pointConfigurations_subset hm)).2.2

/-- **The count through the points over a block on a ray.** Under the hypotheses of
`TauCeti.pointConfigurationCount_union_eq_finsum`, let the classes of the candidates of `t` be
multiples of a class `A₀` of positive area. Then for every `J` with `ω A < (J + 1) ω A₀`, the count
through the points in class `A` over `s ∪ t` is
`∑_{j ≤ J} N^P_s(A - j • A₀) N_t(j • A₀)`. -/
theorem pointConfigurationCount_union_eq_sum_range (hst : Disjoint s t)
    (hcomp : ∀ c ∈ s, ∀ d ∈ t, r c d ∧ r d c) (hpts : ∀ d ∈ t, pts d = ∅)
    (hpos : ∀ c ∈ s ∪ t, 0 < ω (cls c)) (hfin : {c ∈ s ∪ t | ω (cls c) ≤ ω A}.Finite)
    {A₀ : H} (hcls : ∀ c ∈ t, cls c ∈ AddSubmonoid.multiples A₀) (hA₀ : 0 < ω A₀) {J : ℕ}
    (hJ : ω A < (J + 1) * ω A₀) :
    pointConfigurationCount r cls pts w (s ∪ t) A =
      ∑ j ∈ Finset.range (J + 1), pointConfigurationCount r cls pts w s (A - j • A₀) *
        configurationCount r cls w t (j • A₀) := by
  classical
  have hω (j : ℕ) : ω (A - j • A₀) = ω A - j * ω A₀ := by rw [map_sub, map_nsmul, nsmul_eq_mul]
  rw [pointConfigurationCount_union_eq_finsum hst hcomp hpts hpos hfin,
    finsum_eq_sum_of_support_subset (s := (Finset.range (J + 1)).image fun j ↦ A - j • A₀) _ ?_,
    Finset.sum_image fun j _ j' _ h ↦ by
      have := congrArg ω h
      rw [hω, hω] at this
      exact_mod_cast mul_right_cancel₀ hA₀.ne' (sub_right_injective this)]
  · simp only [sub_sub_cancel]
  · -- A contributing class `B` has `A - B = j • A₀` with `0 ≤ ω B = ω A - j ω A₀`.
    intro B hB
    rw [Function.mem_support] at hB
    have hAB : A - B ∈ AddSubmonoid.multiples A₀ :=
      by_contra fun h ↦ right_ne_zero_of_mul hB (configurationCount_eq_zero_of_notMem hcls h)
    obtain ⟨j, hj⟩ := (AddSubmonoid.mem_multiples_iff _ _).1 hAB
    have hB' : B = A - j • A₀ := by rw [hj, sub_sub_cancel]
    have hBnonneg : 0 ≤ ω B := not_lt.1 fun h ↦ left_ne_zero_of_mul hB
      (pointConfigurationCount_eq_zero_of_area_neg (fun c hc ↦ (hpos c (Or.inl hc)).le) h)
    rw [hB', hω] at hBnonneg
    have hjJ : (j : ℝ) < J + 1 := lt_of_mul_lt_mul_right (by linarith) hA₀.le
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_range.2 ?_, hB'.symm⟩)
    exact_mod_cast hjJ

end Union

section Ray

variable [AddCommGroup H] {r : ι → ι → Prop} {cls : ι → H} {pts : ι → Finset P} {s t : Set ι}
  {A A₀ : H} {ω : H →+ ℝ} {w : ι → ℕ → ℤ} {m : ι → ℕ+} {σ : ι → Bool} {i : ι → Fin 4}

/-- **The count through the points with tori on a ray.** Let `s` and `t` be disjoint sets of
candidates such that every candidate of `s` is compatible, in both orders, with every candidate of
`t`, where `t` is a pairwise compatible family of tori carrying none of the points, the torus `c`
having class `m c • A₀` for a class `A₀` of positive area and the four-twist weights
`w c = w_(σ c, i c)`. Let the candidates of `s` have positive area, finitely many of area at most
`ω A`. Then for every `J` with `ω A < (J + 1) ω A₀` and every finite subfamily `F` of `t`
containing the tori of class at most `J • A₀`, the count through the points in class `A` over
`s ∪ t` is `∑_{j ≤ J} N^P_s(A - j • A₀) [t ^ j] ∏_{c ∈ F} f_(σ c, i c)(t ^ m c)`. -/
theorem pointConfigurationCount_union_eq_sum_coeff_rayTorusWeightSeries (hst : Disjoint s t)
    (hcomp : ∀ c ∈ s, ∀ d ∈ t, r c d ∧ r d c) (hpts : ∀ d ∈ t, pts d = ∅)
    (hpos : ∀ c ∈ s, 0 < ω (cls c)) (hfin : {c ∈ s | ω (cls c) ≤ ω A}.Finite)
    (ht : t.Pairwise r) (hcls : ∀ c ∈ t, cls c = (m c : ℕ) • A₀) (hA₀ : 0 < ω A₀)
    (hw : ∀ c ∈ t, w c = torusWeight (σ c) (i c)) {F : Finset ι} (hFt : ↑F ⊆ t) {J : ℕ}
    (hJ : ω A < (J + 1) * ω A₀) (hF : ∀ c ∈ t, (m c : ℕ) ≤ J → c ∈ F) :
    pointConfigurationCount r cls pts w (s ∪ t) A =
      ∑ j ∈ Finset.range (J + 1),
        pointConfigurationCount r cls pts w s (A - j • A₀) *
          coeff j (rayTorusWeightSeries F m σ i) := by
  have hωt (c : ι) (hc : c ∈ t) : ω (cls c) = (m c : ℕ) * ω A₀ := by
    rw [hcls c hc, map_nsmul, nsmul_eq_mul]
  -- A class of positive area is not torsion.
  have hinj : Function.Injective fun n : ℕ ↦ n • A₀ := fun j j' h ↦ by
    have := congrArg ω h
    simp only [map_nsmul, nsmul_eq_mul] at this
    exact_mod_cast mul_right_cancel₀ hA₀.ne' this
  -- The tori have positive area, and those of area at most `ω A` lie in `F`.
  have hpos' : ∀ c ∈ s ∪ t, 0 < ω (cls c) := by
    rintro c (hc | hc)
    · exact hpos c hc
    · rw [hωt c hc]
      exact mul_pos (by exact_mod_cast (m c).pos) hA₀
  have hfin' : {c ∈ s ∪ t | ω (cls c) ≤ ω A}.Finite := by
    refine (hfin.union F.finite_toSet).subset ?_
    rintro c ⟨hc | hc, hcA⟩
    · exact Or.inl ⟨hc, hcA⟩
    · refine Or.inr (hF c hc (Nat.lt_succ_iff.1 ?_))
      rw [hωt c hc] at hcA
      exact_mod_cast lt_of_mul_lt_mul_right (hcA.trans_lt hJ) hA₀.le
  rw [pointConfigurationCount_union_eq_sum_range hst hcomp hpts hpos' hfin'
    (fun c hc ↦ (AddSubmonoid.mem_multiples_iff _ _).2 ⟨m c, (hcls c hc).symm⟩) hA₀ hJ]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [configurationCount_eq_coeff_rayTorusWeightSeries ht hcls hinj hw hFt
    fun c hc hcj ↦ hF c hc (hcj.trans (Finset.mem_range_succ_iff.1 hj))]

end Ray

end TauCeti
