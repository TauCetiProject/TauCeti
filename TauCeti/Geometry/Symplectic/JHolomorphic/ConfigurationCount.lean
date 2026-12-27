/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.TorusWeight
public import TauCeti.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.RingTheory.NovikovSeries.PowerSeries
import TauCeti.Algebra.BigOperators.Finsupp.EquivMapDomain

/-!
# Weighted counts of compatible configurations of pseudoholomorphic curves

In Taubes's count of embedded pseudoholomorphic curves in a symplectic four-manifold, a
configuration in a class `A` is a finite set of distinct embedded connected pseudoholomorphic
images `C_a`, mutually disjoint, with positive multiplicities `l_a` and `∑ l_a [C_a] = A`. Each
component contributes a weight depending on the image and its multiplicity: for an embedded
square-zero torus the coefficient `[t ^ l] f_label(C)` of its local series
(`TauCeti.torusWeight`), for an ordinary component the sign of its determinant line. A
configuration contributes the product of these weights, and the count in class `A` is their
sum over all configurations.

This file sets up that sum for an arbitrary type `ι` of candidate images. An image `c` has a
class `cls c` in an additive monoid `H` (the integral homology), compatibility of two distinct
images is a relation `r` (disjointness of the images), and `w c k` is the weight of `c` taken
with multiplicity `k`. A configuration is a multiplicity assignment `l : ι →₀ ℕ` whose support
lies in a set `s` of admissible candidates and consists of pairwise compatible images, with
total class `∑ l c • cls c = A` (`TauCeti.compatibleConfigurations`). Its weight is
`l.prod w = ∏ c ∈ l.support, w c (l c)`, and `TauCeti.configurationCount` is the sum of these
weights. Point-incidence conditions are not part of the definition: this is the count in
classes of index zero, which carry no point constraints, such as the classes on a square-zero
ray and the pullback classes of a surface mapping torus.

Given a symplectic area `ω : H →+ ℝ` that is nonnegative on the candidates, every configuration
in class `A` uses only candidates of area at most `ω A`, so discarding the candidates of larger
area does not change the count (`TauCeti.configurationCount_eq_of_area_lt`), and the count
vanishes in classes of negative area. If `ω` is positive on the candidates, the multiplicities
are bounded as well. Hence there are finitely many configurations as soon as there are finitely
many candidates of area at most `ω A` (`TauCeti.finite_compatibleConfigurations`), and the
empty configuration is the only one in class `0` (`TauCeti.configurationCount_zero`). For
the same reason the count vanishes in every nonzero class of nonpositive area
(`TauCeti.configurationCount_eq_zero_of_area_nonpos`), in particular in every nonzero torsion
class (`TauCeti.configurationCount_eq_zero_of_isOfFinAddOrder`): a torsion class has zero area
but is not the class of the empty configuration. The class of a configuration lies in every
additive submonoid containing the classes of the candidates, so the count vanishes outside such a
submonoid (`TauCeti.configurationCount_eq_zero_of_notMem`).

With an intersection form `B` on `H`, intersection numbers with the class of a configuration
expand over its components (`TauCeti.apply_eq_sum_of_mem_compatibleConfigurations`). This gives
two further vanishing theorems. If `S` is a candidate of self-intersection at least `-1`, such as
an exceptional sphere, which other candidates meet nonnegatively, then `A · S ≥ l S (S · S)`
(`TauCeti.mul_apply_self_le_apply_of_mem_compatibleConfigurations`), so `A · S ≥ -1` whenever
`S` occurs at most once (`TauCeti.neg_one_le_apply_of_mem_compatibleConfigurations`). Hence if
`S` counts only with multiplicity one, the count vanishes in every class `A` with `A · S < -1`,
that is, in every class that is not good
(`TauCeti.configurationCount_eq_zero_of_apply_lt_neg_one`). If compatible candidates have
intersection number zero, a component `c` of a configuration in class `A` satisfies
`A · c = l c (c · c)` (`TauCeti.apply_eq_mul_apply_self_of_mem_compatibleConfigurations`), so the
virtual dimension `d(A) = A · A - κ · A` is `∑ l c (d(c) + (l c - 1) c · c)`. When the repeated
components are square-zero and orthogonal to `κ`, like square-zero tori, this is the sum of
`d(c)` over the components of multiplicity one. If every candidate has nonnegative virtual
dimension and only candidates of nonnegative square occur with higher multiplicity, then
`d(A) ≥ 0` (`TauCeti.apply_self_sub_apply_canonical_nonneg_of_mem_compatibleConfigurations`).
Hence if only candidates of nonnegative square count with higher multiplicity, the count vanishes
in classes of negative virtual dimension
(`TauCeti.configurationCount_eq_zero_of_apply_self_sub_apply_canonical_neg`).

On the ray of a class `A₀` that is not torsion, let `T` be a set of tori with classes
`m c • A₀`. If `A₀ · A₀ = 0`, then distinct images of `T` have intersection number zero, so
positivity of intersections makes them pairwise disjoint
(`LinearMap.BilinForm.pairwise_of_apply_self_eq_zero`). For pairwise compatible `T` the
configurations of class `j • A₀` supported in `T` are exactly the assignments of the weighted
antidiagonal `Finset.weightedFinsuppAntidiag` used by the ray series, so the count is the
`j`-th coefficient of the product of the local series at `t ^ m c`
(`TauCeti.configurationCount_eq_coeff_rayTorusWeightSeries`), and the generating series of the
ray counts is the infinite product `∏_C f_label(C)(t ^ m_C)`
(`TauCeti.mk_configurationCount_eq_tprod`). A total class on the ray does not force the
components of a configuration onto the ray. The count over all candidates agrees with the ray
count in class `j • A₀` under the additional hypothesis that every configuration of that class
consists of ray tori (`TauCeti.configurationCount_eq_of_forall_support_subset`).

For the orbit tori of a surface mapping torus, which are pairwise disjoint and do not lie on a
single ray, the counts are collected over all classes at once. If the candidates have positive
period `N : H →+ ℝ`, for instance the symplectic area, with finitely many below each cutoff, then
only finitely many classes below each cutoff have a nonzero count
(`TauCeti.finite_setOf_configurationCount_ne_zero_lt`), so the counts are the coefficients of a
Novikov series `∑_A Gr(A) e^A`, the generating series `TauCeti.configurationCountSeries`. Adding
to a finite family of pairwise compatible candidates one more candidate `c` multiplies the
generating series by its local series at `e ^ cls c`, so for finitely many candidates the counts
are the coefficients of the product of their local series
(`TauCeti.configurationCount_eq_coeff_prod_ofPowerSeries`). Below each cutoff only finitely many
candidates matter, so for a pairwise compatible family the generating series is the infinite
product `∏_c f c (e ^ cls c)` of the local series in the period topology
(`TauCeti.hasProd_ofPowerSeries_configurationCountSeries`).

The candidate images, their classes, labels and weights, the area bounds and the positivity of
intersections are inputs here; the geometric theorems supplying them are separate.

## Main declarations

* `TauCeti.compatibleConfigurations r cls s A`: the configurations in class `A` of pairwise
  compatible candidates from `s`.
* `TauCeti.configurationCount r cls w s A`: the sum of the weights `l.prod w` of these
  configurations.
* `TauCeti.finite_compatibleConfigurations`: finiteness of the configurations of a class.
* `TauCeti.add_mem_compatibleConfigurations_union`: a configuration of `K` and one of candidates
  compatible with `K` add up to a configuration of the union, from which they are recovered.
* `TauCeti.configurationCount_zero`, `TauCeti.configurationCount_eq_zero_of_area_neg`: the
  counts in class zero and in classes of negative area.
* `TauCeti.configurationCount_empty`: the counts with no candidates.
* `TauCeti.configurationCount_eq_zero_of_notMem`: the count vanishes outside an additive submonoid
  containing the classes of the candidates.
* `TauCeti.compatibleConfigurations_image_equiv`: relabeling the candidates along a bijection
  carries configurations to configurations.
* `TauCeti.configurationCount_image_equiv`, `TauCeti.configurationCount_insert_eq_insert`,
  `TauCeti.configurationCount_insert_insert_eq_insert_insert`: the count does not change when the
  candidates are relabeled, or one or two of them are replaced, keeping classes, weights and
  compatibility.
* `TauCeti.configurationCount_eq_zero_of_area_nonpos`,
  `TauCeti.configurationCount_eq_zero_of_isOfFinAddOrder`: vanishing in nonzero classes of
  nonpositive area and in nonzero torsion classes.
* `TauCeti.map_eq_sum_of_mem_compatibleConfigurations`: the value of an additive map on the class
  of a configuration, expanded over the components.
* `TauCeti.apply_eq_sum_of_mem_compatibleConfigurations`,
  `TauCeti.apply_eq_sum_of_mem_compatibleConfigurations'`: the pairing of the class of a
  configuration with any class, in either slot, expanded over the components.
* `TauCeti.mul_apply_self_le_apply_of_mem_compatibleConfigurations`,
  `TauCeti.neg_one_le_apply_of_mem_compatibleConfigurations`: the bound at a candidate met
  nonnegatively by all others.
* `TauCeti.apply_eq_zero_of_mem_compatibleConfigurations`: if the class of a configuration not
  containing such a candidate is orthogonal to it, so is every component.
* `TauCeti.apply_eq_mul_apply_self_of_mem_compatibleConfigurations`,
  `TauCeti.apply_self_sub_apply_canonical_eq_sum_of_mem_compatibleConfigurations`,
  `TauCeti.apply_self_sub_apply_canonical_eq_sum_filter_of_mem_compatibleConfigurations`,
  `TauCeti.apply_self_sub_apply_canonical_nonneg_of_mem_compatibleConfigurations`: intersection
  numbers and virtual dimension of the class of a configuration.
* `TauCeti.prod_eq_zero_of_mem_compatibleConfigurations_of_apply_lt_neg_one`,
  `TauCeti.configurationCount_eq_zero_of_apply_lt_neg_one`: vanishing of the weights and of the
  count in a class that is not good.
* `TauCeti.configurationCount_eq_zero_of_apply_self_sub_apply_canonical_neg`: vanishing in negative
  virtual dimension.
* `TauCeti.configurationCount_eq_of_area_lt`: candidates of area larger than `ω A` do not
  contribute.
* `TauCeti.configurationCount_eq_of_forall_support_subset`: the conditional comparison of the
  counts over two candidate sets.
* `LinearMap.BilinForm.pairwise_of_apply_self_eq_zero`: under positivity of intersections, tori
  on a square-zero ray are pairwise compatible.
* `TauCeti.compatibleConfigurations_eq_weightedFinsuppAntidiag`,
  `TauCeti.configurationCount_eq_coeff_prod_expand`,
  `TauCeti.configurationCount_eq_coeff_rayTorusWeightSeries`,
  `TauCeti.mk_configurationCount_eq_tprod`: the ray count is computed by the ray series.
* `TauCeti.configurationCountSeries`: the generating series of the counts of all classes, as a
  Novikov series.
* `TauCeti.configurationCountSeries_empty`, `TauCeti.configurationCountSeries_singleton`: with no
  candidates the generating series is `1`; for a single candidate it is its local series.
* `TauCeti.configurationCount_eq_coeff_prod_ofPowerSeries`,
  `TauCeti.hasProd_ofPowerSeries_configurationCountSeries`: for pairwise compatible candidates,
  the generating series is the product of the local series.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
-/

public section

open PowerSeries

namespace TauCeti

variable {ι H R : Type*}

section Configuration

variable [AddCommMonoid H]

/-- The **compatible configurations** in class `A` of candidates from `s`: the multiplicity
assignments `l : ι →₀ ℕ` supported in `s`, whose support consists of pairwise `r`-compatible
candidates, with total class `∑ c, l c • cls c = A`. For pseudoholomorphic images `r` is
disjointness of the images. -/
def compatibleConfigurations (r : ι → ι → Prop) (cls : ι → H) (s : Set ι) (A : H) :
    Set (ι →₀ ℕ) :=
  {l | ↑l.support ⊆ s ∧ (↑l.support : Set ι).Pairwise r ∧ Finsupp.linearCombination ℕ cls l = A}

variable {r : ι → ι → Prop} {cls : ι → H} {s t : Set ι} {A : H} {l : ι →₀ ℕ}

@[simp]
theorem mem_compatibleConfigurations :
    l ∈ compatibleConfigurations r cls s A ↔
      ↑l.support ⊆ s ∧ (↑l.support : Set ι).Pairwise r ∧
        Finsupp.linearCombination ℕ cls l = A :=
  Iff.rfl

theorem compatibleConfigurations_mono (h : s ⊆ t) :
    compatibleConfigurations r cls s A ⊆ compatibleConfigurations r cls t A :=
  fun _ hl ↦ ⟨hl.1.trans h, hl.2⟩

/-- The configurations of the candidates of `s` satisfying `p` are the configurations of `s` all
of whose components satisfy `p`. -/
theorem mem_compatibleConfigurations_sep_iff {p : ι → Prop} :
    l ∈ compatibleConfigurations r cls {c ∈ s | p c} A ↔
      l ∈ compatibleConfigurations r cls s A ∧ ∀ c ∈ l.support, p c :=
  ⟨fun ⟨hsub, hl⟩ ↦ ⟨⟨fun _ hc ↦ (hsub hc).1, hl⟩, fun _ hc ↦ (hsub hc).2⟩,
    fun ⟨⟨hsub, hl⟩, hp⟩ ↦ ⟨fun c hc ↦ ⟨hsub hc, hp c hc⟩, hl⟩⟩

/-- The empty configuration has class zero. -/
theorem zero_mem_compatibleConfigurations_iff :
    0 ∈ compatibleConfigurations r cls s A ↔ A = 0 := by
  simp [eq_comm]

/-- The candidate `S` with multiplicity `k` is a configuration in the class `k • cls S`. -/
theorem single_mem_compatibleConfigurations_nsmul {S : ι} (hS : S ∈ s) (k : ℕ) :
    Finsupp.single S k ∈ compatibleConfigurations r cls s (k • cls S) := by
  have hsupp : (↑(Finsupp.single S k).support : Set ι) ⊆ {S} :=
    mod_cast Finsupp.support_single_subset
  exact mem_compatibleConfigurations.2
    ⟨hsupp.trans (Set.singleton_subset_iff.2 hS), (Set.pairwise_singleton S r).mono hsupp, by simp⟩

/-- Restricting the candidates to a subset `t` of `s` does not change the configurations in
class `A` if every configuration in class `A` from `s` is supported in `t`. -/
theorem compatibleConfigurations_eq_of_forall_support_subset (hts : t ⊆ s)
    (h : ∀ l ∈ compatibleConfigurations r cls s A, ↑l.support ⊆ t) :
    compatibleConfigurations r cls t A = compatibleConfigurations r cls s A :=
  (compatibleConfigurations_mono hts).antisymm fun l hl ↦ ⟨h l hl, hl.2⟩

/-- The class of a configuration is the sum of the classes of its components, counted with
multiplicity, indexed by the support. -/
theorem sum_support_smul_eq_of_mem_compatibleConfigurations
    (hl : l ∈ compatibleConfigurations r cls s A) :
    ∑ c : l.support, l c • cls c = A := by
  rw [← hl.2.2, Finsupp.linearCombination_eq_sum_coe_of_support_subset subset_rfl]

/-- The value of an additive map on the class of a configuration is the sum of its values on the
classes of the components, counted with multiplicity. -/
theorem map_eq_sum_of_mem_compatibleConfigurations {M : Type*} [AddCommMonoid M] (f : H →+ M)
    (hl : l ∈ compatibleConfigurations r cls s A) :
    f A = ∑ c ∈ l.support, l c • f (cls c) := by
  simp [← hl.2.2, Finsupp.linearCombination_apply, Finsupp.sum]

/-- If the classes of the candidates lie in an additive submonoid `S`, so does the class of every
configuration: there are no configurations in a class outside `S`. -/
theorem compatibleConfigurations_eq_empty_of_notMem {S : AddSubmonoid H}
    (hcls : ∀ c ∈ s, cls c ∈ S) (hA : A ∉ S) : compatibleConfigurations r cls s A = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hl ↦ hA <|
    sum_support_smul_eq_of_mem_compatibleConfigurations hl ▸
      S.sum_mem fun c _ ↦ S.nsmul_mem (hcls c (hl.1 c.property)) _

/-- A configuration has only one class: the configurations in distinct classes are disjoint. -/
theorem pairwise_disjoint_compatibleConfigurations :
    Pairwise (Function.onFun Disjoint (compatibleConfigurations r cls s)) := fun _ _ hAB ↦
  Set.disjoint_left.2 fun _ hA hB ↦ hAB (hA.2.2.symm.trans hB.2.2)

section Area

variable {ω : H →+ ℝ}

/-- The area of the class of a configuration is the sum of the areas of its components, counted
with multiplicity. -/
theorem area_eq_sum_of_mem_compatibleConfigurations
    (hl : l ∈ compatibleConfigurations r cls s A) :
    ω A = ∑ c ∈ l.support, (l c : ℝ) * ω (cls c) := by
  simp [map_eq_sum_of_mem_compatibleConfigurations ω hl, nsmul_eq_mul]

section Nonneg

variable (hnonneg : ∀ c ∈ s, 0 ≤ ω (cls c))
include hnonneg

/-- A class with a configuration of candidates of nonnegative area has nonnegative area. -/
theorem area_nonneg_of_mem_compatibleConfigurations
    (hl : l ∈ compatibleConfigurations r cls s A) : 0 ≤ ω A := by
  rw [area_eq_sum_of_mem_compatibleConfigurations hl]
  exact Finset.sum_nonneg fun c hc ↦ mul_nonneg (Nat.cast_nonneg _) (hnonneg c (hl.1 hc))

/-- In a configuration of candidates of nonnegative area, each component, counted with its
multiplicity, has area at most that of the total class. -/
theorem mul_area_le_of_mem_compatibleConfigurations
    (hl : l ∈ compatibleConfigurations r cls s A) (c : ι) : (l c : ℝ) * ω (cls c) ≤ ω A := by
  by_cases hc : c ∈ l.support
  · rw [area_eq_sum_of_mem_compatibleConfigurations hl]
    exact Finset.single_le_sum (f := fun c ↦ (l c : ℝ) * ω (cls c))
      (fun d hd ↦ mul_nonneg (Nat.cast_nonneg _) (hnonneg d (hl.1 hd))) hc
  · simpa [Finsupp.notMem_support_iff.1 hc] using
      area_nonneg_of_mem_compatibleConfigurations hnonneg hl

/-- In a configuration of candidates of nonnegative area, each component has area at most that
of the total class. -/
theorem area_le_of_mem_compatibleConfigurations
    (hl : l ∈ compatibleConfigurations r cls s A) {c : ι} (hc : c ∈ l.support) :
    ω (cls c) ≤ ω A := by
  have h1 : (1 : ℝ) ≤ l c := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hc)
  calc ω (cls c) ≤ (l c : ℝ) * ω (cls c) := le_mul_of_one_le_left (hnonneg c (hl.1 hc)) h1
    _ ≤ ω A := mul_area_le_of_mem_compatibleConfigurations hnonneg hl c

/-- There is no configuration in a class of negative area. -/
theorem compatibleConfigurations_eq_empty_of_area_neg (hA : ω A < 0) :
    compatibleConfigurations r cls s A = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hl ↦
    hA.not_ge (area_nonneg_of_mem_compatibleConfigurations hnonneg hl)

/-- **Finite cutoff**: candidates of area larger than that of `A` lie in no configuration in
class `A`. -/
theorem compatibleConfigurations_eq_of_area_lt (hts : t ⊆ s)
    (h : ∀ c ∈ s, c ∉ t → ω A < ω (cls c)) :
    compatibleConfigurations r cls t A = compatibleConfigurations r cls s A :=
  compatibleConfigurations_eq_of_forall_support_subset hts fun _ hl c hc ↦
    by_contra fun hct ↦
      (h c (hl.1 hc) hct).not_ge (area_le_of_mem_compatibleConfigurations hnonneg hl hc)

end Nonneg

variable (hpos : ∀ c ∈ s, 0 < ω (cls c))
include hpos

/-- **Finiteness below an area bound.** If the candidates have positive area and only finitely
many of them have area at most `C`, then only finitely many multiplicity assignments supported
in the candidates have total area at most `C`. -/
theorem finite_setOf_support_subset_area_le {C : ℝ} (hfin : {c ∈ s | ω (cls c) ≤ C}.Finite) :
    {l : ι →₀ ℕ | ↑l.support ⊆ s ∧ ω (Finsupp.linearCombination ℕ cls l) ≤ C}.Finite := by
  classical
  refine (hfin.toFinset.finsupp fun c ↦ Finset.range (⌊C / ω (cls c)⌋₊ + 1)).finite_toSet.subset
    fun l hl ↦ ?_
  -- With no compatibility condition, `l` is a configuration in its own class.
  have hl' : l ∈ compatibleConfigurations (fun _ _ ↦ True) cls s
      (Finsupp.linearCombination ℕ cls l) := ⟨hl.1, fun _ _ _ _ _ ↦ trivial, rfl⟩
  rw [Finset.mem_coe, Finset.mem_finsupp_iff]
  have hnonneg : ∀ c ∈ s, 0 ≤ ω (cls c) := fun c hc ↦ (hpos c hc).le
  refine ⟨fun c hc ↦ hfin.mem_toFinset.2
    ⟨hl.1 hc, (area_le_of_mem_compatibleConfigurations hnonneg hl' hc).trans hl.2⟩,
    fun c hc ↦ ?_⟩
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact Nat.le_floor ((le_div_iff₀ (hpos c (hfin.mem_toFinset.1 hc).1)).2
    ((mul_area_le_of_mem_compatibleConfigurations hnonneg hl' c).trans hl.2))

/-- **Finiteness of configurations.** If the candidates have positive area and only finitely
many of them have area at most `ω A`, then there are only finitely many configurations in
class `A`. -/
theorem finite_compatibleConfigurations (hfin : {c ∈ s | ω (cls c) ≤ ω A}.Finite) :
    (compatibleConfigurations r cls s A).Finite :=
  (finite_setOf_support_subset_area_le hpos hfin).subset fun _ hl ↦ ⟨hl.1, by rw [hl.2.2]⟩

/-- If the candidates have positive area, a configuration in a class of nonpositive area is
empty. -/
theorem eq_zero_of_mem_compatibleConfigurations_of_area_nonpos
    (hl : l ∈ compatibleConfigurations r cls s A) (hA : ω A ≤ 0) : l = 0 :=
  Finsupp.support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem fun c hc ↦
    (hpos c (hl.1 hc)).not_ge <|
      (area_le_of_mem_compatibleConfigurations (fun c hc ↦ (hpos c hc).le) hl hc).trans hA

/-- The empty configuration is the only configuration in class zero. -/
theorem compatibleConfigurations_zero : compatibleConfigurations r cls s 0 = {0} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨zero_mem_compatibleConfigurations_iff.2 rfl,
    fun _ hl ↦ eq_zero_of_mem_compatibleConfigurations_of_area_nonpos hpos hl (map_zero ω).le⟩

/-- If the candidates have positive area, there is no configuration in a nonzero class of
nonpositive area. -/
theorem compatibleConfigurations_eq_empty_of_area_nonpos (hA : ω A ≤ 0) (hA₀ : A ≠ 0) :
    compatibleConfigurations r cls s A = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hl ↦ hA₀ <| zero_mem_compatibleConfigurations_iff.1 <|
    eq_zero_of_mem_compatibleConfigurations_of_area_nonpos hpos hl hA ▸ hl

end Area

/-! ### The weighted count -/

variable [CommSemiring R]

variable (r cls) in
/-- The **weighted configuration count** in class `A`: the sum, over the compatible
configurations `l` in class `A` of candidates from `s`, of the products
`l.prod w = ∏ c ∈ l.support, w c (l c)` of the weights of their components, where `w c k` is the
weight of the candidate `c` taken with multiplicity `k`. This is a finite sum when there are
finitely many configurations (`TauCeti.finite_compatibleConfigurations`). In general `finsum`
sums the finitely many nonzero weights if only finitely many configurations have nonzero
weight, and its value is `0` by convention if infinitely many configurations have nonzero
weight. -/
noncomputable def configurationCount (w : ι → ℕ → R) (s : Set ι) (A : H) : R :=
  ∑ᶠ l ∈ compatibleConfigurations r cls s A, l.prod w

variable {w : ι → ℕ → R}

theorem configurationCount_def :
    configurationCount r cls w s A = ∑ᶠ l ∈ compatibleConfigurations r cls s A, l.prod w := by
  rw [configurationCount]

/-- When there are finitely many configurations, the count is a finite sum over them. -/
theorem configurationCount_eq_sum (h : (compatibleConfigurations r cls s A).Finite) :
    configurationCount r cls w s A = ∑ l ∈ h.toFinset, l.prod w := by
  rw [configurationCount_def, finsum_mem_eq_finite_toFinset_sum _ h]

/-- **Conditional comparison**: if every configuration in class `A` of candidates from `s` is
supported in `t ⊆ s`, then the counts over `t` and over `s` agree. -/
theorem configurationCount_eq_of_forall_support_subset (hts : t ⊆ s)
    (h : ∀ l ∈ compatibleConfigurations r cls s A, ↑l.support ⊆ t) :
    configurationCount r cls w t A = configurationCount r cls w s A := by
  rw [configurationCount_def, configurationCount_def,
    compatibleConfigurations_eq_of_forall_support_subset hts h]

/-- If the classes of the candidates lie in an additive submonoid `S`, the count vanishes in every
class outside `S`. -/
theorem configurationCount_eq_zero_of_notMem {S : AddSubmonoid H} (hcls : ∀ c ∈ s, cls c ∈ S)
    (hA : A ∉ S) : configurationCount r cls w s A = 0 := by
  rw [configurationCount_def, compatibleConfigurations_eq_empty_of_notMem hcls hA,
    finsum_mem_empty]

section Relabel

variable {κ : Type*} {r' : κ → κ → Prop} {cls' : κ → H} {w' : κ → ℕ → R}

/-- **Relabeling the candidates of configurations.** If a bijection `σ` of two types of candidates
preserves, on `s`, the mutual compatibility of distinct candidates and their classes, then
relabeling along `σ` carries the configurations of candidates from `s` onto those of candidates from
`σ '' s`. -/
theorem compatibleConfigurations_image_equiv (σ : ι ≃ κ)
    (hr : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → (r' (σ c) (σ d) ∧ r' (σ d) (σ c) ↔ r c d ∧ r d c))
    (hcls : ∀ c ∈ s, cls' (σ c) = cls c) :
    compatibleConfigurations r' cls' (σ '' s) A =
      Finsupp.equivMapDomain σ '' compatibleConfigurations r cls s A := by
  classical
  -- The pairwise compatibility of a set of candidates of `s` is unchanged by `σ`.
  have hpair {S : Set ι} (hS : S ⊆ s) : (σ '' S).Pairwise r' ↔ S.Pairwise r := by
    refine ⟨fun h c hc d hd hcd ↦ ?_, ?_⟩
    · exact ((hr c (hS hc) d (hS hd) hcd).1
        ⟨h (Set.mem_image_of_mem σ hc) (Set.mem_image_of_mem σ hd) (σ.injective.ne hcd),
          h (Set.mem_image_of_mem σ hd) (Set.mem_image_of_mem σ hc)
            (σ.injective.ne hcd.symm)⟩).1
    · rintro h _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hcd
      have hcd' : c ≠ d := fun h ↦ hcd (h ▸ rfl)
      exact ((hr c (hS hc) d (hS hd) hcd').2 ⟨h hc hd hcd', h hd hc hcd'.symm⟩).1
  -- Relabeling a configuration relabels its support.
  have hsupp' (l : ι →₀ ℕ) :
      (↑(Finsupp.equivMapDomain σ l).support : Set κ) = σ '' l.support := by
    ext; simp [Equiv.image_eq_preimage_symm]
  have hmem (l : ι →₀ ℕ) : Finsupp.equivMapDomain σ l ∈
      compatibleConfigurations r' cls' (σ '' s) A ↔ l ∈ compatibleConfigurations r cls s A := by
    rw [mem_compatibleConfigurations, mem_compatibleConfigurations, hsupp',
      Set.image_subset_image_iff σ.injective]
    refine and_congr_right fun hsupp ↦ and_congr (hpair hsupp) (Eq.congr_left ?_)
    rw [Finsupp.linearCombination_equivMapDomain, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun c hc ↦ by rw [Function.comp_apply, hcls c (hsupp hc)]
  ext l
  obtain ⟨l, rfl⟩ := (Finsupp.equivCongrLeft (M := ℕ) σ).surjective l
  exact (hmem l).trans
    ((Finsupp.equivCongrLeft (M := ℕ) σ).injective.mem_set_image (a := l)).symm

/-- **Relabeling the candidates.** If a bijection `σ` of two types of candidates preserves, on `s`,
the mutual compatibility of distinct candidates, their classes and their weights, then the count of
the candidates `σ '' s` is that of `s`: `σ` carries the configurations of `s` bijectively to those
of `σ '' s`, with the same weights. -/
theorem configurationCount_image_equiv (σ : ι ≃ κ)
    (hr : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → (r' (σ c) (σ d) ∧ r' (σ d) (σ c) ↔ r c d ∧ r d c))
    (hcls : ∀ c ∈ s, cls' (σ c) = cls c) (hw : ∀ c ∈ s, w' (σ c) = w c) :
    configurationCount r' cls' w' (σ '' s) A = configurationCount r cls w s A := by
  rw [configurationCount_def, configurationCount_def,
    compatibleConfigurations_image_equiv σ hr hcls]
  exact finsum_mem_image_equivMapDomain_prod σ (fun l hl ↦ hl.1) hw

end Relabel

/-- **Replacing a candidate by an equivalent one.** If `c` and `c'` lie outside `s` and have the
same class, the same weights and the same compatibility with the candidates of `s`, then the
counts of `insert c' s` and of `insert c s` agree. -/
theorem configurationCount_insert_eq_insert {c c' : ι} (hc : c ∉ s) (hc' : c' ∉ s)
    (hcls : cls c' = cls c) (hw : w c' = w c) (hcomp : ∀ d ∈ s, r c' d ∧ r d c' ↔ r c d ∧ r d c) :
    configurationCount r cls w (insert c' s) A = configurationCount r cls w (insert c s) A := by
  classical
  -- The transposition of `c` and `c'` fixes `s` and carries `insert c s` to `insert c' s`.
  have hσ : ∀ d ∈ s, Equiv.swap c c' d = d := fun d hd ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hc (h ▸ hd)) fun h ↦ hc' (h ▸ hd)
  have himage : Equiv.swap c c' '' insert c s = insert c' s := by
    rw [Set.image_insert_eq, Equiv.swap_apply_left]
    exact congrArg _ ((Set.image_congr hσ).trans (Set.image_id' s))
  rw [← himage]
  refine configurationCount_image_equiv _ ?_ ?_ ?_
  · rintro d (rfl | hd) e (rfl | he) hde
    · exact absurd rfl hde
    · rw [Equiv.swap_apply_left, hσ e he]
      exact hcomp e he
    · rw [Equiv.swap_apply_left, hσ d hd, and_comm, and_comm (a := r d _)]
      exact hcomp d hd
    · rw [hσ d hd, hσ e he]
  · rintro d (rfl | hd)
    · rw [Equiv.swap_apply_left, hcls]
    · rw [hσ d hd]
  · rintro d (rfl | hd)
    · rw [Equiv.swap_apply_left, hw]
    · rw [hσ d hd]

/-- **Replacing two candidates at once.** Let `c`, `d` and `c'`, `d'` lie outside `s`, with `c`
different from `d` and `c'` different from `d'`. If `c'` has the class, the weights and the
compatibility with the candidates of `s` of `c`, `d'` has those of `d`, and `c'` and `d'` are
compatible exactly when `c` and `d` are, then the counts of `insert c' (insert d' s)` and of
`insert c (insert d s)` agree. Unlike two successive applications of
`TauCeti.configurationCount_insert_eq_insert`, this needs no comparison of `c'` with `d` or of `c`
with `d'`: the two pairs may overlap. -/
theorem configurationCount_insert_insert_eq_insert_insert {c c' d d' : ι} (hc : c ∉ s)
    (hc' : c' ∉ s) (hd : d ∉ s) (hd' : d' ∉ s) (hcd : c ≠ d) (hc'd' : c' ≠ d')
    (hclsc : cls c' = cls c) (hclsd : cls d' = cls d) (hwc : w c' = w c) (hwd : w d' = w d)
    (hcompc : ∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c)
    (hcompd : ∀ e ∈ s, r d' e ∧ r e d' ↔ r d e ∧ r e d) (hr : r c' d' ∧ r d' c' ↔ r c d ∧ r d c) :
    configurationCount r cls w (insert c' (insert d' s)) A =
      configurationCount r cls w (insert c (insert d s)) A := by
  classical
  -- A permutation fixing `s` and carrying `c` to `c'` and `d` to `d'`: the product of the
  -- transpositions of `c`, `c'` and of `d`, `d'`, in an order that depends on whether `c' = d`.
  have hfix : ∀ e ∈ s, ∀ {a b : ι}, a ∉ s → b ∉ s → Equiv.swap a b e = e := fun e he _ _ ha hb ↦
    Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem he ha) (ne_of_mem_of_not_mem he hb)
  obtain ⟨σ, hσc, hσd, hσ⟩ : ∃ σ : Equiv.Perm ι, σ c = c' ∧ σ d = d' ∧ ∀ e ∈ s, σ e = e := by
    by_cases hc'd : c' = d
    · subst hc'd
      by_cases hcd' : c = d'
      · -- The pairs are exchanged: one transposition suffices.
        subst hcd'
        exact ⟨Equiv.swap c c', Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _,
          fun e he ↦ hfix e he hc hc'⟩
      · refine ⟨(Equiv.swap c' d').trans (Equiv.swap c c'), ?_, ?_, fun e he ↦ ?_⟩
        · simp [Equiv.swap_apply_of_ne_of_ne hcd hcd']
        · simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hcd') hc'd'.symm]
        · rw [Equiv.trans_apply, hfix e he hc' hd', hfix e he hc hc']
    · refine ⟨(Equiv.swap c c').trans (Equiv.swap d d'), ?_, ?_, fun e he ↦ ?_⟩
      · simp [Equiv.swap_apply_of_ne_of_ne hc'd hc'd']
      · simp [Equiv.swap_apply_of_ne_of_ne hcd.symm (Ne.symm hc'd)]
      · rw [Equiv.trans_apply, hfix e he hc hc', hfix e he hd hd']
  have himage : σ '' insert c (insert d s) = insert c' (insert d' s) := by
    rw [Set.image_insert_eq, Set.image_insert_eq, hσc, hσd]
    exact congrArg _ (congrArg _ ((Set.image_congr hσ).trans (Set.image_id' s)))
  rw [← himage]
  refine configurationCount_image_equiv _ ?_ ?_ ?_
  · rintro e (rfl | rfl | he) e' (rfl | rfl | he') hee'
    · exact absurd rfl hee'
    · rw [hσc, hσd]
      exact hr
    · rw [hσc, hσ e' he']
      exact hcompc e' he'
    · rw [hσd, hσc]
      exact and_comm.trans (hr.trans and_comm)
    · exact absurd rfl hee'
    · rw [hσd, hσ e' he']
      exact hcompd e' he'
    · rw [hσ e he, hσc]
      exact and_comm.trans ((hcompc e he).trans and_comm)
    · rw [hσ e he, hσd]
      exact and_comm.trans ((hcompd e he).trans and_comm)
    · rw [hσ e he, hσ e' he']
  · rintro e (rfl | rfl | he)
    · rw [hσc, hclsc]
    · rw [hσd, hclsd]
    · rw [hσ e he]
  · rintro e (rfl | rfl | he)
    · rw [hσc, hwc]
    · rw [hσd, hwd]
    · rw [hσ e he]

section Area

variable {ω : H →+ ℝ}

/-- The count in class zero is `1`, the weight of the empty configuration. -/
theorem configurationCount_zero (hpos : ∀ c ∈ s, 0 < ω (cls c)) :
    configurationCount r cls w s 0 = 1 := by
  rw [configurationCount_def, compatibleConfigurations_zero hpos, finsum_mem_singleton,
    Finsupp.prod_zero_index]

/-- If the candidates have positive area, the count vanishes in nonzero classes of nonpositive
area. -/
theorem configurationCount_eq_zero_of_area_nonpos (hpos : ∀ c ∈ s, 0 < ω (cls c))
    (hA : ω A ≤ 0) (hA₀ : A ≠ 0) : configurationCount r cls w s A = 0 := by
  rw [configurationCount_def, compatibleConfigurations_eq_empty_of_area_nonpos hpos hA hA₀,
    finsum_mem_empty]

/-- If the candidates have positive area, the count vanishes in every nonzero torsion class. -/
theorem configurationCount_eq_zero_of_isOfFinAddOrder (hpos : ∀ c ∈ s, 0 < ω (cls c))
    (hA : IsOfFinAddOrder A) (hA₀ : A ≠ 0) : configurationCount r cls w s A = 0 :=
  configurationCount_eq_zero_of_area_nonpos hpos (ω.isOfFinAddOrder hA).eq_zero'.le hA₀

variable (hnonneg : ∀ c ∈ s, 0 ≤ ω (cls c))
include hnonneg

/-- The count vanishes in classes of negative area. -/
theorem configurationCount_eq_zero_of_area_neg (hA : ω A < 0) :
    configurationCount r cls w s A = 0 := by
  rw [configurationCount_def, compatibleConfigurations_eq_empty_of_area_neg hnonneg hA,
    finsum_mem_empty]

/-- **Finite cutoff**: discarding candidates of area larger than that of `A` does not change
the count in class `A`. -/
theorem configurationCount_eq_of_area_lt (hts : t ⊆ s) (h : ∀ c ∈ s, c ∉ t → ω A < ω (cls c)) :
    configurationCount r cls w t A = configurationCount r cls w s A := by
  rw [configurationCount_def, configurationCount_def,
    compatibleConfigurations_eq_of_area_lt hnonneg hts h]

end Area

/-- With no candidates, the empty configuration in class zero is the only configuration. -/
@[simp]
theorem configurationCount_empty [DecidableEq H] (A : H) :
    configurationCount r cls w ∅ A = if A = 0 then 1 else 0 := by
  split_ifs with hA
  · rw [hA]
    exact configurationCount_zero (ω := 0) fun _ hc ↦ hc.elim
  · rw [configurationCount_def, finsum_mem_eq_zero_of_forall_eq_zero]
    rintro l ⟨hl, -, hlA⟩
    rw [Finsupp.support_eq_empty.1 (Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hl)),
      map_zero] at hlA
    exact absurd hlA.symm hA

end Configuration

section Union

variable [AddCommGroup H] {r : ι → ι → Prop} {cls : ι → H} {K s U : Set ι} {A B : H}

/-- A configuration `m` of the cluster `K` together with a configuration `n` of the candidates
`U` compatible with `K` is a configuration of `K ∪ s`, and splitting it along `K` recovers `m`
and `n`. -/
theorem add_mem_compatibleConfigurations_union [DecidablePred (· ∈ K)]
    (hKs : Disjoint K s) (hUs : U ⊆ s) (hU : ∀ k ∈ K, ∀ d ∈ s, r k d ∧ r d k ↔ d ∈ U)
    {m n : ι →₀ ℕ} (hm : m ∈ compatibleConfigurations r cls K B)
    (hn : n ∈ compatibleConfigurations r cls U (A - B)) :
    m + n ∈ compatibleConfigurations r cls (K ∪ s) A ∧ (m + n).filter (· ∈ K) = m ∧
      (m + n).filter (· ∉ K) = n := by
  classical
  rw [mem_compatibleConfigurations] at hm hn
  rw [mem_compatibleConfigurations]
  have hnK : ∀ d ∈ n.support, d ∉ K := fun d hd hdK ↦
    Set.disjoint_left.1 hKs hdK (hUs (hn.1 hd))
  have hsupp : ↑(m + n).support ⊆ (↑m.support ∪ ↑n.support : Set ι) := by
    exact_mod_cast Finsupp.support_add
  refine ⟨⟨fun d hd ↦ ?_, ?_, ?_⟩, ?_, ?_⟩
  · rcases hsupp hd with hd | hd
    exacts [Or.inl (hm.1 hd), Or.inr (hUs (hn.1 hd))]
  · refine Set.Pairwise.mono hsupp (Set.pairwise_union.2 ⟨hm.2.1, hn.2.1, fun a ha b hb _ ↦ ?_⟩)
    exact (hU a (hm.1 ha) b (hUs (hn.1 hb))).2 (hn.1 hb)
  · rw [map_add, hm.2.2, hn.2.2, add_sub_cancel]
  · rw [Finsupp.filter_add,
      (Finsupp.filter_eq_self_iff _ _).2 fun d hd ↦ hm.1 (Finsupp.mem_support_iff.2 hd),
      (Finsupp.filter_eq_zero_iff _ _).2 fun d hd ↦ Finsupp.notMem_support_iff.1 fun h ↦ hnK d h hd,
      add_zero]
  · rw [Finsupp.filter_add,
      (Finsupp.filter_eq_zero_iff _ _).2 fun d hd ↦
        Finsupp.notMem_support_iff.1 fun h ↦ hd (hm.1 h),
      (Finsupp.filter_eq_self_iff _ _).2 fun d hd ↦ hnK d (Finsupp.mem_support_iff.2 hd), zero_add]

end Union

/-! ### Intersection numbers of configurations -/

section Intersection

open LinearMap (BilinForm)

variable [AddCommGroup H] {B : BilinForm ℤ H} {r : ι → ι → Prop} {cls : ι → H} {s : Set ι}
  {A : H} {l : ι →₀ ℕ}

/-- The pairing of the class of a configuration, in the left slot, with a class `x`, expanded
over the components. -/
theorem apply_eq_sum_of_mem_compatibleConfigurations
    (hl : l ∈ compatibleConfigurations r cls s A) (x : H) :
    B A x = ∑ c ∈ l.support, (l c : ℤ) * B (cls c) x := by
  simpa [nsmul_eq_mul] using map_eq_sum_of_mem_compatibleConfigurations (B.flip x).toAddMonoidHom hl

/-- The pairing of a class `x` with the class of a configuration, in the right slot, expanded
over the components: `apply_eq_sum_of_mem_compatibleConfigurations` for the flipped form. -/
theorem apply_eq_sum_of_mem_compatibleConfigurations'
    (hl : l ∈ compatibleConfigurations r cls s A) (x : H) :
    B x A = ∑ c ∈ l.support, (l c : ℤ) * B x (cls c) :=
  apply_eq_sum_of_mem_compatibleConfigurations (B := B.flip) hl x

/-- A component `c` of a configuration meets the class of the configuration only through itself:
if every candidate compatible with `c` has intersection number zero with it, as for disjoint
images, then `A · c = l c (c · c)`. -/
theorem apply_eq_mul_apply_self_of_mem_compatibleConfigurations {c : ι}
    (hr : ∀ b ∈ s, b ≠ c → r b c → B (cls b) (cls c) = 0)
    (hl : l ∈ compatibleConfigurations r cls s A) (hc : c ∈ l.support) :
    B A (cls c) = l c * B (cls c) (cls c) := by
  classical
  rw [apply_eq_sum_of_mem_compatibleConfigurations hl, ← Finset.add_sum_erase _ _ hc,
    add_eq_left]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  have hbc := Finset.ne_of_mem_erase hb
  rw [hr b (hl.1 (Finset.mem_of_mem_erase hb)) hbc
    (hl.2.1 (Finset.mem_of_mem_erase hb) hc hbc), mul_zero]

/-- If every candidate other than `S` meets `S` nonnegatively, as positivity of intersections
gives for distinct pseudoholomorphic images, then the class of a configuration meets `S` at
least `l S` times the self-intersection of `S`. -/
theorem mul_apply_self_le_apply_of_mem_compatibleConfigurations {S : ι}
    (hpos : ∀ c ∈ s, c ≠ S → 0 ≤ B (cls c) (cls S))
    (hl : l ∈ compatibleConfigurations r cls s A) :
    (l S : ℤ) * B (cls S) (cls S) ≤ B A (cls S) := by
  classical
  rw [apply_eq_sum_of_mem_compatibleConfigurations hl]
  calc (l S : ℤ) * B (cls S) (cls S)
      = ∑ c ∈ l.support, if c = S then (l c : ℤ) * B (cls c) (cls S) else 0 := by
        rw [Finset.sum_ite_eq']
        split_ifs with h
        · rfl
        · simp [Finsupp.notMem_support_iff.1 h]
    _ ≤ ∑ c ∈ l.support, (l c : ℤ) * B (cls c) (cls S) := by
        refine Finset.sum_le_sum fun c hc ↦ ?_
        split_ifs with h
        · exact le_rfl
        · exact mul_nonneg (Int.natCast_nonneg _) (hpos c (hl.1 hc) h)

/-- If every candidate other than `S` meets `S` nonnegatively, as positivity of intersections
gives for distinct pseudoholomorphic images, then the class of a configuration not containing
`S` meets `S` nonnegatively. -/
theorem apply_nonneg_of_mem_compatibleConfigurations {S : ι}
    (hpos : ∀ c ∈ s, c ≠ S → 0 ≤ B (cls c) (cls S))
    (hl : l ∈ compatibleConfigurations r cls s A) (hS : l S = 0) : 0 ≤ B A (cls S) := by
  simpa [hS] using mul_apply_self_le_apply_of_mem_compatibleConfigurations hpos hl

/-- If every candidate other than `S` meets `S` nonnegatively, as positivity of intersections
gives for distinct pseudoholomorphic images, and the class `A` of a configuration not containing `S`
has intersection number zero with `S`, then so has every component of the configuration. -/
theorem apply_eq_zero_of_mem_compatibleConfigurations {S : ι}
    (hpos : ∀ c ∈ s, c ≠ S → 0 ≤ B (cls c) (cls S)) (hA : B A (cls S) = 0)
    (hl : l ∈ compatibleConfigurations r cls s A) (hlS : S ∉ l.support) {c : ι}
    (hc : c ∈ l.support) : B (cls c) (cls S) = 0 := by
  have hne : ∀ b ∈ l.support, b ≠ S := fun b hb h ↦ hlS (h ▸ hb)
  rw [apply_eq_sum_of_mem_compatibleConfigurations hl, Finset.sum_eq_zero_iff_of_nonneg fun b hb ↦
    mul_nonneg (Int.natCast_nonneg _) (hpos b ((mem_compatibleConfigurations.1 hl).1 hb)
      (hne b hb))] at hA
  exact (mul_eq_zero.1 (hA c hc)).resolve_left (mod_cast Finsupp.mem_support_iff.1 hc)

/-- Let `S` be a candidate of self-intersection at least `-1`, such as a pseudoholomorphic
exceptional sphere, which every other candidate meets nonnegatively. Then the class of a
configuration in which `S` occurs at most once meets `S` at least `-1` times. -/
theorem neg_one_le_apply_of_mem_compatibleConfigurations {S : ι}
    (hpos : ∀ c ∈ s, c ≠ S → 0 ≤ B (cls c) (cls S)) (hS : -1 ≤ B (cls S) (cls S))
    (hl : l ∈ compatibleConfigurations r cls s A) (hlS : l S ≤ 1) : -1 ≤ B A (cls S) := by
  refine le_trans ?_ (mul_apply_self_le_apply_of_mem_compatibleConfigurations hpos hl)
  interval_cases l S
  · simp
  · simpa using hS

/-- The virtual dimension `d(A) = A · A - κ · A` of the class of a configuration whose compatible
components have intersection number zero, as for disjoint images, is
`∑ l c (l c (c · c) - κ · c)`. -/
theorem apply_self_sub_apply_canonical_eq_sum_of_mem_compatibleConfigurations
    (hr : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r a b → B (cls a) (cls b) = 0)
    (hl : l ∈ compatibleConfigurations r cls s A) (κ : H) :
    B A A - B κ A =
      ∑ c ∈ l.support, (l c : ℤ) * (l c * B (cls c) (cls c) - B κ (cls c)) := by
  rw [apply_eq_sum_of_mem_compatibleConfigurations' hl A,
    apply_eq_sum_of_mem_compatibleConfigurations' hl κ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [apply_eq_mul_apply_self_of_mem_compatibleConfigurations
    (fun b hb hbc ↦ hr b hb c (hl.1 hc) hbc) hl hc]
  ring

/-- If the components of a configuration occurring more than once have square zero and are
orthogonal to `κ`, like the square-zero tori of Taubes's count, then the virtual dimension of the
class of the configuration is the sum of the dimensions of its components of multiplicity one. -/
theorem apply_self_sub_apply_canonical_eq_sum_filter_of_mem_compatibleConfigurations
    (hr : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r a b → B (cls a) (cls b) = 0)
    (hl : l ∈ compatibleConfigurations r cls s A) {κ : H}
    (hrep : ∀ c, 1 < l c → B (cls c) (cls c) = 0 ∧ B κ (cls c) = 0) :
    B A A - B κ A = ∑ c ∈ l.support with l c = 1, (B (cls c) (cls c) - B κ (cls c)) := by
  rw [apply_self_sub_apply_canonical_eq_sum_of_mem_compatibleConfigurations hr hl κ,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  split_ifs with h
  · simp [h]
  · obtain ⟨h₁, h₂⟩ := hrep c (by have := Finsupp.mem_support_iff.1 hc; omega)
    simp [h₁, h₂]

/-- If compatible candidates have intersection number zero, every candidate has nonnegative
virtual dimension `d(c) = c · c - κ · c`, and the components of negative square occur at most
once, then the class of the configuration has nonnegative virtual dimension. -/
theorem apply_self_sub_apply_canonical_nonneg_of_mem_compatibleConfigurations
    (hr : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r a b → B (cls a) (cls b) = 0)
    (hl : l ∈ compatibleConfigurations r cls s A) {κ : H}
    (hind : ∀ c ∈ s, 0 ≤ B (cls c) (cls c) - B κ (cls c))
    (hmult : ∀ c, B (cls c) (cls c) < 0 → l c ≤ 1) : 0 ≤ B A A - B κ A := by
  rw [apply_self_sub_apply_canonical_eq_sum_of_mem_compatibleConfigurations hr hl]
  refine Finset.sum_nonneg fun c hc ↦ mul_nonneg (Int.natCast_nonneg _) ?_
  have hd := hind c (hl.1 hc)
  have hl0 := Finsupp.mem_support_iff.1 hc
  rcases Nat.lt_or_ge (l c) 2 with h | h
  · have h1 : l c = 1 := by omega
    rw [h1, Nat.cast_one, one_mul]
    exact hd
  · have hsq : 0 ≤ B (cls c) (cls c) := not_lt.1 fun hneg ↦ by have := hmult c hneg; omega
    nlinarith

variable [CommSemiring R] {w : ι → ℕ → R}

/-- **Configurations in a bad class have weight zero.** Let `S` be a candidate of
self-intersection at least `-1`, such as an exceptional sphere, which every other candidate meets
nonnegatively, and which is counted only with multiplicity one: `w S k = 0` for `k ≥ 2`. If
`A · S < -1`, that is, if `A` is not good, then every configuration in class `A` contains `S`
at least twice, so its weight vanishes. -/
theorem prod_eq_zero_of_mem_compatibleConfigurations_of_apply_lt_neg_one {S : ι}
    (hpos : ∀ c ∈ s, c ≠ S → 0 ≤ B (cls c) (cls S)) (hS : -1 ≤ B (cls S) (cls S))
    (hw : ∀ k, 2 ≤ k → w S k = 0) (hA : B A (cls S) < -1)
    (hl : l ∈ compatibleConfigurations r cls s A) : l.prod w = 0 := by
  have hlS : 2 ≤ l S := not_lt.1 fun h ↦
    hA.not_ge (neg_one_le_apply_of_mem_compatibleConfigurations hpos hS hl (by omega))
  rw [Finsupp.prod]
  exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by omega)) (hw _ hlS)

/-- **Vanishing in a bad class.** Let `S` be a candidate of self-intersection at least `-1`, such
as an exceptional sphere, which every other candidate meets nonnegatively, and which is counted
only with multiplicity one: `w S k = 0` for `k ≥ 2`. If `A · S < -1`, that is, if `A` is not
good, then the count in class `A` vanishes. -/
theorem configurationCount_eq_zero_of_apply_lt_neg_one {S : ι}
    (hpos : ∀ c ∈ s, c ≠ S → 0 ≤ B (cls c) (cls S)) (hS : -1 ≤ B (cls S) (cls S))
    (hw : ∀ k, 2 ≤ k → w S k = 0) (hA : B A (cls S) < -1) :
    configurationCount r cls w s A = 0 := by
  rw [configurationCount_def]
  exact finsum_mem_eq_zero_of_forall_eq_zero fun _ hl ↦
    prod_eq_zero_of_mem_compatibleConfigurations_of_apply_lt_neg_one hpos hS hw hA hl

/-- **Vanishing in negative virtual dimension.** Suppose compatible candidates have intersection
number zero, as for disjoint images, every candidate has nonnegative virtual dimension
`d(c) = c · c - κ · c`, as for the simple curves of a generic almost complex structure, and only
candidates of nonnegative square are counted with multiplicity at least two, such as square-zero
tori. If `d(A) = A · A - κ · A < 0`, then the count in class `A` vanishes. -/
theorem configurationCount_eq_zero_of_apply_self_sub_apply_canonical_neg {κ : H}
    (hr : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → r a b → B (cls a) (cls b) = 0)
    (hind : ∀ c ∈ s, 0 ≤ B (cls c) (cls c) - B κ (cls c))
    (hmult : ∀ c ∈ s, ∀ k, 2 ≤ k → w c k ≠ 0 → 0 ≤ B (cls c) (cls c))
    (hA : B A A - B κ A < 0) : configurationCount r cls w s A = 0 := by
  rw [configurationCount_def]
  refine finsum_mem_eq_zero_of_forall_eq_zero fun l hl ↦ ?_
  rw [Finsupp.prod]
  by_contra hne
  refine hA.not_ge <| apply_self_sub_apply_canonical_nonneg_of_mem_compatibleConfigurations hr hl
    hind fun c hc ↦ not_lt.1 fun h ↦ ?_
  have hcs : c ∈ l.support := Finsupp.mem_support_iff.2 (by omega)
  exact hc.not_ge (hmult c (hl.1 hcs) _ h fun hw ↦ hne (Finset.prod_eq_zero hcs hw))

end Intersection

end TauCeti

/-! ### Tori on a square-zero ray -/

/-- **Disjointness on a square-zero ray.** Let `B` be the intersection form and let every
candidate of `T` have class `m c • A₀`, where `A₀ · A₀ = 0`. If distinct candidates of `T` with
intersection number zero are compatible, as positivity of intersections gives for distinct
pseudoholomorphic images, then the candidates of `T` are pairwise compatible. -/
theorem LinearMap.BilinForm.pairwise_of_apply_self_eq_zero {ι H : Type*} [AddCommGroup H]
    {r : ι → ι → Prop} {cls : ι → H} {T : Set ι} {A₀ : H} {m : ι → ℕ}
    (B : LinearMap.BilinForm ℤ H) (hA₀ : B A₀ A₀ = 0) (hcls : ∀ c ∈ T, cls c = m c • A₀)
    (hr : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → B (cls a) (cls b) = 0 → r a b) : T.Pairwise r :=
  fun a ha b hb hab ↦ hr a ha b hb hab (by simp [hcls a ha, hcls b hb, hA₀])

namespace TauCeti

variable {ι H R : Type*}

section Ray

variable [AddCommMonoid H] {r : ι → ι → Prop} {cls : ι → H} {T : Set ι} {A₀ : H}
  {m : ι → ℕ+}

/-- On a ray, an assignment `l` supported in a family `T` of tori, the torus `c` having class
`m c • A₀`, has class `(∑ c, m c * l c) • A₀`. -/
theorem linearCombination_eq_nsmul_of_support_subset (hcls : ∀ c ∈ T, cls c = (m c : ℕ) • A₀)
    {l : ι →₀ ℕ} (hl : ↑l.support ⊆ T) :
    Finsupp.linearCombination ℕ cls l = (∑ c ∈ l.support, (m c : ℕ) * l c) • A₀ := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [hcls c (hl hc), smul_smul, mul_comm]

/-- On a ray, the compatible configurations in class `j • A₀` of a pairwise compatible family
`T` of tori, the torus `c` having class `m c • A₀`, are the assignments of the weighted
antidiagonal `s.weightedFinsuppAntidiag m j`, for every finite subfamily `s` of `T` containing
the tori of class at most `j • A₀`. The class `A₀` must not be torsion. -/
theorem compatibleConfigurations_eq_weightedFinsuppAntidiag (hT : T.Pairwise r)
    (hcls : ∀ c ∈ T, cls c = (m c : ℕ) • A₀) (hA₀ : Function.Injective fun n : ℕ ↦ n • A₀)
    {s : Finset ι} (hsT : ↑s ⊆ T) {j : ℕ} (hs : ∀ c ∈ T, (m c : ℕ) ≤ j → c ∈ s) :
    compatibleConfigurations r cls T (j • A₀) = ↑(s.weightedFinsuppAntidiag m j) := by
  ext l
  simp only [mem_compatibleConfigurations, Finset.mem_coe, Finset.mem_weightedFinsuppAntidiag]
  constructor
  · rintro ⟨hlT, -, hlA⟩
    have hsum : ∑ c ∈ l.support, (m c : ℕ) * l c = j :=
      hA₀ ((linearCombination_eq_nsmul_of_support_subset hcls hlT).symm.trans hlA)
    have hls : l.support ⊆ s := fun c hc ↦ hs c (hlT hc) <| by
      have := Finset.single_le_sum (f := fun c ↦ (m c : ℕ) * l c) (fun _ _ ↦ Nat.zero_le _) hc
      have := Nat.le_mul_of_pos_right (m c : ℕ) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hc))
      omega
    refine ⟨hls, ?_⟩
    rw [← hsum]
    exact (Finset.sum_subset hls fun c _ hc ↦ by simp [Finsupp.notMem_support_iff.1 hc]).symm
  · rintro ⟨hls, hsum⟩
    have hlT : ↑l.support ⊆ T := (Finset.coe_subset.2 hls).trans hsT
    refine ⟨hlT, hT.mono hlT, ?_⟩
    rw [linearCombination_eq_nsmul_of_support_subset hcls hlT, ← hsum,
      Finset.sum_subset hls fun c _ hc ↦ by simp [Finsupp.notMem_support_iff.1 hc]]

variable [CommRing R] {w : ι → ℕ → R}

/-- **Independent-component expansion of the ray count.** For a pairwise compatible family `T`
of tori on the ray of a class `A₀` that is not torsion, the torus `c` having class `m c • A₀` and
weights `w c k = [t ^ k] f c` given by a series `f c` with constant term `1`, the count in class
`j • A₀` of the configurations supported in `T` is the `j`-th coefficient of
`∏ c ∈ s, f c (t ^ m c)`, for every finite subfamily `s` containing the tori of class at most
`j • A₀`. -/
theorem configurationCount_eq_coeff_prod_expand (hT : T.Pairwise r)
    (hcls : ∀ c ∈ T, cls c = (m c : ℕ) • A₀) (hA₀ : Function.Injective fun n : ℕ ↦ n • A₀)
    {f : ι → R⟦X⟧} (hw : ∀ c ∈ T, ∀ k, w c k = coeff k (f c))
    (hf : ∀ c ∈ T, constantCoeff (f c) = 1) {s : Finset ι} (hsT : ↑s ⊆ T) {j : ℕ}
    (hs : ∀ c ∈ T, (m c : ℕ) ≤ j → c ∈ s) :
    configurationCount r cls w T (j • A₀) =
      coeff j (∏ c ∈ s, expand (m c) (m c).ne_zero (f c)) := by
  rw [configurationCount_def,
    compatibleConfigurations_eq_weightedFinsuppAntidiag hT hcls hA₀ hsT hs,
    finsum_mem_coe_finset, coeff_prod_expand]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finsupp.prod_of_support_subset l (Finset.mem_weightedFinsuppAntidiag.1 hl).1 w
    fun c hc ↦ by rw [hw c (hsT hc), coeff_zero_eq_constantCoeff_apply, hf c (hsT hc)]]
  exact Finset.prod_congr rfl fun c hc ↦ hw c (hsT hc) (l c)

/-- **The ray count is the ray series.** For a pairwise compatible family `T` of tori on the ray
of a class `A₀` that is not torsion, the torus `c` having class `m c • A₀` and the four-twist
weights `w c = w_(σ c, i c)`, the count in class `j • A₀` of the configurations supported in `T`
is the `j`-th coefficient of the ray series `∏ c ∈ s, f_(σ c, i c)(t ^ m c)`, for every finite
subfamily `s` containing the tori of class at most `j • A₀`. -/
theorem configurationCount_eq_coeff_rayTorusWeightSeries {w : ι → ℕ → ℤ} (hT : T.Pairwise r)
    (hcls : ∀ c ∈ T, cls c = (m c : ℕ) • A₀) (hA₀ : Function.Injective fun n : ℕ ↦ n • A₀)
    {σ : ι → Bool} {i : ι → Fin 4} (hw : ∀ c ∈ T, w c = torusWeight (σ c) (i c))
    {s : Finset ι} (hsT : ↑s ⊆ T) {j : ℕ} (hs : ∀ c ∈ T, (m c : ℕ) ≤ j → c ∈ s) :
    configurationCount r cls w T (j • A₀) = coeff j (rayTorusWeightSeries s m σ i) := by
  rw [rayTorusWeightSeries_def]
  exact configurationCount_eq_coeff_prod_expand hT hcls hA₀
    (fun c hc k ↦ by rw [hw c hc, torusWeight_def])
    (fun c _ ↦ constantCoeff_torusWeightSeries (σ c) (i c)) hsT hs

open scoped PowerSeries.WithPiTopology in
/-- **The generating series of the ray counts.** For a pairwise compatible family `T` of tori
on the ray of a class `A₀` that is not torsion, with finitely many tori in each class, the torus
`c` having class `m c • A₀` and the four-twist weights `w c = w_(σ c, i c)`, the series
`∑ j, N_j t ^ j` of the counts `N_j` in class `j • A₀` of the configurations supported in `T` is
the infinite product `∏_c f_(σ c, i c)(t ^ m c)` over the tori, in the coefficientwise topology
(`PowerSeries.WithPiTopology`). -/
theorem mk_configurationCount_eq_tprod {w : ι → ℕ → ℤ} (hT : T.Pairwise r)
    (hcls : ∀ c ∈ T, cls c = (m c : ℕ) • A₀) (hA₀ : Function.Injective fun n : ℕ ↦ n • A₀)
    {σ : ι → Bool} {i : ι → Fin 4} (hw : ∀ c ∈ T, w c = torusWeight (σ c) (i c))
    (hfin : ∀ n : ℕ, {c ∈ T | (m c : ℕ) ≤ n}.Finite) :
    mk (fun j ↦ configurationCount r cls w T (j • A₀)) =
      ∏' c : T, expand (m c) (m c).ne_zero (torusWeightSeries (σ c) (i c)) := by
  classical
  ext j
  set s := (hfin j).toFinset
  have hsT : ↑s ⊆ T := fun c hc ↦ ((hfin j).mem_toFinset.1 hc).1
  have hm : ∀ n : ℕ, {c : T | (m c : ℕ) ≤ n}.Finite := fun n ↦
    (hfin n).preimage Subtype.val_injective.injOn |>.subset fun c hc ↦ ⟨c.property, hc⟩
  rw [coeff_mk, configurationCount_eq_coeff_rayTorusWeightSeries hT hcls hA₀ hw hsT
    fun c hc hcj ↦ (hfin j).mem_toFinset.2 ⟨hc, hcj⟩,
    coeff_tprod_expand_torusWeightSeries (m := fun c : T ↦ m c) hm (fun c ↦ σ c) (fun c ↦ i c)
      (s := s.subtype (· ∈ T))
      fun c hcj ↦ Finset.mem_subtype.2 ((hfin j).mem_toFinset.2 ⟨c.property, hcj⟩),
    rayTorusWeightSeries_def, rayTorusWeightSeries_def,
    Finset.prod_subtype_eq_prod_filter (f := fun c ↦ expand (m c) (m c).ne_zero
      (torusWeightSeries (σ c) (i c))), Finset.filter_true_of_mem fun c hc ↦ hsT hc]

end Ray

/-! ### The generating series in the Novikov completion -/

section Series

open NovikovSeries

variable [AddCommMonoid H] {N : H →+ ℝ} {r : ι → ι → Prop} {cls : ι → H} {s : Set ι}

section CommSemiring

variable [CommSemiring R]

/-- If the candidates have positive period `N` and only finitely many of them have period at most
each cutoff, then below each cutoff only finitely many classes have a nonzero count. -/
theorem finite_setOf_configurationCount_ne_zero_lt (hpos : ∀ c ∈ s, 0 < N (cls c))
    (hfin : ∀ C : ℝ, {c ∈ s | N (cls c) ≤ C}.Finite) (w : ι → ℕ → R) (C : ℝ) :
    {A | configurationCount r cls w s A ≠ 0 ∧ N A < C}.Finite := by
  refine ((finite_setOf_support_subset_area_le hpos (hfin C)).image
    (Finsupp.linearCombination ℕ cls)).subset fun A ⟨hA, hAC⟩ ↦ ?_
  rw [configurationCount_def] at hA
  obtain ⟨l, hl, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hA
  exact ⟨l, ⟨hl.1, by rw [hl.2.2]; exact hAC.le⟩, hl.2.2⟩

variable (r cls) in
/-- The **generating series of the configuration counts**: the Novikov series `∑_A Gr(A) e^A`
whose coefficient at a class `A` is the weighted count of the compatible configurations in class
`A`. The period `N`, for instance the symplectic area, or the period of the orbit for the orbit
tori of a mapping torus, must be positive on the candidates, with finitely many candidates below
each cutoff (`TauCeti.finite_setOf_configurationCount_ne_zero_lt`). -/
noncomputable def configurationCountSeries (w : ι → ℕ → R) (hpos : ∀ c ∈ s, 0 < N (cls c))
    (hfin : ∀ C : ℝ, {c ∈ s | N (cls c) ≤ C}.Finite) : NovikovSeries R H N where
  coeff := configurationCount r cls w s
  finite_lt := finite_setOf_configurationCount_ne_zero_lt hpos hfin w

@[simp]
theorem coeff_configurationCountSeries {w : ι → ℕ → R} {hpos : ∀ c ∈ s, 0 < N (cls c)}
    {hfin : ∀ C : ℝ, {c ∈ s | N (cls c) ≤ C}.Finite} (A : H) :
    (configurationCountSeries r cls w hpos hfin).coeff A = configurationCount r cls w s A :=
  (rfl)

/-- The generating series of the counts depends only on the set of candidates, not on the proofs
that the period is positive on it and has finitely many candidates below each cutoff. -/
theorem configurationCountSeries_congr {w : ι → ℕ → R} {s' : Set ι} (h : s = s')
    {hpos : ∀ c ∈ s, 0 < N (cls c)} {hfin : ∀ C : ℝ, {c ∈ s | N (cls c) ≤ C}.Finite}
    {hpos' : ∀ c ∈ s', 0 < N (cls c)} {hfin' : ∀ C : ℝ, {c ∈ s' | N (cls c) ≤ C}.Finite} :
    configurationCountSeries r cls w hpos hfin = configurationCountSeries r cls w hpos' hfin' := by
  subst h
  rfl

variable {w : ι → ℕ → R} {f : ι → R⟦X⟧}

/-- A configuration of `t`, together with a candidate `c` compatible with `t` and taken `k`
times, is a configuration of `t ∪ {c}`. -/
private theorem single_add_mem_compatibleConfigurations_insert {c : ι} {t : Set ι}
    (ht : (insert c t).Pairwise r) {m : ι →₀ ℕ} {B : H}
    (hm : m ∈ compatibleConfigurations r cls t B) (k : ℕ) :
    Finsupp.single c k + m ∈ compatibleConfigurations r cls (insert c t) (k • cls c + B) := by
  classical
  have hsupp : ↑(Finsupp.single c k + m).support ⊆ insert c t := fun d hd ↦ by
    rcases Finset.mem_union.1 (Finsupp.support_add hd) with hd | hd
    · exact Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset hd))
    · exact Or.inr (hm.1 hd)
  refine ⟨hsupp, ht.mono hsupp, ?_⟩
  rw [map_add, Finsupp.linearCombination_single, hm.2.2]

/-- Removing a candidate `c` from a configuration of `t ∪ {c}` leaves a configuration of `t`. -/
private theorem erase_mem_compatibleConfigurations {c : ι} {t : Set ι}
    (ht : (insert c t).Pairwise r) {l : ι →₀ ℕ} {A : H}
    (hl : l ∈ compatibleConfigurations r cls (insert c t) A) :
    l.erase c ∈ compatibleConfigurations r cls t (Finsupp.linearCombination ℕ cls (l.erase c)) := by
  classical
  have hsupp : ↑(l.erase c).support ⊆ t := fun d hd ↦ by
    rw [Finset.mem_coe, Finsupp.support_erase, Finset.mem_erase] at hd
    exact (hl.1 hd.2).resolve_left hd.1
  exact ⟨hsupp, ht.mono (hsupp.trans (Set.subset_insert c t)), rfl⟩

/-- **Adding one candidate.** Let `c` be a candidate, not in `t`, compatible with every candidate
of the finite set `t`, and let its weights `w c k = [t ^ k] f c` come from a series with constant
term `1`. If `b` is the generating series of the counts over `t`, then `f c (e ^ cls c) * b` is
that of the counts over `t ∪ {c}`. -/
private theorem coeff_ofPowerSeries_mul_eq_configurationCount_insert {c : ι} {t : Set ι}
    (hct : c ∉ t) (ht : (insert c t).Pairwise r) (htfin : t.Finite)
    (hpos : ∀ d ∈ insert c t, 0 < N (cls d)) (hw : ∀ k, w c k = coeff k (f c))
    (hf : constantCoeff (f c) = 1) {b : NovikovSeries R H N}
    (hb : ∀ B, b.coeff B = configurationCount r cls w t B) (A : H) :
    (ofPowerSeries (cls c) (hpos c (Set.mem_insert c t)) (f c) * b).coeff A =
      configurationCount r cls w (insert c t) A := by
  classical
  have hγ := hpos c (Set.mem_insert c t)
  have hinj := N.nsmul_left_injective_of_map_ne_zero hγ.ne'
  have hfin (u : Set ι) (hu : u ⊆ insert c t) (B : H) :=
    finite_compatibleConfigurations (r := r) (A := B) (fun d hd ↦ hpos d (hu hd))
      (((htfin.insert c).subset hu).subset fun d hd ↦ hd.1)
  have hw0 : w c 0 = 1 := by rw [hw, coeff_zero_eq_constantCoeff_apply, hf]
  have hmc {m : ι →₀ ℕ} {B : H} (hm : m ∈ compatibleConfigurations r cls t B) : m c = 0 :=
    Finsupp.notMem_support_iff.1 fun h ↦ hct (hm.1 h)
  -- Adding `c` to a configuration of `t`, and splitting a configuration at `c`.
  have hle {m : ι →₀ ℕ} (hm : m c = 0) (k : ℕ) : (Finsupp.single c k + m).erase c = m := by
    rw [Finsupp.erase_add, Finsupp.erase_single, zero_add,
      Finsupp.erase_of_notMem_support (Finsupp.notMem_support_iff.2 hm)]
  have hsplit (l : ι →₀ ℕ) : l c • cls c + Finsupp.linearCombination ℕ cls (l.erase c) =
      Finsupp.linearCombination ℕ cls l := by
    simpa only [Finsupp.linearCombination_apply] using
      Finsupp.add_sum_erase' l c (fun i n ↦ n • cls i) fun _ ↦ zero_smul _ _
  -- The coefficient of the product at `A` is regrouped along the map sending a configuration of
  -- `t ∪ {c}` to the class of its `c`-part and the class of the rest.
  let φ : (ι →₀ ℕ) → H × H := fun l ↦ (l c • cls c, Finsupp.linearCombination ℕ cls (l.erase c))
  set L := (hfin (insert c t) le_rfl A).toFinset
  rw [configurationCount_eq_sum (hfin (insert c t) le_rfl A),
    coeff_mul_eq_sum (s := L.image φ) (fun p hp ↦ ?_) fun u v huv hu hv ↦ ?_]
  · refine Finset.sum_image' _ fun l hl ↦ ?_
    rw [coeff_ofPowerSeries_nsmul, hb, configurationCount_eq_sum (hfin t (Set.subset_insert c t) _),
      Finset.mul_sum, ← hw]
    refine Finset.sum_nbij' (fun m ↦ Finsupp.single c (l c) + m) (fun l' ↦ l'.erase c)
      (fun m hm ↦ ?_) (fun l' hl' ↦ ?_) (fun m hm ↦ ?_) (fun l' hl' ↦ ?_) fun m hm ↦ ?_
    · rw [Set.Finite.mem_toFinset] at hm
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨?_, by simp [φ, hmc hm, hle (hmc hm), hm.2.2]⟩
      rw [← (Set.Finite.mem_toFinset _).1 hl |>.2.2, ← hsplit]
      exact single_add_mem_compatibleConfigurations_insert ht hm (l c)
    · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hl'
      rw [Set.Finite.mem_toFinset, ← (Prod.ext_iff.1 hl'.2).2]
      exact erase_mem_compatibleConfigurations ht hl'.1
    · rw [Set.Finite.mem_toFinset] at hm
      exact hle (hmc hm) _
    · rw [Finset.mem_filter] at hl'
      rw [← hinj (Prod.ext_iff.1 hl'.2).1, Finsupp.single_add_erase]
    · rw [Set.Finite.mem_toFinset] at hm
      rw [Finsupp.prod_add_index_of_disjoint (Finset.disjoint_of_subset_left
        Finsupp.support_single_subset (Finset.disjoint_singleton_left.2
          (Finsupp.notMem_support_iff.2 (hmc hm)))), Finsupp.prod_single_index hw0]
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hp
    exact (hsplit l).trans ((Set.Finite.mem_toFinset _).1 hl).2.2
  · -- A nonzero pair of coefficients comes from a configuration of `t ∪ {c}`.
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, k • cls c = u := by
      by_contra h
      exact hu (coeff_ofPowerSeries_of_forall_nsmul_ne hγ (fun k hk ↦ h ⟨k, hk⟩) _)
    rw [hb, configurationCount_def] at hv
    obtain ⟨m, hm, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hv
    refine Finset.mem_image.2 ⟨Finsupp.single c k + m, (Set.Finite.mem_toFinset _).2 ?_, ?_⟩
    · rw [← huv]
      exact single_add_mem_compatibleConfigurations_insert ht hm k
    · simp [φ, hmc hm, hle (hmc hm), hm.2.2]

/-- **Independent-component expansion over finitely many candidates.** Let the candidates of `s`
be pairwise compatible, of positive period `N`, with weights `w c k = [t ^ k] f c` given by series
`f c` with constant term `1`. For every finite family `T` of candidates, the count in class `A` of
the configurations of candidates from `T` is the coefficient at `A` of the product
`∏_{c ∈ T} f c (e ^ cls c)` of the local series at the monomials of the classes. -/
theorem configurationCount_eq_coeff_prod_ofPowerSeries (hs : s.Pairwise r)
    (hpos : ∀ c ∈ s, 0 < N (cls c)) (hw : ∀ c ∈ s, ∀ k, w c k = coeff k (f c))
    (hf : ∀ c ∈ s, constantCoeff (f c) = 1) (T : Finset s) (A : H) :
    configurationCount r cls w (Subtype.val '' (T : Set s)) A =
      (∏ c ∈ T, ofPowerSeries (cls c) (hpos c c.property) (f c)).coeff A := by
  classical
  symm
  induction T using Finset.induction_on generalizing A with
  | empty => simp [configurationCount_empty]
  | @insert c T hc ih =>
    have hsub : insert (c : ι) (Subtype.val '' (T : Set s)) ⊆ s :=
      Set.insert_subset c.property (Set.image_subset_iff.2 fun e _ ↦ e.property)
    rw [Finset.prod_insert hc, Finset.coe_insert, Set.image_insert_eq]
    exact coeff_ofPowerSeries_mul_eq_configurationCount_insert
      (fun h ↦ hc (Subtype.val_injective.mem_set_image.1 h)) (hs.mono hsub)
      (T.finite_toSet.image _) (fun d hd ↦ hpos d (hsub hd)) (hw c c.property)
          (hf c c.property) ih A

/-- With no candidates, the generating series of the counts is `1`, the series of the empty
configuration. -/
@[simp]
theorem configurationCountSeries_empty (hpos : ∀ c ∈ (∅ : Set ι), 0 < N (cls c))
    (hfin : ∀ C : ℝ, {c ∈ (∅ : Set ι) | N (cls c) ≤ C}.Finite) :
    configurationCountSeries r cls w hpos hfin = 1 := by
  classical
  ext A
  rw [coeff_configurationCountSeries, configurationCount_empty, NovikovSeries.coeff_one]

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
  simpa using h

end CommSemiring

variable [CommRing R] {w : ι → ℕ → R} {f : ι → R⟦X⟧}

/-- **The generating series is the product of the local series.** Let the candidates of `s` be
pairwise compatible, as distinct orbit tori of a mapping torus are, of positive period `N` and
finitely many below each cutoff, with weights `w c k = [t ^ k] f c` given by series `f c` with
constant term `1`. Then the generating series `∑_A Gr(A) e^A` of the configuration counts is the
infinite product `∏_c f c (e ^ cls c)` over the candidates, in the period topology. -/
theorem hasProd_ofPowerSeries_configurationCountSeries (hs : s.Pairwise r)
    (hpos : ∀ c ∈ s, 0 < N (cls c)) (hfin : ∀ C : ℝ, {c ∈ s | N (cls c) ≤ C}.Finite)
    (hw : ∀ c ∈ s, ∀ k, w c k = coeff k (f c)) (hf : ∀ c ∈ s, constantCoeff (f c) = 1) :
    HasProd (fun c : s ↦ ofPowerSeries (cls c) (hpos c c.property) (f c))
      (configurationCountSeries r cls w hpos hfin) := by
  refine tendsto_nhds_iff.2 fun C ↦ ?_
  -- Below the cutoff `C`, only the candidates of period less than `C` matter.
  have hC : {c : s | N (cls c) < C}.Finite :=
    ((hfin C).preimage Subtype.val_injective.injOn).subset fun c hc ↦ ⟨c.property, le_of_lt hc⟩
  filter_upwards [Filter.eventually_ge_atTop hC.toFinset] with T hT A hA
  rw [← configurationCount_eq_coeff_prod_ofPowerSeries hs hpos hw hf,
    coeff_configurationCountSeries]
  refine configurationCount_eq_of_area_lt (fun c hc ↦ (hpos c hc).le)
    (Set.image_subset_iff.2 fun c _ ↦ c.property) fun c hc hcT ↦ hA.trans_le
        (not_lt.1 fun hcC ↦ hcT ?_)
  exact ⟨⟨c, hc⟩, hT (hC.mem_toFinset.2 hcC), rfl⟩

open Function in
/-- **The generating series over an indexed family is the product of the local series.** Let the
candidates be the values of an injective family `e : κ → ι`, pairwise compatible, of positive
period `N` and finitely many below each cutoff, with weights `w (e j) k = [t ^ k] g j` given by
series `g j` with constant term `1`. Then the generating series `∑_A Gr(A) e^A` of the
configuration counts is the infinite product `∏_j g j (e ^ cls (e j))` over the indices. -/
theorem hasProd_ofPowerSeries_configurationCountSeries_range {κ : Type*} {e : κ → ι}
    (he : Injective e) (hr : Pairwise (r on e)) {g : κ → R⟦X⟧}
    (hpos : ∀ c ∈ Set.range e, 0 < N (cls c))
    (hfin : ∀ C : ℝ, {c ∈ Set.range e | N (cls c) ≤ C}.Finite)
    (hw : ∀ j k, w (e j) k = coeff k (g j)) (hg : ∀ j, constantCoeff (g j) = 1) :
    HasProd (fun j ↦ ofPowerSeries (cls (e j)) (hpos _ ⟨j, rfl⟩) (g j))
      (configurationCountSeries r cls w hpos hfin) := by
  classical
  -- Extend the local series by `1` off the candidates and reindex the candidates by `κ`.
  have key := hasProd_ofPowerSeries_configurationCountSeries (w := w) (f := extend e g 1)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij; exact hr (ne_of_apply_ne e hij)) hpos hfin
    (by rintro _ ⟨j, rfl⟩ k; rw [he.extend_apply, hw])
    (by rintro _ ⟨j, rfl⟩; rw [he.extend_apply, hg])
  refine ((Equiv.ofInjective e he).hasProd_iff.2 key).congr_fun fun j ↦ ?_
  simp only [comp_apply, Equiv.ofInjective_apply, he.extend_apply]

end Series

end TauCeti
