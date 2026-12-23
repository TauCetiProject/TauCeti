/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Topology.ConnectedComponents
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Perturbation
import TauCeti.Topology.Perfect

/-!
# Counting critical points

Critical points of a real function `f : M → ℝ` are counted, in total (`TauCeti.totalCriticalCount`)
and by Morse index (`TauCeti.criticalCount`), with values in `ℕ∞`: an infinite critical set has
count `⊤`, never a junk natural number.

The counts of a Morse function on a compact manifold are finite, the counts by index add up to the
total count, and replacing `f` by `-f` exchanges the indices `j` and `dim M - j`. These counts are
the coefficients of the Morse polynomial in the Morse inequalities.

The total critical count is additive over a finite partition of `M` into open sets, such as its
connected components, and over a disjoint union `M ⊕ M'`. On a compact boundaryless manifold with at
least two points a continuous function has at least two critical points, a maximum and a minimum;
on a compact boundaryless manifold of positive dimension every component carries at least two
critical points of a continuous function, so a continuous function with fewer than four critical
points lives on a preconnected manifold. In dimension zero every point is critical, so the count is
the number of points: `1` on a point and `0` on the empty manifold. Every point is a critical point
of a constant function, so on a nonempty manifold of positive dimension a constant function has
count `⊤`.

## Main declarations

* `TauCeti.criticalCount` and `TauCeti.totalCriticalCount`: the extended counts of critical points,
  with `TauCeti.criticalCount_eq_zero_iff`, `TauCeti.criticalCount_eq_zero_of_odd`,
  `TauCeti.natCard_sep_criticalPoints_manifoldMorseIndex_eq_toNat_criticalCount`,
  `TauCeti.natCard_criticalPoints_manifoldMorseIndex_eq_toNat_criticalCount`,
  `TauCeti.sum_criticalCount_eq_totalCriticalCount`, `TauCeti.IsMorse.totalCriticalCount_ne_top`,
  `TauCeti.two_le_totalCriticalCount`, `TauCeti.IsMorse.criticalCount_neg` and
  `TauCeti.criticalCount_const_smul_of_pos`.
* `TauCeti.totalCriticalCount_comp_subtypeVal` and `TauCeti.totalCriticalCount_sumElim`: critical
  counts on an open submanifold and on a disjoint union `M ⊕ M'`.
* `TauCeti.totalCriticalCount_of_isEmpty`, `TauCeti.totalCriticalCount_of_subsingleton`,
  `TauCeti.totalCriticalCount_const` and `TauCeti.totalCriticalCount_const_eq_top`: the count on
  the empty manifold, in dimension zero and for a constant function, which is `⊤` on a nonempty
  manifold of positive dimension.
* `TauCeti.totalCriticalCount_eq_finsum_connectedComponents`: the total count is the sum of the
  counts in the connected components, when there are finitely many.
* `TauCeti.totalCriticalCount_eq_sum` and `TauCeti.totalCriticalCount_eq_sum_connectedComponents`:
  additivity of the total count over finite open partitions and over connected components.
* `TauCeti.two_mul_card_connectedComponents_le_totalCriticalCount` and
  `TauCeti.preconnectedSpace_of_totalCriticalCount_lt_four`: on a compact boundaryless manifold of
  positive dimension each component carries at least two critical points of a continuous function,
  so fewer than four critical points force the manifold to be preconnected.
* `TauCeti.exists_isMinOn_isMaxOn_of_totalCriticalCount_eq_two`: a continuous function on a compact
  boundaryless manifold with exactly two critical points is constant or has them as its minimum and
  maximum.
* `TauCeti.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum`,
  `TauCeti.toNat_totalCriticalCount_modEq_sum_range_neg_one_pow_mul_toNat_criticalCount` and
  `TauCeti.IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_neg`: the signed count
  `∑ᵢ (-1)ⁱ cᵢ` is the sum of `(-1)^λ` over the critical points, it has the parity of the number
  of critical points, and the signed counts of `f` and `-f` differ by the factor `(-1)ᵐ`.
* `TauCeti.criticalCount_zero_ne_zero` and `TauCeti.IsMorse.criticalCount_finrank_ne_zero`: on a
  nonempty compact boundaryless manifold the minimum is a critical point of index `0` and, for a
  Morse function, the maximum is one of index the dimension.
* `TauCeti.manifoldMorseIndex_eq_zero_of_unique_index_zero`: the only critical point of index `0`
  has index `0`, since a point of minimum is a critical point of index `0`.
* `TauCeti.eq_of_manifoldMorseIndex_eq_zero_of_forall_lt`: a critical point whose index is
  smaller than that of every other critical point is the only critical point of index `0`.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963, §2.
-/

public section

open Function Set Filter Topology
open TopologicalSpace (Opens)
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ}

variable (I) in
/-- The number of critical points of `f`, in `ℕ∞`; it is `⊤` when there are infinitely many. -/
noncomputable def totalCriticalCount (f : M → ℝ) : ℕ∞ := (criticalPoints I f).encard

variable (I) in
/-- The number of critical points of `f` of Morse index `j`, in `ℕ∞`; it is `⊤` when there are
infinitely many. -/
noncomputable def criticalCount (f : M → ℝ) (j : ℕ) : ℕ∞ :=
  {x ∈ criticalPoints I f | manifoldMorseIndex I f x = j}.encard

/-- The total critical count is the extended cardinality of the critical set. -/
theorem totalCriticalCount_def : totalCriticalCount I f = (criticalPoints I f).encard := (rfl)

/-- The critical count in index `j` is the extended cardinality of the critical points of index
`j`. -/
theorem criticalCount_def (j : ℕ) :
    criticalCount I f j = {x ∈ criticalPoints I f | manifoldMorseIndex I f x = j}.encard := (rfl)

/-- The critical count in index `j` vanishes exactly when no critical point has index `j`. -/
theorem criticalCount_eq_zero_iff (j : ℕ) :
    criticalCount I f j = 0 ↔ ∀ x ∈ criticalPoints I f, manifoldMorseIndex I f x ≠ j := by
  simp [criticalCount_def, encard_eq_zero, eq_empty_iff_forall_notMem]

/-- If every critical point has even index, then no critical point has odd index `j`. -/
theorem criticalCount_eq_zero_of_odd
    (heven : ∀ x ∈ criticalPoints I f, Even (manifoldMorseIndex I f x)) {j : ℕ} (hj : Odd j) :
    criticalCount I f j = 0 :=
  (criticalCount_eq_zero_iff j).2 fun x hx hxj ↦ Nat.not_even_iff_odd.2 hj (hxj ▸ heven x hx)

/-- The number of critical points of a given index is at most the number of critical points. -/
theorem criticalCount_le_totalCriticalCount (j : ℕ) :
    criticalCount I f j ≤ totalCriticalCount I f := encard_le_encard (sep_subset _ _)

/-- The number of critical points of index `j` is the cardinality of the set of critical points
of index `j`; both are `0` when there are infinitely many. -/
theorem natCard_sep_criticalPoints_manifoldMorseIndex_eq_toNat_criticalCount (j : ℕ) :
    Nat.card {x ∈ criticalPoints I f | manifoldMorseIndex I f x = j} =
      (criticalCount I f j).toNat := by rw [Nat.card_coe_set_eq, ncard_def, criticalCount_def]

/-- The number of critical points of index `j` is the cardinality of the type of critical points
of index `j`; both are `0` when there are infinitely many. -/
@[simp]
theorem natCard_criticalPoints_manifoldMorseIndex_eq_toNat_criticalCount (j : ℕ) :
    Nat.card {p : criticalPoints I f // manifoldMorseIndex I f p = j} =
      (criticalCount I f j).toNat :=
  (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ criticalPoints I f)
    (manifoldMorseIndex I f · = j))).trans
    (natCard_sep_criticalPoints_manifoldMorseIndex_eq_toNat_criticalCount j)

/-- A function on the empty manifold has no critical points. -/
@[simp]
theorem totalCriticalCount_of_isEmpty [IsEmpty M] : totalCriticalCount I f = 0 := by
  rw [totalCriticalCount_def, eq_empty_of_isEmpty (criticalPoints I f), encard_empty]

/-- On a manifold modelled on a zero-dimensional space every point is critical, so the number of
critical points of any function is the number of points; on a single point it is `1`. -/
theorem totalCriticalCount_of_subsingleton [Subsingleton E] :
    totalCriticalCount I f = ENat.card M := by
  rw [totalCriticalCount_def, criticalPoints_eq_univ_of_subsingleton, encard_univ]

/-- The number of critical points of a constant function is the number of points. -/
theorem totalCriticalCount_const (c : ℝ) : totalCriticalCount I (fun _ : M ↦ c) = ENat.card M := by
  rw [totalCriticalCount_def, criticalPoints_const, encard_univ]

/-- **A constant function has infinitely many critical points** on a nonempty manifold of positive
dimension, such as the circle: its critical count is `⊤`, not a junk natural number. -/
theorem totalCriticalCount_const_eq_top [Nontrivial E] [Nonempty M] (c : ℝ) :
    totalCriticalCount I (fun _ : M ↦ c) = ⊤ := by
  -- `M` is a `T1` space without isolated points, so every neighbourhood of a point is infinite.
  have := I.perfectSpace M
  have : T1Space H := I.isClosedEmbedding.isEmbedding.t1Space
  have := ChartedSpace.t1Space H M
  obtain ⟨x⟩ := ‹Nonempty M›
  rw [totalCriticalCount_def, criticalPoints_const, encard_eq_top_iff]
  exact infinite_of_mem_nhds x univ_mem

/-- On a manifold modelled on a zero-dimensional space every point is critical of index `0`, so
the number of critical points of index `0` is the number of points, possibly `⊤`. -/
@[simp]
theorem criticalCount_zero_of_subsingleton [Subsingleton E] :
    criticalCount I f 0 = ENat.card M := by simp [criticalCount_def, encard_univ]

/-- On a manifold modelled on a zero-dimensional space every Morse index is `0`, so there are no
critical points of positive index. -/
theorem criticalCount_eq_zero_of_subsingleton [Subsingleton E] {j : ℕ} (hj : j ≠ 0) :
    criticalCount I f j = 0 := by simp [criticalCount_def, hj.symm]

/-- A function and its negation have the same number of critical points. -/
@[simp]
theorem totalCriticalCount_neg : totalCriticalCount I (-f) = totalCriticalCount I f := by
  rw [totalCriticalCount_def, totalCriticalCount_def, criticalPoints_neg]

/-- Scaling a function by a nonzero constant does not change its number of critical points. -/
@[simp]
theorem totalCriticalCount_const_smul {c : ℝ} (hc : c ≠ 0) :
    totalCriticalCount I (c • f) = totalCriticalCount I f := by
  rw [totalCriticalCount_def, totalCriticalCount_def, criticalPoints_const_smul hc]

/-- Scaling a function by a positive constant does not change its number of critical points of
any index. -/
@[simp]
theorem criticalCount_const_smul_of_pos {c : ℝ} (hc : 0 < c) (j : ℕ) :
    criticalCount I (c • f) j = criticalCount I f j := by
  simp only [criticalCount_def, criticalPoints_const_smul hc.ne', manifoldMorseIndex_smul_of_pos hc]

/-- The number of critical points of the restriction of `f` to an open submanifold `U` is the
number of critical points of `f` in `U`. -/
@[simp]
theorem totalCriticalCount_comp_subtypeVal {U : Opens M} :
    totalCriticalCount I (f ∘ Subtype.val : U → ℝ) = (criticalPoints I f ∩ U).encard := by
  rw [totalCriticalCount_def, criticalPoints_comp_subtypeVal,
    ← Subtype.val_injective.encard_image, image_preimage_eq_inter_range, Subtype.range_val]

/-- **The critical count of a disjoint union** `M ⊕ M'` is the sum of the critical counts of the
restrictions of the function to `M` and to `M'`. -/
@[simp]
theorem totalCriticalCount_sumElim {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    {g : M' → ℝ} :
    totalCriticalCount I (Sum.elim f g) = totalCriticalCount I f + totalCriticalCount I g := by
  simp only [totalCriticalCount_def, criticalPoints_sumElim]
  rw [encard_union_eq disjoint_image_inl_image_inr, Sum.inl_injective.encard_image,
    Sum.inr_injective.encard_image]

/-- **The critical count is additive over components.** If `M` has finitely many connected
components, the number of critical points of `f` is the sum over the components of the numbers of
critical points of `f` in each. -/
theorem totalCriticalCount_eq_finsum_connectedComponents [Finite (ConnectedComponents M)] :
    totalCriticalCount I f = ∑ᶠ C : ConnectedComponents M,
      (criticalPoints I f ∩ ConnectedComponents.mk ⁻¹' {C}).encard := by
  have hd : Pairwise (Disjoint on fun C : ConnectedComponents M ↦
      criticalPoints I f ∩ ConnectedComponents.mk ⁻¹' {C}) := fun _ _ h ↦
    ((disjoint_singleton.2 h).preimage _).mono inter_subset_right inter_subset_right
  rw [totalCriticalCount_def, ← encard_iUnion_of_finite hd, ← inter_iUnion, ← preimage_iUnion,
    iUnion_of_singleton, preimage_univ, inter_univ]

/-- **Additivity of the critical count.** If finitely many pairwise disjoint open subsets `U i`
cover `M`, for instance the connected components of a compact manifold, then the number of
critical points of `f` is the sum of the numbers of critical points of its restrictions to the
`U i`. -/
theorem totalCriticalCount_eq_sum {ι : Type*} [Fintype ι] (U : ι → Opens M)
    (hd : Pairwise (Disjoint on U)) (hU : ⨆ i, U i = ⊤) :
    totalCriticalCount I f = ∑ i, totalCriticalCount I (f ∘ (Subtype.val : U i → M)) := by
  have hd' : Pairwise (Disjoint on fun i ↦ criticalPoints I f ∩ U i) := fun i j hij ↦
    (Opens.coe_disjoint.mpr (hd hij)).inter_left' _ |>.inter_right' _
  simp_rw [totalCriticalCount_comp_subtypeVal, ← finsum_eq_sum_of_fintype,
    ← encard_iUnion_of_finite hd', ← inter_iUnion, ← Opens.coe_iSup, hU, Opens.coe_top,
    inter_univ, totalCriticalCount_def]

/-- **The component sum formula for critical points.** If `M` is locally connected with finitely
many connected components, for instance compact and boundaryless, then the number of critical
points of `f` is the sum over the components `C` of the numbers of critical points of the
restrictions of `f` to `C`, each component carrying its structure as an open submanifold. -/
theorem totalCriticalCount_eq_sum_connectedComponents [LocallyConnectedSpace M]
    [Fintype (ConnectedComponents M)] :
    totalCriticalCount I f =
      ∑ C : ConnectedComponents M, totalCriticalCount I (f ∘ (Subtype.val : C.opens → M)) :=
  totalCriticalCount_eq_sum _ ConnectedComponents.pairwise_disjoint_opens
    ConnectedComponents.iSup_opens

/-- A continuous function on a compact boundaryless manifold with at least two points has at least
two critical points: a point of maximum and a point of minimum, which can coincide only for a
constant function, all of whose points are critical. -/
theorem two_le_totalCriticalCount [I.Boundaryless] [CompactSpace M] [Nontrivial M]
    (hf : Continuous f) : 2 ≤ totalCriticalCount I f := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
  rw [isMaxOn_univ_iff] at hp
  rw [isMinOn_univ_iff] at hq
  have hpair {x y : M} (hxy : x ≠ y) (hx : x ∈ criticalPoints I f)
      (hy : y ∈ criticalPoints I f) : 2 ≤ (criticalPoints I f).encard :=
    (encard_pair hxy).symm.le.trans (encard_le_encard (pair_subset hx hy))
  rw [totalCriticalCount_def]
  obtain hpq | rfl := ne_or_eq p q
  · exact hpair hpq
      (IsLocalMax.mem_criticalPoints (.of_forall hp) BoundarylessManifold.isInteriorPoint)
      (IsLocalMin.mem_criticalPoints (.of_forall hq) BoundarylessManifold.isInteriorPoint)
  · -- The maximum and the minimum are attained at the same point, so `f` is constant and every
    -- point is a local maximum.
    have hcrit (x : M) : x ∈ criticalPoints I f :=
      IsLocalMax.mem_criticalPoints (.of_forall fun y ↦ (hp y).trans (hq x))
        BoundarylessManifold.isInteriorPoint
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    exact hpair hxy (hcrit x) (hcrit y)

/-- On a compact boundaryless manifold of positive dimension, every continuous function has at
least two critical points on each connected component, so its critical count is at least twice the
number of components. -/
theorem two_mul_card_connectedComponents_le_totalCriticalCount [I.Boundaryless] [CompactSpace M]
    [Nontrivial E] (hf : Continuous f) :
    2 * ENat.card (ConnectedComponents M) ≤ totalCriticalCount I f := by
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have : PerfectSpace H := I.toHomeomorph.symm.perfectSpace
  have := Fintype.ofFinite (ConnectedComponents M)
  rw [totalCriticalCount_eq_sum_connectedComponents, ENat.card_eq_coe_fintype_card, mul_comm,
    ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  -- Each component is a nonempty compact boundaryless manifold with no isolated points.
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  have : Nonempty (ConnectedComponents.mk x).opens := ⟨⟨x, ConnectedComponents.mem_opens.2 rfl⟩⟩
  have := ChartedSpace.perfectSpace (H := H) (X := (ConnectedComponents.mk x).opens)
  have := PerfectSpace.nontrivial (ConnectedComponents.mk x).opens
  have : CompactSpace (ConnectedComponents.mk x).opens :=
    isCompact_iff_compactSpace.1 (ConnectedComponents.isClopen_opens _).isClosed.isCompact
  exact two_le_totalCriticalCount (hf.comp continuous_subtypeVal)

/-- A compact boundaryless manifold of positive dimension carrying a continuous function with fewer
than four critical points is preconnected, hence connected when nonempty: each connected component
carries at least two of the critical points. -/
theorem preconnectedSpace_of_totalCriticalCount_lt_four [I.Boundaryless] [CompactSpace M]
    [Nontrivial E] (hf : Continuous f) (h4 : totalCriticalCount I f < 4) : PreconnectedSpace M := by
  have hle := two_mul_card_connectedComponents_le_totalCriticalCount (I := I) hf
  have : Subsingleton (ConnectedComponents M) := by
    rw [← ENat.card_le_one_iff_subsingleton]
    by_contra! h
    have : (4 : ℕ∞) ≤ 2 * ENat.card (ConnectedComponents M) :=
      calc (4 : ℕ∞) = 2 * 2 := by norm_num
        _ ≤ 2 * ENat.card (ConnectedComponents M) := by
          gcongr; simpa [one_add_one_eq_two] using Order.add_one_le_of_lt h
    exact (this.trans hle).not_gt h4
  exact preconnectedSpace_iff_connectedComponent.2 fun x ↦ eq_univ_of_forall fun _ ↦
    ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim _ _)

/-- A continuous function on a compact boundaryless manifold with exactly two critical points
attains its minimum at one of them, `x₀`, and its maximum at the other, `x₁`. Either
`f x₀ < f x₁`, or `f` is constant, every point is critical, and `M` consists of `x₀` and `x₁`. -/
theorem exists_isMinOn_isMaxOn_of_totalCriticalCount_eq_two [I.Boundaryless] [CompactSpace M]
    (hf : Continuous f) (h2 : totalCriticalCount I f = 2) :
    ∃ x₀ x₁ : M, IsMinOn f univ x₀ ∧ IsMaxOn f univ x₁ ∧ x₀ ≠ x₁ ∧
      criticalPoints I f = {x₀, x₁} ∧
      (f x₀ < f x₁ ∨ (∀ x, f x = f x₀) ∧ criticalPoints I f = univ) := by
  obtain ⟨p, q, hpq, hpq'⟩ := encard_eq_two.1 ((totalCriticalCount_def (I := I)).symm.trans h2)
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn ⟨p, mem_univ p⟩ hf.continuousOn
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMaxOn ⟨p, mem_univ p⟩ hf.continuousOn
  rcases (hx₀ (mem_univ x₁)).lt_or_eq with hlt | hconst
  · -- The minimum and the maximum are two distinct critical points, so they are all of them.
    have h₀ := hx₀.mem_criticalPoints (I := I) BoundarylessManifold.isInteriorPoint
    have h₁ := hx₁.mem_criticalPoints (I := I) BoundarylessManifold.isInteriorPoint
    have hne : x₀ ≠ x₁ := fun h ↦ hlt.ne (congrArg f h)
    refine ⟨x₀, x₁, hx₀, hx₁, hne, ?_, .inl hlt⟩
    rw [hpq', mem_insert_iff, mem_singleton_iff] at h₀ h₁
    rw [hpq']
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    grind
  -- A constant function: every point is a minimum and a maximum, and every point is critical.
  have hall (x : M) : f x = f x₀ := le_antisymm (hconst ▸ hx₁ (mem_univ x)) (hx₀ (mem_univ x))
  have hmin (x : M) : IsMinOn f univ x := isMinOn_univ_iff.2 fun y ↦ by rw [hall x, hall y]
  have hmax (x : M) : IsMaxOn f univ x := isMaxOn_univ_iff.2 fun y ↦ by rw [hall x, hall y]
  have hcrit : criticalPoints I f = univ :=
    eq_univ_of_forall fun x ↦ (hmin x).mem_criticalPoints BoundarylessManifold.isInteriorPoint
  exact ⟨p, q, hmin p, hmax q, hpq, hpq', .inr ⟨fun x ↦ by rw [hall x, hall p], hcrit⟩⟩

/-- There are no critical points of index larger than the dimension. -/
theorem criticalCount_eq_zero_of_finrank_lt {j : ℕ} (hj : Module.finrank ℝ E < j) :
    criticalCount I f j = 0 := by
  rw [criticalCount_def, encard_eq_zero, eq_empty_iff_forall_notMem]
  rintro x ⟨-, rfl⟩
  exact (manifoldMorseIndex_le_finrank.trans_lt hj).false

/-- The numbers of critical points of the indices `0, …, dim M` add up to the number of critical
points. -/
theorem sum_criticalCount_eq_totalCriticalCount :
    ∑ j ∈ Finset.range (Module.finrank ℝ E + 1), criticalCount I f j = totalCriticalCount I f := by
  have hU : criticalPoints I f = ⋃ j : Fin (Module.finrank ℝ E + 1),
      {x ∈ criticalPoints I f | manifoldMorseIndex I f x = j} := by
    ext x
    simp only [mem_iUnion]
    refine ⟨fun hx ↦ ⟨⟨manifoldMorseIndex I f x,
      Nat.lt_succ_of_le manifoldMorseIndex_le_finrank⟩, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hdisj : Pairwise (Disjoint on fun j : Fin (Module.finrank ℝ E + 1) ↦
      {x ∈ criticalPoints I f | manifoldMorseIndex I f x = j}) := fun i j hij ↦
    disjoint_left.2 fun x hi hj ↦ hij (Fin.ext (hi.2.symm.trans hj.2))
  rw [totalCriticalCount_def, hU, encard_iUnion_of_finite hdisj, finsum_eq_sum_of_fintype,
    ← Fin.sum_univ_eq_sum_range]
  rfl

/-- The signed count `∑ᵢ (-1)ⁱ cᵢ` of the critical points of `f`, by index, is the sum of `(-1)^λ`
over the critical points, `λ` being the Morse index, when the critical set is finite.
Here `n` is any bound for the dimension of `M`. -/
theorem sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum (h : (criticalPoints I f).Finite)
    {n : ℕ} (hn : Module.finrank ℝ E ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat =
      ∑ x ∈ h.toFinset, (-1 : ℤ) ^ manifoldMorseIndex I f x := by
  rw [← sum_card_filter_nsmul_eq_sum_comp fun x _ ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (manifoldMorseIndex_le_finrank.trans hn))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : {x ∈ criticalPoints I f | manifoldMorseIndex I f x = i} =
      ↑({x ∈ h.toFinset | manifoldMorseIndex I f x = i} : Finset M) := by
    ext x
    simp
  rw [criticalCount_def, hi, encard_coe_eq_coe_finsetCard]
  simp [mul_comm]

/-- Terms of index above the dimension of `M` do not contribute to a signed count
`∑ᵢ (-1)ⁱ cᵢ` of critical points, so it may be truncated at `dim M`. -/
theorem sum_range_neg_one_pow_mul_toNat_criticalCount_of_finrank_le {n : ℕ}
    (hn : Module.finrank ℝ E ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat =
      ∑ i ∈ Finset.range (Module.finrank ℝ E + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi' ↦ ?_).symm
  rw [criticalCount_eq_zero_of_finrank_lt (by simp_all), ENat.toNat_zero, Nat.cast_zero, mul_zero]

/-- **Parity of the critical count.** If `f` has finitely many critical points, their number is
congruent modulo `2` to the signed count `∑ᵢ (-1)ⁱ cᵢ`, for any bound `n` of the dimension of
`M`. -/
theorem toNat_totalCriticalCount_modEq_sum_range_neg_one_pow_mul_toNat_criticalCount
    (h : (criticalPoints I f).Finite) {n : ℕ} (hn : Module.finrank ℝ E ≤ n) :
    ((totalCriticalCount I f).toNat : ℤ) ≡
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat [ZMOD 2] := by
  rw [sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum h hn,
    totalCriticalCount_def, h.encard_eq_coe_toFinset_card, ENat.toNat_natCast,
    Finset.card_eq_sum_ones]
  push_cast
  refine Int.ModEq.sum fun x _ ↦ ?_
  exact (by simpa using ((show (-1 : ℤ) ≡ 1 [ZMOD 2] by decide).pow (manifoldMorseIndex I f x)) :
    (-1 : ℤ) ^ manifoldMorseIndex I f x ≡ 1 [ZMOD 2]).symm

/-- **Duality of critical counts.** Replacing a Morse function by its negation exchanges the
numbers of critical points of index `j` and `dim M - j`. -/
theorem IsMorse.criticalCount_neg (hf : IsMorse I f) {j : ℕ} (hj : j ≤ Module.finrank ℝ E) :
    criticalCount I (-f) j = criticalCount I f (Module.finrank ℝ E - j) := by
  rw [criticalCount_def, criticalCount_def, criticalPoints_neg,
    sep_ext_iff.2 fun x hx ↦ hf.manifoldMorseIndex_neg_eq_iff hx (Nat.add_sub_of_le hj)]

/-- **Signed counts of `f` and `-f`.** For a Morse function `f` on a manifold of dimension `m`, the
signed counts `∑ᵢ (-1)ⁱ cᵢ` of the critical points of `-f` and of `f` differ by the factor `(-1)ᵐ`,
since the critical points of index `i` of `-f` are those of index `m - i` of `f`. -/
theorem IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_neg (hf : IsMorse I f) {n : ℕ}
    (hn : Module.finrank ℝ E ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (criticalCount I (-f) i).toNat =
      (-1) ^ Module.finrank ℝ E *
        ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (criticalCount I f i).toNat := by
  rw [sum_range_neg_one_pow_mul_toNat_criticalCount_of_finrank_le hn,
    sum_range_neg_one_pow_mul_toNat_criticalCount_of_finrank_le hn, Finset.mul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ Module.finrank ℝ E := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  rw [add_tsub_cancel_right, hf.criticalCount_neg (Nat.sub_le _ _), Nat.sub_sub_self hi]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hi
  simp [hd, pow_add, mul_assoc, ← mul_assoc ((-1 : ℤ) ^ i), ← mul_pow]

section Compact

variable [IsManifold I 1 M] [CompactSpace M]

/-- A Morse function on a compact manifold has finitely many critical points. -/
theorem IsMorse.totalCriticalCount_ne_top (hf : IsMorse I f) : totalCriticalCount I f ≠ ⊤ :=
  encard_ne_top_iff.2 hf.finite_criticalPoints

/-- A Morse function on a compact manifold has finitely many critical points of each index. -/
theorem IsMorse.criticalCount_ne_top (hf : IsMorse I f) (j : ℕ) : criticalCount I f j ≠ ⊤ :=
  ne_top_of_le_ne_top hf.totalCriticalCount_ne_top (criticalCount_le_totalCriticalCount j)

end Compact

/-! ### Critical points of extreme index -/

section Extreme

variable [I.Boundaryless] [CompactSpace M] [Nonempty M]

/-- A `C²` function on a nonempty compact boundaryless manifold has a critical point of index `0`,
at a point of minimum. -/
theorem criticalCount_zero_ne_zero (hf : ContMDiff I 𝓘(ℝ) 2 f) : criticalCount I f 0 ≠ 0 := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuous.continuousOn
  have hmin : IsLocalMin f x := hx.isLocalMin Filter.univ_mem
  rw [criticalCount_def]
  exact encard_ne_zero_of_mem
    ⟨hmin.mem_criticalPoints BoundarylessManifold.isInteriorPoint,
      manifoldMorseIndex_eq_zero_of_isLocalMin ((hf x).of_le one_le_two)
        BoundarylessManifold.isInteriorPoint hmin⟩

omit [Nonempty M] in
/-- **The only critical point of index zero has index zero.** A `C²` function on a compact
boundaryless manifold has a critical point of index `0`, at a point of minimum. So if every
critical point of index `0` is `m`, then `m` is a critical point of index `0`. -/
theorem manifoldMorseIndex_eq_zero_of_unique_index_zero (hf : ContMDiff I 𝓘(ℝ) 2 f) {m : M}
    (huniq : ∀ y, mfderiv I 𝓘(ℝ) f y = 0 → manifoldMorseIndex I f y = 0 → y = m) :
    manifoldMorseIndex I f m = 0 := by
  have : Nonempty M := ⟨m⟩
  have h0 := criticalCount_zero_ne_zero (I := I) hf
  rw [criticalCount_def] at h0
  obtain ⟨x, hxc, hx0⟩ := nonempty_of_encard_ne_zero h0
  rwa [← huniq x (mem_criticalPoints_iff_mfderiv_eq_zero.1 hxc) hx0]

omit [I.Boundaryless] [CompactSpace M] [Nonempty M] in
/-- If the Morse index of a critical point `q` is smaller than that of every other critical point,
then every critical point of index `0` is `q`. This produces the hypothesis of
`manifoldMorseIndex_eq_zero_of_unique_index_zero`. -/
theorem eq_of_manifoldMorseIndex_eq_zero_of_forall_lt {q : criticalPoints I f}
    (hq : ∀ x, x ≠ q → manifoldMorseIndex I f q < manifoldMorseIndex I f x)
    (y : M) (hy : mfderiv I 𝓘(ℝ) f y = 0) (hy0 : manifoldMorseIndex I f y = 0) :
    y = q := by
  by_contra hyq
  have := hq ⟨y, mem_criticalPoints_iff_mfderiv_eq_zero.2 hy⟩ fun h ↦ hyq (congrArg Subtype.val h)
  rw [hy0] at this
  omega

/-- A Morse function on a nonempty compact boundaryless manifold has a critical point of index
the dimension of the manifold, at a point of maximum. -/
theorem IsMorse.criticalCount_finrank_ne_zero (hf : IsMorse I f) :
    criticalCount I f (Module.finrank ℝ E) ≠ 0 := by
  have h := criticalCount_zero_ne_zero (I := I) (hf.neg.contMDiff.of_le (by norm_cast))
  rwa [hf.criticalCount_neg (Nat.zero_le _), Nat.sub_zero] at h

end Extreme

end TauCeti
