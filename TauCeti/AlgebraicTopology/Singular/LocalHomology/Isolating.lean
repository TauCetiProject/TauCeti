/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.Homotopy.Affine
import TauCeti.Topology.Compactness.Compact

/-!
# The local degree on an isolating open set

Let `M` and `N` be topological manifolds of the same dimension `n`, oriented by `o` and `o'`
(`TauCeti.HomologicalOrientation`), let `f : M → N` be continuous and let `U ⊆ M` be an open set.
Restricting `f` to `U`, with the orientation `o` restricted to `U`
(`TauCeti.HomologicalOrientation.comap`), gives the local degree of `f` on `U` at `y ∈ N`:

`(o.comap U.isOpenEmbedding').localDegree o' hE (f.restrict U) y`.

It counts, with orientation signs and multiplicities, the solutions in `U` of `f x = y`. This file
develops the properties of this count under the hypothesis that `U` is *isolating*: the closure of
`U` is compact and `f` does not take the value `y` on the frontier of `U`. Then the solutions of
`f x = y` in `U` form a compact set, as do those of a homotopy which avoids `y` on the frontier
(`TauCeti.isCompact_setOf_apply_eq_of_frontier`), and the count is stable:

* **Homotopy invariance.** The count is unchanged along a homotopy which takes no value `y` on the
  frontier of `U` at any time
  (`TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_homotopy`), and in particular along a
  continuous family of maps over a path in a parameter space on which the frontier stays free of
  solutions (`TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_joinedIn`). The solutions
  may move, appear and disappear in `U`, provided none crosses the frontier.
* **Boundary-bounded perturbations (Rouché's principle).** When `N` is a finite-dimensional real
  normed space, two maps `f` and `g` with `‖g x - f x‖ < ‖f x - y‖ + ‖g x - y‖` on the frontier of
  `U` have the same count (`TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_norm_sub_lt`).
  Since the frontier is compact, an isolating `U` has a positive boundary margin `b ≤ ‖f x - y‖`,
  and every perturbation smaller than `b` on the frontier has the same count
  (`TauCeti.HomologicalOrientation.exists_pos_forall_localDegree_restrict_eq`). In particular, an
  isolated solution of `f x = y` has positive local index as soon as arbitrarily close maps have
  solutions near it, all of positive index
  (`TauCeti.HomologicalOrientation.localIndex_pos_of_forall_exists`).
* **Existence.** A nonzero count forces a solution in `U`
  (`TauCeti.HomologicalOrientation.exists_mem_apply_eq_of_localDegree_restrict_ne_zero`). So an
  isolated solution of nonzero local index persists under perturbations which are small on the
  frontier
  (`TauCeti.HomologicalOrientation.exists_pos_forall_exists_mem_apply_eq_of_localIndex_ne_zero`),
  in particular under perturbations which are uniformly small on a closed ball:
  `TauCeti.HomologicalOrientation.exists_pos_forall_exists_mem_ball_apply_eq_of_localIndex_ne_zero`.
* **Excision and localization.** The count does not change when `U` is shrunk to an open subset
  containing every solution in `U`
  (`TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_le`); when every solution lies in
  `U` it is the local degree of `f` itself
  (`TauCeti.HomologicalOrientation.localDegree_restrict_eq_localDegree`). When the solutions in `U`
  are finitely many, it is the sum of the local indices of `f` at them
  (`TauCeti.HomologicalOrientation.localDegree_restrict_eq_sum_localIndex`). For a map between open
  subsets of a vector space, the local index at a solution where the derivative is invertible is
  the sign of the Jacobian (`TauCeti.HomologicalOrientation.localIndex_comap_eq_sign_det`), so the
  count is then `∑ sign det Df(x)`.
* **Several charts.** Let finitely many charts count solutions that stand for points of a set `Z`,
  each chart seeing its points once and all of them together a finite set `S`, with the local
  index at each solution the value of a sign function `ν` at its point. A chart's count is the sum
  of `ν` over the points it sees
  (`TauCeti.HomologicalOrientation.localDegree_restrict_eq_sum_image`), so the counts of the charts
  add up to the sum over `S` of `ν`, each point weighted by the number of charts that see it
  (`TauCeti.HomologicalOrientation.sum_localDegree_restrict_eq_sum_ncard_mul`). When the charts see
  pairwise disjoint sets of points this is `∑_{z ∈ S} ν z`
  (`TauCeti.HomologicalOrientation.sum_localDegree_restrict_eq_sum`). When they overlap, removing
  from each chart the finitely many solutions whose points an earlier chart sees leaves open sets
  whose charts see every point of `S` exactly once, with total count `∑_{z ∈ S} ν z`
  (`TauCeti.HomologicalOrientation.exists_le_sum_localDegree_restrict_eq_sum`).

This is the form in which the solutions of finite-dimensional reductions of nonlinear elliptic
equations are counted (Taubes): a positive boundary margin `b` on an isolating open set lets any
perturbation with sup-norm below `b` on the frontier preserve the oriented count of solutions.

## Main results

* `TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_homotopy`: homotopy invariance on an
  isolating open set.
* `TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_joinedIn`: invariance along a path of
  parameters keeping the frontier free of solutions.
* `TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_norm_sub_lt`: Rouché's principle for
  maps to a normed space.
* `TauCeti.HomologicalOrientation.exists_pos_forall_localDegree_restrict_eq`: an isolating open set
  has a positive boundary margin below which perturbations do not change the count.
* `TauCeti.HomologicalOrientation.exists_mem_apply_eq_of_localDegree_restrict_ne_zero`: a nonzero
  count has a solution.
* `TauCeti.HomologicalOrientation.localDegree_restrict_eq_of_le`,
  `TauCeti.HomologicalOrientation.localDegree_restrict_eq_localDegree`: excision.
* `TauCeti.HomologicalOrientation.localDegree_restrict_eq_sum_localIndex`: the count as a sum of
  local indices.
* `TauCeti.HomologicalOrientation.finite_and_ncard_le_localDegree_restrict`: if all solutions in an
  isolating open set have positive local index, then there are finitely many, and at most as many
  as the count.
* `TauCeti.HomologicalOrientation.sum_localDegree_restrict_eq_sum_ncard_mul`: the total count of
  finitely many overlapping charts, each point weighted by the number of charts that see it.
* `TauCeti.HomologicalOrientation.sum_localDegree_restrict_eq_sum`: the total count of a finite
  family of charts that see every point of a finite set exactly once.
* `TauCeti.HomologicalOrientation.exists_le_sum_localDegree_restrict_eq_sum`: overlapping charts
  shrink to charts that see every point exactly once.
* `TauCeti.HomologicalOrientation.localIndex_pos_of_forall_exists`: if `x₀` is the only
  solution of `f x = y` in the closure of an isolating open set, and `f` is approximated on the
  frontier by maps which have solutions in the set, all of positive index, then `f` has positive
  local index at `x₀`.
* `TauCeti.HomologicalOrientation.exists_pos_forall_exists_mem_apply_eq_of_localIndex_ne_zero`: an
  isolated solution of nonzero local index persists under perturbations which are small on the
  frontier of an isolating open set.
* `TauCeti.HomologicalOrientation.exists_pos_forall_exists_mem_ball_apply_eq_of_localIndex_ne_zero`:
  a solution of nonzero local index persists under perturbations which are uniformly small on any
  closed ball about it.

## References

* K. Deimling, *Nonlinear Functional Analysis*, Springer, 1985, Chapter 1, Theorem 3.1 (the
  properties of the degree on bounded open sets).
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VIII, §4.
* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334 (the count of solutions of a finite-dimensional
  reduction on an isolating set).
-/

public section

noncomputable section

open Module Set Topology TopologicalSpace unitInterval

namespace TauCeti

namespace HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n)

section Manifold

variable {N F : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
  (o' : HomologicalOrientation N F n) (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)

include hF in
/-- **Homotopy invariance on an isolating open set.** Let `U` have compact closure, and let `H` be
a homotopy from `f₀` to `f₁` which takes no value `y` on the frontier of `U`. Then `f₀` and `f₁`
have the same local degree on `U` at `y`. -/
theorem localDegree_restrict_eq_of_homotopy {U : Opens M} (hU : IsCompact (closure (U : Set M)))
    {f₀ f₁ : C(M, N)} (H : f₀.Homotopy f₁) {y : N}
    (hH : ∀ t, ∀ x ∈ frontier (U : Set M), H (t, x) ≠ y) :
    (o.comap U.isOpenEmbedding').localDegree o' hE (f₀.restrict U) y =
      (o.comap U.isOpenEmbedding').localDegree o' hE (f₁.restrict U) y := by
  -- The restricted homotopy is `H` read on `I × U`; its solutions form a compact set, being those
  -- of `H` on the compact set `I × closure U`, which avoid the frontier.
  let H' : (f₀.restrict U).Homotopy (f₁.restrict U) :=
    (H.compContinuousMap ⟨Subtype.val, continuous_subtypeVal⟩).cast
      (by ext x; exact (f₀.restrict_apply U x).symm) (by ext x; exact (f₁.restrict_apply U x).symm)
  refine (o.comap U.isOpenEmbedding').localDegree_eq_of_homotopy_of_isCompact o' hE hF H' ?_
  convert isCompact_setOf_apply_eq_of_frontier hU H.continuous hH using 1
  ext ⟨t, x⟩
  simp [H']

include hF in
/-- **Invariance along a path of parameters.** Let `Φ` be a continuous family of maps `M → N`
parametrized by `P`, and let `S ⊆ P` be a set of parameters for which no map of the family takes
the value `y` on the frontier of `U`, where `U` has compact closure. Then any two parameters joined
by a path in `S` give the same local degree on `U` at `y`. -/
theorem localDegree_restrict_eq_of_joinedIn {P : Type*} [TopologicalSpace P] {U : Opens M}
    (hU : IsCompact (closure (U : Set M))) (Φ : C(P × M, N)) {S : Set P} {y : N}
    (hΦ : ∀ p ∈ S, ∀ x ∈ frontier (U : Set M), Φ (p, x) ≠ y) {p q : P} (hpq : JoinedIn S p q) :
    (o.comap U.isOpenEmbedding').localDegree o' hE ((Φ.curry p).restrict U) y =
      (o.comap U.isOpenEmbedding').localDegree o' hE ((Φ.curry q).restrict U) y := by
  let γ := hpq.somePath
  let H : (Φ.curry p).Homotopy (Φ.curry q) :=
    { toFun := fun tx ↦ Φ (γ tx.1, tx.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp }
  exact o.localDegree_restrict_eq_of_homotopy o' hE hF hU H fun t x hx ↦
    hΦ (γ t) (hpq.somePath_mem t) x hx

include hF in
/-- **A nonzero local degree on `U` has a solution in `U`.** -/
theorem exists_mem_apply_eq_of_localDegree_restrict_ne_zero {U : Opens M} {f : C(M, N)} {y : N}
    (h : (o.comap U.isOpenEmbedding').localDegree o' hE (f.restrict U) y ≠ 0) :
    ∃ x ∈ U, f x = y := by
  obtain ⟨x, hx⟩ := (o.comap U.isOpenEmbedding').mem_range_of_localDegree_ne_zero o' hE hF h
  exact ⟨x, x.property, hx⟩

include hF in
/-- **Excision.** When every solution of `f x = y` lies in `U`, the local degree of `f` on `U` at
`y` is the local degree of `f`. -/
theorem localDegree_restrict_eq_localDegree {U : Opens M} {f : C(M, N)} {y : N}
    (h : f ⁻¹' {y} ⊆ U) :
    (o.comap U.isOpenEmbedding').localDegree o' hE (f.restrict U) y =
      o.localDegree o' hE f y :=
  o.localDegree_comap o' hE hF (j := ⟨Subtype.val, continuous_subtypeVal⟩)
    U.isOpenEmbedding' f (by simpa using h)

include hF in
/-- **Excision within `U`.** Shrinking `U` to an open subset `V` which contains every solution of
`f x = y` in `U` does not change the local degree. -/
theorem localDegree_restrict_eq_of_le {U V : Opens M} (hVU : V ≤ U) {f : C(M, N)} {y : N}
    (h : f ⁻¹' {y} ∩ U ⊆ V) :
    (o.comap V.isOpenEmbedding').localDegree o' hE (f.restrict V) y =
      (o.comap U.isOpenEmbedding').localDegree o' hE (f.restrict U) y := by
  -- Read `V` inside `U` through the inclusion, an open embedding.
  let ι : C(V, U) := ContinuousMap.inclusion hVU
  have hι : IsOpenEmbedding ι := Opens.isOpenEmbedding_of_le hVU
  -- A solution `z` of `f.restrict U z = y` is a solution `f z = y` in `U`, by definition of
  -- `ContinuousMap.restrict`.
  have hy : f.restrict U ⁻¹' {y} ⊆ range ι := fun z hz ↦
    ⟨⟨z, h ⟨hz, z.property⟩⟩, rfl⟩
  have key := (o.comap U.isOpenEmbedding').localDegree_comap o' hE hF hι (f.restrict U) hy
  rwa [comap_comap_of_comp_eq _ _ hι V.isOpenEmbedding' rfl] at key

include hF in
/-- **The local degree on `U` as a sum of local indices.** If `f x = y` has finitely many solutions
in `U`, the local degree of `f` on `U` at `y` is the sum of the local indices of `f` at these
solutions. -/
theorem localDegree_restrict_eq_sum_localIndex {U : Opens M} {f : C(M, N)} {y : N}
    (hy : (f ⁻¹' {y} ∩ U).Finite) :
    (o.comap U.isOpenEmbedding').localDegree o' hE (f.restrict U) y =
      ∑ x ∈ hy.toFinset, o.localIndex o' f x := by
  have hpre : f.restrict U ⁻¹' {y} = Subtype.val ⁻¹' (f ⁻¹' {y} ∩ U) := by
    ext x
    simp only [mem_preimage, mem_inter_iff, ContinuousMap.restrict_apply]
    exact ⟨fun h ↦ ⟨h, x.property⟩, fun h ↦ h.1⟩
  have hy' : (f.restrict U ⁻¹' {y}).Finite :=
    hpre ▸ hy.preimage Subtype.val_injective.injOn
  -- The solutions in `U` are those of the restriction, read in `M`.
  have hfin : hy.toFinset = hy'.toFinset.map (Function.Embedding.subtype _) := by
    ext x
    simp only [Finite.mem_toFinset, Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hx, hxU⟩
      exact ⟨⟨x, hxU⟩, hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, z.property⟩
  rw [(o.comap U.isOpenEmbedding').localDegree_eq_sum_localIndex o' hE hF _ hy', hfin,
    Finset.sum_map]
  -- Each local index of the restriction is that of `f`, by naturality under open embeddings.
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact o.localIndex_comap_comp o' hF U.isOpenEmbedding' f x

include hF in
/-- **The local degree on `U` as a sum over the points it sees.** Let the solutions of `f x = y`
in `U` be finitely many, each standing for the point `s p` of a set `Z`, with `s` injective on
them, and let the local index of `f` at each solution `p` be the value `ν (s p)` of a sign function
`ν : Z → ℤ`. Then the local degree of `f` on `U` at `y` is the sum of `ν` over the points that the
solutions stand for. -/
theorem localDegree_restrict_eq_sum_image {Z : Type*} {U : Opens M} {f : C(M, N)} {y : N}
    {s : M → Z} {ν : Z → ℤ} (hy : (f ⁻¹' {y} ∩ U).Finite) (hinj : InjOn s (f ⁻¹' {y} ∩ U))
    (hν : ∀ p ∈ f ⁻¹' {y} ∩ U, o.localIndex o' f p = ν (s p)) :
    (o.comap U.isOpenEmbedding').localDegree o' hE (f.restrict U) y =
      ∑ z ∈ (hy.image s).toFinset, ν z := by
  classical
  rw [o.localDegree_restrict_eq_sum_localIndex o' hE hF hy, Finite.toFinset_image s hy,
    Finset.sum_image fun p hp q hq hpq ↦ hinj ((Finite.mem_toFinset _).1 hp)
      ((Finite.mem_toFinset _).1 hq) hpq]
  exact Finset.sum_congr rfl fun p hp ↦ hν p ((Finite.mem_toFinset _).1 hp)

include hF in
/-- **The total count of finitely many overlapping charts.** Let finitely many charts `i` count the
solutions of `f i x = y` in the open sets `U i`, each solution `p` standing for the point `s i p`
of a set `Z`. Suppose that each chart sees its points once (`s i` is injective on the solutions of
`f i x = y` in `U i`) and that all the points seen lie in the finite set `S`. If the local index of
`f i` at each solution `p` is the value `ν (s i p)` of a sign function `ν : Z → ℤ`, then the local
degrees of the charts add up to the sum over `S` of `ν`, each point weighted by the number of
charts that see it. Different charts may see the same point: when they see pairwise
disjoint sets of points, every weight is `1`
(`TauCeti.HomologicalOrientation.sum_localDegree_restrict_eq_sum`). -/
theorem sum_localDegree_restrict_eq_sum_ncard_mul {ι Z : Type*} [Fintype ι]
    {U : ι → Opens M} {f : ι → C(M, N)} {y : N} {s : ι → M → Z} {S : Finset Z} {ν : Z → ℤ}
    (hinj : ∀ i, InjOn (s i) (f i ⁻¹' {y} ∩ U i)) (hS : ⋃ i, s i '' (f i ⁻¹' {y} ∩ U i) ⊆ S)
    (hν : ∀ i, ∀ p ∈ f i ⁻¹' {y} ∩ U i, o.localIndex o' (f i) p = ν (s i p)) :
    ∑ i, (o.comap (U i).isOpenEmbedding').localDegree o' hE ((f i).restrict (U i)) y =
      ∑ z ∈ S, ({i | z ∈ s i '' (f i ⁻¹' {y} ∩ U i)}.ncard : ℤ) * ν z := by
  classical
  -- Each chart sees finitely many solutions, since it sees them once and their points lie in `S`.
  have hZ (i : ι) : (f i ⁻¹' {y} ∩ U i).Finite :=
    Finite.of_finite_image (S.finite_toSet.subset ((subset_iUnion _ i).trans hS)) (hinj i)
  -- The finite set of points seen by the chart `i`, a part of `S`.
  set T : ι → Finset Z := fun i ↦ ((hZ i).image (s i)).toFinset
  have hTS (i : ι) : T i ⊆ S := fun z hz ↦
    Finset.mem_coe.1 (hS (mem_iUnion_of_mem i ((Finite.mem_toFinset _).1 hz)))
  -- Sum each chart over `S`, with the points it does not see contributing `0`, and swap the sums.
  have hchart (i : ι) :
      (o.comap (U i).isOpenEmbedding').localDegree o' hE ((f i).restrict (U i)) y =
        ∑ z ∈ S, if z ∈ T i then ν z else 0 := by
    rw [o.localDegree_restrict_eq_sum_image o' hE hF (hZ i) (hinj i) (hν i), Finset.sum_ite_mem,
      Finset.inter_eq_right.2 (hTS i)]
  simp_rw [hchart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  -- The charts that see `z` are those whose `T i` contains it.
  have hcard :
      (Finset.univ.filter (z ∈ T ·)).card = {i | z ∈ s i '' (f i ⁻¹' {y} ∩ U i)}.ncard := by
    simp [T, ncard_eq_toFinset_card']
  simp [Finset.sum_ite, hcard]

include hF in
/-- **The total count of a finite family of charts.** Let finitely many charts `i` count the
solutions of `f i x = y` in the open sets `U i`, each solution `p` standing for the point `s i p`
of a set `Z`. Suppose that each chart sees its points once (`s i` is injective on the solutions of
`f i x = y` in `U i`), that different charts see different points, and that together they see
exactly the finite set `S`. If the local index of `f i` at each solution `p` is the value
`ν (s i p)` of a sign function `ν : Z → ℤ`, then the local degrees of the charts add up to
`∑_{z ∈ S} ν z`: no point of `S` is omitted or counted twice. -/
theorem sum_localDegree_restrict_eq_sum {ι Z : Type*} [Fintype ι]
    {U : ι → Opens M} {f : ι → C(M, N)} {y : N} {s : ι → M → Z} {S : Finset Z} {ν : Z → ℤ}
    (hinj : ∀ i, InjOn (s i) (f i ⁻¹' {y} ∩ U i))
    (hdisj : Pairwise fun i j ↦
      Disjoint (s i '' (f i ⁻¹' {y} ∩ U i)) (s j '' (f j ⁻¹' {y} ∩ U j)))
    (hS : ⋃ i, s i '' (f i ⁻¹' {y} ∩ U i) = S)
    (hν : ∀ i, ∀ p ∈ f i ⁻¹' {y} ∩ U i, o.localIndex o' (f i) p = ν (s i p)) :
    ∑ i, (o.comap (U i).isOpenEmbedding').localDegree o' hE ((f i).restrict (U i)) y =
      ∑ z ∈ S, ν z := by
  rw [o.sum_localDegree_restrict_eq_sum_ncard_mul o' hE hF hinj hS.subset hν]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  -- Each point of `S` is seen by exactly one chart.
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hS.symm ▸ Finset.mem_coe.2 hz :
    z ∈ ⋃ i, s i '' (f i ⁻¹' {y} ∩ U i))
  have hone : {j | z ∈ s j '' (f j ⁻¹' {y} ∩ U j)} = {i} :=
    eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj ↦ by_contra fun hji ↦
      Set.disjoint_left.1 (hdisj hji) hj hi⟩
  rw [hone, ncard_singleton, Nat.cast_one, one_mul]

include hF in
/-- **Choosing one chart for each point.** Let finitely many charts `i` count the solutions of
`f i x = y` in the open sets `U i`, each solution `p` standing for the point `s i p` of a set `Z`,
let each chart see its points once, and let the charts together see exactly the finite set `S`,
possibly several charts the same point. If the local index of `f i` at each solution `p` is the
value `ν (s i p)` of a sign function `ν : Z → ℤ`, the charts can be shrunk to open sets `V i ⊆ U i`
that see pairwise disjoint sets of points, still together all of `S`, and the local degrees on
them add up to `∑_{z ∈ S} ν z`. -/
theorem exists_le_sum_localDegree_restrict_eq_sum {ι Z : Type*} [Fintype ι]
    {U : ι → Opens M} {f : ι → C(M, N)} {y : N} {s : ι → M → Z} {S : Finset Z} {ν : Z → ℤ}
    (hinj : ∀ i, InjOn (s i) (f i ⁻¹' {y} ∩ U i))
    (hS : ⋃ i, s i '' (f i ⁻¹' {y} ∩ U i) = S)
    (hν : ∀ i, ∀ p ∈ f i ⁻¹' {y} ∩ U i, o.localIndex o' (f i) p = ν (s i p)) :
    ∃ V : ι → Opens M, (∀ i, V i ≤ U i) ∧
      (Pairwise fun i j ↦
        Disjoint (s i '' (f i ⁻¹' {y} ∩ V i)) (s j '' (f j ⁻¹' {y} ∩ V j))) ∧
      ⋃ i, s i '' (f i ⁻¹' {y} ∩ V i) = S ∧
      ∑ i, (o.comap (V i).isOpenEmbedding').localDegree o' hE ((f i).restrict (V i)) y =
        ∑ z ∈ S, ν z := by
  -- Enumerate the charts, and remove from `U i` the finitely many solutions whose points an
  -- earlier chart sees; they form a closed set.
  set A : ι → Set M := fun i ↦ f i ⁻¹' {y} ∩ U i
  have hZ (i : ι) : (A i).Finite :=
    Finite.of_finite_image (S.finite_toSet.subset (hS ▸ subset_iUnion (fun j ↦ s j '' A j) i))
      (hinj i)
  set e := Fintype.equivFin ι
  set B : ι → Set M := fun i ↦ {p ∈ A i | ∃ j, e j < e i ∧ s i p ∈ s j '' A j}
  set V : ι → Opens M := fun i ↦ ⟨U i \ B i,
    (U i).isOpen.sdiff ((hZ i).subset (sep_subset _ _)).isClosed⟩
  have hmemV (i : ι) (p : M) : p ∈ V i ↔ p ∈ U i ∧ p ∉ B i := by
    simp only [V, Opens.mem_mk, mem_sdiff, SetLike.mem_coe]
  have hVA (i : ι) : f i ⁻¹' {y} ∩ V i ⊆ A i := fun p hp ↦ ⟨hp.1, ((hmemV i p).1 hp.2).1⟩
  -- The chart `V i` sees exactly the points of `U i` that no earlier chart sees.
  have hmem (i : ι) (z : Z) :
      z ∈ s i '' (f i ⁻¹' {y} ∩ V i) ↔ z ∈ s i '' A i ∧ ∀ j, e j < e i → z ∉ s j '' A j := by
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_image_of_mem _ (hVA i hp),
        fun j hj hpj ↦ ((hmemV i p).1 hp.2).2 ⟨hVA i hp, j, hj, hpj⟩⟩
    · rintro ⟨⟨p, hp, rfl⟩, hz⟩
      exact ⟨p, ⟨hp.1, (hmemV i p).2 ⟨hp.2, fun hpB ↦ hpB.2.elim fun j hj ↦ hz j hj.1 hj.2⟩⟩,
        rfl⟩
  have hdisj : Pairwise fun i j ↦
      Disjoint (s i '' (f i ⁻¹' {y} ∩ V i)) (s j '' (f j ⁻¹' {y} ∩ V j)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun z hi hj ↦ ?_
    rw [hmem] at hi hj
    rcases lt_or_gt_of_ne (e.injective.ne hij) with h | h
    · exact hj.2 i h hi.1
    · exact hi.2 j h hj.1
  have hcover : ⋃ i, s i '' (f i ⁻¹' {y} ∩ V i) = S := by
    refine Subset.antisymm (hS ▸ iUnion_mono fun i ↦ image_mono (hVA i)) fun z hz ↦ ?_
    -- A point of `S` is seen by the first chart that sees it.
    rw [← hS] at hz
    obtain ⟨i, hi, hmin⟩ := Set.exists_min_image {i | z ∈ s i '' A i} e (toFinite _)
      (mem_iUnion.1 hz)
    exact mem_iUnion.2 ⟨i, (hmem i z).2 ⟨hi, fun j hj hzj ↦ (hmin j hzj).not_gt hj⟩⟩
  exact ⟨V, fun i ↦ le_iff_mem_imp_mem.2 fun p hp ↦ ((hmemV i p).1 hp).1, hdisj, hcover,
    o.sum_localDegree_restrict_eq_sum o' hE hF (fun i ↦ (hinj i).mono (hVA i)) hdisj hcover
      fun i p hp ↦ hν i p (hVA i hp)⟩

end Manifold

section Normed

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (o' : HomologicalOrientation F F n) (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)

include hF in
/-- **Rouché's principle.** Let `U` have compact closure, and let `f, g : M → F` satisfy
`‖g x - f x‖ < ‖f x - y‖ + ‖g x - y‖` on the frontier of `U`. Then `f` and `g` have the same local
degree on `U` at `y`: the straight-line homotopy from `f` to `g` takes no value `y` on the
frontier. -/
theorem localDegree_restrict_eq_of_norm_sub_lt {U : Opens M}
    (hU : IsCompact (closure (U : Set M))) {f g : C(M, F)} {y : F}
    (hfg : ∀ x ∈ frontier (U : Set M), ‖g x - f x‖ < ‖f x - y‖ + ‖g x - y‖) :
    (o.comap U.isOpenEmbedding').localDegree o' hE (f.restrict U) y =
      (o.comap U.isOpenEmbedding').localDegree o' hE (g.restrict U) y := by
  refine o.localDegree_restrict_eq_of_homotopy o' hE hF hU (.affine f g) fun t x hx hxy ↦ ?_
  -- A solution `y` lies on the segment from `f x` to `g x`, so its distances to the endpoints
  -- add up to only `‖g x - f x‖`.
  simp only [ContinuousMap.Homotopy.affine_apply] at hxy
  have hle := (show Wbtw ℝ (f x) y (g x) from ⟨t, t.property, hxy⟩).dist_add_dist
  rw [dist_comm y, dist_comm (f x) (g x), dist_eq_norm, dist_eq_norm, dist_eq_norm] at hle
  exact (hfg x hx).ne' hle

include hF in
/-- **The boundary margin of an isolating open set.** Let `U` have compact closure and let `f` take
no value `y` on the frontier of `U`. Then there is a margin `b > 0` with `b ≤ ‖f x - y‖` on the
frontier, and every map `g` with `‖g x - f x‖ < b` on the frontier has the same local degree on
`U` at `y` as `f`. -/
theorem exists_pos_forall_localDegree_restrict_eq {U : Opens M}
    (hU : IsCompact (closure (U : Set M))) {f : C(M, F)} {y : F}
    (hf : ∀ x ∈ frontier (U : Set M), f x ≠ y) :
    ∃ b > 0, (∀ x ∈ frontier (U : Set M), b ≤ ‖f x - y‖) ∧
      ∀ g : C(M, F), (∀ x ∈ frontier (U : Set M), ‖g x - f x‖ < b) →
        (o.comap U.isOpenEmbedding').localDegree o' hE (g.restrict U) y =
          (o.comap U.isOpenEmbedding').localDegree o' hE (f.restrict U) y := by
  have hfr : IsCompact (frontier (U : Set M)) :=
    hU.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨b, hb, hbf⟩ := hfr.exists_forall_le' (f := fun x ↦ ‖f x - y‖) (by fun_prop)
    fun x hx ↦ norm_pos_iff.2 (sub_ne_zero.2 (hf x hx))
  exact ⟨b, hb, hbf, fun g hg ↦ (o.localDegree_restrict_eq_of_norm_sub_lt o' hE hF hU
    fun x hx ↦ lt_add_of_lt_of_nonneg ((hg x hx).trans_le (hbf x hx)) (norm_nonneg _)).symm⟩

include hF in
/-- **Counting solutions of positive local index.** Let `U` have compact closure, let `f` take no
value `y` on the frontier of `U`, and let all solutions of `f x = y` in `U` have positive local
index. Then there are finitely many of them, and at most as many as the local degree of `f` on `U`
at `y`. -/
theorem finite_and_ncard_le_localDegree_restrict {U : Opens M}
    (hU : IsCompact (closure (U : Set M))) {f : C(M, F)} {y : F}
    (hf : ∀ x ∈ frontier (U : Set M), f x ≠ y)
    (h : ∀ x ∈ U, f x = y → 0 < o.localIndex o' f x) :
    (f ⁻¹' {y} ∩ U).Finite ∧ ((f ⁻¹' {y} ∩ U).ncard : ℤ) ≤
      (o.comap U.isOpenEmbedding').localDegree o' hE (f.restrict U) y := by
  have hfr : frontier (U : Set M) = closure U \ U := U.isOpen.frontier_eq
  -- The solutions are isolated since their local indices do not vanish.
  have hfin : (f ⁻¹' {y} ∩ U).Finite := by
    refine Finite.subset ((hU.inter_left
      (isClosed_singleton.preimage f.continuous)).finite_of_finite_nhdsWithin fun x hx ↦ ?_)
      (inter_subset_inter_right _ subset_closure)
    refine ⟨{x}, ?_, finite_singleton x⟩
    have hfx : f x = y := hx.1
    have hxU : x ∈ U := by_contra fun hxU ↦ hf x (hfr ▸ ⟨hx.2, hxU⟩) hfx
    have hiso : ∀ᶠ p in 𝓝[≠] x, f p ≠ y := by
      by_contra hfreq
      refine (h x hxU hfx).ne' (o.localIndex_of_frequently_eq o' f ?_)
      simpa [hfx] using hfreq
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 hiso),
      self_mem_nhdsWithin] with p hp hpf using by_contra fun hpx ↦ hp hpx hpf.1
  refine ⟨hfin, ?_⟩
  rw [o.localDegree_restrict_eq_sum_localIndex o' hE hF hfin, ncard_eq_toFinset_card _ hfin,
    Finset.cast_card]
  exact Finset.sum_le_sum fun x hx ↦ Int.add_one_le_of_lt
    (h x (hfin.mem_toFinset.1 hx).2 (hfin.mem_toFinset.1 hx).1)

include hF in
/-- **Positivity of a local index from approximating maps.** Let `U` have compact closure, and let
`x₀ ∈ U` be the only possible solution of `f x = y` in this closure. Suppose that there are maps
`g` arbitrarily close to `f` on the frontier of `U` for which `g x = y` has a solution in `U`, and
all of whose solutions in `U` have positive local index. Then `f` has positive local index at `x₀`.
(In particular `f x₀ = y`.) The solutions of `g x = y` may move away from `x₀`, and there may be
several. -/
theorem localIndex_pos_of_forall_exists {U : Opens M} (hU : IsCompact (closure (U : Set M)))
    {f : C(M, F)} {x₀ : M} (hx₀ : x₀ ∈ U) {y : F}
    (hf : ∀ x ∈ closure (U : Set M), f x = y → x = x₀)
    (h : ∀ β > 0, ∃ g : C(M, F), (∀ x ∈ frontier (U : Set M), ‖g x - f x‖ < β) ∧
      (∃ x ∈ U, g x = y) ∧ ∀ x ∈ U, g x = y → 0 < o.localIndex o' g x) :
    0 < o.localIndex o' f x₀ := by
  -- A positive local index forces the dimension of `M` to be `n`.
  have hE : finrank ℝ E = n := by
    by_contra hE
    obtain ⟨g, -, ⟨x, hx, hgx⟩, hg⟩ := h 1 one_pos
    exact (hg x hx hgx).ne' (o.localIndex_eq_zero_of_finrank_ne o' hE hF g x)
  have hfr : frontier (U : Set M) = closure U \ U := U.isOpen.frontier_eq
  obtain ⟨β, hβ, hβf, hdeg⟩ := o.exists_pos_forall_localDegree_restrict_eq o' hE hF hU (f := f)
    (y := y) fun x hx hxy ↦ (hfr ▸ hx).2 (hf x (hfr ▸ hx).1 hxy ▸ hx₀)
  obtain ⟨g, hgf, ⟨x₁, hx₁, hgx₁⟩, hg⟩ := h β hβ
  -- The local degree on `U` is at least the number of solutions for `g`.
  have hpos : 0 < (o.comap U.isOpenEmbedding').localDegree o' hE (f.restrict U) y := by
    obtain ⟨hfin, hle⟩ := o.finite_and_ncard_le_localDegree_restrict o' hE hF hU (f := g) (y := y)
      (fun x hx hgx ↦ (hβf x hx).not_gt (by simpa [hgx, norm_sub_rev] using hgf x hx)) hg
    rw [← hdeg g hgf]
    exact (Int.natCast_pos.2 ((ncard_pos hfin).2 ⟨x₁, hgx₁, hx₁⟩)).trans_le hle
  -- So `f x = y` has a solution in `U`, which is `x₀`, and the degree is its local index.
  obtain ⟨x, hx, hfx⟩ := o.exists_mem_apply_eq_of_localDegree_restrict_ne_zero o' hE hF hpos.ne'
  obtain rfl := hf x (subset_closure hx) hfx
  subst hfx
  exact hpos.trans_eq (o.localIndex_eq_localDegree_comp o' hE hF U.isOpenEmbedding' f
    (u := ⟨x, hx₀⟩) fun z hz ↦ Subtype.ext (hf z (subset_closure z.property) hz)).symm

include hF in
/-- **An isolated solution of nonzero local index persists.** Let `U` have compact closure, and let
`x₀ ∈ U` be the only solution of `f x = f x₀` in this closure. If `f` has nonzero local index at
`x₀`, then for every map `g` close enough to `f` on the frontier of `U` the equation `g x = f x₀`
has a solution in `U`. -/
theorem exists_pos_forall_exists_mem_apply_eq_of_localIndex_ne_zero {U : Opens M}
    (hU : IsCompact (closure (U : Set M))) {f : C(M, F)} {x₀ : M} (hx₀ : x₀ ∈ U)
    (hf : ∀ x ∈ closure (U : Set M), f x = f x₀ → x = x₀) (h : o.localIndex o' f x₀ ≠ 0) :
    ∃ β > 0, ∀ g : C(M, F), (∀ x ∈ frontier (U : Set M), ‖g x - f x‖ < β) →
      ∃ x ∈ U, g x = f x₀ := by
  -- A nonzero local index forces the dimension of `M` to be `n`.
  have hE : finrank ℝ E = n := by_contra fun hE ↦
    h (o.localIndex_eq_zero_of_finrank_ne o' hE hF f x₀)
  have hfr : frontier (U : Set M) = closure U \ U := U.isOpen.frontier_eq
  obtain ⟨β, hβ, -, hdeg⟩ := o.exists_pos_forall_localDegree_restrict_eq o' hE hF hU (f := f)
    (y := f x₀) fun x hx hxy ↦ (hfr ▸ hx).2 (hf x (hfr ▸ hx).1 hxy ▸ hx₀)
  -- The local degree of `f` on `U` is its local index at `x₀`, and `g` has the same degree.
  refine ⟨β, hβ, fun g hg ↦
    o.exists_mem_apply_eq_of_localDegree_restrict_ne_zero o' hE hF (hdeg g hg ▸ ?_)⟩
  exact fun h0 ↦ h ((o.localIndex_eq_localDegree_comp o' hE hF U.isOpenEmbedding' f
    (u := ⟨x₀, hx₀⟩) fun z hz ↦ Subtype.ext (hf z (subset_closure z.property) hz)).trans h0)

/-- The form of
`TauCeti.HomologicalOrientation.exists_pos_forall_exists_mem_apply_eq_of_localIndex_ne_zero` on a
closed ball of a normed space: if `f` has nonzero local index at `x₀`, then for every `s > 0` every
map which is continuous on the closed ball of radius `s` about `x₀` and uniformly close enough to
`f` there takes the value `f x₀` in the open ball. -/
theorem exists_pos_forall_exists_mem_ball_apply_eq_of_localIndex_ne_zero
    (o : HomologicalOrientation E E n) (o' : HomologicalOrientation F F n) (hF : finrank ℝ F = n)
    {f : C(E, F)} {x₀ : E} {s : ℝ} (hs : 0 < s) (h : o.localIndex o' f x₀ ≠ 0) :
    ∃ β > 0, ∀ g : E → F, ContinuousOn g (Metric.closedBall x₀ s) →
      (∀ x ∈ Metric.closedBall x₀ s, ‖g x - f x‖ < β) → ∃ x ∈ Metric.ball x₀ s, g x = f x₀ := by
  -- A nonzero local index makes `x₀` isolated in its fibre: shrink the ball so that `x₀` is the
  -- only solution of `f x = f x₀` in its closure.
  obtain ⟨ε, hε, hεf⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (Filter.not_frequently.1 fun hfr ↦ h (o.localIndex_of_frequently_eq o' f hfr)))
  have ht : 0 < min s (ε / 2) := lt_min hs (half_pos hε)
  have hts : Metric.closedBall x₀ (min s (ε / 2)) ⊆ Metric.closedBall x₀ s :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  let U : Opens E := ⟨Metric.ball x₀ (min s (ε / 2)), Metric.isOpen_ball⟩
  have hcl : closure (U : Set E) = Metric.closedBall x₀ (min s (ε / 2)) := closure_ball _ ht.ne'
  obtain ⟨β, hβ, hpers⟩ := o.exists_pos_forall_exists_mem_apply_eq_of_localIndex_ne_zero o' hF
    (U := U) (hcl ▸ isCompact_closedBall _ _) (Metric.mem_ball_self ht) (fun x hx hfx ↦
      by_contra fun hne ↦ hεf (((Metric.mem_closedBall.1 (hcl ▸ hx)).trans
        (min_le_right _ _)).trans_lt (half_lt_self hε)) hne hfx) h
  refine ⟨β, hβ, fun g hg hgβ ↦ ?_⟩
  -- Extend `g` from the smaller closed ball to a continuous map on the whole space.
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (Y := F) Metric.isClosed_closedBall
    ⟨_, (hg.mono hts).domRestrict⟩
  have hG' (x) (hx : x ∈ Metric.closedBall x₀ (min s (ε / 2))) : G x = g x := congr($hG ⟨x, hx⟩)
  obtain ⟨x, hx, hGx⟩ := hpers G fun x hx ↦ by
    have hx' : x ∈ Metric.closedBall x₀ (min s (ε / 2)) := hcl ▸ frontier_subset_closure hx
    rw [hG' x hx']
    exact hgβ x (hts hx')
  exact ⟨x, Metric.ball_subset_ball (min_le_left _ _) hx,
    (hG' x (Metric.ball_subset_closedBall hx)).symm.trans hGx⟩

end Normed

end HomologicalOrientation

end TauCeti
