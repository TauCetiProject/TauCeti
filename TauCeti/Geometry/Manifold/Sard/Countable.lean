/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# Common regular values of countably many maps

Sard's theorem makes the critical values of one smooth map a null set. Since a countable union of
null sets is null, countably many maps `f i : M i → N` into one manifold, defined on manifolds of
possibly different dimensions, have common regular values, and these are dense
(`TauCeti.dense_setOf_forall_isRegularPoint`). The maps are only required to be smooth at the points
of given sets `s i`, and only the points of these sets are then regular.

For real functions which are smooth below a level `c`, every interval below `c` contains a common
regular value (`TauCeti.exists_mem_Ioo_forall_isRegularValue_of_contMDiffOn`). This is used for
sequences of energies on the finite-dimensional approximations of a path or loop space, which are
to be cut at the same level.

## Main results

* `TauCeti.dense_setOf_forall_isRegularPoint`: density of the common regular values.
* `TauCeti.exists_mem_Ioo_forall_isRegularValue_of_contMDiffOn`: common regular values, below a
  level, of real functions smooth below that level.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 6.10 (Sard).
-/

public section

open Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {ι : Type*} [Countable ι]
  {E H M : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] [∀ i, TopologicalSpace (H i)]
  {I : ∀ i, ModelWithCorners ℝ (E i) (H i)} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (H i) (M i)] [∀ i, BoundarylessManifold (I i) (M i)]
  [∀ i, LindelofSpace (M i)]

/-- **Common regular values are dense.** Let `f i : M i → N` be countably many maps from
boundaryless Lindelöf manifolds, possibly of different dimensions, and let `f i` be `C^k` at the
points of `s i`, with `k > dim (M i) - dim N` and `k ≥ 1`. The points `y` of `N` such that, for
every `i`, all points of `s i` over `y` are regular points of `f i` form a dense set. -/
theorem dense_setOf_forall_isRegularPoint
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {k : ℕ∞ω} [∀ i, IsManifold (I i) k (M i)] [IsManifold J k N] {f : ∀ i, M i → N}
    {s : ∀ i, Set (M i)} (hk : ∀ i, ((finrank ℝ (E i) - finrank ℝ E' + 1 : ℕ) : ℕ∞ω) ≤ k)
    (hf : ∀ i, ∀ x ∈ s i, ContMDiffAt (I i) J k (f i) x) :
    Dense {y | ∀ i, ∀ x ∈ s i, f i x = y → IsRegularPoint (I i) J (f i) x} := by
  borelize E'
  have hnull : IsNullSet J (⋃ i, f i '' {x ∈ s i | ¬IsRegularPoint (I i) J (f i) x}) :=
    .iUnion fun i ↦ isNullSet_image_of_not_isRegularPoint_of_contMDiffAt (hk i)
      (fun x hx ↦ hf i x hx.1) fun _ hx ↦ hx.2
  refine hnull.dense_compl.mono ?_
  intro y hy i x hx hxy
  by_contra hreg
  exact hy (mem_iUnion.2 ⟨i, x, ⟨hx, hreg⟩, hxy⟩)

/-- **Common regular values below a level.** Let `f i` be countably many continuous functions on
boundaryless Lindelöf manifolds, possibly of different dimensions, each smooth on `{f i < c}`. Every
interval `(a, b)` with `b ≤ c` contains a common regular value of all of them. -/
theorem exists_mem_Ioo_forall_isRegularValue_of_contMDiffOn [∀ i, IsManifold (I i) ∞ (M i)]
    {f : ∀ i, M i → ℝ} {a b c : ℝ} (hf : ∀ i, Continuous (f i))
    (hfc : ∀ i, ContMDiffOn (I i) 𝓘(ℝ) ∞ (f i) {x | f i x < c}) (hab : a < b) (hbc : b ≤ c) :
    ∃ t ∈ Ioo a b, ∀ i, IsRegularValue (I i) 𝓘(ℝ) (f i) t := by
  obtain ⟨t, ht, hab'⟩ := (dense_setOf_forall_isRegularPoint (J := 𝓘(ℝ)) (k := ∞) (by simp)
    fun i x hx ↦ (hfc i).contMDiffAt
      ((isOpen_lt (hf i) continuous_const).mem_nhds hx)).exists_between hab
  exact ⟨t, hab', fun i ↦ isRegularValue_iff.2 fun x hx ↦
    ht i x (hx.trans_lt (hab'.2.trans_le hbc)) hx⟩

end TauCeti
