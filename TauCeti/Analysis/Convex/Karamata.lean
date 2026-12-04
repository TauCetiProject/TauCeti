/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Jensen
public import TauCeti.Algebra.Order.BigOperators.Majorization
public import TauCeti.Analysis.Convex.PermutationOrbit
import TauCeti.Analysis.Convex.DoublyStochasticMatrix

/-!
# The Hardy–Littlewood–Pólya theorem and Karamata's inequality

For real vectors `x y : ι → ℝ` on a finite index type, majorization `x ≺ y`
(`TauCeti.Majorizes x y`) compares the largest subset sums. This file characterises it in three
ways: by the convex hull of the rearrangements of `y` (Rado), by doubly stochastic matrices
(Hardy–Littlewood–Pólya), and by sums of convex functions (Karamata), and it gives the equality
case of Karamata's inequality for strictly convex functions.

The vectors majorized by `y` form a convex set, since every largest subset sum is subadditive and
positively homogeneous; it contains the rearrangements of `y`, hence their convex hull. For the
converse, transport to `Fin n` along an equivalence and use Rado's theorem for the decreasing
rearrangement of `y`. Birkhoff's theorem identifies the convex hull of the rearrangements with the
images `D *ᵥ y` under doubly stochastic matrices `D`, which gives the Hardy–Littlewood–Pólya
theorem, and Jensen's inequality in every row of `D` gives Karamata's inequality. Conversely, the
hinge functions `t ↦ max (t - c) 0` recover the largest subset sums from sums of convex functions.
In the equality case, write `x` as a convex combination of rearrangements of `y`: equality forces
equality in Jensen's inequality at every coordinate, so all rearrangements of positive weight
agree with `x`.

## Main results

* `TauCeti.convex_setOf_majorizes`: the vectors majorized by `y` form a convex set.
* `TauCeti.majorizes_iff_mem_convexHull_range_comp_perm`: **Rado's theorem**, `x ≺ y` exactly
  when `x` lies in the convex hull of the rearrangements `y ∘ σ`.
* `TauCeti.majorizes_iff_exists_doublyStochastic`: the **Hardy–Littlewood–Pólya theorem**,
  `x ≺ y` exactly when `x = D *ᵥ y` for a doubly stochastic matrix `D`.
* `TauCeti.Majorizes.sum_le_sum_of_convexOn`: **Karamata's inequality**,
  `∑ i, φ (x i) ≤ ∑ i, φ (y i)` for `x ≺ y` and `φ` convex on a set containing the entries of `y`.
* `TauCeti.majorizes_iff_forall_convexOn`: `x ≺ y` exactly when
  `∑ i, φ (x i) ≤ ∑ i, φ (y i)` for every convex `φ : ℝ → ℝ`.
* `TauCeti.Majorizes.sum_eq_sum_iff_of_strictConvexOn`: for strictly convex `φ`, equality holds
  in Karamata's inequality exactly when `x` is a rearrangement of `y`.

## References

* G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press
  (1952), Theorem 46 (p. 49) and Theorem 108 (p. 89).
* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer (2011), 2.B.2 and 2.B.3 (pp. 33–34), 3.C.1 and 3.C.1.a
  (p. 92), 4.B.1 (p. 156).
* P. S. Bullen, *Handbook of Means and Their Inequalities*, Kluwer (2003), Chapter I, Theorem 10
  (p. 30).

The Hardy–Littlewood–Pólya theorem, Karamata's inequality and its equality case are adapted from
`isMajorizedBy_iff_exists_doublyStochastic`, `IsMajorizedBy.sum_convex_le` and
`IsMajorizedBy.sum_strictConvex_eq_iff` in `CKMA/Analysis/Convex/Majorization.lean` of the
lean-CKMA project, https://github.com/bjbraams/lean-CKMA, restated for majorization by largest
subset sums on an arbitrary finite index type.
-/

public section

open Finset Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The vectors majorized by `y` form a convex set. -/
theorem convex_setOf_majorizes {𝕜 M : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid M]
    [LinearOrder M] [IsOrderedAddMonoid M] [Module 𝕜 M] [PosSMulMono 𝕜 M] (y : ι → M) :
    Convex 𝕜 {x | Majorizes x y} := by
  intro x hx z hz a b ha hb hab
  refine ⟨?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, sum_add_distrib, ← smul_sum, hx.sum, hz.sum,
      ← add_smul, hab, one_smul]
  · calc maxSubsetSum i (a • x + b • z) ≤ maxSubsetSum i (a • x) + maxSubsetSum i (b • z) :=
          maxSubsetSum_add_le i _ _
      _ = a • maxSubsetSum i x + b • maxSubsetSum i z := by
          rw [maxSubsetSum_smul ha, maxSubsetSum_smul hb]
      _ ≤ a • maxSubsetSum i y + b • maxSubsetSum i y :=
          add_le_add (smul_le_smul_of_nonneg_left (hx.sums i) ha)
            (smul_le_smul_of_nonneg_left (hz.sums i) hb)
      _ = maxSubsetSum i y := by rw [← add_smul, hab, one_smul]

/-- **Rado's theorem.** A real vector `x` is majorized by `y` exactly when `x` lies in the convex
hull of the rearrangements `y ∘ σ` of `y`. -/
theorem majorizes_iff_mem_convexHull_range_comp_perm {x y : ι → ℝ} :
    Majorizes x y ↔ x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm ι ↦ y ∘ σ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ convexHull_min ?_ (convex_setOf_majorizes y) h⟩
  · -- Transport to `Fin n` along `e`, and compare with the decreasing rearrangement `w` of `y`.
    set e := (Fintype.equivFin ι).symm
    set w := (y ∘ e) ∘ Tuple.sortDesc (y ∘ e)
    have hw : Antitone w := Tuple.antitone_sortDesc (y ∘ e)
    have hxw : Majorizes ((x ∘ e) ∘ Tuple.sortDesc (x ∘ e)) w := by
      rw [majorizes_comp_perm_left_iff, majorizes_comp_perm_right_iff, majorizes_comp_equiv_iff]
      exact h
    rw [majorizes_iff_prefixSum_of_antitone (Tuple.antitone_sortDesc _) hw] at hxw
    have hmem : x ∘ e ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm _ ↦ w ∘ σ) := by
      rw [mem_convexHull_range_comp_perm_iff hw, ← hxw.2]
      exact ⟨hxw.1, (Equiv.sum_comp (Tuple.sortDesc (x ∘ e)) (x ∘ e)).symm⟩
    -- Precomposing with `e.symm` maps the rearrangements of `w` to rearrangements of `y`.
    have himage : LinearMap.funLeft ℝ ℝ e.symm '' Set.range (fun σ : Equiv.Perm _ ↦ w ∘ σ) ⊆
        Set.range fun σ : Equiv.Perm ι ↦ y ∘ σ := by
      rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨e.permCongr (Tuple.sortDesc (y ∘ e) * σ), by
        ext; simp [w, Equiv.permCongr_apply]⟩
    refine convexHull_mono himage ?_
    rw [← LinearMap.image_convexHull]
    exact ⟨x ∘ e, hmem, by ext; simp⟩
  · rintro _ ⟨σ, rfl⟩
    exact (majorizes_comp_perm_left_iff σ).2 (Majorizes.refl y)

/-- **Hardy–Littlewood–Pólya theorem.** A real vector `x` is majorized by `y` exactly when
`x = D *ᵥ y` for some doubly stochastic matrix `D`. -/
theorem majorizes_iff_exists_doublyStochastic [DecidableEq ι] (x y : ι → ℝ) :
    Majorizes x y ↔ ∃ D ∈ doublyStochastic ℝ ι, x = D *ᵥ y := by
  rw [majorizes_iff_mem_convexHull_range_comp_perm, ← image_mulVec_doublyStochastic]
  exact ⟨fun ⟨D, hD, hx⟩ ↦ ⟨D, hD, hx.symm⟩, fun ⟨D, hD, hx⟩ ↦ ⟨D, hD, hx.symm⟩⟩

variable {β : Type*} [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β] [Module ℝ β]
  [IsStrictOrderedModule ℝ β]

/-- **Karamata's inequality.** If `x` is majorized by `y` and `φ` is convex on a set `s`
containing the entries of `y`, then `∑ i, φ (x i) ≤ ∑ i, φ (y i)`. -/
theorem Majorizes.sum_le_sum_of_convexOn {x y : ι → ℝ} (hxy : Majorizes x y) {s : Set ℝ}
    {φ : ℝ → β} (hφ : ConvexOn ℝ s φ) (hy : ∀ i, y i ∈ s) :
    ∑ i, φ (x i) ≤ ∑ i, φ (y i) := by
  classical
  obtain ⟨D, hD, rfl⟩ := (majorizes_iff_exists_doublyStochastic x y).1 hxy
  exact hφ.sum_map_mulVec_le_of_mem_doublyStochastic hD hy

/-- **Karamata's inequality, characterisation.** A real vector `x` is majorized by `y` exactly
when `∑ i, φ (x i) ≤ ∑ i, φ (y i)` for every convex function `φ : ℝ → ℝ`. -/
theorem majorizes_iff_forall_convexOn (x y : ι → ℝ) :
    Majorizes x y ↔ ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ → ∑ i, φ (x i) ≤ ∑ i, φ (y i) := by
  refine ⟨fun h φ hφ ↦ h.sum_le_sum_of_convexOn hφ fun _ ↦ Set.mem_univ _,
    fun h ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · refine le_antisymm (h id (convexOn_id convex_univ)) ?_
    simpa using h (fun t ↦ -t) (concaveOn_id convex_univ).neg
  classical
  rcases Nat.eq_zero_or_pos i with hi | hi
  · simp [maxSubsetSum_of_val_eq_zero hi]
  -- A set `S` of `i` indices carrying the largest entries of `y`, and its least entry `c`.
  obtain ⟨S, hS, hSsum⟩ := exists_sum_eq_maxSubsetSum i y
  have hSne : S.Nonempty := card_pos.1 (hS ▸ hi)
  set c := S.inf' hSne y
  -- Shifting the entries of an `i`-element set by `c` shifts their sum by `i * c`.
  have hshift (f : ι → ℝ) {U : Finset ι} (hU : U.card = i) :
      ∑ j ∈ U, (f j - c) = ∑ j ∈ U, f j - i * c := by
    simp [sum_sub_distrib, hU]
  -- The hinge function at `c` recovers `maxSubsetSum i y` from the entries of `y`.
  have hy : ∑ j, max (y j - c) 0 = maxSubsetSum i y - i * c := by
    have h₁ : ∀ j ∈ S, max (y j - c) 0 = y j - c :=
      fun j hj ↦ max_eq_left (sub_nonneg.2 (inf'_le y hj))
    have h₂ : ∀ j ∈ Sᶜ, max (y j - c) 0 = 0 := fun j hj ↦ max_eq_right (sub_nonpos.2
      (le_inf' hSne y fun k hk ↦ le_of_sum_eq_maxSubsetSum hS hSsum (mem_compl.1 hj) hk))
    rw [← sum_add_sum_compl S, sum_congr rfl h₁, sum_congr rfl h₂, hshift y hS, hSsum]
    simp
  have hconv : ConvexOn ℝ Set.univ fun t ↦ max (t - c) 0 :=
    ((convexOn_id convex_univ).add_const (-c)).sup (convexOn_const 0 convex_univ)
  obtain ⟨T, hT, hTsum⟩ := exists_sum_eq_maxSubsetSum i x
  calc maxSubsetSum i x = ∑ j ∈ T, (x j - c) + i * c := by
        rw [hshift x hT, hTsum, sub_add_cancel]
    _ ≤ ∑ j, max (x j - c) 0 + i * c := by
        gcongr
        exact (sum_le_sum fun j _ ↦ le_max_left _ _).trans
          (sum_le_univ_sum_of_nonneg fun _ ↦ le_max_right _ _)
    _ ≤ ∑ j, max (y j - c) 0 + i * c := add_le_add_left (h _ hconv) _
    _ = maxSubsetSum i y := by rw [hy, sub_add_cancel]

/-- **Equality case of Karamata's inequality.** If `x` is majorized by `y` and `φ` is strictly
convex on a set `s` containing the entries of `y`, then `∑ i, φ (x i) = ∑ i, φ (y i)` exactly
when `x` is a rearrangement `y ∘ σ` of `y`. -/
theorem Majorizes.sum_eq_sum_iff_of_strictConvexOn {x y : ι → ℝ} (hxy : Majorizes x y)
    {s : Set ℝ} {φ : ℝ → β} (hφ : StrictConvexOn ℝ s φ) (hy : ∀ i, y i ∈ s) :
    ∑ i, φ (x i) = ∑ i, φ (y i) ↔ ∃ σ : Equiv.Perm ι, x = y ∘ σ := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ Equiv.sum_comp σ fun i ↦ φ (y i)⟩
  -- Write `x` as a convex combination of rearrangements `y ∘ τ k` of `y`.
  obtain ⟨κ, _, w, z, hw₀, hw₁, hz, hx⟩ :=
    mem_convexHull_iff_exists_fintype.1 (majorizes_iff_mem_convexHull_range_comp_perm.1 hxy)
  choose τ hτ using hz
  have hxi (i : ι) : x i = ∑ k, w k • y (τ k i) := by
    simp [← hx, ← hτ]
  have hmem (i : ι) : ∀ k ∈ (univ : Finset κ), y (τ k i) ∈ s := fun _ _ ↦ hy _
  -- Jensen's inequality at every coordinate, with equality after summing over the coordinates.
  have hle (i : ι) : φ (x i) ≤ ∑ k, w k • φ (y (τ k i)) := by
    rw [hxi i]
    exact hφ.convexOn.map_sum_le (fun k _ ↦ hw₀ k) hw₁ (hmem i)
  have htot : ∑ i, ∑ k, w k • φ (y (τ k i)) = ∑ i, φ (y i) := by
    rw [sum_comm]
    simp_rw [← smul_sum, Equiv.sum_comp (τ _) fun i ↦ φ (y i), ← sum_smul, hw₁, one_smul]
  have heq := (sum_eq_sum_iff_of_le fun i _ ↦ hle i).1 (h.trans htot.symm)
  obtain ⟨k₀, hk₀⟩ : ∃ k, w k ≠ 0 := by
    by_contra! h₀
    simp [h₀] at hw₁
  refine ⟨τ k₀, funext fun i ↦ ?_⟩
  have hi := heq i (mem_univ i)
  rw [hxi i] at hi ⊢
  exact ((hφ.map_sum_eq_iff' (fun k _ ↦ hw₀ k) hw₁ (hmem i)).1 hi k₀ (mem_univ _) hk₀).symm

end TauCeti
