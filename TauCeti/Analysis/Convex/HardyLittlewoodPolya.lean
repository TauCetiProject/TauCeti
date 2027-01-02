/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Function
public import TauCeti.Algebra.Order.BigOperators.Majorization

import Mathlib.Analysis.Convex.Jensen
import TauCeti.Algebra.Order.BigOperators.Majorization.Monotone
import TauCeti.Analysis.Convex.DoublyStochasticMatrix
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.PermutationOrbit

/-!
# The Hardy–Littlewood–Pólya theorem and Karamata's inequality

For real vectors `x y : ι → ℝ` on a finite index type, majorization `x ≺ y`
(`TauCeti.Majorizes x y`) is characterised in three equivalent ways:

* *Rado's theorem*: `x` lies in the convex hull of the rearrangements `y ∘ σ` of `y`;
* the *Hardy–Littlewood–Pólya theorem*: `x = D *ᵥ y` for a doubly stochastic matrix `D`;
* `∑ i, φ (x i) ≤ ∑ i, φ (y i)` for every convex `φ : ℝ → ℝ`.

The set of vectors majorized by `y` is convex, since every largest subset sum
`TauCeti.maxSubsetSum i` is subadditive and positively homogeneous, and it contains every
rearrangement of `y`; so it contains the convex hull of the rearrangements, over every linearly
ordered semiring. Conversely, this convex hull is closed under Robin Hood transfers by
permutation invariance and convexity, so `TauCeti.Majorizes.mem_of_forall_robinHood_mem`
gives the reverse inclusion. By Birkhoff's theorem the convex hull of the
rearrangements of `y` is the set of images of `y` under doubly stochastic matrices
(`Matrix.image_mulVec_doublyStochastic`), which gives the Hardy–Littlewood–Pólya theorem.

*Karamata's inequality*, `∑ i, φ (x i) ≤ ∑ i, φ (y i)` for `x ≺ y` and `φ` convex on a set
containing the coordinates of `y`, follows because convex functions decrease under doubly
stochastic averaging (`ConvexOn.sum_map_mulVec_le_of_mem_doublyStochastic`); its prefix-sum
form for antitone tuples on `Fin n` is `TauCeti.sum_comp_le_of_prefixSum_le_of_sum_eq`.
Conversely, the convex functions `t ↦ max (t - c) 0` detect every largest subset sum
(`TauCeti.exists_sum_max_sub_add_eq_maxSubsetSum`), and `t ↦ t`, `t ↦ -t` detect the total.
Suppose `φ` is strictly convex on a set containing every rearrangement of `y` and is constant
on these rearrangements. Then it takes the value `φ y` at `x ≺ y` exactly when `x` is a
rearrangement of `y`. Indeed, strict Jensen forces every
rearrangement of positive weight in a convex combination representing `x` to agree with `x`.
Applying this to `z ↦ ∑ i, φ (z i)` gives the equality case of Karamata's inequality.

## Main results

* `TauCeti.convex_setOf_majorizes`: the vectors majorized by `y` form a convex set.
* `TauCeti.majorizes_of_mem_convexHull_range_comp_perm`: over a linearly ordered semiring, the
  convex hull of the rearrangements of `y` is majorized by `y`.
* `TauCeti.majorizes_mulVec_of_mem_doublyStochastic`: over a linearly ordered field, every doubly
  stochastic image of `y` is majorized by `y`.
* `TauCeti.mem_convexHull_range_comp_perm_iff_majorizes`: Rado's theorem on an arbitrary finite
  index type.
* `TauCeti.majorizes_iff_exists_doublyStochastic`: the Hardy–Littlewood–Pólya theorem.
* `TauCeti.Majorizes.sum_le_sum_of_convexOn`: Karamata's inequality.
* `TauCeti.majorizes_iff_forall_convexOn`: majorization is the order tested by convex functions.
* `TauCeti.Majorizes.map_eq_map_iff_of_strictConvexOn`: if `φ` is strictly convex on a set
  containing every rearrangement of `y` and constant on those rearrangements, equality under
  majorization characterizes the rearrangements of `y`.
* `TauCeti.Majorizes.sum_eq_sum_iff_of_strictConvexOn`: for strictly convex `φ`, equality holds
  in Karamata's inequality exactly when `x` is a rearrangement of `y`.
* `TauCeti.Majorizes.sum_lt_sum_of_strictConvexOn`: Karamata's inequality is strict for strictly
  convex `φ` and distinct vectors that are ordered the same way.

## References

* G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, 2nd ed., Cambridge University Press
  (1952), Theorems 46 (p. 49) and 108 (p. 89).
* A. W. Marshall, I. Olkin, B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer (2011), 2.B.2 (p. 33), 3.C.1 (p. 92), 4.B.1 (p. 156) and
  4.C.1 (p. 162).
* J. Karamata, *Sur une inégalité relative aux fonctions convexes*, Publ. Math. Univ. Belgrade
  **1** (1932), 145–148.
* R. Rado, *An inequality*, J. London Math. Soc. **27** (1952), 1–6.
* P. S. Bullen, *Handbook of Means and Their Inequalities*, Kluwer (2003), Chapter I, Theorem 10
  (p. 30).

The equality case of Karamata's inequality is adapted from `IsMajorizedBy.sum_strictConvex_eq_iff`
in `CKMA/Analysis/Convex/Majorization.lean` of the lean-CKMA project,
https://github.com/bjbraams/lean-CKMA, restated for majorization by largest subset sums on an
arbitrary finite index type.
-/

public section

open Finset Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### Convex hulls of rearrangements are majorized -/

section OrderedSemiring

/-- The vectors majorized by `y` form a convex set. -/
theorem convex_setOf_majorizes {R : Type*} [Semiring R] [LinearOrder R] [IsOrderedRing R]
    (y : ι → R) : Convex R {x | Majorizes x y} := by
  intro a ha b hb s t hs ht hst
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  refine ⟨?_, fun i ↦ ?_⟩
  · simp [sum_add_distrib, ← mul_sum, ha.sum, hb.sum, ← add_mul, hst]
  · calc maxSubsetSum i (s • a + t • b) ≤ maxSubsetSum i (s • a) + maxSubsetSum i (t • b) :=
          maxSubsetSum_add_le i _ _
      _ = s • maxSubsetSum i a + t • maxSubsetSum i b := by
          rw [maxSubsetSum_smul hs, maxSubsetSum_smul ht]
      _ ≤ s • maxSubsetSum i y + t • maxSubsetSum i y := by
          gcongr
          exacts [ha.sums i, hb.sums i]
      _ = maxSubsetSum i y := by rw [← add_smul, hst, one_smul]

/-- Every point of the convex hull of the rearrangements `y ∘ σ` of `y` is majorized by `y`. -/
theorem majorizes_of_mem_convexHull_range_comp_perm {R : Type*} [Semiring R] [LinearOrder R]
    [IsOrderedRing R] {x y : ι → R}
    (hx : x ∈ convexHull R (Set.range fun σ : Equiv.Perm ι ↦ y ∘ σ)) : Majorizes x y :=
  convexHull_min (by rintro _ ⟨σ, rfl⟩; simp) (convex_setOf_majorizes y) hx

/-- The image of `y` under a doubly stochastic matrix is majorized by `y`. -/
theorem majorizes_mulVec_of_mem_doublyStochastic {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [DecidableEq ι] {D : Matrix ι ι R} (hD : D ∈ doublyStochastic R ι)
    (y : ι → R) : Majorizes (D *ᵥ y) y :=
  majorizes_of_mem_convexHull_range_comp_perm (mulVec_mem_convexHull_range_comp_perm hD y)

end OrderedSemiring

/-! ### Rado's theorem and the Hardy–Littlewood–Pólya theorem -/

/-- **Rado's theorem.** A vector `x` lies in the convex hull of the rearrangements `y ∘ σ`
of `y` exactly when `x` is majorized by `y`. -/
theorem mem_convexHull_range_comp_perm_iff_majorizes {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (x y : ι → R) :
    x ∈ convexHull R (Set.range fun σ : Equiv.Perm ι ↦ y ∘ σ) ↔ Majorizes x y := by
  refine ⟨majorizes_of_mem_convexHull_range_comp_perm, fun h ↦ ?_⟩
  classical
  exact h.mem_of_forall_robinHood_mem
    (fun _ hz _ _ _ ↦ robinHood_mem_convexHull_range_comp_perm hz)
    (subset_convexHull R _ ⟨1, rfl⟩)

/-- **The Hardy–Littlewood–Pólya theorem.** A vector `x` is majorized by `y` exactly when
`x = D *ᵥ y` for a doubly stochastic matrix `D`. -/
theorem majorizes_iff_exists_doublyStochastic {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [DecidableEq ι] (x y : ι → R) :
    Majorizes x y ↔ ∃ D ∈ doublyStochastic R ι, x = D *ᵥ y := by
  rw [← mem_convexHull_range_comp_perm_iff_majorizes, ← image_mulVec_doublyStochastic]
  simp only [Set.mem_image, SetLike.mem_coe, eq_comm]

/-! ### Karamata's inequality -/

/-- **Karamata's inequality.** If `x` is majorized by `y` and `φ` is convex on a set `s`
containing the coordinates of `y`, then `∑ i, φ (x i) ≤ ∑ i, φ (y i)`. -/
theorem Majorizes.sum_le_sum_of_convexOn {β : Type*} [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] [Module ℝ β] [IsStrictOrderedModule ℝ β] {x y : ι → ℝ}
    (hxy : Majorizes x y) {s : Set ℝ} {φ : ℝ → β} (hφ : ConvexOn ℝ s φ) (hy : ∀ i, y i ∈ s) :
    ∑ i, φ (x i) ≤ ∑ i, φ (y i) := by
  classical
  obtain ⟨D, hD, rfl⟩ := (majorizes_iff_exists_doublyStochastic x y).1 hxy
  exact hφ.sum_map_mulVec_le_of_mem_doublyStochastic hD hy

/-- **Majorization is the order tested by convex functions.** A real vector `x` is majorized by
`y` exactly when `∑ i, φ (x i) ≤ ∑ i, φ (y i)` for every convex `φ : ℝ → ℝ`. -/
theorem majorizes_iff_forall_convexOn (x y : ι → ℝ) :
    Majorizes x y ↔ ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ → ∑ i, φ (x i) ≤ ∑ i, φ (y i) := by
  refine ⟨fun h φ hφ ↦ h.sum_le_sum_of_convexOn hφ fun _ ↦ Set.mem_univ _, fun h ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · -- The totals are tested by `t ↦ t` and `t ↦ -t`.
    refine le_antisymm (h id (convexOn_id convex_univ)) ?_
    simpa [sum_neg_distrib] using h (fun t ↦ -t) (concaveOn_id convex_univ).neg
  · -- The largest sums of `i` coordinates are tested by `t ↦ max (t - c) 0` at a suitable `c`.
    obtain ⟨c, hc⟩ := exists_sum_max_sub_add_eq_maxSubsetSum i y
    -- The pointwise supremum `(id - c) ⊔ 0` is `t ↦ max (t - c) 0` by definition.
    have hφ : ConvexOn ℝ Set.univ fun t : ℝ ↦ max (t - c) 0 :=
      ((convexOn_id convex_univ).sub (concaveOn_const c convex_univ)).sup
        (convexOn_const 0 convex_univ)
    calc maxSubsetSum i x ≤ ∑ j, max (x j - c) 0 + (i : ℕ) • c :=
          maxSubsetSum_le_sum_max_sub_add i x c
      _ ≤ ∑ j, max (y j - c) 0 + (i : ℕ) • c := by
          gcongr ?_ + _
          exact h _ hφ
      _ = maxSubsetSum i y := hc

/-- Suppose `φ` is strictly convex on a set containing every rearrangement of `y` and is constant
on those rearrangements. For `x` majorized by `y`, `φ x = φ y` exactly when `x` is a rearrangement
of `y`. -/
theorem Majorizes.map_eq_map_iff_of_strictConvexOn {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    [Module 𝕜 β] [IsStrictOrderedModule 𝕜 β] {x y : ι → 𝕜} (hxy : Majorizes x y)
    {s : Set (ι → 𝕜)} {φ : (ι → 𝕜) → β} (hφ : StrictConvexOn 𝕜 s φ)
    (hy : ∀ σ : Equiv.Perm ι, y ∘ σ ∈ s) (hsym : ∀ σ : Equiv.Perm ι, φ (y ∘ σ) = φ y) :
    φ x = φ y ↔ ∃ σ : Equiv.Perm ι, x = y ∘ σ := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ hsym σ⟩
  obtain ⟨κ, _, w, z, hw₀, hw₁, hz, hx⟩ :=
    mem_convexHull_iff_exists_fintype.1 ((mem_convexHull_range_comp_perm_iff_majorizes x y).2 hxy)
  choose τ hτ using hz
  simp only at hτ
  have hmem (k : κ) : z k ∈ s := hτ k ▸ hy (τ k)
  have hval (k : κ) : φ (z k) = φ y := hτ k ▸ hsym (τ k)
  have hall := (hφ.map_sum_eq_iff' (fun k _ ↦ hw₀ k) hw₁ fun k _ ↦ hmem k).1 (by
    simp only [hx, hval, ← sum_smul, hw₁, one_smul, h])
  obtain ⟨k, hk, hne⟩ := exists_ne_zero_of_sum_ne_zero (hw₁.trans_ne one_ne_zero)
  exact ⟨τ k, (hx.symm.trans (hall k hk hne).symm).trans (hτ k).symm⟩

/-- **Equality case of Karamata's inequality.** If `x` is majorized by `y` and `φ` is strictly
convex on a set `s` containing the coordinates of `y`, then `∑ i, φ (x i) = ∑ i, φ (y i)` exactly
when `x` is a rearrangement `y ∘ σ` of `y`. -/
theorem Majorizes.sum_eq_sum_iff_of_strictConvexOn {𝕜 β : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    [Module 𝕜 β] [IsStrictOrderedModule 𝕜 β] {x y : ι → 𝕜}
    (hxy : Majorizes x y) {s : Set 𝕜} {φ : 𝕜 → β} (hφ : StrictConvexOn 𝕜 s φ)
    (hy : ∀ i, y i ∈ s) :
    ∑ i, φ (x i) = ∑ i, φ (y i) ↔ ∃ σ : Equiv.Perm ι, x = y ∘ σ := by
  exact hxy.map_eq_map_iff_of_strictConvexOn hφ.sum_pi
    (fun σ ↦ Set.mem_univ_pi.mpr fun i ↦ hy (σ i))
    (fun σ ↦ Equiv.sum_comp σ fun i ↦ φ (y i))

/-- **Strict case of Karamata's inequality.** If `x` is majorized by `y`, the two vectors are
ordered the same way and distinct, and `φ` is strictly convex on a set `s` containing the
coordinates of `y`, then `∑ i, φ (x i) < ∑ i, φ (y i)`. -/
theorem Majorizes.sum_lt_sum_of_strictConvexOn {β : Type*} [AddCommGroup β] [PartialOrder β]
    [IsOrderedAddMonoid β] [Module ℝ β] [IsStrictOrderedModule ℝ β] {x y : ι → ℝ}
    (hxy : Majorizes x y) {s : Set ℝ} {φ : ℝ → β} (hφ : StrictConvexOn ℝ s φ) (hy : ∀ i, y i ∈ s)
    (hmono : Monovary x y) (hne : x ≠ y) : ∑ i, φ (x i) < ∑ i, φ (y i) := by
  refine (hxy.sum_le_sum_of_convexOn hφ.convexOn hy).lt_of_ne fun h ↦ hne ?_
  obtain ⟨σ, rfl⟩ := (hxy.sum_eq_sum_iff_of_strictConvexOn hφ hy).1 h
  exact hxy.eq_of_monovary ((majorizes_comp_perm_right_iff σ).2 (.refl y)) hmono

end TauCeti
