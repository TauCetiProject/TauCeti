/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import Mathlib.Topology.Order.Lattice

/-!
# Open simplices of a realization are homogeneous

Two points `p` and `q` of the weak realization `|K|` of an abstract simplicial complex with the
same support `σ` lie in the same open simplex. There is a self-homeomorphism of `|K|` carrying
`p` to `q` that preserves the support of every point, and is the identity at every point whose
support does not contain `σ`, that is, off the open star of `σ`
(`AbstractSimplicialComplex.exists_homeomorph_apply_eq_of_support_eq`).

In barycentric coordinates the homeomorphism is
`x ↦ x + μ(x) • (q - p)`, where `μ(x) = min_{i ∈ σ} x i / p i` is the largest `t` with
`t • p ≤ x` on `σ`. On the closed simplex of `σ` this is the radial map from `p` to `q`:
writing `x = μ(x) • p + (1 - μ(x)) • u` with `u` on the boundary of the simplex, it sends `x`
to `μ(x) • q + (1 - μ(x)) • u`. On a larger simplex `τ ⊇ σ` it is the join of this map with the
identity of the opposite face, and on a simplex not containing `σ` it is the identity since
`μ` vanishes there. The inverse is the same construction from `q` to `p`. No finiteness or local
finiteness of `K` is needed: continuity is checked on closed simplices.

This homogeneity is what moves the vertex introduced by a stellar subdivision of `σ` from the
barycentre of `σ` to an arbitrary point of the open simplex, so that any finite set of points of
a polyhedron becomes a set of vertices of a subdivision.

## Main results

* `AbstractSimplicialComplex.exists_homeomorph_apply_eq_of_support_eq`: points of the same open
  simplex are exchanged by a support-preserving self-homeomorphism of the realization, fixing
  every point whose support does not contain theirs.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 2 (joins, cones and stars).
-/

public section

noncomputable section

open Set

namespace AbstractSimplicialComplex

variable {ι : Type*}

attribute [local instance] Classical.decEq

/-! ### The radial shift in barycentric coordinates -/

section Shift

variable {p q x : ι →₀ ℝ}

/-- The ratio `min_{i ∈ supp p} x i / p i`: the largest `t` with `t * p i ≤ x i` on the support
of `p`, for `p` nonnegative. -/
private def minRatio (p x : ι →₀ ℝ) (hp : p.support.Nonempty) : ℝ :=
  p.support.inf' hp fun i => x i / p i

/-- The radial shift `x + μ(x) • (q - p)` from `p` to `q`. -/
private def radialShift (p q x : ι →₀ ℝ) (hp : p.support.Nonempty) : ι →₀ ℝ :=
  x + minRatio p x hp • (q - p)

private theorem radialShift_apply (hp : p.support.Nonempty) (i : ι) :
    radialShift p q x hp i = x i + minRatio p x hp * (q i - p i) := by
  simp [radialShift]

private theorem minRatio_mul_le (hp : p.support.Nonempty) (hp0 : ∀ i, 0 ≤ p i) {i : ι}
    (hi : i ∈ p.support) : minRatio p x hp * p i ≤ x i := by
  have hpi : 0 < p i := lt_of_le_of_ne (hp0 i) (Finsupp.mem_support_iff.mp hi).symm
  exact (le_div_iff₀ hpi).mp (Finset.inf'_le _ hi)

private theorem exists_minRatio_mul_eq (hp : p.support.Nonempty) :
    ∃ i ∈ p.support, minRatio p x hp * p i = x i := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hp fun i => x i / p i
  refine ⟨i, hi, ?_⟩
  rw [minRatio, heq, div_mul_cancel₀ _ (Finsupp.mem_support_iff.mp hi)]

private theorem minRatio_nonneg (hp : p.support.Nonempty) (hp0 : ∀ i, 0 ≤ p i)
    (hx0 : ∀ i, 0 ≤ x i) : 0 ≤ minRatio p x hp :=
  Finset.le_inf' _ _ fun i _ => div_nonneg (hx0 i) (hp0 i)

/-- The ratio vanishes at a nonnegative point whose support does not contain that of `p`. -/
private theorem minRatio_eq_zero (hp : p.support.Nonempty) (hp0 : ∀ i, 0 ≤ p i)
    (hx0 : ∀ i, 0 ≤ x i) (hpx : ¬ p.support ⊆ x.support) : minRatio p x hp = 0 := by
  obtain ⟨i, hi, hix⟩ := Finset.not_subset.mp hpx
  refine le_antisymm ?_ (minRatio_nonneg hp hp0 hx0)
  have := Finset.inf'_le (fun i => x i / p i) hi
  rwa [Finsupp.notMem_support_iff.mp hix, zero_div] at this

private theorem minRatio_self (hp : p.support.Nonempty) : minRatio p p hp = 1 :=
  le_antisymm (by
      obtain ⟨i, hi⟩ := hp
      have := Finset.inf'_le (fun i => p i / p i) hi
      rwa [div_self (Finsupp.mem_support_iff.mp hi)] at this)
    (Finset.le_inf' _ _ fun i hi => (div_self (Finsupp.mem_support_iff.mp hi)).ge)

private theorem radialShift_self (hp : p.support.Nonempty) : radialShift p q p hp = q := by
  rw [radialShift, minRatio_self, one_smul, add_sub_cancel]

private theorem radialShift_of_not_subset (hp : p.support.Nonempty) (hp0 : ∀ i, 0 ≤ p i)
    (hx0 : ∀ i, 0 ≤ x i) (hpx : ¬ p.support ⊆ x.support) : radialShift p q x hp = x := by
  rw [radialShift, minRatio_eq_zero hp hp0 hx0 hpx, zero_smul, add_zero]

/-- On the support of `p`, the shifted point dominates `μ(x) • q`. -/
private theorem minRatio_mul_le_radialShift (hp : p.support.Nonempty) (hp0 : ∀ i, 0 ≤ p i)
    {i : ι} (hi : i ∈ p.support) :
    minRatio p x hp * q i ≤ radialShift p q x hp i := by
  rw [radialShift_apply]
  linarith [minRatio_mul_le hp hp0 (x := x) hi]

private theorem radialShift_nonneg (hp : p.support.Nonempty) (hp0 : ∀ i, 0 ≤ p i)
    (hq0 : ∀ i, 0 ≤ q i) (hpq : q.support = p.support) (hx0 : ∀ i, 0 ≤ x i) (i : ι) :
    0 ≤ radialShift p q x hp i := by
  by_cases hi : i ∈ p.support
  · exact (mul_nonneg (minRatio_nonneg hp hp0 hx0) (hq0 i)).trans
      (minRatio_mul_le_radialShift hp hp0 hi)
  · have hqi : i ∉ q.support := hpq ▸ hi
    rw [radialShift_apply, Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hqi]
    simpa using hx0 i

private theorem radialShift_apply_of_notMem (hp : p.support.Nonempty)
    (hpq : q.support = p.support) {i : ι} (hi : i ∉ p.support) :
    radialShift p q x hp i = x i := by
  have hqi : i ∉ q.support := hpq ▸ hi
  rw [radialShift_apply, Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hqi]
  ring

private theorem support_radialShift (hp : p.support.Nonempty) (hp0 : ∀ i, 0 ≤ p i)
    (hq0 : ∀ i, 0 ≤ q i) (hpq : q.support = p.support) (hx0 : ∀ i, 0 ≤ x i) :
    (radialShift p q x hp).support = x.support := by
  by_cases hpx : p.support ⊆ x.support
  · ext i
    by_cases hi : i ∈ p.support
    · have hqi : 0 < q i :=
        lt_of_le_of_ne (hq0 i) (Finsupp.mem_support_iff.mp (hpq ▸ hi : i ∈ q.support)).symm
      -- The ratio is positive because every coordinate of `x` on the support of `p` is.
      obtain ⟨j, hj, hjeq⟩ := exists_minRatio_mul_eq hp (x := x)
      have hxj : 0 < x j :=
        lt_of_le_of_ne (hx0 j) (Finsupp.mem_support_iff.mp (hpx hj)).symm
      have hpj : 0 < p j := lt_of_le_of_ne (hp0 j) (Finsupp.mem_support_iff.mp hj).symm
      have hμ : 0 < minRatio p x hp := pos_of_mul_pos_left (hjeq ▸ hxj) hpj.le
      have hshift := minRatio_mul_le_radialShift hp hp0 (q := q) (x := x) hi
      simp only [Finsupp.mem_support_iff, hpx hi, iff_true]
      exact (mul_pos hμ hqi).trans_le hshift |>.ne'
    · simp only [Finsupp.mem_support_iff, radialShift_apply_of_notMem hp hpq hi]
  · rw [radialShift_of_not_subset hp hp0 hx0 hpx]

/-- The ratio of the shifted point with respect to `q` is the ratio of `x` with respect to `p`. -/
private theorem minRatio_radialShift (hp : p.support.Nonempty) (hp0 : ∀ i, 0 ≤ p i)
    (hq0 : ∀ i, 0 ≤ q i) (hpq : q.support = p.support) :
    minRatio q (radialShift p q x hp) (hpq ▸ hp) = minRatio p x hp := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun i hi => ?_)
  · obtain ⟨j, hj, hjeq⟩ := exists_minRatio_mul_eq hp (x := x)
    have hqj : q j ≠ 0 := Finsupp.mem_support_iff.mp (hpq ▸ hj : j ∈ q.support)
    have hj' : radialShift p q x hp j / q j = minRatio p x hp := by
      rw [radialShift_apply, ← hjeq, div_eq_iff hqj]
      ring
    exact hj' ▸ Finset.inf'_le _ (hpq ▸ hj : j ∈ q.support)
  · have hi' : i ∈ p.support := hpq ▸ hi
    have hqi : 0 < q i := lt_of_le_of_ne (hq0 i) (Finsupp.mem_support_iff.mp hi).symm
    exact (le_div_iff₀ hqi).mpr (minRatio_mul_le_radialShift hp hp0 hi')

/-- The shift from `q` back to `p` undoes the shift from `p` to `q`. -/
private theorem radialShift_radialShift (hp : p.support.Nonempty) (hp0 : ∀ i, 0 ≤ p i)
    (hq0 : ∀ i, 0 ≤ q i) (hpq : q.support = p.support) :
    radialShift q p (radialShift p q x hp) (hpq ▸ hp) = x := by
  rw [radialShift.eq_1 q p, minRatio_radialShift hp hp0 hq0 hpq, radialShift.eq_1 p q,
    add_assoc, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero, add_zero]

/-- The shift preserves the total mass when `p` and `q` have the same mass. -/
private theorem sum_radialShift (hp : p.support.Nonempty)
    (hsum : q.sum (fun _ r => r) = p.sum (fun _ r => r)) :
    (radialShift p q x hp).sum (fun _ r => r) = x.sum (fun _ r => r) := by
  let S := Finsupp.linearCombination ℝ (fun _ : ι => (1 : ℝ))
  have hS (y : ι →₀ ℝ) : S y = y.sum (fun _ r => r) := by
    simp [S, Finsupp.linearCombination_apply]
  rw [← hS, ← hS, radialShift, map_add, map_smul, map_sub, hS q, hS p, hsum, sub_self,
    smul_zero, add_zero]

end Shift

/-! ### The homeomorphism of the realization -/

variable {K : AbstractSimplicialComplex ι}

private theorem support_nonempty (x : Realization K) : x.val.support.Nonempty :=
  K.isRelLowerSet_faces.prop_of_mem (support_mem K x)

/-- The radial shift of a point of the realization, between two points of the same open
simplex. -/
private def realizationShift (p q : Realization K) (hpq : q.val.support = p.val.support)
    (x : Realization K) : Realization K :=
  ⟨radialShift p.val q.val x.val (support_nonempty p), by
    have hp0 := Realization.nonneg K p
    have hq0 := Realization.nonneg K q
    have hx0 := Realization.nonneg K x
    refine TauCeti.mem_standardGeometricComplex_space_iff.mpr
      ⟨radialShift_nonneg _ hp0 hq0 hpq hx0, ?_, ?_⟩
    · rw [sum_radialShift _ (by rw [Realization.sum_eq_one,
        Realization.sum_eq_one]), Realization.sum_eq_one]
    · rw [support_radialShift _ hp0 hq0 hpq hx0]
      exact support_mem K x⟩

private theorem realizationShift_val (p q : Realization K) (hpq : q.val.support = p.val.support)
    (x : Realization K) :
    (realizationShift p q hpq x).val = radialShift p.val q.val x.val (support_nonempty p) :=
  rfl

private theorem realizationShift_realizationShift (p q : Realization K)
    (hpq : q.val.support = p.val.support) (x : Realization K) :
    realizationShift q p hpq.symm (realizationShift p q hpq x) = x :=
  Subtype.ext (radialShift_radialShift (support_nonempty p) (Realization.nonneg K p)
    (Realization.nonneg K q) hpq)

/-- The radial shift is continuous for the weak topology: on each closed simplex it is given by
continuous formulas in the barycentric coordinates and stays in that closed simplex. -/
private theorem continuous_realizationShift (p q : Realization K)
    (hpq : q.val.support = p.val.support) : Continuous (realizationShift p q hpq) := by
  refine continuous_iff_faceInclusion.mpr fun τ => ?_
  have hp0 := Realization.nonneg K p
  have hq0 := Realization.nonneg K q
  -- The shift preserves supports, so it maps each closed simplex into itself.
  have hmem (z : StandardSimplex τ.val) :
      radialShift p.val q.val z.val (support_nonempty p) ∈ convexHull ℝ
        (τ.val.image (fun v => Finsupp.single v (1 : ℝ)) : Set (ι →₀ ℝ)) := by
    have hz := (mem_standardSimplex_iff (σ := τ.val)).mp (by
      simpa only [Finset.coe_image] using z.property)
    have hmem' : radialShift p.val q.val z.val (support_nonempty p) ∈ convexHull ℝ
        ((fun v => Finsupp.single v (1 : ℝ)) '' (τ.val : Set ι)) := by
      refine mem_standardSimplex_iff.mpr ⟨radialShift_nonneg _ hp0 hq0 hpq hz.1, ?_, ?_⟩
      · rw [sum_radialShift _ (by rw [Realization.sum_eq_one,
          Realization.sum_eq_one]), hz.2.1]
      · rw [support_radialShift _ hp0 hq0 hpq hz.1]
        exact hz.2.2
    simpa only [Finset.coe_image] using hmem'
  let g : StandardSimplex τ.val → StandardSimplex τ.val := fun z => ⟨_, hmem z⟩
  have hg : Continuous g := by
    refine continuous_induced_rng.mpr (continuous_pi fun j => ?_)
    have hcoord (i : ι) : Continuous fun z : StandardSimplex τ.val => z.val i :=
      (continuous_apply i).comp continuous_induced_dom
    have hμ : Continuous fun z : StandardSimplex τ.val =>
        minRatio p.val z.val (support_nonempty p) :=
      Continuous.finset_inf'_apply _ fun i _ => (hcoord i).div_const _
    simp only [Function.comp_apply, g, radialShift_apply]
    exact (hcoord j).add (hμ.mul continuous_const)
  have heq : realizationShift p q hpq ∘ faceInclusion K τ = faceInclusion K τ ∘ g := by
    funext z
    exact Subtype.ext (by rw [Function.comp_apply, realizationShift_val, faceInclusion_val,
      Function.comp_apply, faceInclusion_val])
  rw [heq]
  exact (continuous_faceInclusion K τ).comp hg

/-- **Homogeneity of open simplices.** Two points `p` and `q` of the realization with the same
support are exchanged by a self-homeomorphism of the realization which preserves the support of
every point and is the identity at every point whose support does not contain that of `p`.
In barycentric coordinates it is `x ↦ x + (min_{i ∈ supp p} x i / p i) • (q - p)`. -/
theorem exists_homeomorph_apply_eq_of_support_eq (p q : Realization K)
    (hpq : q.val.support = p.val.support) :
    ∃ h : Realization K ≃ₜ Realization K, h p = q ∧
      (∀ x, (h x).val.support = x.val.support) ∧
      ∀ x, ¬ p.val.support ⊆ x.val.support → h x = x := by
  let h : Realization K ≃ₜ Realization K :=
    { toFun := realizationShift p q hpq
      invFun := realizationShift q p hpq.symm
      left_inv := realizationShift_realizationShift p q hpq
      right_inv := realizationShift_realizationShift q p hpq.symm
      continuous_toFun := continuous_realizationShift p q hpq
      continuous_invFun := continuous_realizationShift q p hpq.symm }
  refine ⟨h, Subtype.ext (radialShift_self _), fun x => ?_, fun x hx => ?_⟩
  · exact support_radialShift _ (Realization.nonneg K p) (Realization.nonneg K q) hpq
      (Realization.nonneg K x)
  · exact Subtype.ext (radialShift_of_not_subset _ (Realization.nonneg K p)
      (Realization.nonneg K x) hx)

end AbstractSimplicialComplex
