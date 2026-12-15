/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.NonnegRepr.Facet
public import TauCeti.RepresentationTheory.Automorphic.CorootDenominator
import TauCeti.LinearAlgebra.Basis.Triangular

/-!
# Arthur's coroot denominators across an adjacent wall

Two simple coroot bases define adjacent chambers when they cut out the same closed facet
in the real dual and their normals there point in opposite directions. Use one fixed Haar
measure on the coroot space. Delete the vanishing factor from each denominator, retaining
the covolume of the *full* lattice. The resulting products need not be negatives of one
another because the two normals may have different lengths.

`Module.Basis.mul_arthurThetaReduced_eq_neg_of_dualFacet_eq` compares the products in a
common wall coordinate. Along `ξ + t • η` through a point `ξ` on the wall, the deleted
factor is `t * η (b i)`. Retaining `η (b i)` on each side gives opposite values at `t = 0`.
This is the geometric cancellation used to regularize the sum for a `(G,M)`-family.
It holds on the whole complexified wall, including intersections with other walls.

For a chamber indexed by a finite set of walls, the two product formulas in wall
coordinates use one coefficient for both the full and the reduced product. The coefficient
contains all the signed conversion factors from the chosen equations to coroot evaluations,
including the factor at the deleted wall.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §15, (15.7), and §17, Lemma 17.1, pp. 93–94.
-/

public noncomputable section

open Finset MeasureTheory Submodule ZLattice

namespace Module.Basis

variable {ι κ E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Field K] [Algebra ℝ K]

section Reduced

variable [Fintype ι] [DecidableEq ι]
  (b : Basis ι ℝ E) (μ : Measure E) [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
  (i : ι) (ξ : E →ₗ[ℝ] K)

/-- Arthur's denominator with evaluation at the coroot `b i` omitted from the product.
This is defined on the wall itself, where division by that evaluation would lose information. -/
def arthurThetaReduced : K :=
  (∏ k ∈ univ.erase i, ξ (b k)) / algebraMap ℝ K (μ.addHaarScalarFactor b.addHaar : ℝ)

theorem arthurThetaReduced_def :
    b.arthurThetaReduced μ i ξ =
      (∏ k ∈ univ.erase i, ξ (b k)) / algebraMap ℝ K (μ.addHaarScalarFactor b.addHaar : ℝ) :=
  (rfl)

/-- The deleted factor times the reduced denominator recovers the original denominator. -/
theorem arthurTheta_eq_mul_arthurThetaReduced :
    b.arthurTheta μ ξ = ξ (b i) * b.arthurThetaReduced μ i ξ := by
  rw [arthurTheta_def, arthurThetaReduced_def, ← mul_div_assoc,
    ← mul_prod_erase _ _ (mem_univ i)]

/-- The lattice used to normalize the reduced product still contains all the coroots. -/
theorem arthurThetaReduced_eq_prod_div_covolume :
    b.arthurThetaReduced μ i ξ =
      (∏ k ∈ univ.erase i, ξ (b k)) / algebraMap ℝ K (covolume (span ℤ (Set.range b)) μ) := by
  rw [arthurThetaReduced_def, covolume_span_eq_addHaarScalarFactor]

/-- Reordering the coroots transports the deleted index. -/
@[simp] theorem arthurThetaReduced_reindex [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (j : κ) :
    (b.reindex e).arthurThetaReduced μ j ξ = b.arthurThetaReduced μ (e.symm j) ξ := by
  simp only [arthurThetaReduced_def, addHaar_reindex]
  exact congrArg (· / _) (prod_equiv e.symm (by simp) fun k _ ↦ by rw [reindex_apply])

/-- In rank one the reduced denominator is the reciprocal covolume, even at zero. -/
@[simp] theorem arthurThetaReduced_of_subsingleton [Subsingleton ι] :
    b.arthurThetaReduced μ i ξ = (algebraMap ℝ K (covolume (span ℤ {b i}) μ))⁻¹ := by
  have : Nonempty ι := ⟨i⟩
  have hempty : univ.erase i = ∅ := by
    ext k
    simp [Subsingleton.elim k i]
  rw [arthurThetaReduced_eq_prod_div_covolume, hempty, prod_empty, one_div,
    Set.range_eq_singleton (f := b) (fun k ↦ congrArg b (Subsingleton.elim k i))]

/-- After deletion only the other walls are zeros. -/
@[simp] theorem arthurThetaReduced_eq_zero_iff [NeZero μ] :
    b.arthurThetaReduced μ i ξ = 0 ↔ ∃ k, k ≠ i ∧ ξ (b k) = 0 := by
  have := b.finiteDimensional_of_finite
  have : μ.IsAddHaarMeasure := .mk
  rw [arthurThetaReduced_eq_prod_div_covolume]
  simp [div_eq_zero_iff, prod_eq_zero_iff, covolume_ne_zero]

variable [Fintype κ] [DecidableEq κ] (c : Basis κ ℝ E) {i : ι} {j : κ}

/-- **Cancellation across an adjacent wall.** The coefficients of the common wall parameter
in the two denominators are negatives of one another for every direction `η`. The sign assumption
selects opposite sides of the shared facet. Equality of the facets already implies
`c j = b.repr (c j) i • b i`. No matching of the other coroots is required as input. -/
theorem mul_arthurThetaReduced_eq_neg_of_dualFacet_eq (h : b.dualFacet i = c.dualFacet j)
    (hneg : b.repr (c j) i < 0) (hξ : ξ (b i) = 0) (η : E →ₗ[ℝ] K) :
    η (c j) * c.arthurThetaReduced μ j ξ = -(η (b i) * b.arthurThetaReduced μ i ξ) := by
  obtain ⟨e, he, hmatch⟩ := b.exists_equiv_of_dualFacet_eq c h
  let r (k : ι) := b.repr (c (e k)) k
  have hi : c (e i) = r i • b i := by
    simpa only [r, he] using b.eq_smul_of_dualFacet_subset c h.subset
  -- Put the common normal first. Each other coroot differs from its rescaled match
  -- by a multiple of that normal, so this is a triangular change of basis.
  have hdet : b.det (c.reindex e.symm) = ∏ k, r k := by
    apply b.det_eq_prod_of_sub_smul_mem_span_image_apply_lt (fun k ↦ if k = i then 0 else (1 : ℕ))
    intro k
    rw [reindex_apply, Equiv.symm_symm]
    by_cases hk : k = i
    · rw [hk, hi, sub_self]
      exact Submodule.zero_mem _
    rw [(hmatch k hk).2, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (subset_span ⟨i, by simp [hk], rfl⟩)
  have hsign : (∏ k, r k) < 0 := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact mul_neg_of_neg_of_pos (by simpa [r, he] using hneg)
      (prod_pos fun k hk ↦ (hmatch k (mem_erase.mp hk).1).1)
  -- On the wall the same diagonal factors scale the numerator, now with their signs.
  have hprod : η (c (e i)) * ∏ k ∈ univ.erase i, ξ (c.reindex e.symm k) =
      algebraMap ℝ K (∏ k, r k) * (η (b i) * ∏ k ∈ univ.erase i, ξ (b k)) := by
    rw [hi, map_smul, Algebra.smul_def, map_prod, ← mul_prod_erase _ _ (mem_univ i),
      mul_mul_mul_comm _ _ (η (b i)), ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun k hk ↦ ?_
    rw [reindex_apply, Equiv.symm_symm, (hmatch k (mem_erase.mp hk).1).2]
    simp [hξ, Algebra.smul_def, r]
  have hreindex := c.arthurThetaReduced_reindex μ ξ e.symm i
  rw [Equiv.symm_symm] at hreindex
  rw [← he, ← hreindex]
  simp only [arthurThetaReduced_eq_prod_div_covolume, ← mul_div_assoc]
  rw [hprod, covolume_span_eq_abs_det_mul b, hdet, abs_of_neg hsign]
  simp only [map_mul, map_neg, neg_mul, div_neg_eq_neg_div,
    mul_div_mul_left _ _ ((map_ne_zero (algebraMap ℝ K)).mpr hsign.ne)]

end Reduced

section WallCoordinates

variable {W : Type*} {s : Finset W} (b : Basis s ℝ E) (μ : Measure E)
  [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ] (ξ : E →ₗ[ℝ] K) {a : s → K} {x : W → K}

/-- Express the denominator using one equation per wall. Here `x` lists their values at
the spectral parameter, and `a` converts these values into evaluations on coroots. -/
theorem arthurTheta_eq_mul_prod_of_apply_eq_mul (h : ∀ k, ξ (b k) = a k * x k) :
    b.arthurTheta μ ξ =
      ((∏ k, a k) / algebraMap ℝ K (covolume (span ℤ (Set.range b)) μ)) * ∏ k ∈ s, x k := by
  simp_rw [arthurTheta_eq_prod_div_covolume, h, prod_mul_distrib, prod_coe_sort,
    div_mul_eq_mul_div]

/-- Delete the common wall equation, retaining its conversion factor. This formula needs
no relation at `i` and applies even where other equations also vanish. -/
theorem mul_arthurThetaReduced_eq_mul_prod_erase_of_apply_eq_mul [DecidableEq W] (i : s)
    (h : ∀ k, k ≠ i → ξ (b k) = a k * x k) :
    a i * b.arthurThetaReduced μ i ξ =
      ((∏ k, a k) / algebraMap ℝ K (covolume (span ℤ (Set.range b)) μ)) *
        ∏ k ∈ s.erase i.val, x k := by
  have hp : ∏ k ∈ univ.erase i, ξ (b k) = ∏ k ∈ univ.erase i, a k * x k :=
    prod_congr rfl fun k hk ↦ h k (mem_erase.mp hk).1
  rw [arthurThetaReduced_eq_prod_div_covolume, hp, prod_mul_distrib, ← mul_div_assoc,
    ← mul_assoc, mul_prod_erase _ a (mem_univ i), div_mul_eq_mul_div, ← prod_erase_attach x i,
    attach_eq_univ]

end WallCoordinates

end Module.Basis
