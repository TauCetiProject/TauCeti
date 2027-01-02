/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MeanWidth
public import TauCeti.Probability.Distributions.Uniform.Sphere.AbsInner
import TauCeti.Analysis.Convex.IsotropicMeanWidth
import TauCeti.Analysis.Normed.Module.RademacherSum.Signs

/-!
# The cube bound for the cross-polytope

Let `b` be an orthonormal basis of a `d`-dimensional real inner product space. The cross-polytope
`{x | ∑ j, |⟪b j, x⟫| ≤ √d}` circumscribes the unit ball, and the centres of its facets are the
`2^d` unit vectors `v ε = (√d)⁻¹ ∑ j, ε j b j`, one for each choice of signs `ε`. With equal
weights `d / 2^d` they decompose the identity
(`TauCeti.Examples.CrossPolytope.sum_smul_inner_smul_facetCenter`), and `|⟪v ε, x⟫| ≤ 1` on the
cross-polytope. So its mean width is at most `2 d m_d`, the mean width of the cube
`{x | ∀ j, |⟪b j, x⟫| ≤ 1}`.

For `d ≥ 3` the bound is strict (`TauCeti.Examples.CrossPolytope.meanWidth_lt`): changing one sign
of `ε` changes `v ε` into a vector at an acute angle to it. In dimension three the cross-polytope is
the octahedron `{x | |x 0| + |x 1| + |x 2| ≤ √3}`, whose mean width is less than `3`
(`TauCeti.Examples.CrossPolytope.meanWidth_octahedron_lt`).
-/

public section

open Module TauCeti.Probability
open scoped RealInnerProductSpace

namespace TauCeti.Examples.CrossPolytope

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- The centre `(√d)⁻¹ ∑ j, ε j b j` of the facet of the cross-polytope
`{x | ∑ j, |⟪b j, x⟫| ≤ √d}` with signs `ε`. -/
noncomputable def facetCenter (b : OrthonormalBasis ι ℝ E) (ε : ι → ℤˣ) : E :=
  (√(Fintype.card ι))⁻¹ • ∑ j, ε j • b j

/-- The defining formula for the centre of a facet of the cross-polytope. -/
theorem facetCenter_def (b : OrthonormalBasis ι ℝ E) (ε : ι → ℤˣ) :
    facetCenter b ε = (√(Fintype.card ι))⁻¹ • ∑ j, ε j • b j := (rfl)

/-- The inner product of `x` with the centre of a facet of the cross-polytope. -/
theorem inner_facetCenter (b : OrthonormalBasis ι ℝ E) (ε : ι → ℤˣ) (x : E) :
    ⟪facetCenter b ε, x⟫ = (√(Fintype.card ι))⁻¹ * ∑ j, ε j • ⟪b j, x⟫ := by
  simp [facetCenter_def, real_inner_smul_left, sum_inner, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℝ]

/-- The coordinates of the centre of a facet of the cross-polytope. -/
theorem inner_basis_facetCenter (b : OrthonormalBasis ι ℝ E) (ε : ι → ℤˣ) (j : ι) :
    ⟪b j, facetCenter b ε⟫ = (√(Fintype.card ι))⁻¹ * (ε j : ℤ) := by
  classical
  rw [real_inner_comm, inner_facetCenter]
  simp [b.inner_eq_ite, Units.smul_def]

/-- The inner product of the centres of two facets of the cross-polytope. -/
theorem inner_facetCenter_facetCenter (b : OrthonormalBasis ι ℝ E) (ε δ : ι → ℤˣ) :
    ⟪facetCenter b ε, facetCenter b δ⟫ =
      (Fintype.card ι : ℝ)⁻¹ * ∑ j, ((ε j : ℤ) : ℝ) * (δ j : ℤ) := by
  have h : (√(Fintype.card ι))⁻¹ * (√(Fintype.card ι))⁻¹ = (Fintype.card ι : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [inner_facetCenter, inner_basis_facetCenter, Int.units_smul_eq_cast_mul, ← h,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The centres of the facets of the cross-polytope are unit vectors. -/
theorem norm_facetCenter [Nonempty ι] (b : OrthonormalBasis ι ℝ E) (ε : ι → ℤˣ) :
    ‖facetCenter b ε‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    inner_facetCenter_facetCenter]
  simp [Int.cast_units_mul_self]

/-- **The facets of the cross-polytope decompose the identity.** With weights `d / 2^d` the centres
`v ε` of the `2^d` facets satisfy `∑ ε, (d / 2^d) ⟪v ε, x⟫ v ε = x`. -/
theorem sum_smul_inner_smul_facetCenter [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) (x : E) :
    ∑ ε : ι → ℤˣ, ((Fintype.card ι : ℝ) / 2 ^ Fintype.card ι) •
      ⟪facetCenter b ε, x⟫ • facetCenter b ε = x := by
  cases isEmpty_or_nonempty ι
  · have := b.toBasis.repr.toEquiv.subsingleton
    exact Subsingleton.elim _ _
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  -- The scalar factors of the two facet centres and of the weight.
  have hterm (ε : ι → ℤˣ) : ((Fintype.card ι : ℝ) / 2 ^ Fintype.card ι) •
      ⟪facetCenter b ε, x⟫ • facetCenter b ε =
        ((2 : ℝ) ^ Fintype.card ι)⁻¹ • ∑ j, ⟪b j, x⟫ • ε j • ∑ k, ε k • b k := by
    have hsqrt : (√(Fintype.card ι))⁻¹ * (√(Fintype.card ι))⁻¹ = (Fintype.card ι : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hsum : ∑ j, ⟪b j, x⟫ • ε j • ∑ k, ε k • b k =
        (∑ j, ε j • ⟪b j, x⟫) • ∑ k, ε k • b k := by
      simp only [Finset.sum_smul, smul_comm ⟪b _, x⟫, smul_assoc]
    rw [hsum, inner_facetCenter, facetCenter_def]
    simp only [smul_smul]
    congr 1
    linear_combination (Fintype.card ι / 2 ^ Fintype.card ι * ∑ j, ε j • ⟪b j, x⟫) * hsqrt +
      (∑ j, ε j • ⟪b j, x⟫) / 2 ^ Fintype.card ι * mul_inv_cancel₀ hd
  simp only [hterm, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, sum_units_smul_sum_units_smul]
  simp only [smul_comm ⟪b _, x⟫, ← Finset.smul_sum, b.sum_repr']
  rw [Fintype.card_fun, Fintype.card_units_int, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  simp

/-- The cross-polytope `{x | ∑ j, |⟪b j, x⟫| ≤ √d}` satisfies the constraints `|⟪v ε, x⟫| ≤ 1` given
by the centres `v ε` of its facets. -/
theorem abs_inner_facetCenter_le_one (b : OrthonormalBasis ι ℝ E) (ε : ι → ℤˣ) {x : E}
    (hx : ∑ j, |⟪b j, x⟫| ≤ √(Fintype.card ι)) : |⟪facetCenter b ε, x⟫| ≤ 1 := by
  rw [inner_facetCenter, abs_mul, abs_of_nonneg (by positivity)]
  calc (√(Fintype.card ι))⁻¹ * |∑ j, ε j • ⟪b j, x⟫|
      ≤ (√(Fintype.card ι))⁻¹ * ∑ j, |ε j • ⟪b j, x⟫| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ = (√(Fintype.card ι))⁻¹ * ∑ j, |⟪b j, x⟫| := by
        simp [Int.units_smul_eq_cast_mul, abs_mul, abs_unit_intCast]
    _ ≤ (√(Fintype.card ι))⁻¹ * √(Fintype.card ι) := by gcongr
    _ ≤ 1 := inv_mul_le_one

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The mean width of the cross-polytope.** In dimension `d ≥ 3` the cross-polytope
`{x | ∑ j, |⟪b j, x⟫| ≤ √d}` has smaller mean width than the cube `{x | ∀ j, |⟪b j, x⟫| ≤ 1}`. In
dimension two the two sets are congruent squares. -/
theorem meanWidth_lt (b : OrthonormalBasis ι ℝ E) (hd : 3 ≤ finrank ℝ E) :
    Set.meanWidth {x | ∑ j, |⟪b j, x⟫| ≤ √(finrank ℝ E)} <
      2 * finrank ℝ E * sphereAbsMean (finrank ℝ E) := by
  classical
  rw [finrank_eq_card_basis b.toBasis] at hd
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hc : (0 : ℝ) < Fintype.card ι / 2 ^ Fintype.card ι := by positivity
  let i := Classical.arbitrary ι
  -- The sum of the products of the signs of two facets that differ in the sign `i` only.
  have hsum : ∑ j, (((1 : ι → ℤˣ) j : ℤ) : ℝ) * ((Pi.mulSingle i (-1) : ι → ℤˣ) j : ℤ) =
      Fintype.card ι - 2 := by
    have h (j : ι) : (((1 : ι → ℤˣ) j : ℤ) : ℝ) * ((Pi.mulSingle i (-1) : ι → ℤˣ) j : ℤ) =
        1 - if j = i then 2 else 0 := by
      by_cases hj : j = i <;> simp [hj]
      norm_num
    simp only [h, Finset.sum_sub_distrib]
    simp
  have hinner := inner_facetCenter_facetCenter b 1 (Pi.mulSingle i (-1))
  rw [hsum] at hinner
  have hcard : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
  have hpos : 0 < ⟪facetCenter b 1, facetCenter b (Pi.mulSingle i (-1))⟫ := by
    rw [hinner]
    have : (0 : ℝ) < Fintype.card ι - 2 := by linarith
    positivity
  have hlt : ⟪facetCenter b 1, facetCenter b (Pi.mulSingle i (-1))⟫ < 1 := by
    rw [hinner, inv_mul_lt_one₀ (by positivity)]
    linarith
  refine Set.meanWidth_lt_of_isotropic (fun ε ↦ norm_facetCenter b ε) (fun _ ↦ hc.le)
    (sum_smul_inner_smul_facetCenter b) (fun ε x hx ↦ abs_inner_facetCenter_le_one b ε ?_)
    (i := 1) (j := Pi.mulSingle i (-1)) hc hc hpos.ne' (fun h ↦ ?_) fun h ↦ ?_
  · rwa [← finrank_eq_card_basis b.toBasis]
  · rw [h, real_inner_self_eq_norm_sq, norm_facetCenter] at hlt
    norm_num at hlt
  · rw [h, inner_neg_left, real_inner_self_eq_norm_sq, norm_facetCenter] at hpos
    norm_num at hpos

/-- The octahedron `{x | |x 0| + |x 1| + |x 2| ≤ √3}` circumscribed about the unit ball of `ℝ³` has
mean width less than `3`, the mean width of the cube `[-1, 1]³`. -/
theorem meanWidth_octahedron_lt :
    Set.meanWidth {x : EuclideanSpace ℝ (Fin 3) | |x 0| + |x 1| + |x 2| ≤ √3} < 3 := by
  have h := meanWidth_lt (EuclideanSpace.basisFun (Fin 3) ℝ) (by simp)
  norm_num [Fin.sum_univ_three, EuclideanSpace.inner_single_left] at h
  exact h

end TauCeti.Examples.CrossPolytope
