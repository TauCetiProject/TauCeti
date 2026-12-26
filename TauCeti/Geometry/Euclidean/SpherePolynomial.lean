/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.MvPolynomial.SignSets
public import TauCeti.RingTheory.MvPolynomial.Harmonic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.Analysis.Normed.Module.Sphere
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# The equation of a sphere

The sphere with centre `c` and radius `r` in Euclidean space is the zero set of the polynomial
`∑ i, (X i - c i) ^ 2 - r ^ 2`, which we call `TauCeti.spherePolynomial c r`. It has total
degree `2` as soon as there is a variable, and over an ordered field it is irreducible in at least
two variables. Its quadratic part is `MvPolynomial.normSq`, the sum of the squares of the variables.
For a real circle of positive radius, the polynomials that vanish on it are the multiples of its
equation (`MvPolynomial.sphere_subset_zeroSet_iff`, in
`TauCeti.Geometry.PolynomialPartitioning.Circles`).

## Main declarations

* `TauCeti.spherePolynomial`: the polynomial `∑ i, (X i - c i) ^ 2 - r ^ 2`.
* `TauCeti.preimage_zeroSet_spherePolynomial`: for `0 ≤ r` its zero set is the sphere of
  Euclidean space with centre `c` and radius `r`.
* `TauCeti.homogeneousComponent_two_spherePolynomial`: its quadratic part is
  `MvPolynomial.normSq`.
* `TauCeti.totalDegree_spherePolynomial`: its total degree is `2`, in at least one variable.
* `TauCeti.irreducible_spherePolynomial`: it is irreducible over an ordered field, in at least
  two variables, for every `r`.
* `TauCeti.infinite_zeroSet_spherePolynomial`: for `0 < r` its zero set is infinite, in at least
  two variables.
-/

public section

open MvPolynomial

namespace TauCeti

variable {ι R : Type*} [Fintype ι]

section CommRing

variable [CommRing R]

/-- The equation `∑ i, (X i - c i) ^ 2 - r ^ 2` of the sphere with centre `c` and radius `r`. -/
noncomputable def spherePolynomial (c : ι → R) (r : R) : MvPolynomial ι R :=
  ∑ i, (X i - C (c i)) ^ 2 - C (r ^ 2)

theorem spherePolynomial_def (c : ι → R) (r : R) :
    spherePolynomial c r = ∑ i, (X i - C (c i)) ^ 2 - C (r ^ 2) :=
  (rfl)

@[simp]
theorem eval_spherePolynomial (c : ι → R) (r : R) (x : ι → R) :
    eval x (spherePolynomial c r) = ∑ i, (x i - c i) ^ 2 - r ^ 2 := by
  simp [spherePolynomial_def]

/-- The spheres of radii `r` and `-r` have the same equation. -/
@[simp]
theorem spherePolynomial_neg (c : ι → R) (r : R) :
    spherePolynomial c (-r) = spherePolynomial c r := by
  simp [spherePolynomial_def]

/-- The equation of a sphere is the sum of the squares of the variables, a linear form and a
constant. -/
private theorem spherePolynomial_eq (c : ι → R) (r : R) :
    spherePolynomial c r = normSq ι R + (∑ i, C (-(2 * c i)) * X i +
      C (∑ i, c i ^ 2 - r ^ 2)) := by
  rw [normSq_def]
  simp only [spherePolynomial_def, map_sub, map_sum, ← add_assoc, ← add_sub_assoc,
    ← Finset.sum_add_distrib]
  refine congrArg (· - _) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [map_neg, map_mul, map_pow, map_ofNat]
  ring

/-- The quadratic part of the equation of a sphere is `MvPolynomial.normSq`, the sum of the squares
of the variables. -/
theorem homogeneousComponent_two_spherePolynomial (c : ι → R) (r : R) :
    homogeneousComponent 2 (spherePolynomial c r) = normSq ι R := by
  have h1 (i : ι) : (C (-(2 * c i)) * X i : MvPolynomial ι R).IsHomogeneous 1 := by
    simpa using (isHomogeneous_C ι (-(2 * c i))).mul (isHomogeneous_X R i)
  rw [spherePolynomial_eq, map_add, map_add,
    homogeneousComponent_of_mem (IsHomogeneous.sum _ _ 1 fun i _ => h1 i),
    homogeneousComponent_of_mem (isHomogeneous_C ι _),
    homogeneousComponent_of_mem (isHomogeneous_normSq ι R)]
  simp

/-- The equation of a sphere has total degree at most `2`. -/
theorem totalDegree_spherePolynomial_le (c : ι → R) (r : R) :
    (spherePolynomial c r).totalDegree ≤ 2 := by
  have h (i : ι) : ((X i - C (c i)) ^ 2 : MvPolynomial ι R).totalDegree ≤ 2 :=
    (totalDegree_pow _ _).trans (by
      simpa using Nat.mul_le_mul_left 2
        ((totalDegree_sub_C_le _ _).trans (totalDegree_X_le (R := R) i)))
  exact (totalDegree_sub_C_le _ _).trans (totalDegree_finsetSum_le fun i _ => h i)

/-- In at least one variable, the equation of a sphere has total degree `2`. -/
@[simp]
theorem totalDegree_spherePolynomial [Nonempty ι] [Nontrivial R] (c : ι → R) (r : R) :
    (spherePolynomial c r).totalDegree = 2 := by
  refine (totalDegree_spherePolynomial_le c r).antisymm
    (not_lt.1 fun hlt => normSq_ne_zero ι R ?_)
  rw [← homogeneousComponent_two_spherePolynomial c r, homogeneousComponent_eq_zero _ _ hlt]

end CommRing

/-- Over an ordered field, the equation of a sphere in at least two variables is irreducible. The
radius is arbitrary, so the equation `∑ i, (X i - c i) ^ 2` of a point is included. -/
theorem irreducible_spherePolynomial {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Nontrivial ι] (c : ι → K) (r : K) : Irreducible (spherePolynomial c r) := by
  classical
  -- The quadratic part `∑ i, X i ^ 2` vanishes only at the origin, so it is not a product of two
  -- linear forms.
  have hdeg := totalDegree_spherePolynomial c r
  have hne : spherePolynomial c r ≠ 0 := fun h => by simp [h] at hdeg
  refine ⟨fun hu => two_ne_zero (hdeg.symm.trans ((isUnit_iff_totalDegree_eq_zero hne).1 hu)),
    fun a b hab => ?_⟩
  obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.1 (hab ▸ hne)
  rw [hab, totalDegree_mul_of_isDomain ha0 hb0] at hdeg
  by_contra! hu
  have ha : a.totalDegree = 1 := by
    have := mt (isUnit_iff_totalDegree_eq_zero ha0).2 hu.1
    have := mt (isUnit_iff_totalDegree_eq_zero hb0).2 hu.2
    omega
  have hb : b.totalDegree = 1 := by omega
  -- The linear part of `a` vanishes at some `v ≠ 0`, where the quadratic part then vanishes.
  obtain ⟨v, hv0, hv⟩ : ∃ v : ι → K, v ≠ 0 ∧ eval v (homogeneousComponent 1 a) = 0 := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    simp only [homogeneousComponent_one_eq_sum, map_sum, smul_eval, eval_X]
    by_cases h : a.coeff (Finsupp.single i 1) = 0
    · exact ⟨Pi.single i 1, by simp, by simp [Pi.single_apply, h]⟩
    · refine ⟨Pi.single i (-a.coeff (Finsupp.single j 1)) +
        Pi.single j (a.coeff (Finsupp.single i 1)), fun h0 => h ?_, ?_⟩
      · simpa [hij.symm] using congrFun h0 j
      · simp [Pi.single_apply, mul_add, Finset.sum_add_distrib]
        ring
  have h2 := congrArg (eval v) (homogeneousComponent_two_spherePolynomial c r)
  rw [hab, homogeneousComponent_two_mul, homogeneousComponent_eq_zero 2 a (ha.trans_lt one_lt_two),
    homogeneousComponent_eq_zero 2 b (hb.trans_lt one_lt_two)] at h2
  simp only [smul_zero, zero_add, add_zero, map_mul, hv, zero_mul, eval_normSq] at h2
  exact hv0 (_root_.funext fun i => by
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i)).1 h2.symm i
      (Finset.mem_univ i))

/-- The sphere of Euclidean space with centre `c` and radius `r ≥ 0` is the zero set of its
equation. -/
theorem preimage_zeroSet_spherePolynomial (c : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 ≤ r) :
    WithLp.ofLp ⁻¹' zeroSet (spherePolynomial c.ofLp r) = Metric.sphere c r := by
  ext x
  rw [Set.mem_preimage, mem_zeroSet, eval_spherePolynomial, sub_eq_zero, Metric.mem_sphere,
    ← sq_eq_sq₀ dist_nonneg hr]
  simp [dist_eq_norm, EuclideanSpace.norm_sq_eq]

/-- In at least two variables, the zero set of the equation of a sphere of positive radius is
infinite. -/
theorem infinite_zeroSet_spherePolynomial [Nontrivial ι] (c : EuclideanSpace ℝ ι) {r : ℝ}
    (hr : 0 < r) : (zeroSet (spherePolynomial c.ofLp r)).Infinite := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ ι) := by
    simp [← Module.finrank_eq_rank, Fintype.one_lt_card]
  refine fun h => Metric.infinite_sphere hrank c hr ?_
  rw [← preimage_zeroSet_spherePolynomial c hr.le]
  exact h.preimage (WithLp.ofLp_injective 2).injOn

end TauCeti
