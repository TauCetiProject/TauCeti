/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomPolynomial.ShubSmale
import TauCeti.MeasureTheory.MeasurableSpace.Projection

/-!
# Random affine systems and random conics

We evaluate the Shub–Smale theorem `TauCeti.lintegral_encard_commonZeros_kostlan` in two cases.

* All degrees `1`: a system of `m` affine equations in `m` unknowns with independent standard normal
  coefficients has on average one solution. The solutions form an affine subspace, so their number
  is `0`, `1` or `∞`, and the mean `1` forces it to be `1` almost surely: a random affine system
  almost surely has exactly one solution.
* Two random conics in the plane have on average `2` common real points, the square root of their
  Bézout number `4`.

## References

* J.-M. Azaïs and M. Wschebor, *On the roots of a random system of equations. The theorem of
  Shub and Smale and some extensions*, Found. Comput. Math. 5 (2005), Theorem 3.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Real

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}

/-- A monomial of degree at most `1` is affine: it commutes with taking affine combinations. -/
private theorem monomial_lineMap (j : MultiIndex m 1) (s t : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    j.monomial (AffineMap.lineMap s t r) = AffineMap.lineMap (j.monomial s) (j.monomial t) r := by
  by_cases h : ∀ k, (j.val k : ℕ) = 0
  · simp [MultiIndex.monomial_apply, h]
  · push Not at h
    obtain ⟨k, hk⟩ := h
    have hsum := Finset.add_sum_erase Finset.univ (fun l ↦ (j.val l : ℕ)) (Finset.mem_univ k)
    have := j.property
    have hl : ∀ l ≠ k, (j.val l : ℕ) = 0 := fun l hl ↦ by
      have := Finset.single_le_sum (f := fun l ↦ (j.val l : ℕ)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
      grind
    have hk1 : (j.val k : ℕ) = 1 := by grind
    have hj (u : EuclideanSpace ℝ (Fin m)) : j.monomial u = u k := by
      rw [MultiIndex.monomial_apply, Finset.prod_eq_single k (fun l _ h ↦ by simp [hl l h])
        (by simp), hk1, pow_one]
    simp [hj, AffineMap.lineMap_apply]

/-- A system of affine equations with finitely many solutions has at most one: the line through two
solutions consists of solutions. -/
private theorem encard_commonZeros_le_one_of_ne_top (x : Fin m → EuclideanSpace ℝ (MultiIndex m 1))
    (h : {t : EuclideanSpace ℝ (Fin m) | ∀ i, ∑ j, x i j * j.monomial t = 0}.encard ≠ ⊤) :
    {t : EuclideanSpace ℝ (Fin m) | ∀ i, ∑ j, x i j * j.monomial t = 0}.encard ≤ 1 := by
  refine Set.encard_le_one_iff.2 fun s t hs ht ↦ by_contra fun hst ↦ h ?_
  refine Set.Infinite.encard_eq
    ((Set.infinite_range_of_injective (AffineMap.lineMap_injective ℝ hst)).mono ?_)
  rintro _ ⟨r, rfl⟩ i
  have (j : MultiIndex m 1) : x i j * j.monomial (AffineMap.lineMap s t r) =
      (1 - r) * (x i j * j.monomial s) + r * (x i j * j.monomial t) := by
    rw [monomial_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hs i, ht i, mul_zero, add_zero]

/-- **A random affine system has almost surely exactly one solution.** Here `m` affine equations in
`m` unknowns have independent standard normal coefficients: the Kostlan weights of degree `1` are
all `1`. -/
theorem ae_existsUnique_commonZero_kostlan_degree_one
    {a : Fin m → Ω → EuclideanSpace ℝ (MultiIndex m 1)}
    (ha : ∀ i, HasLaw (a i) (multivariateGaussian 0 (diagonal kostlanWeight)) P)
    (hind : iIndepFun a P) :
    ∀ᵐ ω ∂P, ∃! t : EuclideanSpace ℝ (Fin m), ∀ i, ∑ j, a i ω j * j.monomial t = 0 := by
  have := hind.isProbabilityMeasure
  have hmean := lintegral_encard_commonZeros_kostlan (d := fun _ ↦ 1) ha hind
  simp only [Nat.cast_one, Finset.prod_const_one, sqrt_one, ENNReal.ofReal_one] at hmean
  -- The number of solutions is measurable, so it is almost surely finite, hence at most `1`.
  have hmeas : AEMeasurable (fun ω ↦ ({t : EuclideanSpace ℝ (Fin m) |
      ∀ i, ∑ j, a i ω j * j.monomial t = 0}.encard : ENNReal)) P := by
    refine (MeasurableSet.aemeasurable_encard_section
      (s := {q : EuclideanSpace ℝ (Fin m) × (Fin m → EuclideanSpace ℝ (MultiIndex m 1)) |
        ∀ i, ∑ j, q.2 i j * j.monomial q.1 = 0}) ?_).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (ha i).aemeasurable)
    have h (j : MultiIndex m 1) : Continuous j.monomial := j.differentiable_monomial.continuous
    exact measurableSet_setOfPred.2 (by fun_prop)
  have hle : ∀ᵐ ω ∂P, ({t : EuclideanSpace ℝ (Fin m) |
      ∀ i, ∑ j, a i ω j * j.monomial t = 0}.encard : ENNReal) ≤ 1 := by
    filter_upwards [ae_lt_top' hmeas (by simp [hmean])] with ω hω
    exact_mod_cast encard_commonZeros_le_one_of_ne_top (fun i ↦ a i ω) (by simpa using hω.ne)
  -- A function with values at most `1` and mean `1` is almost surely `1`.
  filter_upwards [ae_eq_of_ae_le_of_lintegral_le hle (by simp [hmean]) aemeasurable_const
    (by simp [hmean])] with ω hω
  obtain ⟨t, ht⟩ := Set.encard_eq_one.1 (by exact_mod_cast hω)
  exact ⟨t, ht.ge rfl, fun s hs ↦ ht.le hs⟩

/-- Two independent random conics in the plane, with the Kostlan weights as variances of the
coefficients, have on average `2` common real points. -/
theorem lintegral_encard_commonZeros_kostlan_conics
    {a : Fin 2 → Ω → EuclideanSpace ℝ (MultiIndex 2 2)}
    (ha : ∀ i, HasLaw (a i) (multivariateGaussian 0 (diagonal kostlanWeight)) P)
    (hind : iIndepFun a P) :
    ∫⁻ ω, {t : EuclideanSpace ℝ (Fin 2) | ∀ i, ∑ j, a i ω j * j.monomial t = 0}.encard ∂P = 2 := by
  simpa using lintegral_encard_commonZeros_kostlan (d := fun _ ↦ 2) ha hind

end TauCeti
