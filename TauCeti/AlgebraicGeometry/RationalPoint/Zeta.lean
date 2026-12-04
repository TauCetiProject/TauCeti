/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RationalPoint.Frobenius
public import TauCeti.RingTheory.PowerSeries.EulerTransform
public import TauCeti.RingTheory.PowerSeries.Log

/-!
# Point-count zeta series and integral Euler products

The formal zeta series of a scheme over a field is the exponential of its point counts weighted
by the inverse of the positive degree. The closed-point divisor-sum formula identifies this
exponential with the rationalization of the integral Euler product. The logarithmic comparison
uses the Euler transform on integral power series.

## References

* [P. Deligne, *La conjecture de Weil. I*](https://www.numdam.org/item/PMIHES_1974__43__273_0/),
  Publ. Math. IHÉS 43 (1974), (1.1.2), (1.4.1), and (1.5.2).
* AxiomMath, *Weil*, `Weil/AlgebraicGeometry/EtaleCohomology/Trace/ZetaEulerProduct.lean`,
  commit `27cdb2049be62ee2911429b47f54774078450e32`.
-/

public section

open CategoryTheory PowerSeries
open scoped PowerSeries.WithPiTopology

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}} (a : Y ⟶ Spec (.of k))

/-- The formal exponential of the point-count series with coefficient `a.pointCount n / n` in
positive degree `n` and constant coefficient zero. For a finite-type scheme over a finite field
this is the Hasse–Weil zeta series. Over an infinite field `k`, `pointCount` gives the same number
of `k`-valued points at every degree. -/
noncomputable def pointCountZetaSeries : ℚ⟦X⟧ :=
  (exp ℚ).subst (PowerSeries.mk fun n : ℕ ↦ (n : ℚ)⁻¹ • (a.pointCount n : ℚ))

/-- The point-count zeta series is the exponential of the weighted counts. -/
theorem pointCountZetaSeries_def : a.pointCountZetaSeries =
    (exp ℚ).subst (PowerSeries.mk fun n : ℕ ↦ (n : ℚ)⁻¹ • (a.pointCount n : ℚ)) := by
  unfold pointCountZetaSeries
  rfl

/-- The constant coefficient of the point-count zeta series is one. -/
@[simp] theorem constantCoeff_pointCountZetaSeries : constantCoeff a.pointCountZetaSeries = 1 := by
  rw [pointCountZetaSeries_def]
  exact constantCoeff_subst_exp (by simp)

/-- The logarithm of the point-count zeta series has the weighted point counts as coefficients. -/
@[simp] theorem logOf_pointCountZetaSeries : logOf a.pointCountZetaSeries =
    PowerSeries.mk fun n : ℕ ↦ (n : ℚ)⁻¹ • (a.pointCount n : ℚ) := by
  rw [pointCountZetaSeries_def]
  exact logOf_subst_exp (by simp)

/-- The logarithmic derivative of the point-count zeta series has coefficient `a.pointCount (n + 1)`
in degree `n`. -/
theorem mk_pointCount_succ_mul_pointCountZetaSeries :
    (PowerSeries.mk fun n : ℕ ↦ (a.pointCount (n + 1) : ℚ)) * a.pointCountZetaSeries =
      d⁄dX a.pointCountZetaSeries :=
  (logOf_eq_mk_iff a.constantCoeff_pointCountZetaSeries fun n ↦ (a.pointCount n : ℚ)).mp
    a.logOf_pointCountZetaSeries

/-- Given the closed-point divisor-sum comparison, the point-count zeta series is the image of
any integral Euler product with those exponents under `ℤ → ℚ`. -/
theorem pointCountZetaSeries_eq_map_of_hasProd {e : ℕ → ℤ} {F : ℤ⟦X⟧}
    (hprod : HasProd (fun r : ℕ+ ↦ expand r r.ne_zero ↑(invOneSubPow ℤ 1 ^ e r)) F)
    (hcount : ∀ n : ℕ, n ≠ 0 → ∑ d ∈ n.divisors, (d : ℤ) * e d = (a.pointCount n : ℤ)) :
    a.pointCountZetaSeries = map (Int.castRingHom ℚ) F := by
  rw [pointCountZetaSeries_def]
  simpa only [Int.cast_natCast] using subst_exp_eq_map_of_hasProd hprod hcount

/-- The divisor-sum formula realizes the point-count zeta series as the rationalization of a
convergent integral Euler product. -/
theorem exists_hasProd_expand_invOneSubPow_zpow_and_pointCountZetaSeries_eq_map {e : ℕ → ℤ}
    (hcount : ∀ n : ℕ, n ≠ 0 → ∑ d ∈ n.divisors, (d : ℤ) * e d = (a.pointCount n : ℤ)) :
    ∃ F : ℤ⟦X⟧,
      HasProd (fun r : ℕ+ ↦ expand r r.ne_zero ↑(invOneSubPow ℤ 1 ^ e r)) F ∧
      a.pointCountZetaSeries = map (Int.castRingHom ℚ) F := by
  obtain ⟨F, hF⟩ := multipliable_expand_invOneSubPow_zpow e
  exact ⟨F, hF, a.pointCountZetaSeries_eq_map_of_hasProd hF hcount⟩

/-- The `n`-th coefficient of the point-count zeta series agrees with the rationalized
partial Euler product through degree `n`, given the divisor-sum formula for point counts. -/
theorem coeff_pointCountZetaSeries_eq_coeff_map_prod_of_hasProd {e : ℕ → ℤ} {F : ℤ⟦X⟧}
    (hprod : HasProd (fun r : ℕ+ ↦ expand r r.ne_zero ↑(invOneSubPow ℤ 1 ^ e r)) F)
    (hcount : ∀ n : ℕ, n ≠ 0 → ∑ d ∈ n.divisors, (d : ℤ) * e d = (a.pointCount n : ℤ))
    (n : ℕ) : coeff n a.pointCountZetaSeries =
      coeff n (map (Int.castRingHom ℚ) (∏ i ∈ Finset.range n,
        expand (i + 1) i.succ_ne_zero (↑(invOneSubPow ℤ 1 ^ e (i + 1)) : ℤ⟦X⟧))) := by
  rw [a.pointCountZetaSeries_eq_map_of_hasProd hprod hcount, coeff_map, coeff_map]
  apply congrArg (Int.castRingHom ℚ)
  have hn := X_pow_dvd_iff.mp (hasProd_expand_invOneSubPow_zpow_iff.mp hprod n) n
    (Nat.lt_succ_self n)
  simpa only [map_sub, sub_eq_zero] using hn

/-- The zeta series of a rational point is the geometric series. -/
theorem pointCountZetaSeries_id_mul_one_sub_X :
    pointCountZetaSeries (𝟙 (Spec (.of k))) * (1 - X) = 1 := by
  have hcount (n : ℕ) : pointCount (𝟙 (Spec (.of k))) n = 1 := by
    rw [pointCount_def, numberOfRationalPoints_id]
  simp only [pointCountZetaSeries_def, hcount, Nat.cast_one]
  simpa only [one_pow, map_one, one_mul] using subst_exp_mul_one_sub_C_mul_X (1 : ℚ)

end AlgebraicGeometry.Scheme.Hom
