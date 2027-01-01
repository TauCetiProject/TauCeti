/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RationalPoint.ClosedPoint
public import TauCeti.RingTheory.PowerSeries.EulerTransform
public import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint

/-!
# Point-count zeta series and integral Euler products

The formal zeta series of a scheme over a field is the exponential of its point counts weighted
by the inverse of the positive degree. The closed-point Euler product is the integral power series
`∏_{r ≥ 1} (1 - X ^ r) ^ (-a_r)`, where `a_r` is the number of closed points of degree `r`. For a
scheme of finite type over a finite field it is the product `∏_x (1 - X ^ deg x)⁻¹` over the closed
points, and its coefficient of `X ^ n` counts the effective zero-cycles of degree `n`. The
closed-point divisor-sum formula identifies the exponential with the rationalization of this
integral Euler product. The logarithmic comparison uses the Euler transform on integral power
series.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.pointCountZetaSeries`: the exponential `exp (∑ N_n X ^ n / n)`
  of the point counts.
* `AlgebraicGeometry.Scheme.Hom.closedPointEulerProduct`: the integral Euler product
  `∏_{r ≥ 1} (1 - X ^ r) ^ (-a_r)` of the closed-point counts.

## Main results

* `AlgebraicGeometry.Scheme.Hom.hasProd_invOfUnit_one_sub_X_pow_residueDegree`: over a finite
  field, the closed-point Euler product is `∏_x (1 - X ^ deg x)⁻¹` over the closed points.
* `AlgebraicGeometry.Scheme.Hom.coeff_closedPointEulerProduct`: its coefficients count effective
  zero-cycles by degree.
* `AlgebraicGeometry.Scheme.Hom.pointCountZetaSeries_eq_map_closedPointEulerProduct`: the
  point-count zeta series of a scheme of finite type over a finite field is the image of the
  closed-point Euler product in `ℚ⟦X⟧`.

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
theorem derivative_pointCountZetaSeries : d⁄dX a.pointCountZetaSeries =
    (PowerSeries.mk fun n : ℕ ↦ (a.pointCount (n + 1) : ℚ)) * a.pointCountZetaSeries :=
  ((logOf_eq_mk_iff a.constantCoeff_pointCountZetaSeries fun n ↦ (a.pointCount n : ℚ)).mp
    a.logOf_pointCountZetaSeries).symm

/-- Given the closed-point divisor-sum comparison, the point-count zeta series is the image of
any integral Euler product with those exponents under `ℤ → ℚ`. -/
theorem pointCountZetaSeries_eq_map_of_hasProd {e : ℕ → ℤ} {F : ℤ⟦X⟧}
    (hprod : HasProd (fun r : ℕ+ ↦ expand r r.ne_zero ↑(invOneSubPow ℤ 1 ^ e r)) F)
    (hcount : ∀ n : ℕ, n ≠ 0 → ∑ d ∈ n.divisors, (d : ℤ) * e d = (a.pointCount n : ℤ)) :
    a.pointCountZetaSeries = map (Int.castRingHom ℚ) F := by
  rw [pointCountZetaSeries_def]
  simpa only [Int.cast_natCast] using subst_exp_eq_map_of_hasProd hprod hcount

/-- The `n`-th coefficient of the point-count zeta series agrees with the rationalized
partial Euler product through degree `n`, given the divisor-sum formula for point counts. -/
theorem coeff_pointCountZetaSeries_eq_coeff_map_prod {e : ℕ → ℤ}
    (hcount : ∀ n : ℕ, n ≠ 0 → ∑ d ∈ n.divisors, (d : ℤ) * e d = (a.pointCount n : ℤ))
    (n : ℕ) : coeff n a.pointCountZetaSeries =
      coeff n (map (Int.castRingHom ℚ) (∏ i ∈ Finset.range n,
        expand (i + 1) i.succ_ne_zero (↑(invOneSubPow ℤ 1 ^ e (i + 1)) : ℤ⟦X⟧))) := by
  obtain ⟨F, hprod⟩ := multipliable_expand_invOneSubPow_zpow e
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

/-- The **closed-point Euler product** `∏_{r ≥ 1} (1 - X ^ r) ^ (-a_r)` in `ℤ⟦X⟧`, where `a_r` is
the number of closed points of degree `r` (`AlgebraicGeometry.Scheme.Hom.closedPointCount`). The
product converges for every exponent sequence. For a scheme of finite type over a finite field it
is the product of `(1 - X ^ deg x)⁻¹` over the closed points `x`, and it maps to the point-count
zeta series in `ℚ⟦X⟧`. -/
noncomputable def closedPointEulerProduct : ℤ⟦X⟧ :=
  ∏' r : ℕ+, expand r r.ne_zero ↑(invOneSubPow ℤ 1 ^ (a.closedPointCount r : ℤ))

/-- The closed-point Euler product is the convergent product of the factors
`(1 - X ^ r) ^ (-a_r)` over the positive degrees `r`. -/
theorem hasProd_closedPointEulerProduct :
    HasProd (fun r : ℕ+ ↦ expand r r.ne_zero ↑(invOneSubPow ℤ 1 ^ (a.closedPointCount r : ℤ)))
      a.closedPointEulerProduct := by
  -- Elaborating the product before comparing it with the goal fixes the exponent sequence, which
  -- the goal only determines through a higher-order unification problem at `↑r`.
  have h := (multipliable_expand_invOneSubPow_zpow fun r ↦ (a.closedPointCount r : ℤ)).hasProd
  exact h

/-- The constant coefficient of the closed-point Euler product is one. -/
@[simp] theorem constantCoeff_closedPointEulerProduct :
    constantCoeff a.closedPointEulerProduct = 1 := by
  simpa [X_dvd_iff, sub_eq_zero] using
    (hasProd_expand_invOneSubPow_zpow_iff (e := fun r ↦ (a.closedPointCount r : ℤ))).mp
      a.hasProd_closedPointEulerProduct 0

/-- The spectrum of a finite extension `L/k` of degree `d` has a single closed point, of
degree `d`, so its closed-point Euler product is `(1 - X ^ d)⁻¹`. -/
theorem closedPointEulerProduct_SpecMap_algebraMap_mul_one_sub_X_pow (L : Type u) [Field L]
    [Algebra k L] [Module.Finite k L] :
    (Spec.map (CommRingCat.ofHom (algebraMap k L))).closedPointEulerProduct *
      (1 - X ^ Module.finrank k L) = 1 := by
  set b := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let d : ℕ+ := ⟨Module.finrank k L, Module.finrank_pos⟩
  rw [b.hasProd_closedPointEulerProduct.unique (hasProd_single d fun r hr ↦ ?_)]
  · simpa [b, d, closedPointCount_SpecMap_algebraMap] using
      expand_invOneSubPow_zpow_natCast_mul_one_sub_X_pow_pow (R := ℤ) d d.ne_zero 1
  · rw [closedPointCount_SpecMap_algebraMap, ite_eq_right fun h ↦ hr (PNat.coe_inj.mp h.symm),
      Nat.cast_zero, zpow_zero, Units.val_one, map_one]

variable [Finite k] [LocallyOfFiniteType a] [QuasiCompact a]

/-- **The closed-point Euler product as a product over closed points.** For a scheme of finite
type over a finite field, `∏_x (1 - X ^ deg x)⁻¹` over the closed points `x` converges
coefficientwise to the closed-point Euler product, `deg x` being the residue degree of `x`. -/
theorem hasProd_invOfUnit_one_sub_X_pow_residueDegree :
    HasProd (fun x : closedPoints Y ↦ invOfUnit (1 - X ^ a.residueDegree x.val : ℤ⟦X⟧) 1)
      a.closedPointEulerProduct := by
  -- The residue degree of a closed point, as a positive integer.
  let m : closedPoints Y → ℕ+ := fun x ↦
    ⟨a.residueDegree x.val, Nat.pos_of_ne_zero (a.residueDegree_ne_zero_of_isClosed x.property)⟩
  have hm : ∀ n : ℕ, {x | (m x : ℕ) ≤ n}.Finite := a.finite_setOf_residueDegree_le
  have hfib (r : ℕ+) : Nat.card (m ⁻¹' {r}) = a.closedPointCount r := by
    rw [closedPointCount_def]
    exact Nat.card_congr <| (Equiv.subtypeEquivRight fun x ↦ PNat.coe_inj.symm).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ closedPoints Y) (a.residueDegree · = r)).trans
        (Equiv.subtypeEquivRight fun y ↦ a.mem_closedPointsOfDegree_iff.symm)
  have hE := a.hasProd_closedPointEulerProduct.unique
    ((hasProd_expand_invOneSubPow_zpow_natCard_fiber (R := ℤ) hm).congr_fun fun r ↦ by
      rw [hfib])
  rw [hE]
  refine (hasProd_expand_invOneSubPow_one (R := ℤ) hm).congr_fun fun x ↦ ?_
  simpa [m] using (expand_invOneSubPow_zpow_natCast (R := ℤ) (m x) (m x).ne_zero 1).symm

/-- **Effective zero-cycles.** For a scheme of finite type over a finite field, the coefficient
of `X ^ n` in the closed-point Euler product is the number of effective zero-cycles of degree `n`,
that is, of finitely supported multiplicities `D` on the closed points with
`∑_x D x * deg x = n`. -/
theorem coeff_closedPointEulerProduct (n : ℕ) :
    coeff n a.closedPointEulerProduct =
      Nat.card {D : closedPoints Y →₀ ℕ // D.weight (fun x ↦ a.residueDegree x.val) = n} := by
  have h := hasProd_invOfUnit_one_sub_X_pow_natCard_weight (R := ℤ)
    (fun x : closedPoints Y ↦ a.residueDegree_ne_zero_of_isClosed x.property)
    a.finite_setOf_residueDegree_le
  rw [a.hasProd_invOfUnit_one_sub_X_pow_residueDegree.unique h, coeff_mk]

/-- **Euler product of the point-count zeta series.** For a scheme of finite type over a finite
field, the point-count zeta series `exp (∑ N_n X ^ n / n)` is the image in `ℚ⟦X⟧` of the
closed-point Euler product `∏_x (1 - X ^ deg x)⁻¹`. -/
theorem pointCountZetaSeries_eq_map_closedPointEulerProduct :
    a.pointCountZetaSeries = map (Int.castRingHom ℚ) a.closedPointEulerProduct :=
  a.pointCountZetaSeries_eq_map_of_hasProd (e := fun r ↦ (a.closedPointCount r : ℤ))
    a.hasProd_closedPointEulerProduct fun n hn ↦ by
    simp [a.pointCount_eq_sum_closedPointDegrees hn]

/-- For a scheme of finite type over a finite field, the coefficient of `X ^ n` in the point-count
zeta series is the number of effective zero-cycles of degree `n`. -/
theorem coeff_pointCountZetaSeries (n : ℕ) :
    coeff n a.pointCountZetaSeries =
      Nat.card {D : closedPoints Y →₀ ℕ // D.weight (fun x ↦ a.residueDegree x.val) = n} := by
  rw [pointCountZetaSeries_eq_map_closedPointEulerProduct, coeff_map,
    coeff_closedPointEulerProduct, eq_intCast, Int.cast_natCast]

/-- Over a finite field, the zeta series of the spectrum of an extension of degree `d` is
`(1 - X ^ d)⁻¹`. For `d = 2` this is `exp (∑_m X ^ (2 m) / m) = 1 + X ^ 2 + X ^ 4 + ⋯`. -/
theorem pointCountZetaSeries_SpecMap_algebraMap_mul_one_sub_X_pow (L : Type u) [Field L]
    [Algebra k L] [Module.Finite k L] :
    (Spec.map (CommRingCat.ofHom (algebraMap k L))).pointCountZetaSeries *
      (1 - X ^ Module.finrank k L) = 1 := by
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have h := congrArg (map (Int.castRingHom ℚ))
    (closedPointEulerProduct_SpecMap_algebraMap_mul_one_sub_X_pow (k := k) L)
  rw [map_mul, map_one] at h
  simpa [pointCountZetaSeries_eq_map_closedPointEulerProduct] using h

end AlgebraicGeometry.Scheme.Hom
