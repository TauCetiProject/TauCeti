/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.Descent
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MajorIndex
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.DoublePrincipalSpecialization

/-!
# The generating functions of the double Eulerian polynomials

For a permutation `σ` of `n` letters let `maj σ` be the sum of the `i + 1` over the descents `i` of
`σ`, counted from `0`. This file studies the joint distribution

`F_n(q, t) = ∑_(σ ∈ S_n) q^(maj σ⁻¹) t^(maj σ)`

of the major indices of a permutation and of its inverse. By the Robinson–Schensted correspondence
`F_n(q, t)` is the sum over the shapes `μ` with `n` cells of the products of the generating
polynomials of the major index over the standard Young tableaux of shape `μ`, in `q` and in `t`
(`TauCeti.sum_perm_pow_maj_inv_mul_pow_maj`). Two consequences are proved here.

With the major-index formula for tableaux, `F_n(q, t)` is a sum of products of hook quotients,

`F_n(q, t) = ∑_(μ ⊢ n) q^(n(μ)) t^(n(μ)) [n]_q! [n]_t! / ∏_(u ∈ μ) [h(u)]_q [h(u)]_t`,

where `h(u)` is the hook length of the cell `u` and `n(μ) = ∑_((i, j) ∈ μ) i`. Each summand is the
product of a polynomial in `q` and a polynomial in `t`, given by exact quotients.

Since `s_μ(1, q, q², …) = (∑_T q^(maj T)) / (q; q)_n`, with `(q; q)_n = (1 - q) ⋯ (1 - qⁿ)`, the
Cauchy identity shows that `F_n(q, t) / ((q; q)_n (t; t)_n)` is the value of the complete
homogeneous symmetric function `h_n` at the alphabet of the products `q^i t^j`. This gives the
generating function of Garsia and Gessel as a product and as an exponential,

`∑ₙ F_n(q, t) zⁿ / ((q; q)_n (t; t)_n) = ∏_(i,j ≥ 0) (1 - q^i t^j z)⁻¹`
`  = exp (∑_(n ≥ 1) zⁿ / (n (1 - qⁿ)(1 - tⁿ)))`.

These are identities of power series in `z` over `R⟦q, t⟧`, with `q` and `t` the variables
`MvPowerSeries.X 0` and `MvPowerSeries.X 1` of `MvPowerSeries (Fin 2) R`. The first holds over
every commutative ring `R`, the infinite product converging coefficientwise, and the second over
every commutative `ℚ`-algebra.

For example `F_2(q, t) = 1 + q t` and
`F_3(q, t) = 1 + q t + q t² + q² t + q² t² + q³ t³`.

## Main definitions

* `TauCeti.doubleEulerianSeries R`: the series `∑ₙ F_n(q, t) zⁿ / ((q; q)_n (t; t)_n)`.

## Main results

* `TauCeti.sum_perm_pow_maj_inv_mul_pow_maj_eq_sum_divByMonic`,
  `TauCeti.sum_perm_pow_maj_inv_mul_pow_maj_eq_sum_div`: `F_n(q, t)` as a sum of products of hook
  quotients, as polynomials and in a field.
* `TauCeti.doublePrincipalSpecialization_of_stableHsymm_mul_qPochhammer`: the value of `h_n` at the
  products `q^i t^j` is `F_n(q, t) / ((q; q)_n (t; t)_n)`.
* `TauCeti.hasProd_invOfUnit_doubleEulerianSeries`, `TauCeti.doubleEulerianSeries_mul_tprod`: the
  product formula.
* `TauCeti.doubleEulerianSeries_eq_subst_exp`: the exponential formula.

## References

* A. M. Garsia and I. Gessel, *Permutation statistics and partitions*, Advances in Mathematics 31
  (1979), 288–305.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999,
  Corollary 7.23.9.
-/

public section

open Finset TauCeti.QCrys TauCeti.SymmetricFunction

namespace TauCeti

/-! ### Hook quotients -/

/-- **The double Eulerian identity with hook quotients**, as polynomials: at all elements `q` and
`t` of a commutative ring, `∑_σ q^(maj σ⁻¹) t^(maj σ)` is the sum over the partitions `μ` of `n` of
the products of the values at `q` and at `t` of the polynomial
`X^(n(μ)) [n]_X! / ∏_(u ∈ μ) [h(u)]_X`. This quotient by a monic polynomial is exact
(`YoungDiagram.sum_X_pow_majorIndex_eq_divByMonic`). -/
theorem sum_perm_pow_maj_inv_mul_pow_maj_eq_sum_divByMonic {A : Type*} [CommRing A] (n : ℕ)
    (q t : A) :
    ∑ σ : Equiv.Perm (Fin n), q ^ maj (descentSet ⇑σ⁻¹) * t ^ maj (descentSet σ) =
      ∑ μ : n.Partition,
        Polynomial.aeval q ((Polynomial.X ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) *
            qFactorial (Polynomial.X : Polynomial ℤ) n) /ₘ
          ∏ c ∈ (YoungDiagram.ofPartition μ).cells,
            qInteger Polynomial.X ((YoungDiagram.ofPartition μ).hookLength c)) *
        Polynomial.aeval t ((Polynomial.X ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) *
            qFactorial (Polynomial.X : Polynomial ℤ) n) /ₘ
          ∏ c ∈ (YoungDiagram.ofPartition μ).cells,
            qInteger Polynomial.X ((YoungDiagram.ofPartition μ).hookLength c)) := by
  rw [sum_perm_pow_maj_inv_mul_pow_maj]
  refine sum_congr rfl fun μ _ => ?_
  have h := (YoungDiagram.ofPartition μ).sum_X_pow_majorIndex_eq_divByMonic (R := ℤ)
  rw [YoungDiagram.card_ofPartition] at h
  simp [← h]

/-- **The double Eulerian identity with hook quotients**, in a field: if `[n]_q!` and `[n]_t!` are
not zero, then `∑_σ q^(maj σ⁻¹) t^(maj σ)` is the sum over the partitions `μ` of `n` of the
quotients `q^(n(μ)) t^(n(μ)) [n]_q! [n]_t! / ∏_(u ∈ μ) [h(u)]_q [h(u)]_t`. -/
theorem sum_perm_pow_maj_inv_mul_pow_maj_eq_sum_div {K : Type*} [Field K] {n : ℕ} {q t : K}
    (hq : qFactorial q n ≠ 0) (ht : qFactorial t n ≠ 0) :
    ∑ σ : Equiv.Perm (Fin n), q ^ maj (descentSet ⇑σ⁻¹) * t ^ maj (descentSet σ) =
      ∑ μ : n.Partition,
        q ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) *
            t ^ (∑ c ∈ (YoungDiagram.ofPartition μ).cells, c.1) *
            (qFactorial q n * qFactorial t n) /
          ∏ c ∈ (YoungDiagram.ofPartition μ).cells,
            (qInteger q ((YoungDiagram.ofPartition μ).hookLength c) *
              qInteger t ((YoungDiagram.ofPartition μ).hookLength c)) := by
  rw [sum_perm_pow_maj_inv_mul_pow_maj]
  refine sum_congr rfl fun μ _ => ?_
  have hcard : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
  -- a hook length is a positive integer at most `n`, so its `q`-integer divides `[n]_q!`
  have hne {x : K} (hx : qFactorial x n ≠ 0) :
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells,
        qInteger x ((YoungDiagram.ofPartition μ).hookLength c) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun c hc => ?_
    rw [qFactorial_eq_prod_range_qInteger, prod_ne_zero_iff] at hx
    have hpos := (YoungDiagram.ofPartition μ).hookLength_pos c
    have hle := YoungDiagram.hookLength_le_card ((YoungDiagram.mem_cells _).mp hc)
    simpa [Nat.sub_add_cancel hpos] using
      hx ((YoungDiagram.ofPartition μ).hookLength c - 1) (mem_range.mpr (by omega))
  have h (x : K) := (YoungDiagram.ofPartition μ).sum_pow_majorIndex_mul_prod_hookLength x
  rw [hcard] at h
  rw [prod_mul_distrib, eq_div_iff (mul_ne_zero (hne hq) (hne ht)), mul_mul_mul_comm, h, h,
    mul_mul_mul_comm]

/-! ### The generating function -/

variable (R : Type*) [CommRing R]

/-- **The generating series of the double Eulerian polynomials**
`∑ₙ F_n(q, t) zⁿ / ((q; q)_n (t; t)_n)`, where `F_n(q, t) = ∑_σ q^(maj σ⁻¹) t^(maj σ)` is the sum
over the permutations `σ` of `Fin n`: a power series in `z` over `R⟦q, t⟧`, with `q = X 0` and
`t = X 1`. -/
noncomputable def doubleEulerianSeries : PowerSeries (MvPowerSeries (Fin 2) R) :=
  PowerSeries.mk fun n =>
    (∑ σ : Equiv.Perm (Fin n), MvPowerSeries.X 0 ^ maj (descentSet ⇑σ⁻¹) *
        MvPowerSeries.X 1 ^ maj (descentSet σ)) *
      Ring.inverse (qPochhammer (MvPowerSeries.X 0) (MvPowerSeries.X 0) n *
        qPochhammer (MvPowerSeries.X 1) (MvPowerSeries.X 1) n)

variable {R}

/-- The `q`-Pochhammer product `(q; q)_n` in a variable `q` is a unit of the power series ring. -/
private theorem isUnit_qPochhammer_X (i : Fin 2) (n : ℕ) :
    IsUnit (qPochhammer (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) (MvPowerSeries.X i) n) :=
  (isUnit_qPochhammer_self_iff _ n).mpr fun k _ =>
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- The coefficient of `zⁿ` in the generating series is `F_n(q, t) / ((q; q)_n (t; t)_n)`. -/
@[simp]
theorem coeff_doubleEulerianSeries (n : ℕ) :
    PowerSeries.coeff n (doubleEulerianSeries R) =
      (∑ σ : Equiv.Perm (Fin n), MvPowerSeries.X 0 ^ maj (descentSet ⇑σ⁻¹) *
          MvPowerSeries.X 1 ^ maj (descentSet σ)) *
        Ring.inverse (qPochhammer (MvPowerSeries.X 0) (MvPowerSeries.X 0) n *
          qPochhammer (MvPowerSeries.X 1) (MvPowerSeries.X 1) n) :=
  PowerSeries.coeff_mk _ _

/-- The stable principal specialization of `s_μ` at a variable, multiplied by `(q; q)_n`, is the
generating function of the major index over the standard Young tableaux of shape `μ`. -/
private theorem subst_stablePrincipalSpecialization_mul_qPochhammer (i : Fin 2) {n : ℕ}
    (μ : n.Partition) :
    (stablePrincipalSpecialization R (DirectSum.of _ n (stableSchur R μ))).subst
          (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) *
        qPochhammer (MvPowerSeries.X i) (MvPowerSeries.X i) n =
      ∑ T : StandardYoungTableau (YoungDiagram.ofPartition μ),
        MvPowerSeries.X i ^ T.majorIndex := by
  have hX := PowerSeries.HasSubst.X (S := R) i
  have h := congrArg (PowerSeries.substAlgHom (R := R) hX)
    (stablePrincipalSpecialization_of_stableSchur_mul_qPochhammer (YoungDiagram.ofPartition μ))
  rw [of_stableSchur_shapePartition_ofPartition, YoungDiagram.card_ofPartition] at h
  simpa only [map_mul, map_sum, map_pow, map_qPochhammer, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hX] using h

/-- **The double Eulerian polynomial as a value of `h_n`**: at the alphabet of the products
`q^i t^j` with `i, j ≥ 0`, the complete homogeneous symmetric function `h_n` takes the value
`F_n(q, t) / ((q; q)_n (t; t)_n)`, where `F_n(q, t) = ∑_σ q^(maj σ⁻¹) t^(maj σ)`. -/
theorem doublePrincipalSpecialization_of_stableHsymm_mul_qPochhammer (n : ℕ) :
    doublePrincipalSpecialization R (DirectSum.of _ n (stableHsymm R n)) *
        (qPochhammer (MvPowerSeries.X 0) (MvPowerSeries.X 0) n *
          qPochhammer (MvPowerSeries.X 1) (MvPowerSeries.X 1) n) =
      ∑ σ : Equiv.Perm (Fin n), MvPowerSeries.X 0 ^ maj (descentSet ⇑σ⁻¹) *
        MvPowerSeries.X 1 ^ maj (descentSet σ) := by
  rw [sum_perm_pow_maj_inv_mul_pow_maj, doublePrincipalSpecialization_of_stableHsymm, sum_mul]
  refine sum_congr rfl fun μ _ => ?_
  rw [mul_mul_mul_comm, subst_stablePrincipalSpecialization_mul_qPochhammer,
    subst_stablePrincipalSpecialization_mul_qPochhammer]

variable (R) in
/-- The generating series of the double Eulerian polynomials is the generating series of the values
of the `h_n` at the alphabet of the products `q^i t^j`. -/
theorem doubleEulerianSeries_eq_hsymmSeriesHom :
    doubleEulerianSeries R =
      hsymmSeriesHom R _ (WithConv.toConv (doublePrincipalSpecialization R)) := by
  ext1 n
  rw [coeff_doubleEulerianSeries, coeff_hsymmSeriesHom, WithConv.ofConv_toConv, eq_comm,
    Ring.eq_mul_inverse_iff_mul_eq _ _ _
      ((isUnit_qPochhammer_X 0 n).mul (isUnit_qPochhammer_X 1 n)),
    doublePrincipalSpecialization_of_stableHsymm_mul_qPochhammer]

section Topology

open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable [TopologicalSpace R]

variable (R) in
/-- **The product `∏_(i,j ≥ 0) (1 - q^i t^j z)` converges coefficientwise**, for any topology on
`R`, to the inverse of the generating series `∑ₙ F_n(q, t) zⁿ / ((q; q)_n (t; t)_n)` of the double
Eulerian polynomials. -/
theorem hasProd_invOfUnit_doubleEulerianSeries :
    HasProd (fun p : ℕ × ℕ => 1 -
        PowerSeries.C (MvPowerSeries.X 0 ^ p.1 * MvPowerSeries.X 1 ^ p.2 :
          MvPowerSeries (Fin 2) R) * PowerSeries.X)
      (PowerSeries.invOfUnit (doubleEulerianSeries R) 1) := by
  rw [doubleEulerianSeries_eq_hsymmSeriesHom]
  exact hasProd_invOfUnit_hsymmSeriesHom_doublePrincipalSpecialization R

/-- **The generating function of the double Eulerian polynomials as a product** (Garsia and Gessel):
`(∑ₙ F_n(q, t) zⁿ / ((q; q)_n (t; t)_n)) ∏_(i,j ≥ 0) (1 - q^i t^j z) = 1`, where
`F_n(q, t) = ∑_σ q^(maj σ⁻¹) t^(maj σ)`. -/
theorem doubleEulerianSeries_mul_tprod [T2Space R] :
    doubleEulerianSeries R *
      ∏' p : ℕ × ℕ, (1 - PowerSeries.C (MvPowerSeries.X 0 ^ p.1 * MvPowerSeries.X 1 ^ p.2) *
        PowerSeries.X) = 1 := by
  rw [doubleEulerianSeries_eq_hsymmSeriesHom]
  exact hsymmSeriesHom_doublePrincipalSpecialization_mul_tprod

end Topology

/-- **The generating function of the double Eulerian polynomials as an exponential**: over a
`ℚ`-algebra, `∑ₙ F_n(q, t) zⁿ / ((q; q)_n (t; t)_n) = exp (∑_(n ≥ 1) zⁿ / (n (1 - qⁿ)(1 - tⁿ)))`,
where `F_n(q, t) = ∑_σ q^(maj σ⁻¹) t^(maj σ)`. The term for `n = 0` of the series in the exponent is
`0`, since `(0 : ℚ)⁻¹ = 0`. -/
theorem doubleEulerianSeries_eq_subst_exp [Algebra ℚ R] :
    doubleEulerianSeries R =
      (PowerSeries.exp R).subst (PowerSeries.mk fun n => algebraMap ℚ R (n : ℚ)⁻¹ •
        Ring.inverse ((1 - MvPowerSeries.X 0 ^ n) * (1 - MvPowerSeries.X 1 ^ n) :
          MvPowerSeries (Fin 2) R)) := by
  rw [doubleEulerianSeries_eq_hsymmSeriesHom,
    hsymmSeriesHom_doublePrincipalSpecialization_eq_subst_exp]

end TauCeti
