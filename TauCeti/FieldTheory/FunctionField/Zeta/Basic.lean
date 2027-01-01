/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TauCeti.FieldTheory.FunctionField.Divisor.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.RingTheory.PowerSeries.EulerTransform

/-!
# The zeta series of a function field over a finite field

Let `F / k` be an algebraic function field over a finite field `k`. There are finitely many
effective divisors of each degree `n` and finitely many places of each degree `d`; write
`A_n = effectiveDivisorCount k F n` and `B_d = placeCount k F d` for these numbers, and
`N_r = pointCount k F r = ∑_{d ∣ r} d B_d`. The **zeta series** of `F` is the generating series

`Z_F(T) = ∑_{n ≥ 0} A_n T ^ n ∈ ℤ⟦T⟧`.

Writing an effective divisor uniquely as a finite sum of places with multiplicities gives its
**Euler product** `Z_F(T) = ∏_P (1 - T ^ deg P)⁻¹`, the product over all places, converging
coefficientwise. Taking the logarithmic derivative gives `T Z_F' = Z_F ∑_{r ≥ 1} N_r T ^ r`, which
on coefficients is the recursion `r A_r = ∑_{i = 1}^{r} N_i A_{r - i}`.

Classically, for `r ≥ 1`, `N_r` is the number of points of the corresponding curve over the
extension of `k` of degree `r`. If `k` is the exact constant field of `F`, it is also the number of
rational places of the constant field extension of `F` of degree `r`. Exactness is needed for this:
for `F = 𝔽₄(t)` over `k = 𝔽₂` one has `B_1 = 0` and `N_2 = 2 B_2 = 10`, but the compositum of `F`
and `𝔽₄` is `F` itself, with five rational places over `𝔽₄`.

This file works with `N_r` through its defining formula, which Möbius inversion recovers as
`r B_r = ∑_{d ∣ r} μ(r / d) N_d`; the comparison with constant field extensions is
`TauCeti.placeCount_one_eq_pointCount_of_constantCompositum_eq_top`, in
`TauCeti.FieldTheory.FunctionField.Zeta.ConstantExtension`. The counts for the rational function
field are in `TauCeti.FieldTheory.FunctionField.Zeta.RatFunc`.

## Main definitions

* `TauCeti.effectiveDivisorCount k F n`: the number `A_n` of effective divisors of degree `n`.
* `TauCeti.placeCount k F d`: the number `B_d` of places of degree `d`.
* `TauCeti.pointCount k F r`: the weighted place count `N_r = ∑_{d ∣ r} d B_d`.
* `TauCeti.zetaSeries k F`: the zeta series `∑_n A_n T ^ n ∈ ℤ⟦T⟧`.

## Main results

* `TauCeti.effectiveDivisorCount_zero`: `A_0 = 1`, the zero divisor being the only effective
  divisor of degree zero; so `Z_F` has constant coefficient one.
* `TauCeti.effectiveDivisorCount_one`: `A_1 = B_1`, the effective divisors of degree one being the
  rational places.
* `TauCeti.hasProd_zetaSeries`: the Euler product `Z_F(T) = ∏_P (1 - T ^ deg P)⁻¹`.
* `TauCeti.hasProd_expand_invOneSubPow_zpow_placeCount`: the Euler product grouped by degree,
  `Z_F(T) = ∏_{d ≥ 1} (1 - T ^ d) ^ (-B_d)`.
* `TauCeti.X_mul_derivative_zetaSeries`: `T Z_F' = Z_F ∑_r N_r T ^ r`.
* `TauCeti.mul_effectiveDivisorCount_eq_sum`: `r A_r = ∑_{i = 1}^{r} N_i A_{r - i}`.
* `TauCeti.natCast_mul_placeCount`: `r B_r = ∑_{d ∣ r} μ(r / d) N_d`.
* `TauCeti.pointCount_eq_finsum`: `N_r = ∑_{deg P ∣ r} deg P`, the sum over the places.

## References

* P. Roquette, *Class field theory in characteristic p, its origin and development*, equation (4),
  p. 22 (the Euler product), and §4.3.3, pp. 25–26 (the zeta function of a function field).
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section V.1 (the zeta function of a function field over a finite field).
-/

public section

open Finset PowerSeries
open scoped ArithmeticFunction.Moebius PowerSeries.WithPiTopology

namespace TauCeti

open AlgebraicGeometry

section Defs

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- The number `A_n` of effective divisors of degree `n` of a function field. Over a finite
constant field this set is finite (`TauCeti.Divisor.finite_setOf_nonneg_degree_le`); in general
`Set.ncard` gives the junk value `0` for an infinite set. -/
noncomputable def effectiveDivisorCount (n : ℕ) : ℕ :=
  {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (n : ℤ)}.ncard

/-- The number of places of degree `d` of a function field. Over a finite constant field this set
is finite (`TauCeti.Place.finite_setOf_degree_eq`); in general `Set.ncard` gives the junk value
`0` for an infinite set. -/
noncomputable def placeCount (d : ℕ) : ℕ :=
  {P : Place k F | P.degree = d}.ncard

/-- The weighted place count `N_r = ∑_{d ∣ r} d B_d`, with `B_d = placeCount k F d`; it is `0` at
`r = 0`. Classically, for `r ≥ 1` and `k` the finite exact constant field of `F`, it is the number
of rational places of the constant field extension of degree `r`. -/
noncomputable def pointCount (r : ℕ) : ℕ :=
  ∑ d ∈ r.divisors, d * placeCount k F d

/-- The **zeta series** `Z_F(T) = ∑_{n ≥ 0} A_n T ^ n` of a function field, whose coefficients
count the effective divisors of each degree. -/
noncomputable def zetaSeries : ℤ⟦X⟧ :=
  mk fun n ↦ (effectiveDivisorCount k F n : ℤ)

theorem effectiveDivisorCount_def (n : ℕ) :
    effectiveDivisorCount k F n = {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (n : ℤ)}.ncard :=
  (rfl)

theorem placeCount_def (d : ℕ) : placeCount k F d = {P : Place k F | P.degree = d}.ncard :=
  (rfl)

theorem pointCount_def (r : ℕ) : pointCount k F r = ∑ d ∈ r.divisors, d * placeCount k F d :=
  (rfl)

@[simp]
theorem coeff_zetaSeries (n : ℕ) : coeff n (zetaSeries k F) = effectiveDivisorCount k F n := by
  rw [zetaSeries, coeff_mk]

@[simp]
theorem pointCount_zero : pointCount k F 0 = 0 := by
  simp [pointCount_def]

/-- `N_1` is the number of rational places. -/
@[simp]
theorem pointCount_one : pointCount k F 1 = placeCount k F 1 := by
  simp [pointCount_def]

end Defs

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### Degrees zero and one -/

/-- The zero divisor is the only effective divisor of degree zero of an algebraic function field:
`A_0 = 1`. -/
@[simp]
theorem effectiveDivisorCount_zero (hF : IsFunctionField k F) :
    effectiveDivisorCount k F 0 = 1 := by
  rw [effectiveDivisorCount_def, Set.ncard_eq_one]
  refine ⟨0, Set.ext fun D ↦ ⟨fun h ↦ (Divisor.degree_eq_zero_iff hF h.1).mp h.2, ?_⟩⟩
  rintro rfl
  exact ⟨le_rfl, Divisor.degree_zero⟩

/-- The zeta series of an algebraic function field has constant coefficient one. -/
@[simp]
theorem constantCoeff_zetaSeries (hF : IsFunctionField k F) :
    constantCoeff (zetaSeries k F) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_zetaSeries, effectiveDivisorCount_zero hF,
    Nat.cast_one]

/-- **The effective divisors of degree one are the rational places**: `A_1 = B_1`, since every
place of a function field has positive degree. -/
@[simp]
theorem effectiveDivisorCount_one (hF : IsFunctionField k F) :
    effectiveDivisorCount k F 1 = placeCount k F 1 := by
  have h : {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = ((1 : ℕ) : ℤ)} =
      WeilDivisor.ofPoint '' {P : Place k F | P.degree = 1} := by
    ext D
    refine ⟨fun hD ↦ ?_, ?_⟩
    · obtain ⟨P, hP, rfl⟩ :=
        Divisor.exists_eq_ofPoint_of_degree_eq_one hF hD.1 (by exact_mod_cast hD.2)
      exact ⟨P, hP, rfl⟩
    · rintro ⟨P, hP, rfl⟩
      exact ⟨WeilDivisor.ofPoint_nonneg P, by rw [Divisor.degree_ofPoint, hP, Nat.cast_one]⟩
  rw [effectiveDivisorCount_def, h, Set.ncard_image_of_injective _ WeilDivisor.ofPoint_injective,
    placeCount_def]

/-- A function field has no place of degree zero. -/
@[simp]
theorem placeCount_zero (hF : IsFunctionField k F) : placeCount k F 0 = 0 := by
  have h : {P : Place k F | P.degree = 0} = ∅ := Set.eq_empty_of_forall_notMem
    fun P (hP : P.degree = 0) ↦ absurd (P.one_le_degree_of_isFunctionField hF) (by omega)
  rw [placeCount_def, h, Set.ncard_empty]

/-! ### The Euler product -/

/-- The degree of a place of an algebraic function field, as a positive integer. -/
private noncomputable def degreePNat (hF : IsFunctionField k F) (P : Place k F) : ℕ+ :=
  ⟨P.degree, P.one_le_degree_of_isFunctionField hF⟩

@[simp]
private theorem coe_degreePNat (hF : IsFunctionField k F) (P : Place k F) :
    (degreePNat hF P : ℕ) = P.degree :=
  PNat.mk_coe _ _

private theorem degreePNat_preimage_singleton (hF : IsFunctionField k F) (r : ℕ+) :
    degreePNat hF ⁻¹' {r} = {P : Place k F | P.degree = r} := by
  ext P
  rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, ← coe_degreePNat hF, PNat.coe_inj]

/-- The divisor of a natural-number assignment on places has as degree its weighted sum over any
finite set of places containing its support. -/
private theorem degree_ofFinsupp_of_support_subset {s : Finset (Place k F)} {l : Place k F →₀ ℕ}
    (hl : l.support ⊆ s) :
    Divisor.degree (WeilDivisor.ofFinsupp l) = ((∑ P ∈ s, P.degree * l P : ℕ) : ℤ) := by
  rw [Divisor.degree_eq_weightedDegree, WeilDivisor.weightedDegree_ofFinsupp,
    sum_subset hl fun P _ hP ↦ by simp [Finsupp.notMem_support_iff.mp hP]]
  push_cast
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The effective divisors of degree `n` are the natural-number assignments on any finite set of
places containing those of degree at most `n`, with weighted sum `n`. -/
private theorem effectiveDivisorCount_eq_card_weightedFinsuppAntidiag
    (hF : IsFunctionField k F) {n : ℕ} {s : Finset (Place k F)}
    (hs : ∀ P : Place k F, P.degree ≤ n → P ∈ s) :
    effectiveDivisorCount k F n = (s.weightedFinsuppAntidiag (degreePNat hF) n).card := by
  classical
  have himage : {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (n : ℤ)} =
      WeilDivisor.ofFinsupp ''
        (s.weightedFinsuppAntidiag (degreePNat hF) n : Set (Place k F →₀ ℕ)) := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
      Finset.mem_weightedFinsuppAntidiag]
    constructor
    · rintro ⟨hD, hdeg⟩
      set l : Place k F →₀ ℕ := D.mapRange Int.toNat Int.toNat_zero
      have hsupp : l.support ⊆ s := fun P hP ↦ by
        have hP' : D.coeff P ≠ 0 := fun h ↦
          Finsupp.mem_support_iff.mp hP (by simp [l, ← WeilDivisor.coeff_eq_apply, h])
        exact hs P (by exact_mod_cast hdeg ▸ Divisor.degree_le_degree_of_coeff_ne_zero hD hP')
      have hfl : WeilDivisor.ofFinsupp l = D := WeilDivisor.ofFinsupp_mapRange_toNat_of_nonneg hD
      refine ⟨l, ⟨hsupp, ?_⟩, hfl⟩
      have h := degree_ofFinsupp_of_support_subset (k := k) hsupp
      rw [hfl, hdeg] at h
      exact_mod_cast h.symm
    · rintro ⟨l, ⟨hsupp, hsum⟩, rfl⟩
      refine ⟨WeilDivisor.ofFinsupp_nonneg l, ?_⟩
      rw [degree_ofFinsupp_of_support_subset hsupp, ← hsum]
      simp
  rw [effectiveDivisorCount_def, himage,
    Set.ncard_image_of_injective _ WeilDivisor.ofFinsupp_injective, Set.ncard_coe_finset]

private theorem zetaSeries_eq_mk_card_weightedFinsuppAntidiag (hF : IsFunctionField k F)
    [Finite k] :
    zetaSeries k F = mk fun n ↦
      (#((Place.finite_setOf_degree_le hF n).toFinset.weightedFinsuppAntidiag
        (degreePNat hF) n) : ℤ) := by
  ext n
  rw [coeff_zetaSeries, coeff_mk, effectiveDivisorCount_eq_card_weightedFinsuppAntidiag hF
    (fun _ hP ↦ (Place.finite_setOf_degree_le hF n).mem_toFinset.mpr hP)]

/-- **The Euler product of the zeta series** of an algebraic function field over a finite field:
`Z_F(T) = ∏_P (1 - T ^ deg P)⁻¹` over all places `P`, converging coefficientwise. The factor at `P`
is the geometric series `(1 - X)⁻¹` expanded at `X ^ deg P`. -/
theorem hasProd_zetaSeries (hF : IsFunctionField k F) [Finite k] :
    HasProd (fun P : Place k F ↦ expand P.degree
        (Nat.one_le_iff_ne_zero.mp (P.one_le_degree_of_isFunctionField hF))
        (↑(invOneSubPow ℤ 1) : ℤ⟦X⟧)) (zetaSeries k F) := by
  rw [zetaSeries_eq_mk_card_weightedFinsuppAntidiag hF]
  exact hasProd_expand_invOneSubPow_one (m := degreePNat hF) (Place.finite_setOf_degree_le hF)

/-- **The Euler product grouped by degree**, for an algebraic function field over a finite field:
`Z_F(T) = ∏_{d ≥ 1} (1 - T ^ d) ^ (-B_d)`, where `B_d` is the number of places of degree `d`. -/
theorem hasProd_expand_invOneSubPow_zpow_placeCount (hF : IsFunctionField k F) [Finite k] :
    HasProd (fun r : ℕ+ ↦ expand r r.ne_zero
        (↑(invOneSubPow ℤ 1 ^ (placeCount k F r : ℤ)) : ℤ⟦X⟧)) (zetaSeries k F) := by
  rw [zetaSeries_eq_mk_card_weightedFinsuppAntidiag hF]
  refine (hasProd_expand_invOneSubPow_zpow_natCard_fiber (m := degreePNat hF)
    (Place.finite_setOf_degree_le hF)).congr_fun fun r ↦ ?_
  rw [degreePNat_preimage_singleton, Nat.card_coe_set_eq, placeCount_def]

/-! ### The logarithmic derivative -/

/-- **The logarithmic derivative of the zeta series** of an algebraic function field over a finite
field: `T Z_F' = Z_F ∑_{r ≥ 1} N_r T ^ r`, with `N_r = ∑_{d ∣ r} d B_d`. -/
theorem X_mul_derivative_zetaSeries (hF : IsFunctionField k F) [Finite k] :
    X * d⁄dX (zetaSeries k F) = zetaSeries k F * mk fun r ↦ (pointCount k F r : ℤ) := by
  rw [X_mul_derivative_eq_mul_of_hasProd (e := fun r ↦ (placeCount k F r : ℤ))
    (hasProd_expand_invOneSubPow_zpow_placeCount hF)]
  congr 1
  ext r
  simp only [coeff_mk, pointCount_def, Nat.cast_sum, Nat.cast_mul]

/-- **The recursion for effective divisor counts** of an algebraic function field over a finite
field: `r A_r = ∑_{i = 1}^{r} N_i A_{r - i}`, the coefficientwise form of
`T Z_F' = Z_F ∑_r N_r T ^ r`. -/
theorem mul_effectiveDivisorCount_eq_sum (hF : IsFunctionField k F) [Finite k] (r : ℕ) :
    r * effectiveDivisorCount k F r =
      ∑ i ∈ Icc 1 r, pointCount k F i * effectiveDivisorCount k F (r - i) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  zify
  simpa only [coeff_zetaSeries, pointCount_def, Nat.cast_sum, Nat.cast_mul, add_comm 1] using
    natCast_mul_coeff_eq_sum_of_hasProd (e := fun d ↦ (placeCount k F d : ℤ))
      (hasProd_expand_invOneSubPow_zpow_placeCount hF) r

/-! ### Möbius inversion -/

/-- **Möbius inversion of the weighted place counts**: `r B_r = ∑_{d ∣ r} μ(r / d) N_d` in `ℤ`
for every `r`, where `B_r` is the number of places of degree `r`. -/
theorem natCast_mul_placeCount (r : ℕ) :
    (r * placeCount k F r : ℤ) = ∑ d ∈ r.divisors, μ (r / d) * (pointCount k F d : ℤ) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  -- Mathlib's inversion sums over the factor pairs `(r / d, d)` of `r`.
  simp only [← Nat.sum_divisorsAntidiagonal' fun i j ↦ μ i * (pointCount k F j : ℤ)]
  have := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun d ↦ (d : ℤ) * placeCount k F d)
    (g := fun d ↦ (pointCount k F d : ℤ))).mp (fun m _ ↦ by simp [pointCount_def]) r
    (Nat.pos_of_ne_zero hr)
  simpa only [Int.cast_id] using this.symm

/-! ### The point count as a sum over places -/

/-- **The weighted place count as a sum over places**, for an algebraic function field over a finite
field: `N_r = ∑_{deg P ∣ r} deg P`, the sum over the places of `F` whose degree divides `r`. At
`r = 0` both sides vanish, the right side as a `finsum` with infinite support. -/
theorem pointCount_eq_finsum (hF : IsFunctionField k F) [Finite k] (r : ℕ) :
    pointCount k F r = ∑ᶠ P ∈ {P : Place k F | P.degree ∣ r}, P.degree := by
  classical
  rcases eq_or_ne r 0 with rfl | hr
  · -- Every place has positive degree, and there are infinitely many places.
    have := Place.infinite hF
    refine (finsum_mem_eq_zero_of_infinite ?_).symm
    convert Set.infinite_univ (α := Place k F)
    exact Set.eq_univ_of_forall fun P ↦ ⟨dvd_zero _,
      Nat.one_le_iff_ne_zero.mp (P.one_le_degree_of_isFunctionField hF)⟩
  have hfin : {P : Place k F | P.degree ∣ r}.Finite :=
    (Place.finite_setOf_degree_le hF r).subset fun P hP ↦ Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hP
  have hdiv : {P : Place k F | P.degree ∣ r} = Place.degree ⁻¹' (r.divisors : Set ℕ) :=
    Set.ext fun P ↦ by simp [hr]
  -- Group the places by degree; the places of degree `d` contribute `d B_d`.
  rw [hdiv, ← finsum_mem_fiberwise _ _ _ ((hdiv ▸ hfin).subset Set.inter_subset_left),
    finsum_mem_congr rfl fun d _ ↦ (finsum_mem_congr (g := fun _ ↦ d) rfl fun _ hP ↦ hP).trans
      (Set.finsum_mem_const _ d), finsum_mem_coe_finset, pointCount_def]
  exact Finset.sum_congr rfl fun d _ ↦ by
    simp only [smul_eq_mul, placeCount_def, Set.preimage, Set.mem_singleton_iff, mul_comm]

end TauCeti
