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
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
import TauCeti.RingTheory.PowerSeries.EulerTransform
import TauCeti.RingTheory.PowerSeries.Expand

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

Classically, for `r ≥ 1`, `N_r` is the number of rational places of the constant field extension
of `F` of degree `r`, that is, the number of points of the corresponding curve over the extension
of `k` of degree `r`. That comparison is not proved here: this file works with `N_r` through its
defining formula, which Möbius inversion recovers as `r B_r = ∑_{d ∣ r} μ(r / d) N_d`. The counts
for the rational function field are in `TauCeti.FieldTheory.FunctionField.Zeta.RatFunc`.

## Main definitions

* `TauCeti.effectiveDivisorCount k F n`: the number `A_n` of effective divisors of degree `n`.
* `TauCeti.placeCount k F d`: the number `B_d` of places of degree `d`.
* `TauCeti.pointCount k F r`: the weighted place count `N_r = ∑_{d ∣ r} d B_d`.
* `TauCeti.zetaSeries k F`: the zeta series `∑_n A_n T ^ n ∈ ℤ⟦T⟧`.

## Main results

* `TauCeti.effectiveDivisorCount_zero`: `A_0 = 1`, the zero divisor being the only effective
  divisor of degree zero; so `Z_F` has constant coefficient one.
* `TauCeti.hasProd_zetaSeries`: the Euler product `Z_F(T) = ∏_P (1 - T ^ deg P)⁻¹`.
* `TauCeti.hasProd_expand_invOneSubPow_zpow_placeCount`: the Euler product grouped by degree,
  `Z_F(T) = ∏_{d ≥ 1} (1 - T ^ d) ^ (-B_d)`.
* `TauCeti.X_mul_derivative_zetaSeries`: `T Z_F' = Z_F ∑_r N_r T ^ r`.
* `TauCeti.mul_effectiveDivisorCount_eq_sum`: `r A_r = ∑_{i = 1}^{r} N_i A_{r - i}`.
* `TauCeti.natCast_mul_placeCount`: `r B_r = ∑_{d ∣ r} μ(r / d) N_d`.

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
`r = 0`. Classically, for `r ≥ 1`, it is the number of rational places of the constant field
extension of degree `r`. -/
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

/-! ### Degree zero -/

/-- The zero divisor is the only effective divisor of degree zero: `A_0 = 1`. -/
@[simp]
theorem effectiveDivisorCount_zero (hF : IsFunctionField k F) :
    effectiveDivisorCount k F 0 = 1 := by
  rw [effectiveDivisorCount_def, Set.ncard_eq_one]
  refine ⟨0, Set.ext fun D ↦ ⟨fun h ↦ (Divisor.degree_eq_zero_iff hF h.1).mp h.2, ?_⟩⟩
  rintro rfl
  exact ⟨le_rfl, Divisor.degree_zero⟩

/-- The zeta series has constant coefficient one. -/
@[simp]
theorem constantCoeff_zetaSeries (hF : IsFunctionField k F) :
    constantCoeff (zetaSeries k F) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_zetaSeries, effectiveDivisorCount_zero hF,
    Nat.cast_one]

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

/-- A natural-number assignment on places, viewed as a divisor, has as degree its weighted sum over
any finite set of places containing its support. -/
private theorem degree_mapRange_natCast {s : Finset (Place k F)} {l : Place k F →₀ ℕ}
    (hl : l.support ⊆ s) :
    Divisor.degree (l.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero) =
      ((∑ P ∈ s, P.degree * l P : ℕ) : ℤ) := by
  rw [Divisor.degree_apply, Finsupp.sum_mapRange_index (by simp),
    Finsupp.sum_of_support_subset l hl _ (by simp)]
  push_cast
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The effective divisors of degree `n` are the natural-number assignments on any finite set of
places containing those of degree at most `n`, with weighted sum `n`. -/
private theorem effectiveDivisorCount_eq_card_weightedFinsuppAntidiag
    (hF : IsFunctionField k F) {n : ℕ} {s : Finset (Place k F)}
    (hs : ∀ P : Place k F, P.degree ≤ n → P ∈ s) :
    effectiveDivisorCount k F n = (s.weightedFinsuppAntidiag (degreePNat hF) n).card := by
  classical
  let f : (Place k F →₀ ℕ) → Divisor k F := fun l ↦ l.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero
  have hf : Function.Injective f := fun l₁ l₂ h ↦ Finsupp.ext fun P ↦ by
    simpa [f] using DFunLike.congr_fun h P
  have himage : {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (n : ℤ)} =
      f '' (s.weightedFinsuppAntidiag (degreePNat hF) n : Set (Place k F →₀ ℕ)) := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
      Finset.mem_weightedFinsuppAntidiag]
    constructor
    · rintro ⟨hD, hdeg⟩
      set l : Place k F →₀ ℕ := D.mapRange Int.toNat (by simp)
      have hsupp : l.support ⊆ s := fun P hP ↦ by
        have hP' : D.coeff P ≠ 0 := fun h ↦
          Finsupp.mem_support_iff.mp hP (by simp [l, ← WeilDivisor.coeff_eq_apply, h])
        exact hs P (by exact_mod_cast hdeg ▸ Divisor.degree_le_degree_of_coeff_ne_zero hD hP')
      have hfl : f l = D := Finsupp.ext fun P ↦ by
        have h0 : 0 ≤ D P := by
          simpa [WeilDivisor.coeff_eq_apply] using WeilDivisor.coeff_nonneg hD P
        simp [f, l, Int.toNat_of_nonneg h0]
      refine ⟨l, ⟨hsupp, ?_⟩, hfl⟩
      have h := degree_mapRange_natCast (k := k) hsupp
      rw [show l.mapRange _ _ = D from hfl, hdeg] at h
      exact_mod_cast h.symm
    · rintro ⟨l, ⟨hsupp, hsum⟩, rfl⟩
      refine ⟨(WeilDivisor.nonneg_iff _).mpr fun P ↦ by simp [f, WeilDivisor.coeff_eq_apply], ?_⟩
      rw [degree_mapRange_natCast hsupp, ← hsum]
      simp
  rw [effectiveDivisorCount_def, himage, Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset]

/-- Every coefficient of the geometric series `(1 - X)⁻¹` is one. -/
private theorem coeff_invOneSubPow_one (n : ℕ) : coeff n (↑(invOneSubPow ℤ 1) : ℤ⟦X⟧) = 1 := by
  simp [invOneSubPow_val_one_eq_invUnitSub_one, coeff_invUnitsSub]

/-- **The Euler product of the zeta series**: `Z_F(T) = ∏_P (1 - T ^ deg P)⁻¹` over all places
`P`, converging coefficientwise. The factor at `P` is the geometric series `(1 - X)⁻¹` expanded
at `X ^ deg P`. -/
theorem hasProd_zetaSeries (hF : IsFunctionField k F) [Finite k] :
    HasProd (fun P : Place k F ↦ expand P.degree
        (Nat.one_le_iff_ne_zero.mp (P.one_le_degree_of_isFunctionField hF))
        (↑(invOneSubPow ℤ 1) : ℤ⟦X⟧)) (zetaSeries k F) := by
  have hm (n : ℕ) : {P | ((degreePNat hF P : ℕ)) ≤ n}.Finite := by
    simpa only [coe_degreePNat] using Place.finite_setOf_degree_le hF n
  have h := hasProd_expand hm (f := fun _ ↦ (↑(invOneSubPow ℤ 1) : ℤ⟦X⟧))
    fun _ ↦ by rw [← coeff_zero_eq_constantCoeff_apply, coeff_invOneSubPow_one]
  have hz : (mk fun n ↦ coeff n (∏ P ∈ (hm n).toFinset, expand (degreePNat hF P)
      (degreePNat hF P).ne_zero (↑(invOneSubPow ℤ 1) : ℤ⟦X⟧))) = zetaSeries k F := by
    ext n
    rw [coeff_zetaSeries, coeff_mk, coeff_prod_expand]
    simp only [coeff_invOneSubPow_one, prod_const_one, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (effectiveDivisorCount_eq_card_weightedFinsuppAntidiag hF fun P hP ↦
      (hm n).mem_toFinset.mpr (by simpa only [Set.mem_ofPred_eq, coe_degreePNat] using hP)).symm
  rw [hz] at h
  simpa only [coe_degreePNat] using h

/-- **The Euler product grouped by degree**: `Z_F(T) = ∏_{d ≥ 1} (1 - T ^ d) ^ (-B_d)`, where `B_d`
is the number of places of degree `d`. -/
theorem hasProd_expand_invOneSubPow_zpow_placeCount (hF : IsFunctionField k F) [Finite k] :
    HasProd (fun r : ℕ+ ↦ expand r r.ne_zero
        (↑(invOneSubPow ℤ 1 ^ (placeCount k F r : ℤ)) : ℤ⟦X⟧)) (zetaSeries k F) := by
  classical
  have h := (Equiv.sigmaFiberEquiv (degreePNat hF)).hasProd_iff.mpr (hasProd_zetaSeries hF)
  refine h.sigma fun r ↦ ?_
  have hiff (P : Place k F) : degreePNat hF P = r ↔ P ∈ {P : Place k F | P.degree = r} := by
    rw [Set.mem_ofPred_eq, ← coe_degreePNat hF, PNat.coe_inj]
  have := (Place.finite_setOf_degree_eq hF r).to_subtype
  have : Finite {P : Place k F // degreePNat hF P = r} :=
    Finite.of_equiv _ (Equiv.subtypeEquivRight hiff).symm
  let _ := Fintype.ofFinite {P : Place k F // degreePNat hF P = r}
  have hcard : Fintype.card {P : Place k F // degreePNat hF P = r} = placeCount k F r := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (Equiv.subtypeEquivRight hiff),
      Nat.card_coe_set_eq, placeCount_def]
  have hval : expand r r.ne_zero (↑(invOneSubPow ℤ 1 ^ (placeCount k F r : ℤ)) : ℤ⟦X⟧) =
      ∏ P : {P : Place k F // degreePNat hF P = r}, expand P.val.degree
        (Nat.one_le_iff_ne_zero.mp (P.val.one_le_degree_of_isFunctionField hF))
        (↑(invOneSubPow ℤ 1) : ℤ⟦X⟧) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow, ← hcard, ← card_univ, ← prod_const]
    refine prod_congr rfl fun P _ ↦ ?_
    have h : P.val.degree = r := by rw [← coe_degreePNat hF, P.property]
    simp only [h]
  rw [hval]
  exact hasProd_fintype _

/-! ### The logarithmic derivative -/

/-- **The logarithmic derivative of the zeta series**: `T Z_F' = Z_F ∑_{r ≥ 1} N_r T ^ r`, with
`N_r = ∑_{d ∣ r} d B_d`. -/
theorem X_mul_derivative_zetaSeries (hF : IsFunctionField k F) [Finite k] :
    X * d⁄dX (zetaSeries k F) = zetaSeries k F * mk fun r ↦ (pointCount k F r : ℤ) := by
  rw [X_mul_derivative_eq_mul_of_hasProd (e := fun r ↦ (placeCount k F r : ℤ))
    (hasProd_expand_invOneSubPow_zpow_placeCount hF)]
  congr 1
  ext r
  simp only [coeff_mk, pointCount_def, Nat.cast_sum, Nat.cast_mul]

/-- **The recursion for effective divisor counts**: `r A_r = ∑_{i = 1}^{r} N_i A_{r - i}`, the
coefficientwise form of `T Z_F' = Z_F ∑_r N_r T ^ r`. -/
theorem mul_effectiveDivisorCount_eq_sum (hF : IsFunctionField k F) [Finite k] (r : ℕ) :
    r * effectiveDivisorCount k F r =
      ∑ i ∈ Icc 1 r, pointCount k F i * effectiveDivisorCount k F (r - i) := by
  rcases r with _ | r
  · simp
  have h := congrArg (coeff (r + 1)) (X_mul_derivative_zetaSeries hF)
  rw [coeff_succ_X_mul, coeff_derivative, coeff_mul, ← Nat.sum_antidiagonal_swap,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ'] at h
  simp only [Prod.swap_prod_mk, coeff_zetaSeries, coeff_mk, pointCount_zero, Nat.cast_zero,
    mul_zero, add_zero] at h
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, add_tsub_cancel_right]
  have h' : (((r + 1) * effectiveDivisorCount k F (r + 1) : ℕ) : ℤ) =
      ((∑ i ∈ range (r + 1),
        pointCount k F (1 + i) * effectiveDivisorCount k F (r + 1 - (1 + i)) : ℕ) : ℤ) := by
    push_cast
    rw [mul_comm ((r : ℤ) + 1), h]
    exact sum_congr rfl fun i _ ↦ by rw [add_comm 1 i, mul_comm]
  exact_mod_cast h'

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

end TauCeti
