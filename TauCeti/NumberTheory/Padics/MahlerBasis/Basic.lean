/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.AddChar
public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.ContinuousMap.Polynomial
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import Mathlib.RingTheory.PowerSeries.Binomial
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.PowerSeries.Order

/-!
# The Mahler basis on the p-adic integers

This file records identities for Mathlib's Mahler basis functions on `ℤ_p` and for Mathlib's
Mahler isometry `PadicInt.mahlerEquiv E : C(ℤ_[p], E) ≃ₗᵢ[ℤ_[p]] C₀(ℕ, E)`, which sends a continuous
function to its sequence of Mahler coefficients `Δ^n f (0)`.

Mathlib states Mahler's theorem as a `ℤ_[p]`-linear isometry. Since the forward differences
commute with every scalar action on the coefficient module, the isometry is linear over any
additional scalars `S` acting on `E`; this scalar-linear refinement is
`PadicInt.mahlerLinearIsometryEquiv S E`. It is what turns Mahler's theorem into a statement about
`S`-linear functionals, for instance measures with values in a `ℤ_[p]`-algebra `S = E`.

## Main results

* `TauCeti.id_mul_mahler`: multiplication by the coordinate function satisfies
  `x * mahler n = (n + 1) • mahler (n + 1) + n • mahler n`.
* `TauCeti.factorial_smul_mahler`: `n ! • mahler n` is the descending Pochhammer polynomial
  `x (x - 1) ⋯ (x - n + 1)`.
* `PadicInt.mahlerEquiv_smul`: the Mahler coefficients commute with scalar actions.
* `PadicInt.mahlerLinearIsometryEquiv`: Mahler's isometry as an `S`-linear isometric equivalence.
* `PadicInt.mahlerEquiv_symm_single`: the Mahler series of a coordinate vector `single n a` is the
  Mahler term `x ↦ (x choose n) • a`.
* `PadicInt.mahlerTerm_eq_smul`: over a normed ring with a `ℤ_[p]`-action commuting with left
  multiplication, the Mahler term with coefficient `a` is `a` times `mahler n • 1`.
* `PadicInt.mahler_natCast_mul`: for `m : ℕ`, the Mahler function `(m x choose n)` is the integral
  combination of the `(x choose k)`, `k ≤ n`, with coefficients those of `((1 + T) ^ m - 1) ^ k`
  at `T ^ n`.
* `PadicInt.mahlerEquiv_eq_pow_of_coe_eq_addChar`: the Mahler coefficients of the
  character `χ_t(x) = (1 + t) ^ x` are the powers `tⁿ`.
* `PadicInt.mahlerEquiv_eq_choose_smul_of_coe_eq_mahler_smul`: the Mahler coefficients of
  `x ↦ (x choose n) • (1 + t) ^ x` are `(m choose n) • (1 + t) ^ n t ^ (m - n)`.
* `PadicInt.addChar_of_value_at_one_mul_addChar_of_value_at_one`: the product of the characters
  `χ_t` and `χ_w` is `χ_{(1 + t)(1 + w) - 1}`.
-/

public section

variable {p : ℕ} [Fact p.Prime]

namespace TauCeti

/-- The Mahler recurrence `x * (x choose n) = (n + 1) * (x choose (n + 1)) + n * (x choose n)`. -/
theorem id_mul_mahler (n : ℕ) :
    ContinuousMap.id ℤ_[p] * mahler n = (n + 1) • mahler (n + 1) + n • mahler n := by
  refine ContinuousMap.ext fun x => ?_
  simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.id_apply, mahler_apply]
  rw [Ring.add_one_nsmul_choose_add_one x n, nsmul_eq_mul]
  ring

/-- `n !` times the Mahler function `x choose n` is the descending Pochhammer polynomial
`x (x - 1) ⋯ (x - n + 1)`. -/
theorem factorial_smul_mahler (n : ℕ) :
    n.factorial • mahler n = (descPochhammer ℤ_[p] n).toContinuousMap := by
  refine ContinuousMap.ext fun x => ?_
  rw [ContinuousMap.smul_apply, mahler_apply, ← Ring.descPochhammer_eq_factorial_smul_choose]
  simp [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    descPochhammer_map]

end TauCeti

namespace PadicInt

open ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

section Module

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- The Mahler coefficients of `c • f` are `c` times those of `f`, for every scalar action on the
coefficient module, since the forward differences commute with it. -/
theorem mahlerEquiv_smul {S : Type*} [Monoid S] [DistribMulAction S E] [ContinuousConstSMul S E]
    (c : S) (f : C(ℤ_[p], E)) : mahlerEquiv E (c • f) = c • mahlerEquiv E f := by
  ext n
  simp [mahlerEquiv_apply]

end Module

/-- **Mahler's theorem, scalar-linear form.** Mathlib's Mahler isometry
`mahlerEquiv E : C(ℤ_[p], E) ≃ₗᵢ[ℤ_[p]] C₀(ℕ, E)` is linear over any semiring `S` acting on the
coefficient module `E`. -/
noncomputable def mahlerLinearIsometryEquiv (S E : Type*) [Semiring S] [NormedAddCommGroup E]
    [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E] [CompleteSpace E] [Module S E]
    [ContinuousConstSMul S E] : C(ℤ_[p], E) ≃ₗᵢ[S] C₀(ℕ, E) where
  toFun := mahlerEquiv E
  invFun := (mahlerEquiv E).symm
  map_add' := map_add (mahlerEquiv E)
  map_smul' := mahlerEquiv_smul
  left_inv := (mahlerEquiv E).symm_apply_apply
  right_inv := (mahlerEquiv E).apply_symm_apply
  norm_map' := (mahlerEquiv E).norm_map

section Module

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E]

@[simp]
theorem coe_mahlerLinearIsometryEquiv :
    ⇑(mahlerLinearIsometryEquiv S E) = mahlerEquiv (p := p) E :=
  (rfl)

@[simp]
theorem coe_mahlerLinearIsometryEquiv_symm :
    ⇑(mahlerLinearIsometryEquiv S E).symm = (mahlerEquiv (p := p) E).symm :=
  (rfl)

end Module

section Module

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- The Mahler series of the coordinate vector `single n a` is the single Mahler term
`x ↦ (x choose n) • a`. -/
@[simp]
theorem mahlerEquiv_symm_single (n : ℕ) (a : E) :
    (mahlerEquiv (p := p) E).symm (single n a) = mahlerTerm a n := by
  rw [mahlerEquiv_symm_apply, mahlerSeries, tsum_eq_single n fun k hk ↦ by
    simp [single_apply, hk, mahlerTerm]]
  simp

/-- The Mahler coordinates of a single Mahler term form the coordinate vector `single n a`. -/
@[simp]
theorem mahlerEquiv_mahlerTerm (n : ℕ) (a : E) :
    mahlerEquiv (p := p) E (mahlerTerm a n) = single n a := by
  rw [← mahlerEquiv_symm_single, LinearIsometryEquiv.apply_symm_apply]

end Module

section AddChar

open Filter Topology

variable {R : Type*} [NormedRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]

/-- **The Mahler coefficients of `χ_t` are the powers `tⁿ`.** If a continuous function `f` on `ℤ_p`
evaluates to the character `χ_t(x) = (1 + t) ^ x`, its `n`-th Mahler coefficient is `tⁿ`. -/
theorem mahlerEquiv_eq_pow_of_coe_eq_addChar {t : R} (hr : Tendsto (t ^ ·) atTop (𝓝 0))
    {f : C(ℤ_[p], R)} (hf : ⇑f = addChar_of_value_at_one t hr) (n : ℕ) :
    mahlerEquiv R f n = t ^ n := by
  rw [mahlerEquiv_apply, hf, coe_addChar_of_value_at_one]
  exact fwdDiff_mahlerSeries hr n

/-- **The Mahler coefficients of `x ↦ (x choose n) • χ_t(x)`.** If a continuous function `f` on
`ℤ_p` is `x ↦ (x choose n) • (1 + t) ^ x`, its `m`-th Mahler coefficient is
`(m choose n) • (1 + t) ^ n t ^ (m - n)`, the coefficient of `Tⁿ` in `(t + (1 + t) T) ^ m`. -/
theorem mahlerEquiv_eq_choose_smul_of_coe_eq_mahler_smul {t : R}
    (hr : Tendsto (t ^ ·) atTop (𝓝 0)) (n : ℕ) {f : C(ℤ_[p], R)}
    (hf : ∀ x, f x = mahler n x • addChar_of_value_at_one t hr x) (m : ℕ) :
    mahlerEquiv R f m = m.choose n • ((1 + t) ^ n * t ^ (m - n)) := by
  have ha : Tendsto (fun m ↦ m.choose n • ((1 + t) ^ n * t ^ (m - n))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m ↦ (1 + t) ^ n * t ^ (m - n)) atTop (𝓝 0) := by
      simpa using (hr.comp (tendsto_sub_atTop_nat n)).const_mul ((1 + t) ^ n)
    exact squeeze_zero_norm (fun m ↦ IsUltrametricDist.norm_nsmul_le _ _)
      (tendsto_zero_iff_norm_tendsto_zero.mp h0)
  -- At a natural number `k`, the Mahler series is a finite sum, equal to `(k choose n) (1 + t) ^ k`
  -- by the binomial theorem: only the indices `n + j` with `j ≤ k - n` contribute, and
  -- `(n + d choose n + j) (n + j choose n) = (n + d choose n) (d choose j)`.
  have hsum (k : ℕ) : ∑ i ∈ Finset.range (k + 1),
      k.choose i • (i.choose n • ((1 + t) ^ n * t ^ (i - n))) = k.choose n • (1 + t) ^ k := by
    rcases lt_or_ge k n with hkn | hnk
    · rw [Nat.choose_eq_zero_of_lt hkn, zero_smul]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Nat.choose_eq_zero_of_lt ((Finset.mem_range_succ_iff.mp hi).trans_lt hkn), zero_smul,
        smul_zero]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
    have hd : (1 + t) ^ d = ∑ j ∈ Finset.range (d + 1), t ^ j * (d.choose j : R) := by
      simp [add_comm (1 : R) t, (Commute.one_right t).add_pow]
    rw [show n + d + 1 = n + (d + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), zero_smul, smul_zero],
      zero_add, pow_add, hd, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, Nat.choose_mul (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [mul_smul, nsmul_eq_mul' ((1 + t) ^ n * t ^ j), mul_assoc]
  -- Both functions are continuous, so they agree once they agree at the natural numbers.
  have hfa : ⇑f = mahlerSeries (fun m ↦ m.choose n • ((1 + t) ^ n * t ^ (m - n))) := by
    refine denseRange_natCast.equalizer f.continuous (mahlerSeries _).continuous
      (funext fun k ↦ ?_)
    simp only [Function.comp_apply, hf, mahler_natCast_eq, mahlerSeries_apply_nat ha le_rfl,
      hsum, Nat.cast_smul_eq_nsmul]
    rw [← nsmul_one, AddChar.map_nsmul_eq_pow, addChar_of_value_at_one_def]
  rw [mahlerEquiv_apply, hfa]
  exact fwdDiff_mahlerSeries ha m

/-- **The product of two characters `χ_t χ_w` is the character `χ_{(1 + t)(1 + w) - 1}`**, the
continuous character with value `(1 + t)(1 + w)` at `1`. -/
theorem addChar_of_value_at_one_mul_addChar_of_value_at_one {A : Type*} [NormedCommRing A]
    [Algebra ℤ_[p] A] [IsBoundedSMul ℤ_[p] A] [IsUltrametricDist A] [CompleteSpace A] {t w : A}
    (ht : Tendsto (t ^ ·) atTop (𝓝 0)) (hw : Tendsto (w ^ ·) atTop (𝓝 0))
    (htw : Tendsto (((1 + t) * (1 + w) - 1) ^ ·) atTop (𝓝 0)) :
    (addChar_of_value_at_one t ht * addChar_of_value_at_one w hw : AddChar ℤ_[p] A) =
      addChar_of_value_at_one ((1 + t) * (1 + w) - 1) htw :=
  eq_addChar_of_value_at_one htw
    ((continuous_addChar_of_value_at_one ht).mul (continuous_addChar_of_value_at_one hw))
    (by rw [mul_apply, addChar_of_value_at_one_def, addChar_of_value_at_one_def]; ring)

end AddChar

/-- For a normed ring `R` with a `ℤ_[p]`-action commuting with left multiplication, the Mahler term
with coefficient `a` is `a` times the Mahler basis function `mahler n • 1`. -/
theorem mahlerTerm_eq_smul {R : Type*} [NormedRing R] [Module ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
    [SMulCommClass ℤ_[p] R R] (a : R) (n : ℕ) :
    mahlerTerm a n = a • ((mahler n : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], R))) := by
  ext x
  simp [mahlerTerm_apply, mul_smul_comm]

section Dilation

open PowerSeries

/-- **Mahler functions of a dilation.** For `m : ℕ`, the function `x ↦ (m x choose n)` is the
integral combination `∑_{k ≤ n} c_{n,k} (x choose k)`, where `c_{n,k}` is the coefficient of `T ^ n`
in `((1 + T) ^ m - 1) ^ k`. This is the coefficientwise form of
`(1 + T) ^ (m x) = ((1 + T) ^ m) ^ x = ∑_k (x choose k) ((1 + T) ^ m - 1) ^ k`. -/
theorem mahler_natCast_mul (m n : ℕ) (x : ℤ_[p]) :
    mahler n ((m : ℤ_[p]) * x) = ∑ k ∈ Finset.range (n + 1),
      ((coeff n (((1 + X) ^ m - 1) ^ k : ℤ⟦X⟧) : ℤ) : ℤ_[p]) * mahler k x := by
  set G : ℤ⟦X⟧ := (1 + X) ^ m - 1
  have hG : constantCoeff G = 0 := by simp [G]
  -- Both sides are continuous in `x`, so it suffices to compare them on `ℕ`.
  have hcont : Continuous fun x : ℤ_[p] ↦ mahler n ((m : ℤ_[p]) * x) :=
    (mahler n).continuous.comp (continuous_const.mul continuous_id)
  refine congrFun (denseRange_natCast.equalizer hcont
    (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (mahler k).continuous)
    (funext fun l ↦ ?_)) x
  simp only [Function.comp_apply, ← Nat.cast_mul, Pi.mul_apply, mahler_natCast_eq]
  -- For natural `l`, expand `(1 + T) ^ (m l) = (G + 1) ^ l` by the binomial theorem.
  have hnat :
      ((m * l).choose n : ℤ) = ∑ k ∈ Finset.range (l + 1), coeff n (G ^ k) * l.choose k := by
    have hpow : ((1 + X : ℤ⟦X⟧) ^ (m * l)) = (G + 1) ^ l := by
      rw [pow_mul, sub_add_cancel]
    have hcoeff := congrArg (coeff n) hpow
    rw [← binomialSeries_nat (R := ℤ), binomialSeries_coeff, Ring.choose_natCast, add_pow,
      map_sum] at hcoeff
    simpa using hcoeff
  -- Both finite sums agree with the sum over `k ≤ n + l`.
  have hsub₁ : ∑ k ∈ Finset.range (l + 1), coeff n (G ^ k) * (l.choose k : ℤ) =
      ∑ k ∈ Finset.range (n + l + 1), coeff n (G ^ k) * (l.choose k : ℤ) :=
    Finset.sum_subset (Finset.range_subset_range.mpr (by lia)) fun k _ hk ↦ by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero, mul_zero]
  have hsub₂ : ∑ k ∈ Finset.range (n + 1), coeff n (G ^ k) * (l.choose k : ℤ) =
      ∑ k ∈ Finset.range (n + l + 1), coeff n (G ^ k) * (l.choose k : ℤ) :=
    Finset.sum_subset (Finset.range_subset_range.mpr (by lia)) fun k _ hk ↦ by
      rw [coeff_pow_eq_zero_of_lt hG (by simpa using hk), zero_mul]
  have hint : ((m * l).choose n : ℤ) =
      ∑ k ∈ Finset.range (n + 1), coeff n (G ^ k) * (l.choose k : ℤ) := by
    rw [hnat, hsub₁, hsub₂]
  exact_mod_cast congrArg (Int.cast : ℤ → ℤ_[p]) hint

end Dilation

end PadicInt
