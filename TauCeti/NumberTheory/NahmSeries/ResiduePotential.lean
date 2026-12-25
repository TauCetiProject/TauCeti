/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.DeformedSolution
public import TauCeti.RingTheory.PowerSeries.Polylog
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# The residue potential of an integral matrix

Let `A` be a symmetric integral matrix with index set `ι`, and let `z` be the deformed Nahm solution
(`TauCeti.deformedNahmSolution`), the solution of `1 - z i = (-1) ^ A i i * t i * ∏ j, z j ^ A i j`
in power series in the variables `t i` with constant coefficient `1`. The *residue potential* of `A`
is the power series

`V_A = -∑ j, Li₂ (1 - z j) - (1 / 2) * ∑ i, ∑ j, A i j * log (z i) * log (z j)`

over any commutative `ℚ`-algebra. It is the only power series without constant term whose Euler
derivatives are `t j * ∂V_A/∂t j = log (z j)`. In terms of the formal Nahm series `F_A(t, q)` of `A`
it is the coefficient of `(q - 1)⁻¹` in `log F_A`; this is proved in
`TauCeti.NumberTheory.NahmSeries.FormalSeries.Residue`, with the poles at the other roots of unity.

The matrix of the second Euler derivatives of `V_A` is the inverse of `-A - diag (z / (1 - z))`,
once the series `1 - z j` are inverted. The coefficients of degree at most two are given by the
entries of `A`, so that `V_A` determines `A`. The duality `V_{1 - A} = -V_A` and the coefficients of
the pure powers `t j` and `t j ^ 2` do not need the symmetry of `A`.

The logarithm of a power series `f` with constant coefficient `1` is written as the composite
`(PowerSeries.log R).subst (f - 1)`, and the dilogarithm of a power series without constant term as
a composite with `TauCeti.rationalPolylogSeries 2`.

## Main definitions

* `TauCeti.nahmResiduePotential R A`: the residue potential of `A` over `R`.

## Main results

* `TauCeti.X_mul_pderiv_nahmResiduePotential`, `TauCeti.eq_nahmResiduePotential_iff`: the Euler
  derivatives, and the characterization by them.
* `TauCeti.natCast_mul_coeff_nahmResiduePotential`: the coefficients in terms of `log (z j)`.
* `TauCeti.coeff_single_nahmResiduePotential`, `TauCeti.coeff_single_two_nahmResiduePotential`,
  `TauCeti.coeff_single_add_single_nahmResiduePotential`: the coefficients of degree one and two.
* `TauCeti.nahmResiduePotential_injOn`: the residue potential determines the symmetric matrix `A`.
* `TauCeti.hessian_nahmResiduePotential_mul`, `TauCeti.map_hessian_nahmResiduePotential_mul`: the
  matrix of second Euler derivatives.
* `TauCeti.map_nahmResiduePotential`, `TauCeti.nahmResiduePotential_submatrix`,
  `TauCeti.nahmResiduePotential_fromBlocks`, `TauCeti.nahmResiduePotential_one_sub`: coefficient
  maps, permutations of the coordinates, block diagonal sums, and `V_{1 - A} = -V_A`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, §2.4, (79), and (116), (168).
-/

public section

open Matrix MvPowerSeries

namespace TauCeti

variable {ι κ R S : Type*} [Fintype ι] [Fintype κ]
  [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-! ### Definition and Euler derivatives -/

/-- The **residue potential**
`-∑ j, Li₂ (1 - z j) - (1 / 2) * ∑ i, ∑ j, A i j * log (z i) * log (z j)` of an integral matrix `A`,
where `z` is the deformed Nahm solution of `A`. For symmetric `A` it is characterized by its Euler
derivatives `log (z j)` (`TauCeti.eq_nahmResiduePotential_iff`). -/
noncomputable def nahmResiduePotential (R : Type*) [CommRing R] [Algebra ℚ R] (A : Matrix ι ι ℤ) :
    MvPowerSeries ι R :=
  -(∑ j, (rationalPolylogSeries 2).subst
      (1 - (deformedNahmSolution R A j : MvPowerSeries ι R))) -
    (2⁻¹ : ℚ) • ∑ i, ∑ j, (A i j : MvPowerSeries ι R) *
      ((PowerSeries.log R).subst ((deformedNahmSolution R A i : MvPowerSeries ι R) - 1) *
        (PowerSeries.log R).subst ((deformedNahmSolution R A j : MvPowerSeries ι R) - 1))

theorem nahmResiduePotential_def (A : Matrix ι ι ℤ) :
    nahmResiduePotential R A =
      -(∑ j, (rationalPolylogSeries 2).subst
        (1 - (deformedNahmSolution R A j : MvPowerSeries ι R))) -
      (2⁻¹ : ℚ) • ∑ i, ∑ j, (A i j : MvPowerSeries ι R) *
        ((PowerSeries.log R).subst ((deformedNahmSolution R A i : MvPowerSeries ι R) - 1) *
          (PowerSeries.log R).subst ((deformedNahmSolution R A j : MvPowerSeries ι R) - 1)) :=
  (rfl)

/-- The residue potential has no constant term. -/
@[simp]
theorem constantCoeff_nahmResiduePotential (A : Matrix ι ι ℤ) :
    constantCoeff (nahmResiduePotential R A) = 0 := by
  have hlog (i : ι) : constantCoeff ((PowerSeries.log R).subst
      ((deformedNahmSolution R A i : MvPowerSeries ι R) - 1)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (by simp) _ PowerSeries.constantCoeff_log
  have hLi (i : ι) : constantCoeff ((rationalPolylogSeries 2).subst
      (1 - (deformedNahmSolution R A i : MvPowerSeries ι R))) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (by simp) _ (constantCoeff_rationalPolylogSeries 2)
  rw [nahmResiduePotential_def, map_sub, map_neg, map_sum, constantCoeff_smul]
  simp [hlog, hLi]

/-- The Euler derivatives of the dilogarithms `Li₂ (1 - z j)`. -/
private theorem X_mul_pderiv_subst_polylog_two [DecidableEq ι] (A : Matrix ι ι ℤ) (j k : ι) :
    X k * pderiv k ((rationalPolylogSeries 2).subst
        (1 - (deformedNahmSolution R A j : MvPowerSeries ι R))) =
      -(PowerSeries.log R).subst ((deformedNahmSolution R A j : MvPowerSeries ι R) - 1) *
        ((if j = k then 1 else 0) + ∑ i, (A j i : MvPowerSeries ι R) *
          (X k * pderiv k ((PowerSeries.log R).subst
            ((deformedNahmSolution R A i : MvPowerSeries ι R) - 1)))) := by
  -- Both sides agree after multiplication by `1 - z j`, which is not a zero divisor.
  have hreg := one_sub_deformedNahmSolution_mem_nonZeroDivisors (R := R) A j
  rw [← mul_cancel_left_mem_nonZeroDivisors hreg]
  have h := mul_pderiv_subst_rationalPolylogSeries 2 (w := 1 -
    (deformedNahmSolution R A j : MvPowerSeries ι R)) (.of_constantCoeff_zero (by simp)) k
  rw [show (2 : ℤ) - 1 = 1 by norm_num,
    subst_one_sub_rationalPolylogSeries_one (constantCoeff_deformedNahmSolution A j)] at h
  have h' := X_mul_pderiv_one_sub_deformedNahmSolution (R := R) A j k
  simp only [PowerSeries.smul_pderiv_logDeriv_ofMul _ (constantCoeff_deformedNahmSolution A _)]
    at h'
  linear_combination X k * h - (PowerSeries.log R).subst
    ((deformedNahmSolution R A j : MvPowerSeries ι R) - 1) * h'

omit [Algebra ℚ R] in
/-- The Euler derivative of a quadratic form in power series `L i`. The second sum vanishes for
symmetric `A`. -/
private theorem X_mul_pderiv_sum_sum_mul (A : Matrix ι ι ℤ) (k : ι) (L : ι → MvPowerSeries ι R) :
    X k * pderiv k (∑ i, ∑ j, (A i j : MvPowerSeries ι R) * (L i * L j)) =
      2 * ∑ j, L j * ∑ i, (A j i : MvPowerSeries ι R) * (X k * pderiv k (L i)) +
        ∑ i, ∑ j, (A i j : MvPowerSeries ι R) *
          (L j * (X k * pderiv k (L i)) - L i * (X k * pderiv k (L j))) := by
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Derivation.leibniz, Derivation.map_intCast, smul_eq_mul]
  ring

/-- The Euler derivatives of the residue potential of an arbitrary matrix. The double sum vanishes
for symmetric `A`. -/
private theorem X_mul_pderiv_nahmResiduePotential_add (A : Matrix ι ι ℤ) (k : ι)
    {L : ι → MvPowerSeries ι R}
    (hL : ∀ i, L i = (PowerSeries.log R).subst
      ((deformedNahmSolution R A i : MvPowerSeries ι R) - 1)) :
    X k * pderiv k (nahmResiduePotential R A) + (2⁻¹ : ℚ) • ∑ i, ∑ j,
      (A i j : MvPowerSeries ι R) * (L j * (X k * pderiv k (L i)) - L i * (X k * pderiv k (L j))) =
      L k := by
  classical
  have h2 : (2 : MvPowerSeries ι R) = algebraMap ℚ _ 2 := (map_ofNat _ 2).symm
  rw [nahmResiduePotential_def]
  simp only [← hL]
  rw [map_sub, map_neg, map_sum, Derivation.map_smul_of_tower, mul_sub, mul_neg, Finset.mul_sum,
    mul_smul_comm, X_mul_pderiv_sum_sum_mul, smul_add, h2, ← Algebra.smul_def, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]
  simp only [X_mul_pderiv_subst_polylog_two, ← hL, mul_add, neg_mul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

/-- **The Euler derivatives of the residue potential** of a symmetric matrix are the logarithms of
the coordinates of the deformed Nahm solution: `t k * ∂V_A/∂t k = log (z k)`. -/
theorem X_mul_pderiv_nahmResiduePotential {A : Matrix ι ι ℤ} (hA : A.IsSymm) (k : ι) :
    X k * pderiv k (nahmResiduePotential R A) =
      (PowerSeries.log R).subst ((deformedNahmSolution R A k : MvPowerSeries ι R) - 1) := by
  rw [← X_mul_pderiv_nahmResiduePotential_add A k fun _ ↦ rfl, left_eq_add]
  -- The summands are antisymmetric in `i` and `j`.
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [hA.apply, sub_self, smul_zero]

/-- **Characterization of the residue potential** of a symmetric matrix by its constant term and its
Euler derivatives. -/
theorem eq_nahmResiduePotential_iff {A : Matrix ι ι ℤ} (hA : A.IsSymm) {V : MvPowerSeries ι R} :
    V = nahmResiduePotential R A ↔ constantCoeff V = 0 ∧ ∀ j, X j * pderiv j V =
      (PowerSeries.log R).subst ((deformedNahmSolution R A j : MvPowerSeries ι R) - 1) := by
  refine ⟨?_, fun ⟨h₀, h⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨constantCoeff_nahmResiduePotential A, X_mul_pderiv_nahmResiduePotential hA⟩
  · have : HasUniqueDiv R := .of_module_rat R
    refine pderiv.ext (fun j ↦ ?_) (by rw [h₀, constantCoeff_nahmResiduePotential])
    have hX : (X j : MvPowerSeries ι R) ∈ nonZeroDivisors (MvPowerSeries ι R) :=
      X_mem_nonZeroDivisors
    rw [← mul_cancel_left_mem_nonZeroDivisors hX, h, X_mul_pderiv_nahmResiduePotential hA]

/-- The coefficients of the residue potential of a symmetric matrix: `n j * [t ^ n] V_A` is the
coefficient of `t ^ n` in `log (z j)`, for every `j`. -/
theorem natCast_mul_coeff_nahmResiduePotential {A : Matrix ι ι ℤ} (hA : A.IsSymm) (j : ι)
    (n : ι →₀ ℕ) :
    (n j : R) * coeff n (nahmResiduePotential R A) = coeff n ((PowerSeries.log R).subst
      ((deformedNahmSolution R A j : MvPowerSeries ι R) - 1)) := by
  rw [← X_mul_pderiv_nahmResiduePotential hA, coeff_X_mul_pderiv]

/-! ### Coefficients of low degree -/

/-- The series `log (z i)` is divisible by `t i`. -/
private theorem X_dvd_subst_log (A : Matrix ι ι ℤ) (i : ι) :
    X i ∣ (PowerSeries.log R).subst ((deformedNahmSolution R A i : MvPowerSeries ι R) - 1) := by
  have hz : X i ∣ (deformedNahmSolution R A i : MvPowerSeries ι R) - 1 := by
    rw [← neg_sub, one_sub_deformedNahmSolution, dvd_neg]
    exact (dvd_mul_left _ _).mul_right _
  refine X_dvd_iff.2 fun n hn ↦ ?_
  rw [PowerSeries.coeff_subst_eq_sum_range_degree (by simp)]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [X_dvd_iff.1 (dvd_pow hz hr) n hn, smul_zero]

/-- The coefficients of the pure powers of `t j` in the residue potential, for an arbitrary
matrix. -/
private theorem natCast_mul_coeff_single_nahmResiduePotential (A : Matrix ι ι ℤ) (j : ι) (c : ℕ) :
    (c : R) * coeff (Finsupp.single j c) (nahmResiduePotential R A) =
      coeff (Finsupp.single j c) ((PowerSeries.log R).subst
        ((deformedNahmSolution R A j : MvPowerSeries ι R) - 1)) := by
  classical
  have hdvd (i k : ι) : X i ∣ X k * pderiv k ((PowerSeries.log R).subst
      ((deformedNahmSolution R A i : MvPowerSeries ι R) - 1)) :=
    X_dvd_iff.2 fun n hn ↦ by
      rw [coeff_X_mul_pderiv, X_dvd_iff.1 (X_dvd_subst_log A i) n hn, mul_zero]
  rw [← X_mul_pderiv_nahmResiduePotential_add A j fun _ ↦ rfl, map_add, coeff_X_mul_pderiv,
    Finsupp.single_eq_same, left_eq_add, LinearMap.map_smul_of_tower, map_sum]
  simp only [map_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_)
  -- The term for `i = k` vanishes, and for `i ≠ k` it is divisible by a variable other than `t j`.
  rcases eq_or_ne i k with rfl | hik
  · rw [sub_self, mul_zero, map_zero]
  rcases eq_or_ne i j with rfl | hij
  · refine X_dvd_iff.1 (Dvd.dvd.mul_left ?_ _) _ (show Finsupp.single i c k = 0 by simp [hik.symm])
    exact ((X_dvd_subst_log A k).mul_right _).sub ((hdvd k i).mul_left _)
  · refine X_dvd_iff.1 (Dvd.dvd.mul_left ?_ _) _ (show Finsupp.single j c i = 0 by simp [hij])
    exact ((hdvd i j).mul_left _).sub ((X_dvd_subst_log A i).mul_right _)

/-- The coefficients of degree two of `log (z j)`. -/
private theorem coeff_single_add_single_subst_log [DecidableEq ι] (A : Matrix ι ι ℤ) (i j : ι) :
    coeff (Finsupp.single j 1 + Finsupp.single i 1) ((PowerSeries.log R).subst
        ((deformedNahmSolution R A j : MvPowerSeries ι R) - 1)) =
      ((nahmSign A j * nahmSign A i : ℤˣ) : ℤ) * (A j i : R) -
        if i = j then algebraMap ℚ R 2⁻¹ else 0 := by
  have hd : Finsupp.single j 1 + Finsupp.single i 1 ≠ 0 := fun h ↦ by
    simpa using DFunLike.congr_fun h j
  -- Only the square of the linear term `±X j` contributes to the quadratic term of the logarithm.
  have hsq : coeff (Finsupp.single j 1 + Finsupp.single i 1)
      (((deformedNahmSolution R A j : MvPowerSeries ι R) - 1) ^ 2) = if i = j then 1 else 0 := by
    set P : (MvPowerSeries ι R)ˣ := ∏ k, deformedNahmSolution R A k ^ A j k with hP
    have hs : ((nahmSign A j : ℤ) : MvPowerSeries ι R) ^ 2 = 1 := by
      rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
    have hz : ((deformedNahmSolution R A j : MvPowerSeries ι R) - 1) ^ 2 =
        X j * (X j * (P : MvPowerSeries ι R) ^ 2) := by
      rw [← neg_sub, neg_sq, one_sub_deformedNahmSolution]
      linear_combination (X j) ^ 2 * (P : MvPowerSeries ι R) ^ 2 * hs
    have hP1 : constantCoeff (P : MvPowerSeries ι R) = 1 :=
      constantCoeff_prod_deformedNahmSolution_zpow A _
    rw [hz, X_def, coeff_add_monomial_mul, one_mul]
    split_ifs with h
    · subst h
      rw [coeff_monomial_mul, ite_eq_left le_rfl, tsub_self, one_mul,
        coeff_zero_eq_constantCoeff_apply, map_pow, hP1, one_pow]
    · rw [← X_def]
      exact X_dvd_iff.1 (dvd_mul_right _ _) _ (by simp [Ne.symm h])
  rw [PowerSeries.coeff_subst_eq_sum_range_degree (by simp), map_add, Finsupp.degree_single,
    Finsupp.degree_single, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hsq,
    pow_zero, pow_one, map_sub, coeff_single_add_single_deformedNahmSolution, coeff_one,
    ite_eq_right hd]
  norm_num [PowerSeries.coeff_log]
  split_ifs <;> simp [← sub_eq_add_neg]

/-- The coefficient of `t j` in the residue potential is `-(-1) ^ A j j`. -/
theorem coeff_single_nahmResiduePotential (A : Matrix ι ι ℤ) (j : ι) :
    coeff (Finsupp.single j 1) (nahmResiduePotential R A) = -((nahmSign A j : ℤ) : R) := by
  classical
  have h := natCast_mul_coeff_single_nahmResiduePotential (R := R) A j 1
  rw [Nat.cast_one, one_mul] at h
  rw [h, PowerSeries.coeff_subst_eq_sum_range_degree (by simp), Finsupp.degree_single,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, map_sub,
    coeff_single_deformedNahmSolution, coeff_one, ite_eq_right (by simp), ite_eq_left rfl]
  simp

/-- The coefficient of `t j ^ 2` in the residue potential is `(A j j - 1 / 2) / 2`. -/
theorem coeff_single_two_nahmResiduePotential (A : Matrix ι ι ℤ) (j : ι) :
    coeff (Finsupp.single j 2) (nahmResiduePotential R A) =
      algebraMap ℚ R ((A j j - 2⁻¹) / 2) := by
  classical
  have h := natCast_mul_coeff_single_nahmResiduePotential (R := R) A j (1 + 1)
  rw [Finsupp.single_add, coeff_single_add_single_subst_log, ← Finsupp.single_add, ite_eq_left rfl,
    Int.units_mul_self, Units.val_one, Int.cast_one, one_mul] at h
  have h2 : algebraMap ℚ R 2⁻¹ * ((1 + 1 : ℕ) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]
    norm_num
  rw [div_eq_inv_mul, map_mul, map_sub, map_intCast, ← h, ← mul_assoc, h2, one_mul]

/-- For `i ≠ j` the coefficient of `t i * t j` in the residue potential of a symmetric matrix is
`A i j`, up to the signs of the coordinates `i` and `j`. -/
theorem coeff_single_add_single_nahmResiduePotential {A : Matrix ι ι ℤ} (hA : A.IsSymm) {i j : ι}
    (hij : i ≠ j) :
    coeff (Finsupp.single i 1 + Finsupp.single j 1) (nahmResiduePotential R A) =
      ((nahmSign A i * nahmSign A j : ℤˣ) : ℤ) * (A i j : R) := by
  classical
  have h := natCast_mul_coeff_nahmResiduePotential (R := R) hA i
    (Finsupp.single i 1 + Finsupp.single j 1)
  rw [coeff_single_add_single_subst_log, ite_eq_right hij.symm, sub_zero] at h
  simpa [hij] using h

/-- **The residue potential determines the matrix** among all symmetric integral matrices. -/
theorem nahmResiduePotential_injOn [Nontrivial R] :
    Set.InjOn (nahmResiduePotential R) {A : Matrix ι ι ℤ | A.IsSymm} := by
  have : CharZero R := algebraRat.charZero R
  intro A hA B hB h
  have hdiag (j : ι) : A j j = B j j := by
    have h' := congrArg (coeff (Finsupp.single j 2)) h
    rw [coeff_single_two_nahmResiduePotential, coeff_single_two_nahmResiduePotential] at h'
    have h'' := (algebraMap ℚ R).injective h'
    exact_mod_cast (by linarith : (A j j : ℚ) = B j j)
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · exact hdiag i
  have h' := congrArg (coeff (Finsupp.single i 1 + Finsupp.single j 1)) h
  rw [coeff_single_add_single_nahmResiduePotential hA hij,
    coeff_single_add_single_nahmResiduePotential hB hij, nahmSign_apply, nahmSign_apply,
    hdiag i, hdiag j, ← nahmSign_apply, ← nahmSign_apply] at h'
  exact_mod_cast ((nahmSign B i * nahmSign B j).isUnit.map (Int.castRingHom R)).mul_left_cancel h'

/-! ### The logarithmic Hessian -/

section Hessian

variable [DecidableEq ι]

/-- **The logarithmic Hessian without denominators.** For a symmetric matrix `A` the matrix `H` of
the second Euler derivatives `t i ∂/∂t i (t j ∂V_A/∂t j)` satisfies
`H * (A * diag (1 - z) + diag z) = -diag (1 - z)`. -/
theorem hessian_nahmResiduePotential_mul {A : Matrix ι ι ℤ} (hA : A.IsSymm) :
    (of fun i j ↦ X i * pderiv i (X j * pderiv j (nahmResiduePotential R A))) *
        (A.map ((↑) : ℤ → MvPowerSeries ι R) *
          diagonal (fun j ↦ 1 - (deformedNahmSolution R A j : MvPowerSeries ι R)) +
        diagonal fun j ↦ (deformedNahmSolution R A j : MvPowerSeries ι R)) =
      -diagonal fun j ↦ 1 - (deformedNahmSolution R A j : MvPowerSeries ι R) := by
  rw [Matrix.mul_add, ← Matrix.mul_assoc]
  ext1 k j
  have h := X_mul_pderiv_one_sub_deformedNahmSolution (R := R) A j k
  simp only [PowerSeries.smul_pderiv_logDeriv_ofMul _ (constantCoeff_deformedNahmSolution A _)]
    at h
  rw [map_sub, Derivation.map_one_eq_zero, zero_sub, ← PowerSeries.pderiv_subst_log_sub_one_mul
    (constantCoeff_deformedNahmSolution A j) k] at h
  simp only [hA.apply _ j] at h
  rw [Matrix.add_apply, mul_diagonal, mul_diagonal, Matrix.neg_apply, diagonal_apply,
    Matrix.mul_apply]
  simp only [of_apply, map_apply, X_mul_pderiv_nahmResiduePotential hA,
    mul_comm _ (A _ _ : MvPowerSeries ι R)]
  rcases eq_or_ne j k with rfl | hjk
  · simp only [ite_true] at h ⊢
    linear_combination -h
  · simp only [hjk, hjk.symm, ite_false] at h ⊢
    linear_combination -h

/-- **The logarithmic Hessian.** After a ring homomorphism `f` that makes the series `1 - z j`
invertible, for instance to the localization at the product of the variables, the matrix of the
second Euler derivatives of the residue potential is the inverse of `-A - diag (z / (1 - z))`. -/
theorem map_hessian_nahmResiduePotential_mul {A : Matrix ι ι ℤ} (hA : A.IsSymm) {B : Type*}
    [CommRing B] (f : MvPowerSeries ι R →+* B) {w : ι → Bˣ}
    (hw : ∀ j, (w j : B) = f (1 - (deformedNahmSolution R A j : MvPowerSeries ι R))) :
    (of fun i j ↦ X i * pderiv i (X j * pderiv j (nahmResiduePotential R A))).map f *
        (-A.map ((↑) : ℤ → B) -
          diagonal fun j ↦ f (deformedNahmSolution R A j : MvPowerSeries ι R) * ↑(w j)⁻¹) = 1 := by
  have h := congrArg f.mapMatrix (hessian_nahmResiduePotential_mul (R := R) hA)
  have hA' : (A.map ((↑) : ℤ → MvPowerSeries ι R)).map f = A.map ((↑) : ℤ → B) := by
    ext
    simp
  simp only [map_mul, map_add, map_neg, RingHom.mapMatrix_apply, diagonal_map (map_zero f), hA',
    ← hw] at h
  -- Multiply by the inverse of the invertible diagonal matrix `f (1 - z)`.
  have hD : diagonal (fun j ↦ (w j : B)) * diagonal (fun j ↦ ((w j)⁻¹ : Bˣ).val) = 1 := by
    simp [diagonal_mul_diagonal]
  have h' := congrArg (· * diagonal fun j ↦ ((w j)⁻¹ : Bˣ).val) h
  simp only [Matrix.neg_mul, hD, Matrix.mul_assoc, Matrix.add_mul, diagonal_mul_diagonal,
    Matrix.mul_one] at h'
  rw [← neg_neg (1 : Matrix ι ι B), ← h', ← Matrix.mul_neg, neg_add]
  simp [sub_eq_add_neg]

end Hessian

/-! ### Coefficient maps, permutations, block sums and duality -/

omit [Fintype κ] in
/-- The image of the residue potential under a ring homomorphism that commutes with the dilogarithm
and the logarithm. -/
private theorem ringHom_nahmResiduePotential (Φ : MvPowerSeries ι R →+* MvPowerSeries κ S)
    (hLi : ∀ w, constantCoeff w = 0 →
      Φ ((rationalPolylogSeries 2).subst w) = (rationalPolylogSeries 2).subst (Φ w))
    (hlog : ∀ w, constantCoeff w = 0 →
      Φ ((PowerSeries.log R).subst w) = (PowerSeries.log S).subst (Φ w)) (A : Matrix ι ι ℤ) :
    Φ (nahmResiduePotential R A) =
      -(∑ j, (rationalPolylogSeries 2).subst (1 - Φ (deformedNahmSolution R A j))) -
      (2⁻¹ : ℚ) • ∑ i, ∑ j, (A i j : MvPowerSeries κ S) *
        ((PowerSeries.log S).subst (Φ (deformedNahmSolution R A i) - 1) *
          (PowerSeries.log S).subst (Φ (deformedNahmSolution R A j) - 1)) := by
  rw [nahmResiduePotential_def, map_sub, map_neg, map_sum, map_rat_smul, map_sum]
  simp only [map_sum, map_mul, map_intCast]
  simp only [hLi _ (show constantCoeff (1 - (deformedNahmSolution R A _ : MvPowerSeries ι R)) = 0
    by simp), hlog _ (show constantCoeff ((deformedNahmSolution R A _ : MvPowerSeries ι R) - 1) = 0
    by simp), map_sub, map_one]

/-- The residue potential commutes with coefficient homomorphisms. -/
@[simp]
theorem map_nahmResiduePotential (φ : R →+* S) (A : Matrix ι ι ℤ) :
    map φ (nahmResiduePotential R A) = nahmResiduePotential S A := by
  rw [ringHom_nahmResiduePotential (map φ)
    (fun w hw ↦ map_subst_rationalPolylogSeries φ 2 (.of_constantCoeff_zero hw))
    (fun w hw ↦ by rw [PowerSeries.map_subst (.of_constantCoeff_zero hw), PowerSeries.map_log]),
    nahmResiduePotential_def]
  simp only [map_deformedNahmSolution]

omit [Fintype κ] in
/-- Renaming the variables of the residue potential renames them in the deformed Nahm solution. -/
private theorem rename_nahmResiduePotential (e : ι → κ) [Filter.TendstoCofinite e]
    (A : Matrix ι ι ℤ) :
    rename e (nahmResiduePotential R A) =
      -(∑ j, (rationalPolylogSeries 2).subst
        (1 - rename e (deformedNahmSolution R A j : MvPowerSeries ι R))) -
      (2⁻¹ : ℚ) • ∑ i, ∑ j, (A i j : MvPowerSeries κ R) * ((PowerSeries.log R).subst
          (rename e (deformedNahmSolution R A i : MvPowerSeries ι R) - 1) *
        (PowerSeries.log R).subst
          (rename e (deformedNahmSolution R A j : MvPowerSeries ι R) - 1)) :=
  ringHom_nahmResiduePotential (rename (R := R) e).toRingHom
    (fun w hw ↦ by
      simpa only [rename_eq_subst, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
        subst_powerSeriesSubst (HasSubst.X_comp e) (.of_constantCoeff_zero hw) _)
    (fun w hw ↦ by
      simpa only [rename_eq_subst, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
        subst_powerSeriesSubst (HasSubst.X_comp e) (.of_constantCoeff_zero hw) _) A

/-- Permuting the coordinates of `A` renames the variables of the residue potential. -/
theorem nahmResiduePotential_submatrix (A : Matrix ι ι ℤ) (e : ι ≃ κ) :
    nahmResiduePotential R (A.submatrix e.symm e.symm) =
      rename e (nahmResiduePotential R A) := by
  rw [rename_nahmResiduePotential, nahmResiduePotential_def]
  simp only [deformedNahmSolution_submatrix, submatrix_apply]
  simp only [← e.symm.sum_comp fun _ ↦ _]

/-- The residue potential of a block diagonal sum is the sum of the two residue potentials, in
disjoint sets of variables. -/
@[simp]
theorem nahmResiduePotential_fromBlocks (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    nahmResiduePotential R (fromBlocks A 0 0 B) =
      rename Function.Embedding.inl (nahmResiduePotential R A) +
        rename Function.Embedding.inr (nahmResiduePotential R B) := by
  rw [rename_nahmResiduePotential, rename_nahmResiduePotential, nahmResiduePotential_def]
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, deformedNahmSolution_fromBlocks_inl, deformedNahmSolution_fromBlocks_inr,
    Matrix.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, smul_add]
  ring

/-- For `A = 0` the residue potential is `-∑ j, Li₂ (t j)`. -/
@[simp]
theorem nahmResiduePotential_zero :
    nahmResiduePotential R (0 : Matrix ι ι ℤ) = -∑ j, (rationalPolylogSeries 2).subst (X j) := by
  simp [nahmResiduePotential_def]

/-- The inversion identity `Li₂ (1 - z⁻¹) + Li₂ (1 - z) = -log(z) ^ 2 / 2` for the coordinates of
the deformed Nahm solution. -/
private theorem subst_polylog_two_one_sub_inv (A : Matrix ι ι ℤ) (j : ι) :
    (rationalPolylogSeries 2).subst
        (1 - ((deformedNahmSolution R A j)⁻¹ : (MvPowerSeries ι R)ˣ).val) =
      -(rationalPolylogSeries 2).subst (1 - (deformedNahmSolution R A j : MvPowerSeries ι R)) -
        (2⁻¹ : ℚ) • ((PowerSeries.log R).subst
          ((deformedNahmSolution R A j : MvPowerSeries ι R) - 1)) ^ 2 := by
  have : HasUniqueDiv R := .of_module_rat R
  set z := deformedNahmSolution R A j with hz
  have hz1 : constantCoeff (z : MvPowerSeries ι R) = 1 := constantCoeff_deformedNahmSolution A j
  have hz1' : constantCoeff (z⁻¹ : (MvPowerSeries ι R)ˣ).val = 1 :=
    constantCoeff_inv_deformedNahmSolution A j
  refine pderiv.ext (fun i ↦ ?_) ?_
  · -- Compare the derivatives after multiplication by `1 - z`, which is not a zero divisor.
    have hreg := one_sub_deformedNahmSolution_mem_nonZeroDivisors (R := R) A j
    rw [← hz] at hreg
    rw [← mul_cancel_left_mem_nonZeroDivisors hreg]
    have h := mul_pderiv_subst_rationalPolylogSeries 2 (w := 1 - (z : MvPowerSeries ι R))
      (.of_constantCoeff_zero (by simp [hz1])) i
    have h' := mul_pderiv_subst_rationalPolylogSeries 2 (w := 1 - (z⁻¹ : (MvPowerSeries ι R)ˣ).val)
      (.of_constantCoeff_zero (by simp [hz1'])) i
    rw [show (2 : ℤ) - 1 = 1 by norm_num, subst_one_sub_rationalPolylogSeries_one hz1, map_sub,
      Derivation.map_one_eq_zero, ← PowerSeries.pderiv_subst_log_sub_one_mul hz1 i] at h
    rw [show (2 : ℤ) - 1 = 1 by norm_num, subst_one_sub_rationalPolylogSeries_one hz1', map_sub,
      Derivation.map_one_eq_zero, ← PowerSeries.pderiv_subst_log_sub_one_mul hz1' i,
      PowerSeries.subst_log_val_inv_sub_one hz1, map_neg] at h'
    have hsq : pderiv i ((2⁻¹ : ℚ) •
        ((PowerSeries.log R).subst ((z : MvPowerSeries ι R) - 1)) ^ 2) =
        (PowerSeries.log R).subst ((z : MvPowerSeries ι R) - 1) *
          pderiv i ((PowerSeries.log R).subst ((z : MvPowerSeries ι R) - 1)) := by
      rw [Derivation.map_smul_of_tower, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul ℚ,
        smul_smul]
      simp
    rw [map_sub, map_neg, hsq]
    linear_combination -(z : MvPowerSeries ι R) * h' + h -
      (pderiv i ((rationalPolylogSeries 2).subst (1 - (z⁻¹ : (MvPowerSeries ι R)ˣ).val)) +
        (PowerSeries.log R).subst ((z : MvPowerSeries ι R) - 1) *
          pderiv i ((PowerSeries.log R).subst ((z : MvPowerSeries ι R) - 1))) * z.mul_inv
  · rw [map_sub, map_neg, constantCoeff_smul, map_pow,
      PowerSeries.constantCoeff_subst_eq_zero (by simp [hz1']) _
        (constantCoeff_rationalPolylogSeries 2),
      PowerSeries.constantCoeff_subst_eq_zero (by simp [hz1]) _
        (constantCoeff_rationalPolylogSeries 2),
      PowerSeries.constantCoeff_subst_eq_zero (by simp [hz1]) _ PowerSeries.constantCoeff_log]
    simp

/-- **Duality.** The residue potential of `1 - A` is the negative of that of `A`. -/
@[simp]
theorem nahmResiduePotential_one_sub [DecidableEq ι] (A : Matrix ι ι ℤ) :
    nahmResiduePotential R (1 - A) = -nahmResiduePotential R A := by
  rw [nahmResiduePotential_def, nahmResiduePotential_def]
  simp only [deformedNahmSolution_one_sub, subst_polylog_two_one_sub_inv,
    PowerSeries.subst_log_val_inv_sub_one (constantCoeff_deformedNahmSolution A _), neg_mul_neg,
    Matrix.sub_apply, Matrix.one_apply, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_sub, Finset.smul_sum, pow_two]
  ring

/-- For `A = 1` the residue potential is `∑ j, Li₂ (t j)`. -/
@[simp]
theorem nahmResiduePotential_one [DecidableEq ι] :
    nahmResiduePotential R (1 : Matrix ι ι ℤ) = ∑ j, (rationalPolylogSeries 2).subst (X j) := by
  rw [← sub_zero (1 : Matrix ι ι ℤ), nahmResiduePotential_one_sub,
    nahmResiduePotential_zero, neg_neg]

end TauCeti
