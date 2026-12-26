/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.NumberTheory.NahmSeries.FormalSeries.ShiftRatio
public import TauCeti.NumberTheory.NahmSeries.ResiduePotential
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.RingTheory.LaurentSeries.SimplePole
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Expand
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable

/-!
# The poles of the logarithm of the formal Nahm series at roots of unity

Let `F_A(t, q)` be the formal Nahm series of a symmetric integral matrix `A`. Its coefficients are
rational functions of `q` with poles at roots of unity, of an order that grows with the degree in
`t`. The logarithm `log F_A` is much less singular: at every root of unity its coefficients have at
most simple poles. Let `ζ` be a root of the cyclotomic polynomial `Φ_m` with `m > 0`, in a
commutative `ℚ`-algebra `R`, for instance a primitive `m`-th root of unity in a field of
characteristic zero. Then

`log F_A(t, ζ + x) = ζ V_A(t ^ m) / (m ^ 2 x) + O(1)`,

where `V_A` is the residue potential `TauCeti.nahmResiduePotential` and `t ^ m` replaces every
variable by its `m`-th power. So one power series describes the poles at all roots of unity, and it
is itself the coefficient of `(q - 1)⁻¹` in `log F_A`.

Here `F_A(t, ζ + x)` is the formal Nahm series at the unit `q = ζ + x` of the ring `R⸨X⸩` of
Laurent series in `x`. It is defined there because every `(ζ + x) ^ n - 1` with `n > 0` is a unit.

The proof takes logarithms in `R_j F_A = σ_j F_A`. The coefficients of the shift ratio `R_j` have no
poles, and neither do those of `log R_j = σ_j log F_A - log F_A`. So the coefficient of `t ^ n` in
`log F_A` becomes regular after multiplication by `(ζ + x) ^ n_j - 1`, which has at most a simple
zero at `x = 0`. The residue is determined by `log R_j(t, ζ)`, and the orbit product of `R_j(t, ζ)`
over `m` shifts is the deformed Nahm solution `z_j(t ^ m)`.

## Main results

* `TauCeti.exists_logOf_formalNahmSeries_eq`: the expansion above.
* `TauCeti.coeff_coeff_logOf_formalNahmSeries_eq_zero_of_lt`,
  `TauCeti.coeff_neg_one_coeff_logOf_formalNahmSeries`: the same statement for coefficients.
* `TauCeti.coeff_nahmResiduePotential_eq_coeff_neg_one`: the residue potential is the coefficient of
  `(q - 1)⁻¹` in `log F_A`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, Lemma 2.6, (79). The proof here uses the shift ratios of the proof of Theorem 6,
  (83)–(89).
-/

public section

open Matrix MvPowerSeries
open scoped LaurentSeries

namespace TauCeti

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]

/-- The logarithm of `R_{e_j}(t, ζ)` in terms of the residue potential, at the exponents `n` for
which `m` divides `n j`. -/
private theorem coeff_logOf_nahmShiftRatio_eq [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    {m : ℕ} (hm : m ≠ 0) {ζ : Rˣ} (hζ : (Polynomial.cyclotomic m R).IsRoot (ζ : R)) {j : ι}
    {n : ι →₀ ℕ} (hn : m ∣ n j) :
    coeff n (logOf (hA.nahmShiftRatio ζ (Pi.single j 1))) =
      ((m : ℚ) ^ 2)⁻¹ • (n j * coeff n (expand m hm (nahmResiduePotential R A))) := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  -- `log (z j)` is the Euler derivative of the residue potential.
  have h := congrArg (coeff n) (X_mul_pderiv_expand m hm j (nahmResiduePotential R A))
  rw [coeff_X_mul_pderiv, X_mul_pderiv_nahmResiduePotential hA, ← map_natCast C, coeff_C_mul] at h
  rw [hA.coeff_logOf_nahmShiftRatio_of_dvd hζ hm
      (by rwa [single_one_dotProduct, Int.natCast_dvd_natCast]),
    Matrix.IsSymm.nahmShiftRatio_one_left_single R hA, h, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  field_simp

/-- The coefficients of `log F_A(t, ζ + x)` are `ζ [t ^ n] V_A(t ^ m) / (m ^ 2 x)` plus a power
series in `x`. -/
private theorem exists_coeff_logOf_formalNahmSeries_eq {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    {m : ℕ} (hm : m ≠ 0) {ζ : R} (hζ : (Polynomial.cyclotomic m R).IsRoot ζ) {q : R⸨X⸩ˣ}
    (hq : (q : R⸨X⸩) = HahnSeries.ofPowerSeries ℤ R (PowerSeries.C ζ + PowerSeries.X))
    (n : ι →₀ ℕ) : ∃ g : PowerSeries R,
      coeff n (logOf (formalNahmSeries A q)) =
        HahnSeries.single (-1)
            (((m : ℚ) ^ 2)⁻¹ • ζ * coeff n (expand m hm (nahmResiduePotential R A))) +
          HahnSeries.ofPowerSeries ℤ R g := by
  classical
  have hζm := Polynomial.pow_eq_one_of_isRoot_cyclotomic hζ
  have hpow {a : ℕ} (h : m ∣ a) : ζ ^ a = 1 :=
    orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one hζm).trans h)
  -- For `m ∤ a` the constant term of the power series `(ζ + x) ^ a - 1` is a unit.
  have hunit {a : ℕ} (h : ¬m ∣ a) :
      IsUnit ((PowerSeries.C ζ + PowerSeries.X : PowerSeries R) ^ a - 1) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by
      simpa using Polynomial.isUnit_pow_sub_one_of_isRoot_cyclotomic
        (isUnit_natCast_of_ne_zero ℚ hm) hζ h)
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨0, ?_⟩
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_expand,
      constantCoeff_logOf (constantCoeff_formalNahmSeries A q)]
    simp
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hn
  -- The unit `ζ + x` of the power series ring specializes to `q` and to `ζ`.
  have hζu : IsUnit ζ := .of_pow_eq_one hζm hm
  let p : (PowerSeries R)ˣ := (PowerSeries.isUnit_iff_constantCoeff.2
    (by simpa using hζu) : IsUnit (PowerSeries.C ζ + PowerSeries.X)).unit
  have hpq : Units.map (HahnSeries.ofPowerSeries ℤ R : PowerSeries R →* R⸨X⸩) p = q :=
    Units.ext (by simp [p, hq])
  have hpζ : Units.map ((PowerSeries.constantCoeff : PowerSeries R →+* R) : PowerSeries R →* R) p =
      hζu.unit := Units.ext (by simp [p])
  have hq1 (k : ℕ) : IsUnit (1 - (q : R⸨X⸩) ^ (k + 1)) := by
    rw [← neg_sub, IsUnit.neg_iff, hq, ← map_pow, ← map_one (HahnSeries.ofPowerSeries ℤ R),
      ← map_sub]
    by_cases h : m ∣ k + 1
    · exact LaurentSeries.isUnit_ofPowerSeries_C_add_X_pow_sub_one
        (isUnit_natCast_of_ne_zero ℚ k.succ_ne_zero) (hpow h)
    · exact (hunit h).map _
  -- The coefficient of `log R_{e_j}` at `q = ζ + x` is a power series in `x`.
  have h : HahnSeries.ofPowerSeries ℤ R ((PowerSeries.C ζ + PowerSeries.X) ^ n j - 1) *
      coeff n (logOf (formalNahmSeries A q)) =
        HahnSeries.ofPowerSeries ℤ R
          (coeff n (logOf (hA.nahmShiftRatio p (Pi.single j 1)))) := by
    have hF := congrArg (coeff n) (hA.logOf_nahmShiftRatio hq1 (Pi.single j 1))
    rw [map_sub, coeff_torusScale_single, ← sub_one_mul] at hF
    rw [← coeff_map, map_logOf _ (hA.constantCoeff_nahmShiftRatio p _), hA.map_nahmShiftRatio, hpq,
      hF, map_sub, map_pow, ← hq, map_one]
  by_cases hdvd : m ∣ n j
  · refine LaurentSeries.exists_eq_single_add_of_C_add_X_pow_sub_one_mul_eq
      (isUnit_natCast_of_ne_zero ℚ hj) (hpow hdvd) h ?_
    -- Its constant coefficient is the coefficient of `log R_{e_j}` at `q = ζ`.
    rw [← coeff_map, map_logOf _ (hA.constantCoeff_nahmShiftRatio p _), hA.map_nahmShiftRatio, hpζ,
      coeff_logOf_nahmShiftRatio_eq hA hm hζ hdvd]
    simp only [smul_mul_assoc, mul_smul_comm, mul_left_comm]
  · refine LaurentSeries.exists_eq_single_add_of_X_mul_mul_eq (hunit hdvd)
      (c := PowerSeries.X * coeff n (logOf (hA.nahmShiftRatio p (Pi.single j 1))))
      (by rw [map_mul, map_mul, mul_assoc, h]) ?_
    simp [coeff_expand_of_not_dvd m hm _ hdvd]

/-- **The poles of `log F_A` at roots of unity.** For a symmetric integral matrix `A` and a root `ζ`
of the cyclotomic polynomial `Φ_m` with `m > 0`, for instance a primitive `m`-th root of unity in a
field of characteristic zero, `log F_A(t, ζ + x) = ζ V_A(t ^ m) / (m ^ 2 x) + g(t, x)` with a power
series `g` in `t` and `x`. Here `V_A` is the residue potential. -/
theorem exists_logOf_formalNahmSeries_eq {A : Matrix ι ι ℤ} (hA : A.IsSymm) {m : ℕ}
    (hm : m ≠ 0) {ζ : R} (hζ : (Polynomial.cyclotomic m R).IsRoot ζ) {q : R⸨X⸩ˣ}
    (hq : (q : R⸨X⸩) = HahnSeries.ofPowerSeries ℤ R (PowerSeries.C ζ + PowerSeries.X)) :
    ∃ g : MvPowerSeries ι (PowerSeries R),
      logOf (formalNahmSeries A q) =
        C (HahnSeries.single (-1) (((m : ℚ) ^ 2)⁻¹ • ζ)) *
            MvPowerSeries.map HahnSeries.C (expand m hm (nahmResiduePotential R A)) +
          MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ R) g := by
  have h : logOf (formalNahmSeries A q) -
      C (HahnSeries.single (-1) (((m : ℚ) ^ 2)⁻¹ • ζ)) *
        MvPowerSeries.map HahnSeries.C (expand m hm (nahmResiduePotential R A)) ∈
      (MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ R)).range := by
    refine mem_range_map_iff.2 fun n ↦ ?_
    obtain ⟨g, hg⟩ := exists_coeff_logOf_formalNahmSeries_eq hA hm hζ hq n
    refine ⟨g, ?_⟩
    rw [map_sub, coeff_C_mul, coeff_map, hg, HahnSeries.C_apply, HahnSeries.single_mul_single,
      add_zero, add_sub_cancel_left]
  obtain ⟨g, hg⟩ := h
  exact ⟨g, by rw [hg, add_sub_cancel]⟩

/-- The coefficients of `log F_A(t, q)` have at most a simple pole at a root `q = ζ` of a cyclotomic
polynomial. -/
theorem coeff_coeff_logOf_formalNahmSeries_eq_zero_of_lt {A : Matrix ι ι ℤ} (hA : A.IsSymm) {m : ℕ}
    (hm : m ≠ 0) {ζ : R} (hζ : (Polynomial.cyclotomic m R).IsRoot ζ) {q : R⸨X⸩ˣ}
    (hq : (q : R⸨X⸩) = HahnSeries.ofPowerSeries ℤ R (PowerSeries.C ζ + PowerSeries.X))
    (n : ι →₀ ℕ) {k : ℤ} (hk : k < -1) :
    (coeff n (logOf (formalNahmSeries A q))).coeff k = 0 :=
  (LaurentSeries.exists_eq_single_add_ofPowerSeries_iff.1
    (exists_coeff_logOf_formalNahmSeries_eq hA hm hζ hq n)).1 k hk

/-- **The residues of `log F_A` at roots of unity.** The coefficient of `x⁻¹` in `log F_A(t, ζ + x)`
is `ζ V_A(t ^ m) / m ^ 2`, for a root `ζ` of the cyclotomic polynomial `Φ_m` with `m > 0`. -/
theorem coeff_neg_one_coeff_logOf_formalNahmSeries {A : Matrix ι ι ℤ} (hA : A.IsSymm) {m : ℕ}
    (hm : m ≠ 0) {ζ : R} (hζ : (Polynomial.cyclotomic m R).IsRoot ζ) {q : R⸨X⸩ˣ}
    (hq : (q : R⸨X⸩) = HahnSeries.ofPowerSeries ℤ R (PowerSeries.C ζ + PowerSeries.X))
    (n : ι →₀ ℕ) :
    (coeff n (logOf (formalNahmSeries A q))).coeff (-1) =
      ((m : ℚ) ^ 2)⁻¹ • ζ * coeff n (expand m hm (nahmResiduePotential R A)) :=
  (LaurentSeries.exists_eq_single_add_ofPowerSeries_iff.1
    (exists_coeff_logOf_formalNahmSeries_eq hA hm hζ hq n)).2

/-- **The residue potential as a residue.** The coefficients of `V_A` are the residues at `q = 1` of
the coefficients of `log F_A(t, q)`. -/
theorem coeff_nahmResiduePotential_eq_coeff_neg_one {A : Matrix ι ι ℤ} (hA : A.IsSymm) {q : R⸨X⸩ˣ}
    (hq : (q : R⸨X⸩) = HahnSeries.ofPowerSeries ℤ R (1 + PowerSeries.X)) (n : ι →₀ ℕ) :
    coeff n (nahmResiduePotential R A) =
      (coeff n (logOf (formalNahmSeries A q))).coeff (-1) := by
  rw [coeff_neg_one_coeff_logOf_formalNahmSeries hA one_ne_zero (ζ := 1) (by simp)
    (by rw [hq, map_one])]
  simp

end TauCeti
