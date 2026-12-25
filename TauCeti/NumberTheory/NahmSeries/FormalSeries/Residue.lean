/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.NumberTheory.NahmSeries.FormalSeries.ShiftRatio
public import TauCeti.NumberTheory.NahmSeries.ResiduePotential
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The poles of the logarithm of the formal Nahm series at roots of unity

Let `F_A(t, q)` be the formal Nahm series of a symmetric integral matrix `A`. Its coefficients are
rational functions of `q` with poles at roots of unity, of an order that grows with the degree in
`t`. The logarithm `log F_A` is much less singular: at every root of unity its coefficients have at
most simple poles. For a primitive `m`-th root of unity `ζ`, in a field `K` of characteristic zero,

`log F_A(t, ζ + x) = ζ V_A(t ^ m) / (m ^ 2 x) + O(1)`,

where `V_A` is the residue potential `TauCeti.nahmResiduePotential` and `t ^ m` replaces every
variable by its `m`-th power. So one power series describes the poles at all roots of unity, and it
is itself the coefficient of `(q - 1)⁻¹` in `log F_A`.

Here `F_A(t, ζ + x)` is the formal Nahm series at the unit `q = ζ + x` of the field `K⸨X⸩` of
Laurent series in `x`. It is defined there because `ζ + x` is not a root of unity.

The proof compares logarithmic derivatives. The shift ratio `R_j = σ_j F_A / F_A` is a power series
in `t` whose coefficients have no poles. So the coefficient of `t ^ n` in `log F_A` becomes regular
after multiplication by `ζ + x` to the power `n j`, minus `1`, which has at most a simple zero at
`x = 0`. The residue is determined by `R_j(t, ζ)`, whose orbit product over `m` shifts is the
deformed Nahm solution `z_j(t ^ m)`.

## Main results

* `TauCeti.exists_subst_log_formalNahmSeries_eq`: the expansion above.
* `TauCeti.coeff_coeff_subst_log_formalNahmSeries_of_lt`,
  `TauCeti.coeff_neg_one_coeff_subst_log_formalNahmSeries`: the same statement for coefficients.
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

variable {ι K : Type*} [Fintype ι] [Field K] [Algebra ℚ K]

omit [Algebra ℚ K] in
/-- For `ζ ≠ 0` the power series `ζ + x` is a unit. -/
private theorem isUnit_C_add_X {ζ : K} (hζ : ζ ≠ 0) :
    IsUnit (PowerSeries.C ζ + PowerSeries.X : PowerSeries K) :=
  PowerSeries.isUnit_iff_constantCoeff.2 (by simp [hζ])

/-- The power series `ζ + x` is not a root of unity. -/
private theorem C_add_X_pow_ne_one {ζ : K} (hζ : ζ ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    (PowerSeries.C ζ + PowerSeries.X : PowerSeries K) ^ n ≠ 1 := by
  have : CharZero K := algebraRat.charZero K
  intro h
  have h' := congrArg (fun f ↦ PowerSeries.constantCoeff (PowerSeries.derivative f)) h
  simp [Derivation.leibniz_pow, hn, hζ] at h'

/-- The logarithmic derivatives of the shift ratios commute with coefficient homomorphisms. -/
private theorem coeff_logDeriv_nahmShiftRatioUnit_map {ι R S : Type*} [Finite ι] [CommRing R]
    [CommRing S] {A : Matrix ι ι ℤ} (hA : A.IsSymm) (φ : R →+* S) (q : Rˣ) (a : ι → ℤ) (j : ι)
    (n : ι →₀ ℕ) :
    coeff n (((X j : MvPowerSeries ι S) • pderiv j).logDeriv
        (.ofMul (hA.nahmShiftRatioUnit (Units.map (φ : R →* S) q) a))) =
      φ (coeff n (((X j : MvPowerSeries ι R) • pderiv j).logDeriv
        (.ofMul (hA.nahmShiftRatioUnit q a)))) := by
  have h : Units.map (map (σ := ι) φ : MvPowerSeries ι R →* MvPowerSeries ι S)
      (hA.nahmShiftRatioUnit q a) = hA.nahmShiftRatioUnit (Units.map (φ : R →* S) q) a :=
    Units.ext (by simp)
  rw [← h, ← coeff_map]
  generalize hA.nahmShiftRatioUnit q a = u
  simp [Derivation.logDeriv_apply, _root_.smul_apply, ← map_inv]

/-- The `q`-shifts multiply the coefficients of a logarithmic derivative by powers of `q`. -/
private theorem coeff_logDeriv_torusScale {ι R : Type*} [Fintype ι] [CommRing R] (q : Rˣ)
    (a : ι → ℤ) (j : ι) (u : (MvPowerSeries ι R)ˣ) (n : ι →₀ ℕ) :
    coeff n (((X j : MvPowerSeries ι R) • pderiv j).logDeriv
        (.ofMul (Units.map (torusScale q a : MvPowerSeries ι R →* MvPowerSeries ι R) u))) =
      ((q ^ (a ⬝ᵥ fun i ↦ (n i : ℤ)) : Rˣ) : R) *
        coeff n (((X j : MvPowerSeries ι R) • pderiv j).logDeriv (.ofMul u)) := by
  rw [← coeff_torusScale_eq_zpow_dotProduct]
  simp [Derivation.logDeriv_apply, _root_.smul_apply, ← map_inv, X_mul_pderiv_torusScale]

/-- The logarithmic derivative of `R_{e_j}(t, ζ)` in the variable `t j`, in terms of the residue
potential, at the exponents `n` for which `m` divides `n j`. -/
private theorem natCast_sq_mul_coeff_logDeriv [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    {m : ℕ} (hm : m ≠ 0) {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) m) {j : ι} {n : ι →₀ ℕ}
    (hn : m ∣ n j) :
    (m : K) ^ 2 * coeff n (((X j : MvPowerSeries ι K) • pderiv j).logDeriv
        (.ofMul (hA.nahmShiftRatioUnit ζ (Pi.single j 1)))) =
      (n j : K) ^ 2 * coeff n (expand m hm (nahmResiduePotential K A)) := by
  set D : Derivation K (MvPowerSeries ι K) (MvPowerSeries ι K) :=
    (X j : MvPowerSeries ι K) • pderiv j
  have hD (f : MvPowerSeries ι K) : D f = X j * pderiv j f := by
    simp [D, _root_.smul_apply]
  have hroot : (Polynomial.cyclotomic m K).IsRoot (ζ : K) :=
    hζ.isRoot_cyclotomic (Nat.pos_of_ne_zero hm)
  have hexp (f : MvPowerSeries ι K) :
      D (expand m hm f) = (m : MvPowerSeries ι K) * expand m hm (D f) :=
    X_mul_pderiv_expand m hm j f
  -- The orbit product is a product of shifts, whose logarithmic derivatives agree at `t ^ n`.
  have hprod : coeff n (D.logDeriv (.ofMul (hA.nahmShiftRatioUnit ζ (m • Pi.single j 1)))) =
      m * coeff n (D.logDeriv (.ofMul (hA.nahmShiftRatioUnit ζ (Pi.single j 1)))) := by
    have h : hA.nahmShiftRatioUnit ζ (m • Pi.single j 1) = ∏ s ∈ Finset.range m,
        Units.map (torusScale (σ := ι) ζ (s • Pi.single j 1) : MvPowerSeries ι K →* _)
          (hA.nahmShiftRatioUnit ζ (Pi.single j 1)) :=
      Units.ext (by simpa [Units.coe_prod] using hA.nahmShiftRatio_nsmul ζ (Pi.single j 1) m)
    have hpow (s : ℕ) : ζ ^ ((s • Pi.single j 1 : ι → ℤ) ⬝ᵥ fun i ↦ (n i : ℤ)) = 1 := by
      obtain ⟨k, hk⟩ := hn
      have hζm : ζ ^ m = 1 := Units.ext (by simpa using hζ.pow_eq_one)
      rw [smul_dotProduct, single_one_dotProduct, hk, nsmul_eq_mul, ← Nat.cast_mul, zpow_natCast,
        mul_left_comm, pow_mul, hζm, one_pow]
    rw [h, ofMul_prod, map_sum, map_sum, Finset.sum_congr rfl fun s _ ↦ by
      rw [coeff_logDeriv_torusScale, hpow s, Units.val_one, one_mul],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- The orbit product is `z j (t ^ m)`, and `log (z j)` is the Euler derivative of the potential.
  have horbit : D.logDeriv (.ofMul (hA.nahmShiftRatioUnit ζ (m • Pi.single j 1))) =
      D (expand m hm (D (nahmResiduePotential K A))) := by
    have h : hA.nahmShiftRatioUnit ζ (m • Pi.single j 1) =
        Units.map ((expand (σ := ι) (R := K) m hm).toRingHom : MvPowerSeries ι K →* _)
          (deformedNahmSolution K A j) :=
      Units.ext (by
        simpa using hA.nahmShiftRatio_nsmul_single_eq_expand_deformedNahmSolution hroot hm j)
    rw [hexp, hD (nahmResiduePotential K A), X_mul_pderiv_nahmResiduePotential hA, hD,
      ← PowerSeries.smul_pderiv_logDeriv_ofMul _ (constantCoeff_deformedNahmSolution A j), h]
    simp only [Derivation.logDeriv_apply, ← map_inv, Units.coe_map, MonoidHom.coe_ofClass,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, smul_eq_mul, map_mul, hexp]
    ring
  have hcoeff (f : MvPowerSeries ι K) : coeff n (D f) = n j * coeff n f := coeff_X_mul_pderiv j f n
  have h := hcoeff (expand m hm (D (nahmResiduePotential K A)))
  rw [← horbit, hprod] at h
  have h' := hcoeff (expand m hm (nahmResiduePotential K A))
  rw [hexp, ← map_natCast C, coeff_C_mul] at h'
  linear_combination (m : K) * h + (n j : K) * h'

/-- The first order `q`-difference equation `σ_j F_A = R_{e_j} F_A` for the logarithmic derivatives
in the variable `t j`, as an equation for the coefficients of `log F_A`. -/
private theorem coeff_logDeriv_eq {A : Matrix ι ι ℤ} [DecidableEq ι] (hA : A.IsSymm) {q : K⸨X⸩ˣ}
    (hq : ∀ n, IsUnit (1 - (q : K⸨X⸩) ^ (n + 1))) (j : ι) (n : ι →₀ ℕ) :
    ((q : K⸨X⸩) ^ n j - 1) * (n j * coeff n ((PowerSeries.log K⸨X⸩).subst
        (formalNahmSeries A q - 1))) =
      coeff n (((X j : MvPowerSeries ι K⸨X⸩) • pderiv j).logDeriv
        (.ofMul (hA.nahmShiftRatioUnit q (Pi.single j 1)))) := by
  set D : Derivation K⸨X⸩ (MvPowerSeries ι K⸨X⸩) (MvPowerSeries ι K⸨X⸩) :=
    (X j : MvPowerSeries ι K⸨X⸩) • pderiv j
  obtain ⟨F, hF⟩ : IsUnit (formalNahmSeries A q) := isUnit_iff_constantCoeff.2 (by simp)
  let σ := torusScale (σ := ι) q (Pi.single j 1)
  have hσ : Units.map (σ : MvPowerSeries ι K⸨X⸩ →* MvPowerSeries ι K⸨X⸩) F =
      hA.nahmShiftRatioUnit q (Pi.single j 1) * F :=
    Units.ext (by simp [σ, hF, hA.nahmShiftRatio_mul_formalNahmSeries hq])
  have hn := coeff_logDeriv_torusScale q (Pi.single j 1) j F n
  have hlog : coeff n (D.logDeriv (.ofMul F)) = n j * coeff n ((PowerSeries.log K⸨X⸩).subst
      (formalNahmSeries A q - 1)) := by
    rw [PowerSeries.smul_pderiv_logDeriv_ofMul _ (by simp [hF]), coeff_X_mul_pderiv, hF]
  rw [hσ, ofMul_mul, map_add, map_add, hlog, single_one_dotProduct, zpow_natCast,
    Units.val_pow_eq_pow_val] at hn
  linear_combination -hn

omit [Algebra ℚ K] in
/-- A Laurent series `f` for which `x v f` is a power series `c`, where `v` is a power series with
nonzero constant term, has at most a simple pole, with residue `c(0) / v(0)`. -/
private theorem exists_eq_single_add_of_single_mul_eq {f : K⸨X⸩} {v c : PowerSeries K}
    (hv : PowerSeries.constantCoeff v ≠ 0)
    (h : HahnSeries.single 1 1 * HahnSeries.ofPowerSeries ℤ K v * f =
      HahnSeries.ofPowerSeries ℤ K c) :
    ∃ g : PowerSeries K, f = HahnSeries.single (-1)
        (PowerSeries.constantCoeff c / PowerSeries.constantCoeff v) +
      HahnSeries.ofPowerSeries ℤ K g := by
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.2 (show PowerSeries.constantCoeff
    (v⁻¹ * c - PowerSeries.C (PowerSeries.constantCoeff (v⁻¹ * c))) = 0 by simp)
  refine ⟨g, ?_⟩
  have hinv : HahnSeries.ofPowerSeries ℤ K v⁻¹ * HahnSeries.ofPowerSeries ℤ K v = 1 := by
    rw [← map_mul, PowerSeries.inv_mul_cancel _ hv, map_one]
  have hs : (HahnSeries.single (-1) 1 : K⸨X⸩) * HahnSeries.single 1 1 = 1 := by
    simp [HahnSeries.single_mul_single]
  have hg' := congrArg (HahnSeries.ofPowerSeries ℤ K) (sub_eq_iff_eq_add.1 hg)
  rw [map_mul, ← h, map_add, map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply] at hg'
  have hres : (HahnSeries.single (-1) 1 : K⸨X⸩) *
      HahnSeries.single 0 (PowerSeries.constantCoeff (v⁻¹ * c)) =
        HahnSeries.single (-1) (PowerSeries.constantCoeff c / PowerSeries.constantCoeff v) := by
    rw [HahnSeries.single_mul_single, add_zero, one_mul, map_mul, PowerSeries.constantCoeff_inv,
      div_eq_inv_mul]
  rw [← hres]
  linear_combination HahnSeries.single (-1) 1 * hg' - (HahnSeries.single (-1) 1 *
    HahnSeries.single 1 1 * f) * hinv - (f - HahnSeries.ofPowerSeries ℤ K g) * hs

/-- Division of a power series by `a ((ζ + x) ^ a - 1)`, for a primitive `m`-th root of unity `ζ`
and `a ≠ 0`. There is a pole only if `m` divides `a`. It is simple, and the residue is known. -/
private theorem exists_eq_single_add_of_mul_eq {m : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) {a : ℕ} (ha : a ≠ 0) {f : K⸨X⸩} {c : PowerSeries K}
    (h : (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C ζ + PowerSeries.X) ^ a - 1) * (a * f) =
      HahnSeries.ofPowerSeries ℤ K c) :
    ∃ g : PowerSeries K, f = HahnSeries.single (-1)
      (if m ∣ a then ζ * PowerSeries.constantCoeff c / a ^ 2 else 0) +
        HahnSeries.ofPowerSeries ℤ K g := by
  have : CharZero K := algebraRat.charZero K
  have ha' : (a : K) ≠ 0 := Nat.cast_ne_zero.2 ha
  set w := (PowerSeries.C ζ + PowerSeries.X : PowerSeries K) ^ a - 1 with hw
  have hwc : PowerSeries.constantCoeff w = ζ ^ a - 1 := by simp [hw]
  have hf : HahnSeries.ofPowerSeries ℤ K (w * PowerSeries.C (a : K)) * f =
      HahnSeries.ofPowerSeries ℤ K c := by
    rw [← h, hw]
    simp [mul_assoc]
  split_ifs with hdvd
  · -- The factor `(ζ + x) ^ a - 1` is `x` times a series with constant term `a ζ ^ (a - 1)`.
    have hζa : ζ ^ a = 1 := (hζ.pow_eq_one_iff_dvd a).2 hdvd
    have hpow : ζ ^ (a - 1) * ζ = 1 := by rw [← pow_succ, Nat.sub_add_cancel (by omega), hζa]
    obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.2 (hwc.trans (by rw [hζa, sub_self]))
    have hvc : PowerSeries.constantCoeff (v * PowerSeries.C (a : K)) = a ^ 2 * ζ ^ (a - 1) := by
      have h' := congrArg (fun f ↦ PowerSeries.constantCoeff (PowerSeries.derivative f)) hv
      have h' : PowerSeries.constantCoeff v = a * ζ ^ (a - 1) := by
        simpa [hw, Derivation.leibniz_pow] using h'.symm
      rw [map_mul, h', PowerSeries.constantCoeff_C]
      ring
    have hζ' : ζ ^ (a - 1) ≠ 0 := left_ne_zero_of_mul_eq_one hpow
    rw [hv, mul_assoc, map_mul, HahnSeries.ofPowerSeries_X] at hf
    obtain ⟨g, hg⟩ := exists_eq_single_add_of_single_mul_eq (by rw [hvc]; positivity) hf
    refine ⟨g, hg.trans ?_⟩
    rw [hvc, mul_comm ((a : K) ^ 2), ← div_div, div_eq_mul_inv _ (ζ ^ (a - 1)),
      inv_eq_of_mul_eq_one_right hpow, mul_comm _ ζ]
  · -- The factor `(ζ + x) ^ a - 1` is a unit.
    have hw0 : PowerSeries.constantCoeff (w * PowerSeries.C (a : K)) ≠ 0 := by
      rw [map_mul, hwc, PowerSeries.constantCoeff_C]
      exact mul_ne_zero (sub_ne_zero.2 (mt (hζ.pow_eq_one_iff_dvd a).1 hdvd)) ha'
    refine ⟨(w * PowerSeries.C (a : K))⁻¹ * c, ?_⟩
    rw [HahnSeries.single_eq_zero, zero_add, map_mul, ← hf, ← mul_assoc, ← map_mul,
      PowerSeries.inv_mul_cancel _ hw0, map_one, one_mul]

/-- The coefficients of `log F_A(t, ζ + x)` are `ζ [t ^ n] V_A(t ^ m) / (m ^ 2 x)` plus a power
series in `x`. -/
private theorem exists_coeff_subst_log_formalNahmSeries_eq {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    {m : ℕ} (hm : m ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ m) {q : K⸨X⸩ˣ}
    (hq : (q : K⸨X⸩) = HahnSeries.ofPowerSeries ℤ K (PowerSeries.C ζ + PowerSeries.X))
    (n : ι →₀ ℕ) : ∃ g : PowerSeries K,
      coeff n ((PowerSeries.log K⸨X⸩).subst (formalNahmSeries A q - 1)) =
        HahnSeries.single (-1) (ζ / m ^ 2 * coeff n (expand m hm (nahmResiduePotential K A))) +
          HahnSeries.ofPowerSeries ℤ K g := by
  classical
  have : CharZero K := algebraRat.charZero K
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨0, ?_⟩
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_expand,
      PowerSeries.constantCoeff_subst_eq_zero (by simp) _ PowerSeries.constantCoeff_log]
    simp
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hn
  -- The unit `ζ + x` of the power series ring specializes to `q` and to `ζ`.
  let p : (PowerSeries K)ˣ := (isUnit_C_add_X hζ0).unit
  have hpq : Units.map (HahnSeries.ofPowerSeries ℤ K : PowerSeries K →* K⸨X⸩) p = q :=
    Units.ext hq.symm
  have hpζ : Units.map ((PowerSeries.constantCoeff : PowerSeries K →+* K) : PowerSeries K →* K) p =
      Units.mk0 ζ hζ0 := Units.ext (by simp [p])
  have hunit (n : ℕ) : IsUnit (1 - (q : K⸨X⸩) ^ (n + 1)) := by
    refine (sub_ne_zero.2 fun h ↦ C_add_X_pow_ne_one hζ0 n.succ_ne_zero ?_).isUnit
    exact HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by rw [map_pow, ← hq, ← h, map_one])
  have hj' : (n j : K) ≠ 0 := Nat.cast_ne_zero.2 hj
  have h := coeff_logDeriv_eq hA hunit j n
  rw [← hpq, coeff_logDeriv_nahmShiftRatioUnit_map, hpq, hq] at h
  obtain ⟨g, hg⟩ := exists_eq_single_add_of_mul_eq hζ hj h
  refine ⟨g, hg.trans ?_⟩
  congr 2
  split_ifs with hdvd
  · have hm' : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm
    have h' := natCast_sq_mul_coeff_logDeriv hA hm (ζ := Units.mk0 ζ hζ0) hζ hdvd
    rw [← hpζ, coeff_logDeriv_nahmShiftRatioUnit_map] at h'
    field_simp
    linear_combination h'
  · rw [coeff_expand_of_not_dvd m hm _ hdvd, mul_zero]

/-- **The poles of `log F_A` at roots of unity.** For a symmetric integral matrix `A` and a
primitive `m`-th root of unity `ζ` in a field of characteristic zero, `m > 0`,
`log F_A(t, ζ + x) = ζ V_A(t ^ m) / (m ^ 2 x) + g(t, x)` with a power series `g` in `t` and `x`.
Here `V_A` is the residue potential. -/
theorem exists_subst_log_formalNahmSeries_eq {A : Matrix ι ι ℤ} (hA : A.IsSymm) {m : ℕ}
    (hm : m ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ m) {q : K⸨X⸩ˣ}
    (hq : (q : K⸨X⸩) = HahnSeries.ofPowerSeries ℤ K (PowerSeries.C ζ + PowerSeries.X)) :
    ∃ g : MvPowerSeries ι (PowerSeries K),
      (PowerSeries.log K⸨X⸩).subst (formalNahmSeries A q - 1) =
        C (HahnSeries.single (-1) (ζ / m ^ 2)) *
            MvPowerSeries.map HahnSeries.C (expand m hm (nahmResiduePotential K A)) +
          MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ K) g := by
  have h : (PowerSeries.log K⸨X⸩).subst (formalNahmSeries A q - 1) -
      C (HahnSeries.single (-1) (ζ / m ^ 2)) *
        MvPowerSeries.map HahnSeries.C (expand m hm (nahmResiduePotential K A)) ∈
      (MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ K)).range := by
    refine mem_range_map_iff.2 fun n ↦ ?_
    obtain ⟨g, hg⟩ := exists_coeff_subst_log_formalNahmSeries_eq hA hm hζ hq n
    refine ⟨g, ?_⟩
    rw [map_sub, coeff_C_mul, coeff_map, hg, HahnSeries.C_apply, HahnSeries.single_mul_single,
      add_zero, add_sub_cancel_left]
  obtain ⟨g, hg⟩ := h
  exact ⟨g, by rw [hg, add_sub_cancel]⟩

/-- The coefficients of `log F_A(t, q)` have at most a simple pole at a root of unity `q = ζ`. -/
theorem coeff_coeff_subst_log_formalNahmSeries_of_lt {A : Matrix ι ι ℤ} (hA : A.IsSymm) {m : ℕ}
    (hm : m ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ m) {q : K⸨X⸩ˣ}
    (hq : (q : K⸨X⸩) = HahnSeries.ofPowerSeries ℤ K (PowerSeries.C ζ + PowerSeries.X))
    (n : ι →₀ ℕ) {k : ℤ} (hk : k < -1) :
    (coeff n ((PowerSeries.log K⸨X⸩).subst (formalNahmSeries A q - 1))).coeff k = 0 := by
  obtain ⟨g, hg⟩ := exists_coeff_subst_log_formalNahmSeries_eq hA hm hζ hq n
  rw [hg, HahnSeries.coeff_add, HahnSeries.coeff_single_of_ne hk.ne, PowerSeries.coeff_coe,
    ite_eq_left (by omega), add_zero]

/-- **The residues of `log F_A` at roots of unity.** The coefficient of `x⁻¹` in `log F_A(t, ζ + x)`
is `ζ V_A(t ^ m) / m ^ 2`, for a primitive `m`-th root of unity `ζ`. -/
theorem coeff_neg_one_coeff_subst_log_formalNahmSeries {A : Matrix ι ι ℤ} (hA : A.IsSymm) {m : ℕ}
    (hm : m ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ m) {q : K⸨X⸩ˣ}
    (hq : (q : K⸨X⸩) = HahnSeries.ofPowerSeries ℤ K (PowerSeries.C ζ + PowerSeries.X))
    (n : ι →₀ ℕ) :
    (coeff n ((PowerSeries.log K⸨X⸩).subst (formalNahmSeries A q - 1))).coeff (-1) =
      ζ / m ^ 2 * coeff n (expand m hm (nahmResiduePotential K A)) := by
  obtain ⟨g, hg⟩ := exists_coeff_subst_log_formalNahmSeries_eq hA hm hζ hq n
  rw [hg, HahnSeries.coeff_add, HahnSeries.coeff_single_same, PowerSeries.coeff_coe,
    ite_eq_left (by norm_num), add_zero]

/-- **The residue potential as a residue.** The coefficients of `V_A` are the residues at `q = 1` of
the coefficients of `log F_A(t, q)`. -/
theorem coeff_nahmResiduePotential_eq_coeff_neg_one {A : Matrix ι ι ℤ} (hA : A.IsSymm) {q : K⸨X⸩ˣ}
    (hq : (q : K⸨X⸩) = HahnSeries.ofPowerSeries ℤ K (1 + PowerSeries.X)) (n : ι →₀ ℕ) :
    coeff n (nahmResiduePotential K A) =
      (coeff n ((PowerSeries.log K⸨X⸩).subst (formalNahmSeries A q - 1))).coeff (-1) := by
  rw [coeff_neg_one_coeff_subst_log_formalNahmSeries hA one_ne_zero IsPrimitiveRoot.one
    (by rw [hq, map_one])]
  simp

end TauCeti
