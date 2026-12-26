/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.NumberTheory.NahmSeries.FormalSeries.ShiftRatio
public import TauCeti.NumberTheory.NahmSeries.ResiduePotential
import TauCeti.RingTheory.LaurentSeries.SimplePole
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Derivative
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

The proof takes logarithms in `R_j F_A = σ_j F_A`. The coefficients of the shift ratio `R_j` have no
poles, and neither do those of `log R_j = σ_j log F_A - log F_A`. So the coefficient of `t ^ n` in
`log F_A` becomes regular after multiplication by `(ζ + x) ^ n_j - 1`, which has at most a simple
zero at `x = 0`. The residue is determined by `log R_j(t, ζ)`, and the orbit product of `R_j(t, ζ)`
over `m` shifts is the deformed Nahm solution `z_j(t ^ m)`.

## Main results

* `TauCeti.exists_logOf_formalNahmSeries_eq`: the expansion above.
* `TauCeti.coeff_coeff_logOf_formalNahmSeries_of_lt`,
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

variable {ι K : Type*} [Fintype ι] [Field K] [Algebra ℚ K]

/-- The logarithm of `R_{e_j}(t, ζ)` in terms of the residue potential, at the exponents `n` for
which `m` divides `n j`. -/
private theorem coeff_logOf_nahmShiftRatio_eq [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    {m : ℕ} (hm : m ≠ 0) {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) m) {j : ι} {n : ι →₀ ℕ}
    (hn : m ∣ n j) :
    coeff n (logOf (hA.nahmShiftRatio ζ (Pi.single j 1))) =
      n j / m ^ 2 * coeff n (expand m hm (nahmResiduePotential K A)) := by
  have : CharZero K := algebraRat.charZero K
  have hm' : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm
  -- `log (z j)` is the Euler derivative of the residue potential.
  have h := congrArg (coeff n) (X_mul_pderiv_expand m hm j (nahmResiduePotential K A))
  rw [coeff_X_mul_pderiv, X_mul_pderiv_nahmResiduePotential hA, ← map_natCast C, coeff_C_mul] at h
  rw [hA.coeff_logOf_nahmShiftRatio_of_dvd (hζ.isRoot_cyclotomic (Nat.pos_of_ne_zero hm)) hm hn,
    Matrix.IsSymm.nahmShiftRatio_one_left_single K hA, Algebra.smul_def, map_inv₀, map_natCast,
    div_mul_eq_mul_div, h]
  field_simp

/-- The coefficients of `log F_A(t, ζ + x)` are `ζ [t ^ n] V_A(t ^ m) / (m ^ 2 x)` plus a power
series in `x`. -/
private theorem exists_coeff_logOf_formalNahmSeries_eq {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    {m : ℕ} (hm : m ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ m) {q : K⸨X⸩ˣ}
    (hq : (q : K⸨X⸩) = HahnSeries.ofPowerSeries ℤ K (PowerSeries.C ζ + PowerSeries.X))
    (n : ι →₀ ℕ) : ∃ g : PowerSeries K,
      coeff n (logOf (formalNahmSeries A q)) =
        HahnSeries.single (-1) (ζ / m ^ 2 * coeff n (expand m hm (nahmResiduePotential K A))) +
          HahnSeries.ofPowerSeries ℤ K g := by
  classical
  have : CharZero K := algebraRat.charZero K
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨0, ?_⟩
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_expand,
      constantCoeff_logOf (constantCoeff_formalNahmSeries A q)]
    simp
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hn
  -- The unit `ζ + x` of the power series ring specializes to `q` and to `ζ`.
  let p : (PowerSeries K)ˣ := (PowerSeries.isUnit_iff_constantCoeff.2
    (by simp [hζ0]) : IsUnit (PowerSeries.C ζ + PowerSeries.X)).unit
  have hpq : Units.map (HahnSeries.ofPowerSeries ℤ K : PowerSeries K →* K⸨X⸩) p = q :=
    Units.ext (by simp [p, hq])
  have hpζ : Units.map ((PowerSeries.constantCoeff : PowerSeries K →+* K) : PowerSeries K →* K) p =
      Units.mk0 ζ hζ0 := Units.ext (by simp [p])
  have hunit (n : ℕ) : IsUnit (1 - (q : K⸨X⸩) ^ (n + 1)) := by
    -- `ζ + x` is a polynomial of degree one, so none of its positive powers is `1`.
    refine (sub_ne_zero.2 fun h ↦ Polynomial.not_isUnit_X_add_C ζ
      (.of_pow_eq_one (Polynomial.coe_injective K ?_) n.succ_ne_zero)).isUnit
    refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm,
      map_pow, ← hq, ← h, Polynomial.coe_one, map_one]
  have hj' : (n j : K) ≠ 0 := Nat.cast_ne_zero.2 hj
  -- The coefficient of `log R_{e_j}` at `q = ζ + x` is a power series in `x`.
  have h := (congrArg (coeff n) (hA.logOf_nahmShiftRatio hunit (Pi.single j 1))).symm
  rw [map_sub, coeff_torusScale_single, ← sub_one_mul, ← hpq, ← hA.map_nahmShiftRatio,
    ← map_logOf _ (hA.constantCoeff_nahmShiftRatio p _), coeff_map, hpq, hq, ← map_pow,
    ← map_one (HahnSeries.ofPowerSeries ℤ K), ← map_sub] at h
  obtain ⟨g, hg⟩ := LaurentSeries.exists_eq_single_add_of_C_add_X_pow_sub_one_mul_eq hj' h
  refine ⟨g, hg.trans (congrArg (HahnSeries.single (-1) · + HahnSeries.ofPowerSeries ℤ K g) ?_)⟩
  -- Its constant coefficient is the coefficient of `log R_{e_j}` at `q = ζ`.
  rw [← coeff_map, map_logOf _ (hA.constantCoeff_nahmShiftRatio p _), hA.map_nahmShiftRatio, hpζ]
  simp only [hζ.pow_eq_one_iff_dvd]
  split_ifs with hdvd
  · rw [coeff_logOf_nahmShiftRatio_eq hA hm (by simpa using hζ) hdvd]
    field_simp
  · rw [coeff_expand_of_not_dvd m hm _ hdvd, mul_zero]

/-- **The poles of `log F_A` at roots of unity.** For a symmetric integral matrix `A` and a
primitive `m`-th root of unity `ζ` in a field of characteristic zero, `m > 0`,
`log F_A(t, ζ + x) = ζ V_A(t ^ m) / (m ^ 2 x) + g(t, x)` with a power series `g` in `t` and `x`.
Here `V_A` is the residue potential. -/
theorem exists_logOf_formalNahmSeries_eq {A : Matrix ι ι ℤ} (hA : A.IsSymm) {m : ℕ}
    (hm : m ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ m) {q : K⸨X⸩ˣ}
    (hq : (q : K⸨X⸩) = HahnSeries.ofPowerSeries ℤ K (PowerSeries.C ζ + PowerSeries.X)) :
    ∃ g : MvPowerSeries ι (PowerSeries K),
      logOf (formalNahmSeries A q) =
        C (HahnSeries.single (-1) (ζ / m ^ 2)) *
            MvPowerSeries.map HahnSeries.C (expand m hm (nahmResiduePotential K A)) +
          MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ K) g := by
  have h : logOf (formalNahmSeries A q) -
      C (HahnSeries.single (-1) (ζ / m ^ 2)) *
        MvPowerSeries.map HahnSeries.C (expand m hm (nahmResiduePotential K A)) ∈
      (MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ K)).range := by
    refine mem_range_map_iff.2 fun n ↦ ?_
    obtain ⟨g, hg⟩ := exists_coeff_logOf_formalNahmSeries_eq hA hm hζ hq n
    refine ⟨g, ?_⟩
    rw [map_sub, coeff_C_mul, coeff_map, hg, HahnSeries.C_apply, HahnSeries.single_mul_single,
      add_zero, add_sub_cancel_left]
  obtain ⟨g, hg⟩ := h
  exact ⟨g, by rw [hg, add_sub_cancel]⟩

/-- The coefficients of `log F_A(t, q)` have at most a simple pole at a root of unity `q = ζ`. -/
theorem coeff_coeff_logOf_formalNahmSeries_of_lt {A : Matrix ι ι ℤ} (hA : A.IsSymm) {m : ℕ}
    (hm : m ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ m) {q : K⸨X⸩ˣ}
    (hq : (q : K⸨X⸩) = HahnSeries.ofPowerSeries ℤ K (PowerSeries.C ζ + PowerSeries.X))
    (n : ι →₀ ℕ) {k : ℤ} (hk : k < -1) :
    (coeff n (logOf (formalNahmSeries A q))).coeff k = 0 :=
  (LaurentSeries.exists_eq_single_add_ofPowerSeries_iff.1
    (exists_coeff_logOf_formalNahmSeries_eq hA hm hζ hq n)).1 k hk

/-- **The residues of `log F_A` at roots of unity.** The coefficient of `x⁻¹` in `log F_A(t, ζ + x)`
is `ζ V_A(t ^ m) / m ^ 2`, for a primitive `m`-th root of unity `ζ`. -/
theorem coeff_neg_one_coeff_logOf_formalNahmSeries {A : Matrix ι ι ℤ} (hA : A.IsSymm) {m : ℕ}
    (hm : m ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ m) {q : K⸨X⸩ˣ}
    (hq : (q : K⸨X⸩) = HahnSeries.ofPowerSeries ℤ K (PowerSeries.C ζ + PowerSeries.X))
    (n : ι →₀ ℕ) :
    (coeff n (logOf (formalNahmSeries A q))).coeff (-1) =
      ζ / m ^ 2 * coeff n (expand m hm (nahmResiduePotential K A)) :=
  (LaurentSeries.exists_eq_single_add_ofPowerSeries_iff.1
    (exists_coeff_logOf_formalNahmSeries_eq hA hm hζ hq n)).2

/-- **The residue potential as a residue.** The coefficients of `V_A` are the residues at `q = 1` of
the coefficients of `log F_A(t, q)`. -/
theorem coeff_nahmResiduePotential_eq_coeff_neg_one {A : Matrix ι ι ℤ} (hA : A.IsSymm) {q : K⸨X⸩ˣ}
    (hq : (q : K⸨X⸩) = HahnSeries.ofPowerSeries ℤ K (1 + PowerSeries.X)) (n : ι →₀ ℕ) :
    coeff n (nahmResiduePotential K A) =
      (coeff n (logOf (formalNahmSeries A q))).coeff (-1) := by
  rw [coeff_neg_one_coeff_logOf_formalNahmSeries hA one_ne_zero IsPrimitiveRoot.one
    (by rw [hq, map_one])]
  simp

end TauCeti
