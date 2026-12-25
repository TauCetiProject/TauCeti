/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.PowerTower
public import TauCeti.NumberTheory.NahmSeries.FormalSeries.ShiftRatio
public import TauCeti.RingTheory.QCalculus.Plethystic.Admissible
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Minpoly
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Admissibility of the formal Nahm series

Let `F_A(t, q)` be the formal Nahm series of a symmetric integral matrix `A`. Its coefficients have
the denominators `(q; q)_n`. This file proves that `F_A` is *admissible*: in the expansion

`log F_A = -∑ (n ≠ 0), ∑ (ℓ ≥ 1), L_n(q ^ ℓ) t ^ (ℓ n) / (ℓ (1 - q ^ ℓ))`

every `L_n` is a Laurent polynomial in `q` with integer coefficients.

The proof compares `L_n` with the shift ratios `R_{e_j} = σ_j F_A / F_A`. Let `P_n` be the
coefficient of `t ^ n` in the plethystic logarithm of `R_{e_j}`. The equation
`R_{e_j} F_A = σ_j F_A` gives `(1 + q + ⋯ + q ^ (n_j - 1)) L_n = P_n`. The coefficients of `R_{e_j}`
lie in `ℤ[q, q⁻¹]`, hence so does `P_n`. It remains to divide `P_n` by the cyclotomic factors
of `1 + q + ⋯ + q ^ (n_j - 1)`, that is, to show `P_n(ζ) = 0` for the primitive `m`-th roots of
unity `ζ` with `1 < m` and `m ∣ n_j`. The product of the shifts of `R_{e_j}(t, ζ)` over the orbit of
length `m` is `R_{e_j}(t ^ m, 1)`. In terms of the plethystic logarithm this says that
`∑ P_{n / ℓ}(ζ ^ ℓ) / ℓ = 0`, where `ℓ` runs over the common divisors of the entries of `n` that `m`
does not divide. By induction on `n` only the term `P_n(ζ)` with `ℓ = 1` is left.

## Main results

* `Matrix.IsSymm.geom_sum_mul_plethysticCoeff_formalNahmSeries`: the plethystic coefficients of
  `F_A` in terms of the shift ratios.
* `Matrix.IsSymm.isPlethysticAdmissible_formalNahmSeries`: admissibility over every commutative
  `ℚ`-algebra with a suitable action of the positive integers.
* `Matrix.IsSymm.isPlethysticAdmissible_formalNahmSeries_ratFunc`: admissibility over `ℚ(q)`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, Definition 1.7 and §2.4, Theorem 6. The proof here uses their root orbits
  (83)–(89), and replaces the residue potential by the vanishing of `P_n(ζ)`.
-/

public section

open Finset LaurentPolynomial Matrix MvPowerSeries TauCeti

namespace Matrix.IsSymm

variable {ι : Type*} {A : Matrix ι ι ℤ}

/-! ### Evaluation of rational Laurent polynomials -/

section Eval

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- Evaluation at a unit `u` of a `ℚ`-algebra, as a ring homomorphism on `ℚ[T;T⁻¹]`. -/
private noncomputable def evalHom (u : Kˣ) : ℚ[T;T⁻¹] →+* K :=
  LaurentPolynomial.eval₂ (algebraMap ℚ K) u

private theorem evalHom_T (u : Kˣ) (k : ℤ) : evalHom u (T k) = ((u ^ k : Kˣ) : K) :=
  LaurentPolynomial.eval₂_T _ u k

private theorem units_map_evalHom (u : Kˣ) :
    Units.map (evalHom u : ℚ[T;T⁻¹] →* K) (genericUnit ℚ) = u :=
  Units.ext (by simp [evalHom_T])

/-- Evaluation at `u` on `ℤ[T;T⁻¹]` factors through `ℚ[T;T⁻¹]`. -/
private theorem evalHom_eval₂ (u : Kˣ) (p : ℤ[T;T⁻¹]) :
    evalHom u (LaurentPolynomial.eval₂ (Int.castRingHom _) (genericUnit ℚ) p) =
      LaurentPolynomial.eval₂ (Int.castRingHom K) u p := by
  rw [LaurentPolynomial.hom_eval₂, units_map_evalHom,
    RingHom.eq_intCast' ((evalHom u).comp (Int.castRingHom _))]

/-- Ring homomorphisms commute with evaluation. -/
private theorem map_evalHom {L : Type*} [CommRing L] [Algebra ℚ L] (φ : K →+* L) (u : Kˣ)
    (p : ℚ[T;T⁻¹]) : φ (evalHom u p) = evalHom (Units.map (φ : K →* L) u) p := by
  rw [evalHom, evalHom, LaurentPolynomial.hom_eval₂, Subsingleton.elim (φ.comp (algebraMap ℚ K))]

/-- The substitutions `T ↦ T ^ r` of `ℚ[T;T⁻¹]`. -/
private noncomputable def powHom : ℕ+ →* (ℚ[T;T⁻¹] →+* ℚ[T;T⁻¹]) where
  toFun r := evalHom (genericUnit ℚ ^ (r : ℕ))
  map_one' := RingHom.ext fun p ↦ by
    rw [evalHom, ← laurentEval_eq_eval₂, ← laurentEval_unique _ (AlgHom.id ℚ _) (by simp),
      AlgHom.id_apply, RingHom.one_def, RingHom.id_apply]
  map_mul' r s := RingHom.ext fun p ↦ by
    rw [RingHom.mul_def, RingHom.comp_apply, map_evalHom, map_pow, units_map_evalHom, PNat.mul_coe,
      pow_mul]

private theorem powHom_genericUnit (r : ℕ+) :
    powHom r (genericUnit ℚ : ℚ[T;T⁻¹]) = (genericUnit ℚ : ℚ[T;T⁻¹]) ^ (r : ℕ) := by
  simp [powHom, evalHom_T]

/-- Evaluation at `u` after the substitution `T ↦ T ^ r` is evaluation at `u ^ r`. -/
private theorem evalHom_powHom (u : Kˣ) (r : ℕ+) (p : ℚ[T;T⁻¹]) :
    evalHom u (powHom r p) = evalHom (u ^ (r : ℕ)) p := by
  rw [powHom, MonoidHom.coe_mk, OneHom.coe_mk, map_evalHom, map_pow, units_map_evalHom]

end Eval

/-! ### The logarithm of a shift ratio at roots of unity -/

section Finite

variable [Finite ι] [DecidableEq ι] (hA : A.IsSymm)

/-- The coefficient of `t ^ n` in the plethystic logarithm of the shift ratio `R_{e_j}(t, T)` over
`ℚ[T;T⁻¹]`. -/
private noncomputable def logShiftRatio (j : ι) (n : ι →₀ ℕ) : ℚ[T;T⁻¹] :=
  coeff n (plethysticLog powHom (hA.nahmShiftRatio (genericUnit ℚ) (Pi.single j 1)))

section Domain

variable {K : Type*} [CommRing K] [IsDomain K] [Algebra ℚ K]

/-- **The logarithm of the root orbit.** If `ζ` is a primitive `m`-th root of unity and `m` divides
`n_j`, then `log R_{e_j}(t, ζ)` and `log R_{e_j}(t ^ m, 1) / m` have the same coefficient at
`t ^ n`. -/
private theorem coeff_logOf_nahmShiftRatio_of_dvd {m : ℕ} (hm : m ≠ 0) {ζ : Kˣ}
    (hζ : IsPrimitiveRoot (ζ : K) m) {j : ι} {n : ι →₀ ℕ} (hn : m ∣ n j) :
    coeff n (logOf (hA.nahmShiftRatio ζ (Pi.single j 1))) =
      (m : ℚ)⁻¹ • coeff n (expand m hm (logOf (hA.nahmShiftRatio (1 : Kˣ) (Pi.single j 1)))) := by
  have h1 (q : Kˣ) := constantCoeff_nahmShiftRatio hA q (Pi.single j 1)
  -- The shifts by `s e_j` multiply the coefficient of `t ^ n` by `ζ ^ (s n_j) = 1`.
  have hshift (s : ℕ) (f : MvPowerSeries ι K) :
      coeff n (torusScale ζ (s • Pi.single j 1) f) = coeff n f := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [succ_nsmul', ← torusScale_torusScale, coeff_torusScale_single,
        (hζ.pow_eq_one_iff_dvd _).2 hn, one_mul, ih]
  rw [← logOf_expand _ _ (h1 1), ← nahmShiftRatio_nsmul_eq_expand hA
    (hζ.isRoot_cyclotomic (Nat.pos_of_ne_zero hm)) hm, nahmShiftRatio_nsmul,
    logOf_prod fun s _ ↦ by rw [constantCoeff_torusScale, h1], map_sum,
    sum_congr rfl fun s _ ↦ by
      rw [torusScale_def, logOf_rescale _ (h1 ζ), ← torusScale_def, hshift],
    sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 hm)]

/-- The logarithm of `R_{e_j}(t, ζ)` cancels against the terms `ψ_r (Log R_{e_j}) / r` for which the
order `m` of `ζ` divides `r`, at the exponents `n` with `m ∣ n_j`. -/
private theorem evalHom_coeff_logOf_sub {m : ℕ+} {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) (m : ℕ))
    {j : ι} {n : ι →₀ ℕ} (hn : (m : ℕ) ∣ n j) :
    evalHom ζ (coeff n (logOf (hA.nahmShiftRatio (genericUnit ℚ) (Pi.single j 1))) -
      (m : ℚ)⁻¹ • coeff n (adamsExpand powHom m
        (logOf (hA.nahmShiftRatio (genericUnit ℚ) (Pi.single j 1))))) = 0 := by
  have hlog (u : Kˣ) : MvPowerSeries.map (evalHom u)
      (logOf (hA.nahmShiftRatio (genericUnit ℚ) (Pi.single j 1))) =
        logOf (hA.nahmShiftRatio u (Pi.single j 1)) := by
    rw [map_logOf _ (constantCoeff_nahmShiftRatio hA _ _), map_nahmShiftRatio, units_map_evalHom]
  have hcomp : (evalHom ζ).comp (powHom m) = evalHom (1 : Kˣ) := RingHom.ext fun p ↦ by
    rw [RingHom.comp_apply, evalHom_powHom, (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one]
  rw [map_sub, map_rat_smul, ← coeff_map, ← coeff_map, hlog, adamsExpand_apply, map_expand,
    ← RingHom.comp_apply (MvPowerSeries.map (evalHom ζ)), ← map_comp, hcomp, hlog,
    coeff_logOf_nahmShiftRatio_of_dvd hA m.ne_zero hζ hn, sub_self]

/-- **Vanishing at roots of unity.** The coefficient of `t ^ n` in the plethystic logarithm of the
shift ratio `R_{e_j}` vanishes at every root of unity `ζ ≠ 1` with `ζ ^ n_j = 1`. -/
private theorem evalHom_logShiftRatio {j : ι} (n : ι →₀ ℕ) {ζ : Kˣ} (hfin : IsOfFinOrder ζ)
    (h1 : ζ ≠ 1) (hn : ζ ^ n j = 1) : evalHom ζ (logShiftRatio hA j n) = 0 := by
  have : WellFoundedLT (ι →₀ ℕ) := Finsupp.lt_wf ι
  induction n using WellFoundedLT.induction generalizing ζ with
  | ind n ih =>
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [logShiftRatio]
  -- Evaluate `log R_{e_j} - ψ_m (log R_{e_j}) / m` at `ζ`, where `m` is the order of `ζ`.
  let m : ℕ+ := ⟨orderOf ζ, hfin.orderOf_pos⟩
  have h := evalHom_coeff_logOf_sub hA (m := m)
    (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf ζ)) (orderOf_dvd_of_pow_eq_one hn)
  rw [coeff_logOf_sub_adamsExpand_logOf powHom (constantCoeff_nahmShiftRatio hA _ _) m n, map_sum,
    sum_eq_single_of_mem 1 ?_ fun r hr hr1 ↦ ?_] at h
  · simpa [logShiftRatio, show Nat.toPNat' 1 = 1 from rfl] using h
  · refine mem_filter.2 ⟨Nat.one_mem_divisors.2 (mt (Finsupp.degree_eq_zero_iff n).1 hn0), ?_⟩
    rw [Nat.dvd_one]
    exact mt orderOf_eq_one_iff.1 h1
  -- The terms with `r > 1` and `m ∤ r` vanish by induction, since `ζ ^ r ≠ 1`.
  · obtain ⟨hr, hmr⟩ := mem_filter.1 hr
    have hr0 := Nat.pos_of_mem_divisors hr
    have hr' := PNat.toPNat'_coe hr0
    rw [map_rat_smul]
    by_cases hk : ∃ k, (r.toPNat' : ℕ) • k = n
    · obtain ⟨k, rfl⟩ := hk
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at hn0
      have hlt : k < (r.toPNat' : ℕ) • k := by
        simpa using nsmul_lt_nsmul_left (pos_iff_ne_zero.2 hk0)
          (show 1 < (r.toPNat' : ℕ) by omega)
      have hk1 := ih k hlt (ζ := ζ ^ (r.toPNat' : ℕ)) hfin.pow
        (by rw [hr']; exact mt orderOf_dvd_of_pow_eq_one hmr) (by rwa [← pow_mul])
      rw [coeff_adamsExpand_nsmul, evalHom_powHom, ← logShiftRatio, hk1, smul_zero]
    · push Not at hk
      rw [coeff_adamsExpand_eq_zero _ hk, map_zero, smul_zero]

end Domain

/-- For `n_j ≠ 0` the coefficient of `t ^ n` in the plethystic logarithm of `R_{e_j}` is an integral
Laurent polynomial divisible by `1 + T + ⋯ + T ^ (n_j - 1)`. -/
private theorem exists_logShiftRatio_eq {j : ι} {n : ι →₀ ℕ} (hn : n j ≠ 0) :
    ∃ p : ℤ[T;T⁻¹], logShiftRatio hA j n =
      LaurentPolynomial.eval₂ (Int.castRingHom _) (genericUnit ℚ)
        (Polynomial.toLaurent (∑ i ∈ range (n j), Polynomial.X ^ i) * p) := by
  obtain ⟨p, hp⟩ := coeff_plethysticLog_mem_range_eval₂ powHom powHom_genericUnit
    (constantCoeff_nahmShiftRatio hA (genericUnit ℚ) (Pi.single j 1))
    (coeff_nahmShiftRatio_mem hA (genericUnit ℚ)
      (S := (LaurentPolynomial.eval₂ (Int.castRingHom _) (genericUnit ℚ)).range)
      ⟨T 1, by simp [LaurentPolynomial.eval₂_T]⟩ ⟨T (-1), by simp [LaurentPolynomial.eval₂_T]⟩ _) n
  obtain ⟨a, f, hf⟩ := p.exists_T_pow
  -- `f = T ^ a p` vanishes at all roots of unity `ζ ≠ 1` with `ζ ^ n_j = 1`.
  have hdvd : (∑ i ∈ range (n j), Polynomial.X ^ i : Polynomial ℤ) ∣ f := by
    rw [← Polynomial.prod_cyclotomic_eq_geom_sum (Nat.pos_of_ne_zero hn)]
    refine Polynomial.prod_cyclotomic_dvd_of_aeval_eq_zero (K := ℂ) fun m hm ↦ ?_
    obtain ⟨hm1, hm⟩ := mem_erase.1 hm
    have hm0 := Nat.pos_of_mem_divisors hm
    have hζ := Complex.isPrimitiveRoot_exp m hm0.ne'
    obtain ⟨ζ, hζu⟩ := hζ.isUnit hm0.ne'
    rw [← hζu] at hζ
    refine ⟨ζ, hζ, ?_⟩
    have hζ' := IsPrimitiveRoot.coe_units_iff.1 hζ
    have hz := evalHom_logShiftRatio hA (j := j) n
      (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm0, hζ'.pow_eq_one⟩) (hζ'.ne_one (by omega))
      ((hζ'.pow_eq_one_iff_dvd _).2 (Nat.dvd_of_mem_divisors hm))
    rw [logShiftRatio, ← hp, evalHom_eval₂] at hz
    rw [Polynomial.aeval_def, algebraMap_int_eq, ← LaurentPolynomial.eval₂_toLaurent, hf,
      map_mul, hz, zero_mul]
  obtain ⟨g, rfl⟩ := hdvd
  refine ⟨Polynomial.toLaurent g * T (-a), hp.symm.trans (congrArg _ ?_)⟩
  rw [← mul_assoc, ← map_mul, hf, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]

end Finite

/-! ### Admissibility -/

section Admissible

variable [Fintype ι] {R : Type*} [CommRing R] [Algebra ℚ R] {ψ : ℕ+ →* (R →+* R)} {q : Rˣ}

omit [Algebra ℚ R] in
/-- If `1 - q` is a unit and `ψ_r q = q ^ r`, then every `1 - q ^ n` with `n > 0` is a unit. -/
private theorem isUnit_one_sub_pow_succ (hψ : ∀ r : ℕ+, ψ r q = (q : R) ^ (r : ℕ))
    (hq : IsUnit (1 - (q : R))) (n : ℕ) : IsUnit (1 - (q : R) ^ (n + 1)) := by
  simpa [hψ] using hq.map (ψ n.succPNat)

/-- The plethystic coefficients of `F_A` in terms of the shift ratio of the unit vector `e_j`:
`(1 + q + ⋯ + q ^ (n_j - 1)) L_n` is the coefficient of `t ^ n` in `Log R_{e_j}`. -/
theorem geom_sum_mul_plethysticCoeff_formalNahmSeries [DecidableEq ι] (hA : A.IsSymm)
    (hψ : ∀ r : ℕ+, ψ r q = (q : R) ^ (r : ℕ)) (hq : IsUnit (1 - (q : R))) (j : ι)
    (n : ι →₀ ℕ) :
    (∑ i ∈ range (n j), (q : R) ^ i) * plethysticCoeff ψ (q : R) (formalNahmSeries A q) n =
      coeff n (plethysticLog ψ (hA.nahmShiftRatio q (Pi.single j 1))) := by
  have hF := constantCoeff_formalNahmSeries A q
  -- Take plethystic logarithms in `R_{e_j} F_A = σ_j F_A`.
  have h := congrArg (fun F ↦ coeff n (plethysticLog ψ F))
    (nahmShiftRatio_mul_formalNahmSeries hA (isUnit_one_sub_pow_succ hψ hq) (Pi.single j 1))
  simp only [plethysticLog_mul ψ (constantCoeff_nahmShiftRatio hA q (Pi.single j 1)) hF,
    plethysticLog_torusScale ψ hψ _ hF, map_add, coeff_torusScale_single] at h
  rw [plethysticCoeff_def, ← mul_assoc, geom_sum_mul]
  linear_combination -h

/-- **Admissibility of the formal Nahm series.** Let `R` be a commutative `ℚ`-algebra with an action
`ψ` of the positive integers, and let `q` be a unit with `ψ_r q = q ^ r`. For every symmetric
integral matrix `A` the plethystic coefficients `L_n = (q - 1) [t ^ n] Log F_A(t, q)` of the formal
Nahm series lie in `ℤ[q, q⁻¹]`. The case of interest is that `1 - q` is a unit. Otherwise `F_A` is
`1` by the convention for inverses in its definition. -/
theorem isPlethysticAdmissible_formalNahmSeries (hA : A.IsSymm)
    (hψ : ∀ r : ℕ+, ψ r q = (q : R) ^ (r : ℕ)) :
    IsPlethysticAdmissible ψ q (formalNahmSeries A q) := by
  classical
  by_cases hq : IsUnit (1 - (q : R))
  swap
  · rw [formalNahmSeries_of_not_isUnit A hq]
    exact .one
  refine ⟨constantCoeff_formalNahmSeries A q, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [plethysticCoeff_zero]
    exact zero_mem _
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hn
  obtain ⟨p, hp⟩ := exists_logShiftRatio_eq hA hj
  refine ⟨p, ?_⟩
  have hu : IsUnit (∑ i ∈ range (n j), (q : R) ^ i) := by
    refine isUnit_of_dvd_unit ⟨1 - (q : R), (geom_sum_mul_neg _ _).symm⟩ ?_
    simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)] using
      isUnit_one_sub_pow_succ hψ hq (n j - 1)
  refine hu.mul_left_cancel ?_
  rw [geom_sum_mul_plethysticCoeff_formalNahmSeries hA hψ hq]
  -- The plethystic logarithm of `R_{e_j}(t, q)` is the value of the generic one at `q`.
  have hφ (r : ℕ+) (x : ℚ[T;T⁻¹]) : evalHom q (powHom r x) = ψ r (evalHom q x) := by
    rw [evalHom_powHom, map_evalHom, show Units.map (ψ r : R →* R) q = q ^ (r : ℕ) from
      Units.ext (hψ r)]
  have h := congrArg (evalHom q) hp
  rw [evalHom_eval₂, map_mul, LaurentPolynomial.eval₂_toLaurent, logShiftRatio, ← coeff_map,
    map_plethysticLog hφ (constantCoeff_nahmShiftRatio hA _ _), map_nahmShiftRatio,
    units_map_evalHom] at h
  simpa [Polynomial.eval₂_finsetSum] using h.symm

/-- **Admissibility of the formal Nahm series over `ℚ(q)`**, where the positive integers act by the
substitutions `q ↦ q ^ r`. -/
theorem isPlethysticAdmissible_formalNahmSeries_ratFunc (hA : A.IsSymm) {q : (RatFunc ℚ)ˣ}
    (hq : (q : RatFunc ℚ) = RatFunc.X) :
    IsPlethysticAdmissible (RatFunc.expandMonoidHom ℚ) q (formalNahmSeries A q) :=
  isPlethysticAdmissible_formalNahmSeries hA fun r ↦ by simp [hq]

end Admissible

end Matrix.IsSymm
