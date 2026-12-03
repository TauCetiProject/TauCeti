/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.NumberTheory.EulerProduct.SymPower
public import TauCeti.NumberTheory.SatoTate.WeylCriterion
import Mathlib.NumberTheory.LSeries.WeakPNT
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GoodPrimes.Finite
import TauCeti.NumberTheory.EulerProduct.PrimeSum
import TauCeti.RepresentationTheory.SU2.Completeness
import TauCeti.RepresentationTheory.SU2.SymmetricPower

/-!
# The Sato–Tate theorem from the symmetric-power `L`-functions

Let `E` be an elliptic curve over `ℚ` with Frobenius angles `θ_p ∈ [0, π]` at its good primes. In
the unitary normalization the `m`-th symmetric power of `E` has Satake parameters
`e^{i(2j - m)θ_p}`, `0 ≤ j ≤ m`, at a good prime `p`, and its partial `L`-function over the good
primes is the Euler product

`L^S(Sym^m E, s + m/2) = ∏_{p good} symPowerEulerFactor m (e^{iθ_p}) (e^{-iθ_p}) (p^{-s})⁻¹`,

convergent on `Re s > 1`. This file proves Serre's reduction of the Sato–Tate theorem to the
analytic behaviour of these Euler products: if, for every `m ≥ 1`, the Euler product extends to a
function holomorphic and nonvanishing at every point of the closed half-plane `Re s ≥ 1`, then the
Frobenius angles of `E` are equidistributed for `(2/π) sin² θ dθ`.

The character of `Sym^m` at the Frobenius class is `∑_j e^{i(2j - m)θ_p} = U_m(cos θ_p)`, so
`TauCeti.tendsto_sum_mul_log_div_of_hasProd_eulerFactor` with `c = 0` gives
`∑_{p ≤ x good} U_m(cos θ_p) = o(x / log x)`. By the prime number theorem the number of good
primes up to `x` is `x / log x + o(x / log x)`, so the averages of `U_m(cos θ_p)` tend to `0`, and
the Weyl criterion `WeierstrassCurve.tendsto_frobeniusAngle_average_iff` concludes.

For a non-CM elliptic curve the hypothesis follows from the potential automorphy of its symmetric
powers, through Brauer's induction theorem and the analytic properties of automorphic
`L`-functions; it is not proved here.

## Main results

* `WeierstrassCurve.card_goodReductionPrimes_le_primeCounting` and
  `WeierstrassCurve.exists_primeCounting_le_card_goodReductionPrimes_add`: the good primes up to
  `x` are all but a bounded number of the `π(x)` primes up to `x`.
* `WeierstrassCurve.tendsto_card_goodReductionPrimes_mul_log_div`: the number of good primes up to
  `x` is asymptotic to `x / log x`.
* `WeierstrassCurve.tendsto_chebyshevU_average_of_hasProd_symPowerEulerFactor`: holomorphy and
  nonvanishing of the `m`-th symmetric-power Euler product on `Re s ≥ 1` give
  `(1 / #{p ≤ x good}) ∑_{p ≤ x good} U_m(cos θ_p) → 0`.
* `WeierstrassCurve.tendsto_frobeniusAngle_average_of_hasProd_symPowerEulerFactor`: the Sato–Tate
  equidistribution of the Frobenius angles, assuming that holomorphy and nonvanishing for every
  `m ≥ 1`.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, §§24.2 and 24.5.
* J.-P. Serre, *Abelian `l`-adic representations and elliptic curves*, Chapter I, Appendix.
-/

public section

open Filter Finset Polynomial Complex TauCeti
open scoped Topology

namespace WeierstrassCurve

variable (E : WeierstrassCurve ℚ)

/-- There are at most `π(x)` good primes up to `x`. -/
theorem card_goodReductionPrimes_le_primeCounting (x : ℕ) :
    #(E.goodReductionPrimes x) ≤ Nat.primeCounting x := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range, ← card_subtype]
  refine card_le_card fun p hp ↦ ?_
  rw [mem_goodReductionPrimes] at hp
  exact mem_subtype.mpr (mem_range.mpr (Nat.lt_succ_of_le hp.1))

/-- At an angle `θ ∈ [0, π]` the character of `Sym^m` at `diag (e^{iθ}, e^{-iθ})`, the sum of the
`m + 1` products `e^{ijθ} e^{-i(m-j)θ}`, is the Chebyshev value `U_m(cos θ)`. -/
private lemma sum_exp_mul_exp_neg_eq_chebyshevU {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) (m : ℕ) :
    ∑ j : Fin (m + 1), cexp (θ * I) ^ (j : ℕ) * cexp (-(θ * I)) ^ (m - j) =
      (((Chebyshev.U ℝ m).eval (Real.cos θ) : ℝ) : ℂ) := by
  have h := SU2.character_symPower_eq_chebyshevU_eval_cos_conjugacyAngle m (SU2.torusExp θ)
  rw [SU2.conjugacyAngle_torusExp hθ, SU2.torusExp_def, SU2.character_symPower_torusHom,
    Circle.coe_exp] at h
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ cexp (θ * I) ^ j * cexp (-(θ * I)) ^ (m - j)), ← h,
    Complex.exp_neg]

/-- The unitary Satake parameters `e^{ijθ_p} e^{-i(m-j)θ_p} = e^{i(2j - m)θ_p}` of `Sym^m E` at a
good prime `p`, and `0` at a bad prime. -/
private noncomputable def symPowerSatake (m : ℕ) (p : Nat.Primes) (j : Fin (m + 1)) : ℂ :=
  {p | E.HasGoodReductionAt p}.indicator (fun p ↦
    cexp (E.frobeniusAngle p * I) ^ (j : ℕ) * cexp (-(E.frobeniusAngle p * I)) ^ (m - j)) p

private lemma norm_symPowerSatake_le (m : ℕ) (p : Nat.Primes) (j : Fin (m + 1)) :
    ‖E.symPowerSatake m p j‖ ≤ 1 := by
  by_cases hp : E.HasGoodReductionAt p
  · simp [symPowerSatake, Set.indicator_of_mem (show p ∈ {p | E.HasGoodReductionAt p} from hp),
      Complex.norm_exp]
  · simp [symPowerSatake, Set.indicator_of_notMem (show p ∉ {p | E.HasGoodReductionAt p} from hp)]

private lemma inv_prod_one_sub_symPowerSatake (m : ℕ) (s : ℂ) (p : Nat.Primes) :
    (∏ j, (1 - E.symPowerSatake m p j * (p : ℂ) ^ (-s)))⁻¹ =
      {p | E.HasGoodReductionAt p}.mulIndicator (fun p ↦ (symPowerEulerFactor m
        (cexp (E.frobeniusAngle p * I)) (cexp (-(E.frobeniusAngle p * I)))
        ((p : ℂ) ^ (-s)))⁻¹) p := by
  by_cases hp : p ∈ {p | E.HasGoodReductionAt p}
  · rw [Set.mulIndicator_of_mem hp, symPowerEulerFactor_def,
      ← Fin.prod_univ_eq_prod_range (fun j ↦ 1 - cexp (E.frobeniusAngle p * I) ^ j *
        cexp (-(E.frobeniusAngle p * I)) ^ (m - j) * (p : ℂ) ^ (-s))]
    simp [symPowerSatake, Set.indicator_of_mem hp]
  · simp [symPowerSatake, Set.indicator_of_notMem hp, Set.mulIndicator_of_notMem hp]

/-- The sum of the parameters of `Sym^m E` over the primes up to `x` is the sum of the characters
`U_m(cos θ_p)` over the good primes up to `x`. -/
private lemma sum_primesLE_sum_symPowerSatake (m x : ℕ) :
    ∑ p ∈ ((Nat.primesLE x).subtype Nat.Prime : Finset Nat.Primes), ∑ j, E.symPowerSatake m p j =
      ((∑ p ∈ E.goodReductionPrimes x,
        (Chebyshev.U ℝ m).eval (Real.cos (E.frobeniusAngle p)) : ℝ) : ℂ) := by
  have hchar (p : Nat.Primes) : ∑ j, E.symPowerSatake m p j =
      {p | E.HasGoodReductionAt p}.indicator
        (fun p ↦ (((Chebyshev.U ℝ m).eval (Real.cos (E.frobeniusAngle p)) : ℝ) : ℂ)) p := by
    by_cases hp : p ∈ {p | E.HasGoodReductionAt p}
    · simp only [symPowerSatake, Set.indicator_of_mem hp]
      exact sum_exp_mul_exp_neg_eq_chebyshevU
        ⟨E.frobeniusAngle_nonneg p, E.frobeniusAngle_le_pi p⟩ m
    · simp [symPowerSatake, Set.indicator_of_notMem hp]
  have hsub : E.goodReductionPrimes x ⊆
      ((Nat.primesLE x).subtype Nat.Prime : Finset Nat.Primes) := fun p hp ↦ by
    rw [mem_goodReductionPrimes] at hp
    exact mem_subtype.mpr (Nat.mem_primesLE.mpr ⟨hp.1, p.property⟩)
  rw [Complex.ofReal_sum]
  refine (sum_subset (f := fun p ↦ ∑ j, E.symPowerSatake m p j) hsub fun p hpQ hp ↦ ?_).symm.trans
    (sum_congr rfl fun p hp ↦ ?_)
  · rw [hchar, Set.indicator_of_notMem]
    exact fun hgood ↦ hp ((E.mem_goodReductionPrimes).mpr
      ⟨Nat.le_of_mem_primesLE (mem_subtype.mp hpQ), hgood⟩)
  · rw [hchar, Set.indicator_of_mem ((E.mem_goodReductionPrimes).mp hp).2]

variable [E.IsElliptic]

/-- All but a bounded number of the `π(x)` primes up to `x` are good. -/
theorem exists_primeCounting_le_card_goodReductionPrimes_add :
    ∃ B : ℕ, ∀ x, Nat.primeCounting x ≤ #(E.goodReductionPrimes x) + B := by
  classical
  refine ⟨#E.finite_not_hasGoodReductionAt.toFinset, fun x ↦ ?_⟩
  let Q : Finset Nat.Primes := (range (x + 1)).subtype Nat.Prime
  have hbad : Q \ E.goodReductionPrimes x ⊆ E.finite_not_hasGoodReductionAt.toFinset :=
    fun p hp ↦ by
      obtain ⟨hpQ, hpg⟩ := Finset.mem_sdiff.mp hp
      have hpx : (p : ℕ) ≤ x := Nat.lt_succ_iff.mp (mem_range.mp (mem_subtype.mp hpQ))
      exact (Set.Finite.mem_toFinset _).mpr fun hgood ↦
        hpg ((E.mem_goodReductionPrimes).mpr ⟨hpx, hgood⟩)
  calc Nat.primeCounting x = #Q := by
        rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
        exact (card_subtype _ _).symm
    _ ≤ #(Q \ E.goodReductionPrimes x) + #(E.goodReductionPrimes x) := card_le_card_sdiff_add_card
    _ ≤ #E.finite_not_hasGoodReductionAt.toFinset + #(E.goodReductionPrimes x) :=
      Nat.add_le_add_right (card_le_card hbad) _
    _ = _ := add_comm _ _

/-- **The prime number theorem for the good primes** of an elliptic curve over `ℚ`: their number
up to `x` is `x / log x + o(x / log x)`, since only finitely many primes are bad. -/
theorem tendsto_card_goodReductionPrimes_mul_log_div :
    Tendsto (fun x : ℕ ↦ (#(E.goodReductionPrimes x) : ℝ) * Real.log x / x) atTop (𝓝 1) := by
  obtain ⟨B, hB⟩ := E.exists_primeCounting_le_card_goodReductionPrimes_add
  -- the prime number theorem along the natural numbers
  have hπ : Tendsto (fun x : ℕ ↦ (Nat.primeCounting x : ℝ) * Real.log x / x) atTop (𝓝 1) := by
    have h := (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_ne_zero (by linarith) (Real.log_pos hx).ne')).mp Nat.isEquivalent_primeCounting
    refine (h.comp tendsto_natCast_atTop_atTop).congr fun x ↦ ?_
    simp [div_div_eq_mul_div]
  -- the at most `B` bad primes up to `x` are negligible
  have hbad : Tendsto (fun x : ℕ ↦ ((Nat.primeCounting x : ℝ) - #(E.goodReductionPrimes x)) *
      Real.log x / x) atTop (𝓝 0) := by
    have hlog : Tendsto (fun x : ℕ ↦ (B : ℝ) * (Real.log x / x)) atTop (𝓝 0) := by
      simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (B : ℝ)
    refine squeeze_zero' ?_ ?_ hlog
    · refine .of_forall fun x ↦ ?_
      have : (#(E.goodReductionPrimes x) : ℝ) ≤ Nat.primeCounting x := by
        exact_mod_cast E.card_goodReductionPrimes_le_primeCounting x
      have : (0 : ℝ) ≤ Nat.primeCounting x - #(E.goodReductionPrimes x) := by linarith
      positivity
    · filter_upwards [eventually_ge_atTop 1] with x hx
      have hl : 0 ≤ Real.log x / x := div_nonneg (Real.log_nonneg (by exact_mod_cast hx))
        (Nat.cast_nonneg _)
      have : (Nat.primeCounting x : ℝ) - #(E.goodReductionPrimes x) ≤ B := by
        rw [sub_le_iff_le_add']
        exact_mod_cast hB x
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right this hl
  refine (sub_zero (1 : ℝ) ▸ hπ.sub hbad).congr fun x ↦ ?_
  ring

variable {E} in
/-- **The averages of a symmetric-power character from its `L`-function.** If the Euler product
over the good primes of the `m`-th symmetric power of `E`, in the unitary normalization
`∏_{p good} symPowerEulerFactor m (e^{iθ_p}) (e^{-iθ_p}) (p^{-s})⁻¹` (that is,
`L^S(Sym^m E, s + m/2)`), is a function `L` holomorphic and nonvanishing at every point of the
closed half-plane `Re s ≥ 1`, then the averages of `U_m(cos θ_p)` over the good primes `p ≤ x`
tend to `0`. -/
theorem tendsto_chebyshevU_average_of_hasProd_symPowerEulerFactor {m : ℕ} {L : ℂ → ℂ}
    (hL : ∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ L s) (hL0 : ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0)
    (hprod : ∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes ↦
      {p | E.HasGoodReductionAt p}.mulIndicator (fun p ↦ (symPowerEulerFactor m
        (cexp (E.frobeniusAngle p * I)) (cexp (-(E.frobeniusAngle p * I)))
        ((p : ℂ) ^ (-s)))⁻¹) p) (L s)) :
    Tendsto (fun x : ℕ ↦ (∑ p ∈ E.goodReductionPrimes x,
      (Chebyshev.U ℝ m).eval (Real.cos (E.frobeniusAngle p))) / #(E.goodReductionPrimes x))
      atTop (𝓝 0) := by
  have h := tendsto_sum_mul_log_div_of_hasProd_eulerFactor (E.norm_symPowerSatake_le m) (c := 0)
    hL hL0 fun s hs ↦ by simpa [inv_prod_one_sub_symPowerSatake] using hprod s hs
  -- so `∑_{p ≤ x good} U_m(cos θ_p) = o(x / log x)`, while the good primes number `~ x / log x`
  have hreal : Tendsto (fun x : ℕ ↦ (∑ p ∈ E.goodReductionPrimes x,
      (Chebyshev.U ℝ m).eval (Real.cos (E.frobeniusAngle p))) * Real.log x / x) atTop (𝓝 0) := by
    have h' := (Complex.continuous_re.tendsto _).comp (h.comp tendsto_natCast_atTop_atTop)
    rw [Int.cast_zero, Complex.zero_re] at h'
    refine h'.congr fun x ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, Nat.floor_natCast,
      sum_primesLE_sum_symPowerSatake, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      Complex.ofReal_re]
  have hlim := hreal.div E.tendsto_card_goodReductionPrimes_mul_log_div one_ne_zero
  rw [zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have ht : Real.log x / x ≠ 0 :=
    div_ne_zero (Real.log_pos (by exact_mod_cast hx)).ne' (by positivity)
  rw [Pi.div_apply, mul_div_assoc, mul_div_assoc (#(E.goodReductionPrimes x) : ℝ),
    mul_div_mul_right _ _ ht]

/-- **The Sato–Tate theorem from the symmetric-power `L`-functions** (Kedlaya, Theorem 24.5;
Serre). Suppose that for every `m ≥ 1` the Euler product over the good primes of the `m`-th
symmetric power of `E` in the unitary normalization,
`∏_{p good} symPowerEulerFactor m (e^{iθ_p}) (e^{-iθ_p}) (p^{-s})⁻¹`, is a function holomorphic
and nonvanishing at every point of the closed half-plane `Re s ≥ 1`. Then the Frobenius angles of
`E` are equidistributed in `[0, π]` for the measure `(2/π) sin² θ dθ`. -/
theorem tendsto_frobeniusAngle_average_of_hasProd_symPowerEulerFactor
    (h : ∀ m : ℕ, m ≠ 0 → ∃ L : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ L s ∧ L s ≠ 0) ∧
      ∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes ↦
        {p | E.HasGoodReductionAt p}.mulIndicator (fun p ↦ (symPowerEulerFactor m
          (cexp (E.frobeniusAngle p * I)) (cexp (-(E.frobeniusAngle p * I)))
          ((p : ℂ) ^ (-s)))⁻¹) p) (L s))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 Real.pi)) :
    Tendsto (fun x : ℕ ↦
      (∑ p ∈ E.goodReductionPrimes x, f (E.frobeniusAngle p)) / #(E.goodReductionPrimes x))
      atTop (𝓝 ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f θ * Real.sin θ ^ 2)) := by
  refine (E.tendsto_frobeniusAngle_average_iff.mpr fun m hm ↦ ?_) f hf
  obtain ⟨L, hL, hprod⟩ := h m hm
  exact tendsto_chebyshevU_average_of_hasProd_symPowerEulerFactor (fun s hs ↦ (hL s hs).1)
    (fun s hs ↦ (hL s hs).2) hprod

end WeierstrassCurve
