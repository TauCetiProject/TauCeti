/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.EulerProduct.SymPower
public import TauCeti.NumberTheory.SatoTate.WeylCriterion
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GoodPrimes.Counting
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
`TauCeti.tendsto_sum_primesLE_mul_log_div_of_hasProd_inv_prod_one_sub` with `c = 0` gives
`∑_{p ≤ x good} U_m(cos θ_p) = o(x / log x)`. By the prime number theorem the number of good
primes up to `x` is `x / log x + o(x / log x)`
(`WeierstrassCurve.tendsto_card_goodReductionPrimes_mul_log_div`), so the averages of
`U_m(cos θ_p)` tend to `0`, and the Weyl criterion
`WeierstrassCurve.tendsto_frobeniusAngle_average_iff` concludes.

For a non-CM elliptic curve the hypothesis follows from the potential automorphy of its symmetric
powers, through Brauer's induction theorem and the analytic properties of automorphic
`L`-functions; it is not proved here.

## Main results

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
      exact SU2.sum_exp_mul_exp_neg_eq_chebyshevU m (E.frobeniusAngle p)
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
  have h := tendsto_sum_primesLE_mul_log_div_of_hasProd_inv_prod_one_sub
    (E.norm_symPowerSatake_le m) (c := 0) hL hL0 fun s hs ↦ by
      simpa [inv_prod_one_sub_symPowerSatake] using hprod s hs
  -- so `∑_{p ≤ x good} U_m(cos θ_p) = o(x / log x)`, while the good primes number `~ x / log x`
  have hreal : Tendsto (fun x : ℕ ↦ (∑ p ∈ E.goodReductionPrimes x,
      (Chebyshev.U ℝ m).eval (Real.cos (E.frobeniusAngle p))) * Real.log x / x) atTop (𝓝 0) := by
    have h' := (Complex.continuous_re.tendsto _).comp (h.comp tendsto_natCast_atTop_atTop)
    rw [Int.cast_zero, Complex.zero_re] at h'
    refine h'.congr fun x ↦ ?_
    simp only [Function.comp_apply, Nat.floor_natCast, sum_primesLE_sum_symPowerSatake]
    norm_cast
  have hlim := hreal.div E.tendsto_card_goodReductionPrimes_mul_log_div one_ne_zero
  rw [zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have ht : Real.log x / x ≠ 0 :=
    div_ne_zero (Real.log_pos (by exact_mod_cast hx)).ne' (by positivity)
  rw [Pi.div_apply, mul_div_assoc, mul_div_assoc (#(E.goodReductionPrimes x) : ℝ)]
  exact mul_div_mul_right _ _ ht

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
