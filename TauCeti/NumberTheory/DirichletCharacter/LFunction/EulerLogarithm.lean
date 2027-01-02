/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.PrimeSum
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Weight.Rat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# Prime Dirichlet sums of nontrivial Dirichlet characters and Eisenstein trace moments

For a nontrivial Dirichlet character `χ : DirichletCharacter ℂ N` (`N ≠ 0`, `χ ≠ 1`), the
Dirichlet `L`-function `L(s, χ)` is entire and nonzero at `s = 1`. Transporting `χ` to a unitary
ideal weight over `ℚ` via `RayClassCharacter.ratDirichletEquiv` and applying the prime-sum bound
`TauCeti.MultiplicativeIdealWeight.exists_norm_primeSum_le` shows that the prime Dirichlet sum
`∑_p χ(p) p⁻ˢ` stays bounded as `s → 1⁺` (`DirichletCharacter.tsum_prime_rpow_isBigO`).

For two distinct Dirichlet characters `χ₁ ≠ χ₂` modulo `N`, expanding
`|χ₁(q) + χ₂(q)|² = 2 + 2 Re ((χ₁ χ₂⁻¹)(q))` at every prime `q ∤ N` combines the all-prime
estimate `∑_{q ∤ N} q⁻ˢ = log (1 / (s - 1)) + O(1)` with the boundedness of the nontrivial
character sum for `χ₁ χ₂⁻¹ ≠ 1`, yielding
`∑_{q ∤ N} |χ₁(q) + χ₂(q)|² q⁻ˢ = 2 log (1 / (s - 1)) + O(1)` as `s → 1⁺`
(`DirichletCharacter.tsum_prime_coprime_norm_sq_add_sub_two_mul_log_isBigO`). This supplies the
weight-one Eisenstein comparison against the cuspidal prime-moment bound `log (1 / (s - 1)) + O(1)`,
illustrated at the end of the file for `1 + χ₋₃` modulo `3`.

## Main results

* `TauCeti.tsum_primes_rpow_sub_log_one_div_sub_one_isBigO` and
  `TauCeti.tsum_primes_coprime_rpow_sub_log_one_div_sub_one_isBigO`: over rational primes (and over
  primes coprime to `N ≠ 0`), `∑ p⁻ˢ = log (1 / (s - 1)) + O(1)` as `s → 1⁺`.
* `DirichletCharacter.exists_norm_tsum_prime_rpow_le` and
  `DirichletCharacter.tsum_prime_rpow_isBigO`: for `χ ≠ 1`, `∑_p χ(p) p⁻ˢ = O(1)` as `s → 1⁺`.
* `DirichletCharacter.tsum_prime_coprime_norm_sq_add_sub_two_mul_log_isBigO`: for distinct
  Dirichlet characters `χ₁ ≠ χ₂` modulo `N ≠ 0`,
  `∑_{q ∤ N} |χ₁(q) + χ₂(q)|² q⁻ˢ = 2 log (1 / (s - 1)) + O(1)` as `s → 1⁺`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. ÉNS (4) **7** (1974),
  507–530, §5.2.
* J.-P. Serre, *A Course in Arithmetic*, Chapter VI, §4.
-/

public section

open Filter Asymptotics NumberField IsDedekindDomain
open scoped Topology ComplexConjugate NumberField

namespace TauCeti

/-- **All-prime Dirichlet sum over `Nat.Primes`.** As `s → 1⁺`,
`∑_p p⁻ˢ = log (1 / (s - 1)) + O(1)`. -/
theorem tsum_primes_rpow_sub_log_one_div_sub_one_isBigO :
    (fun s : ℝ ↦ (∑' p : Nat.Primes, (p.val : ℝ) ^ (-s)) - Real.log (1 / (s - 1))) =O[𝓝[>] 1]
      fun _ ↦ (1 : ℝ) := by
  have heq (s : ℝ) : (Set.univ : Set (HeightOneSpectrum (𝓞 ℚ))).primeIdealZetaSum s =
      ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s) := by
    rw [NumberField.Set.primeIdealZetaSum_def,
      tsum_univ (f := fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-s)),
      ← (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).tsum_eq
        fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-s)]
    exact tsum_congr fun v ↦ by
      rw [Rat.HeightOneSpectrum.coe_primesEquiv, ← Rat.HeightOneSpectrum.absNorm_asIdeal]
  simpa only [heq] using primeIdealZetaSum_univ_sub_log_one_div_sub_one_isBigO (K := ℚ)

/-- At any real `s > 1`, removing the primes dividing `N ≠ 0` changes the prime Dirichlet sum by
at most `N.primeFactors.card`. -/
private theorem abs_tsum_primes_coprime_sub_tsum_primes_le (N : ℕ) [NeZero N] {s : ℝ}
    (hs : 1 < s) :
    |(∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}, (q.val : ℝ) ^ (-s)) -
      (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s))| ≤ (N.primeFactors.card : ℝ) := by
  have hsum : Summable fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-s) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  let P : Set Nat.Primes := {p : Nat.Primes | Nat.Coprime (p : ℕ) N}
  let e : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ≃ P :=
    { toFun := fun q ↦ ⟨⟨q.val, q.property.1⟩, q.property.2⟩
      invFun := fun p ↦ ⟨p.val, p.val.prop, p.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcop : (∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}, (q.val : ℝ) ^ (-s)) =
      ∑' p : P, ((p.val : ℕ) : ℝ) ^ (-s) :=
    e.tsum_eq fun p ↦ ((p.val : ℕ) : ℝ) ^ (-s)
  have hsplit := hsum.tsum_subtype_add_tsum_subtype_compl P
  have hsub : (∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}, (q.val : ℝ) ^ (-s)) -
      (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s)) =
      -(∑' p : (Pᶜ : Set Nat.Primes), ((p.val : ℕ) : ℝ) ^ (-s)) := by
    rw [hcop, ← hsplit]; ring
  rw [hsub, abs_neg, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
  let f : (Pᶜ : Set Nat.Primes) → N.primeFactors := fun p ↦
    ⟨p.val, Nat.mem_primeFactors.mpr ⟨p.val.prop,
      p.val.prop.coprime_iff_not_dvd.not_left.mp p.property, NeZero.ne N⟩⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : N.primeFactors ↦ (x : ℕ)) h))
  let _ : Fintype (Pᶜ : Set Nat.Primes) := Fintype.ofInjective f hf_inj
  rw [tsum_fintype]
  calc ∑ p : (Pᶜ : Set Nat.Primes), ((p.val : ℕ) : ℝ) ^ (-s)
      ≤ ∑ _p : (Pᶜ : Set Nat.Primes), (1 : ℝ) := Finset.sum_le_sum fun p _ ↦
        Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast p.val.prop.one_lt.le) (by linarith)
    _ = (Fintype.card (Pᶜ : Set Nat.Primes) : ℝ) := by simp
    _ ≤ (Fintype.card N.primeFactors : ℝ) := by
        exact_mod_cast Fintype.card_le_of_injective f hf_inj
    _ = (N.primeFactors.card : ℝ) := by simp

/-- **Prime Dirichlet sum away from `N`.** For `N ≠ 0`, as `s → 1⁺`,
`∑_{q ∤ N} q⁻ˢ = log (1 / (s - 1)) + O(1)`. -/
theorem tsum_primes_coprime_rpow_sub_log_one_div_sub_one_isBigO (N : ℕ) [NeZero N] :
    (fun s : ℝ ↦ (∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}, (q.val : ℝ) ^ (-s)) -
      Real.log (1 / (s - 1))) =O[𝓝[>] 1] fun _ ↦ (1 : ℝ) := by
  have hdiff :
      (fun s : ℝ ↦ (∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}, (q.val : ℝ) ^ (-s)) -
        (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s))) =O[𝓝[>] 1] fun _ ↦ (1 : ℝ) :=
    IsBigO.of_bound (N.primeFactors.card : ℝ) <| by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      simpa [Real.norm_eq_abs] using abs_tsum_primes_coprime_sub_tsum_primes_le N hs
  have hcomb := hdiff.add tsum_primes_rpow_sub_log_one_div_sub_one_isBigO
  simpa only [sub_add_sub_cancel] using hcomb

end TauCeti

namespace DirichletCharacter

open TauCeti TauCeti.GlobalNumberFields

/-- **Boundedness of the prime Dirichlet sum of a nontrivial Dirichlet character.** For any
`χ ≠ 1` modulo `N`, `∑_p χ(p) p⁻ˢ` remains bounded as `s → 1⁺`. -/
theorem exists_norm_tsum_prime_rpow_le {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ B : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1,
      ‖∑' p : Nat.Primes, χ p * ((p : ℕ) : ℂ) ^ (-(s : ℂ))‖ ≤ B := by
  rcases eq_or_ne N 0 with rfl | hN
  · refine ⟨0, Eventually.of_forall fun s ↦ ?_⟩
    have hzero (p : Nat.Primes) : χ (p : ℕ) = 0 :=
      MulChar.map_nonunit χ (by
        rw [ZMod.isUnit_iff_coprime, Nat.coprime_zero_right]
        exact p.prop.ne_one)
    simp [hzero]
  have : NeZero N := ⟨hN⟩
  let η := (ratDirichletEquiv N hN).symm χ
  let w := η.toMultiplicativeIdealWeight
  have hw : ∀ I : Ideal (𝓞 ℚ), ‖w I‖ ≤ 1 := fun I ↦ by
    simpa [w] using η.toUnitaryIdealWeight.norm_le_one I
  have hCL : ∀ z : ℂ, 1 < z.re →
      χ.LFunction z = LSeries (normCoeff ℚ w.toIdealArithmeticFunction) z := by
    intro z hz
    rw [χ.LFunction_eq_LSeries hz]
    have hL := RayClassCharacter.LSeries_ratDirichletEquiv_symm hN χ z
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      RayClassCharacter.val_toUnitaryIdealWeight] at hL
    exact hL.symm
  obtain ⟨B, hB⟩ := MultiplicativeIdealWeight.exists_norm_primeSum_le hw
    ((differentiable_LFunction hχ).analyticAt 1) (LFunction_apply_one_ne_zero hχ) hCL
  refine ⟨B, ?_⟩
  filter_upwards [hB] with s hs
  have hsum : w.primeSum s = ∑' p : Nat.Primes, χ p * ((p : ℕ) : ℂ) ^ (-(s : ℂ)) := by
    rw [MultiplicativeIdealWeight.primeSum_def,
      ← (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).tsum_eq
        fun p : Nat.Primes ↦ χ p * ((p : ℕ) : ℂ) ^ (-(s : ℂ))]
    refine tsum_congr fun v ↦ ?_
    have hηv : w v.asIdeal = χ (Ideal.absNorm v.asIdeal) := by
      rw [RayClassCharacter.toMultiplicativeIdealWeight_eq_toDirichletCharacter_absNorm η v.ne_bot]
      simp [η]
    rw [hηv, Rat.HeightOneSpectrum.coe_primesEquiv, ← Rat.HeightOneSpectrum.absNorm_asIdeal,
      Complex.cpow_neg, div_eq_mul_inv]
  rwa [← hsum]

/-- **Asymptotic boundedness of the prime Dirichlet sum of a nontrivial character.** For any
`χ ≠ 1` modulo `N`, `∑_p χ(p) p⁻ˢ = O(1)` as `s → 1⁺`. -/
theorem tsum_prime_rpow_isBigO {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    (fun s : ℝ ↦ ∑' p : Nat.Primes, χ p * ((p : ℕ) : ℂ) ^ (-(s : ℂ))) =O[𝓝[>] 1]
      fun _ ↦ (1 : ℝ) := by
  obtain ⟨B, hB⟩ := exists_norm_tsum_prime_rpow_le hχ
  exact IsBigO.of_bound B (hB.mono fun s hs ↦ by simpa using hs)

/-- At an integer coprime to `N`, `‖χ₁ q + χ₂ q‖² = 2 + 2 Re ((χ₁ χ₂⁻¹) q)`. -/
private theorem norm_sq_add_eq_two_add_two_re_mul_inv {N : ℕ}
    (χ₁ χ₂ : DirichletCharacter ℂ N) {q : ℕ} (hqN : Nat.Coprime q N) :
    ‖χ₁ q + χ₂ q‖ ^ 2 = 2 + 2 * ((χ₁ * χ₂⁻¹) q).re := by
  have hu : IsUnit (q : ZMod N) := (ZMod.isUnit_iff_coprime _ _).mpr hqN
  have h1 : ‖χ₁ q‖ = 1 := hu.unit_spec ▸ χ₁.unit_norm_eq_one hu.unit
  have h2 : ‖χ₂ q‖ = 1 := hu.unit_spec ▸ χ₂.unit_norm_eq_one hu.unit
  have hinv : conj (χ₂ q) = χ₂⁻¹ q := by
    rw [MulChar.inv_apply_eq_inv', Complex.inv_eq_conj h2]
  have hC : ((‖χ₁ q + χ₂ q‖ ^ 2 : ℝ) : ℂ) =
      2 + (χ₁ * χ₂⁻¹) q + conj ((χ₁ * χ₂⁻¹) q) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_add]
    have hm1 : χ₁ q * conj (χ₁ q) = 1 := by rw [Complex.mul_conj', h1]; norm_num
    have hm2 : χ₂ q * conj (χ₂ q) = 1 := by rw [Complex.mul_conj', h2]; norm_num
    have hcross : χ₁ q * conj (χ₂ q) = (χ₁ * χ₂⁻¹) q := by rw [MulChar.mul_apply, hinv]
    have hcross' : χ₂ q * conj (χ₁ q) = conj ((χ₁ * χ₂⁻¹) q) := by
      rw [← hcross, map_mul, Complex.conj_conj, mul_comm]
    linear_combination hm1 + hm2 + hcross + hcross'
  have hre := congrArg Complex.re hC
  simp only [Complex.ofReal_re, Complex.add_re, Complex.re_ofNat, Complex.conj_re] at hre
  linarith

/-- The real part of `∑_p ψ(p) p⁻ˢ` for a Dirichlet character `ψ` modulo `N` agrees with the
sum over primes coprime to `N`, since `ψ` vanishes on primes dividing `N`. -/
private theorem re_tsum_prime_rpow_eq_coprime {N : ℕ} (ψ : DirichletCharacter ℂ N)
    {s : ℝ} (hs : 1 < s) :
    (∑' p : Nat.Primes, ψ (p : ℕ) * ((p : ℕ) : ℂ) ^ (-(s : ℂ))).re =
      ∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}, (ψ q.val).re * (q.val : ℝ) ^ (-s) := by
  have hsum_all : Summable fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-s) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  have hsum_char : Summable fun p : Nat.Primes ↦ ψ (p : ℕ) * ((p : ℕ) : ℂ) ^ (-(s : ℂ)) :=
    Summable.of_norm_bounded hsum_all fun p ↦ by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re, Complex.ofReal_re]
      exact mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one _ _)
  rw [Complex.re_tsum hsum_char]
  have hterm (p : Nat.Primes) :
      (ψ (p : ℕ) * ((p : ℕ) : ℂ) ^ (-(s : ℂ))).re = (ψ (p : ℕ)).re * ((p : ℕ) : ℝ) ^ (-s) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  simp_rw [hterm]
  refine (Function.Injective.tsum_eq
    (g := fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦ (⟨q.val, q.property.1⟩ : Nat.Primes))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h)) fun p hp ↦ ?_).symm
  by_contra h
  have hnd : ¬ Nat.Coprime (p : ℕ) N := fun hcop ↦ h ⟨⟨(p : ℕ), p.prop, hcop⟩, rfl⟩
  have hzero : ψ ((p : ℕ) : ZMod N) = 0 :=
    MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])
  have hne : (ψ ((p : ℕ) : ZMod N)).re * ((p : ℕ) : ℝ) ^ (-s) ≠ 0 := hp
  rw [hzero, Complex.zero_re, zero_mul] at hne
  exact hne rfl

/-- **Two-character Eisenstein trace moment.** For distinct Dirichlet characters `χ₁ ≠ χ₂` modulo
`N ≠ 0`,
`∑_{q ∤ N} |χ₁(q) + χ₂(q)|² q⁻ˢ = 2 log (1 / (s - 1)) + O(1)` as `s → 1⁺`. -/
theorem tsum_prime_coprime_norm_sq_add_sub_two_mul_log_isBigO {N : ℕ} [NeZero N]
    {χ₁ χ₂ : DirichletCharacter ℂ N} (hne : χ₁ ≠ χ₂) :
    (fun s : ℝ ↦
      (∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q N},
        ‖χ₁ q.val + χ₂ q.val‖ ^ 2 * (q.val : ℝ) ^ (-s)) - 2 * Real.log (1 / (s - 1))) =O[𝓝[>] 1]
      fun _ ↦ (1 : ℝ) := by
  let ψ : DirichletCharacter ℂ N := χ₁ * χ₂⁻¹
  have hprod_ne : ψ ≠ 1 := fun h ↦ hne (mul_inv_eq_one.mp h)
  have hchar : (fun s : ℝ ↦
      (∑' p : Nat.Primes, ψ (p : ℕ) * ((p : ℕ) : ℂ) ^ (-(s : ℂ))).re) =O[𝓝[>] 1]
      fun _ ↦ (1 : ℝ) := by
    obtain ⟨B, hB⟩ := exists_norm_tsum_prime_rpow_le hprod_ne
    exact IsBigO.of_bound B (hB.mono fun s hs ↦ by
      simpa [Real.norm_eq_abs] using (Complex.abs_re_le_norm _).trans hs)
  have hcomb := ((tsum_primes_coprime_rpow_sub_log_one_div_sub_one_isBigO N).const_mul_left 2).add
    (hchar.const_mul_left 2)
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hsum_all : Summable fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-s) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  have hsum_cop : Summable fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦ (q.val : ℝ) ^ (-s) :=
    hsum_all.comp_injective (i := fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦
      (⟨q.val, q.property.1⟩ : Nat.Primes))
      fun _ _ h ↦ Subtype.ext (congrArg (fun p : Nat.Primes ↦ (p : ℕ)) h)
  have hsum_re : Summable fun q : {q : ℕ // q.Prime ∧ Nat.Coprime q N} ↦
      (ψ q.val).re * (q.val : ℝ) ^ (-s) :=
    Summable.of_norm_bounded hsum_cop fun q ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        ((Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one _ _))
  have hpt (q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}) :
      ‖χ₁ q.val + χ₂ q.val‖ ^ 2 * (q.val : ℝ) ^ (-s) =
        2 * (q.val : ℝ) ^ (-s) + 2 * ((ψ q.val).re * (q.val : ℝ) ^ (-s)) := by
    rw [norm_sq_add_eq_two_add_two_re_mul_inv χ₁ χ₂ q.property.2]; ring
  simp_rw [hpt]
  rw [(hsum_cop.mul_left 2).tsum_add (hsum_re.mul_left 2), tsum_mul_left, tsum_mul_left,
    ← re_tsum_prime_rpow_eq_coprime ψ hs]
  ring

/-! ### Check: the weight-one Eisenstein eigensystem `1 + χ₋₃` -/

/-- For the weight-one Eisenstein eigensystem `1 + χ₋₃` modulo `3`, the prime second moment is
`2 log (1 / (s - 1)) + O(1)` as `s → 1⁺`, contrasting with the cuspidal bound
`log (1 / (s - 1)) + O(1)`. -/
example :
    let χ₃ : DirichletCharacter ℂ 3 := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)
    (fun s : ℝ ↦
      (∑' q : {q : ℕ // q.Prime ∧ Nat.Coprime q 3},
        ‖(1 : DirichletCharacter ℂ 3) q.val + χ₃ q.val‖ ^ 2 * (q.val : ℝ) ^ (-s)) -
        2 * Real.log (1 / (s - 1))) =O[𝓝[>] 1] fun _ ↦ (1 : ℝ) := by
  intro χ₃
  refine tsum_prime_coprime_norm_sq_add_sub_two_mul_log_isBigO fun h ↦ ?_
  have hval := congrArg (fun ψ : DirichletCharacter ℂ 3 ↦ ψ (2 : ZMod 3)) h
  have hu : IsUnit (2 : ZMod 3) := by decide
  have hq : quadraticChar (ZMod 3) 2 = -1 := by decide
  simp only [MulChar.one_apply hu, χ₃, MulChar.ringHomComp_apply, hq] at hval
  norm_num at hval

end DirichletCharacter
