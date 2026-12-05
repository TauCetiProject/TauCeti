/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.Quadratic.TwistSelection
import TauCeti.Analysis.Asymptotics.Sum.ThresholdCount
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.CoprimeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LegendreTwist
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LSeries.Quadratic.JacobiMeanSquare
import TauCeti.NumberTheory.LSeries.Quadratic.TailComparison
import TauCeti.NumberTheory.LSeries.Quadratic.ThetaTail.MeanSquare
import TauCeti.NumberTheory.LSeries.Quadratic.ThetaTail.ZeroDetection

/-!
# Zero density for Legendre twists in a fixed box

A zero to the right of `1/2` forces a large Gaussian theta tail for the primitive
character of the twist. For primes `d ≡ 7 mod 8`, quadratic reciprocity lets us pay
for these tails out of the sum over Jacobi numerators. This gives a power saving in
the count of bad primes in a fixed residue class whose primes are coprime to the modulus.

The argument follows `New.zero_density_quadTwist` in `grh/src/Lib/Analytic/QuadraticTwist.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision
`72fead102f663d5c7a407964a13dc0cf9d977207`, which uses the real-character mean-value
method of Jutila and Heath-Brown with a Pólya–Vinogradov bound.
-/

public section

open Asymptotics DirichletCharacter Filter MeasureTheory Set
open scoped Nat

namespace TauCeti

/-- For primes `d ≡ 7 mod 8` coprime to the base level, a zero of a Legendre twist
forces a large Jacobi theta tail for the inducing primitive base character. -/
private theorem eventually_rpow_lt_legendreTwist_primitive_thetaTail
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (j : Fin 2)
    (hj : -χ.primitiveCharacter (-1) = (-1) ^ j.val) (H : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ {d : ℕ} [Fact d.Prime], q.Coprime d → d % 8 = 7 →
      (q : ℝ) * d ≤ T ^ 2 → ∀ {s : ℂ}, 1 / 2 + 9 * δ ≤ s.re → |s.im| ≤ H →
      (χ.legendreTwist d).LFunction s = 0 →
      T ^ (2 * δ) < quadraticTwistGaussianThetaTailIntegral j
        (fun n ↦ χ.primitiveCharacter n * jacobiSym (-(d : ℤ)) (ordCompl[2] n)) T := by
  let ψ := χ.primitiveCharacter
  filter_upwards [eventually_rpow_lt_quadraticTwistGaussianThetaTailIntegral j H hδ]
    with T hdetect d hd hcop hmod hsize s hs him hz
  have hd₂ : d ≠ 2 := by omega
  have hψcop := hcop.of_dvd_left χ.conductor_dvd_level
  have hn := ψ.legendreTwist_ne_one d hd₂ hψcop
  have hp : (ψ.legendreTwist d).IsPrimitive := by
    let η : DirichletCharacter ℂ d := (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)
    have he : coprimeLevelEquiv hψcop (ψ, η) = ψ.legendreTwist d := by
      rw [coprimeLevelEquiv_apply, legendreTwist_def]
    have hη : η.IsPrimitive := by
      apply isPrimitive_of_ne_one_of_prime hd.out
      exact quadraticChar_ringHomComp_ne_one (by simp) hd₂
    rw [← he, isPrimitive_iff_coprimeLevelEquiv_symm hψcop, MulEquiv.symm_apply_apply]
    exact ⟨χ.primitiveCharacter_isPrimitive, hη⟩
  have hpar : ψ.legendreTwist d (-1) = (-1 : ℂ) ^ j.val :=
    (ψ.legendreTwist_apply_neg_one d (by omega)).trans hj
  have hcond : (χ.conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  have hN : ((χ.conductor * d : ℕ) : ℝ) ≤ T ^ 2 := by
    push_cast
    exact (mul_le_mul_of_nonneg_right hcond (Nat.cast_nonneg d)).trans hsize
  have hlevel : χ.legendreTwist d = changeLevel
      (Nat.mul_dvd_mul_right χ.conductor_dvd_level d) (ψ.legendreTwist d) := by
    rw [← legendreTwist_changeLevel χ.conductor_dvd_level, changeLevel_primitiveCharacter]
  rw [hlevel, LFunction_changeLevel_eq_zero_iff _ _ (by linarith) (.inl hn)] at hz
  rw [← ψ.quadraticTwistGaussianThetaTailIntegral_legendreTwist hmod]
  exact hdetect hp hn hpar hN hs him hz

/-- For a residue class whose primes are coprime to the modulus and `7` modulo `8`, the
number of primes at most `x` for which some Legendre twist vanishes in `Re s ≥ 1/2 + 9δ`,
`|Im s| ≤ H` is `O(x^(1 - δ/2))`. The box and the progression are fixed as `x` tends to infinity. -/
theorem isBigO_ncard_quadraticTwistBadPrimes {q : ℕ} [NeZero q] {a : ZMod q}
    (hprime : ∀ d : ℕ, d.Prime → (d : ZMod q) = a → q.Coprime d ∧ d % 8 = 7)
    (H : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (fun x : ℝ ↦ ({d ∈ quadraticTwistBadPrimes a (1 / 2 + 9 * δ) H | (d : ℝ) ≤ x}.ncard : ℝ))
      =O[atTop] (· ^ (1 - δ / 2)) := by
  let S := quadraticTwistBadPrimes a (1 / 2 + 9 * δ) H
  have hparity (χ : DirichletCharacter ℂ q) :
      ∃ j : Fin 2, -χ.primitiveCharacter (-1) = (-1 : ℂ) ^ j.val := by
    rcases χ.primitiveCharacter.even_or_odd with he | ho
    · exact ⟨1, by simpa using congrArg Neg.neg he⟩
    · exact ⟨0, by simpa using congrArg Neg.neg ho⟩
  choose j hj using hparity
  let w (χ : DirichletCharacter ℂ q) (T : ℝ) (d : ℕ) :=
    quadraticTwistGaussianThetaTailIntegral (j χ)
      (fun n ↦ χ.primitiveCharacter n * jacobiSym (-(d : ℤ)) (ordCompl[2] n)) T
  have havg (χ : DirichletCharacter ℂ q) :
      (fun T : ℝ ↦ ∑ d ∈ Finset.Icc 1 ⌊T ^ 2⌋₊, w χ T d) =O[atTop] (· ^ (2 + δ)) := by
    obtain ⟨D, _, hD⟩ := exists_sum_norm_gaussianThetaSeries_jacobiSym_sq_le_cutoff (j χ) hδ
    refine IsBigO.of_bound (2 * √D / δ) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hnonneg : 0 ≤ ∑ d ∈ Finset.Icc 1 ⌊T ^ 2⌋₊, w χ T d :=
      Finset.sum_nonneg fun _ _ ↦ quadraticTwistGaussianThetaTailIntegral_nonneg T
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.rpow_nonneg hT.le _)]
    exact sum_quadraticTwistGaussianThetaTailIntegral_jacobiSym_le
      (c := fun n ↦ χ.primitiveCharacter n) hT hδ
      (fun n : ℕ+ ↦ χ.primitiveCharacter.norm_le_one (n : ℕ))
      (fun b hb ↦ (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ hD b hb hT.le hu.le)
  have hdetect : ∀ᶠ T : ℝ in atTop, ∀ d ∈ S, 1 ≤ d → (q : ℝ) * d ≤ T ^ 2 →
      ∃ χ, T ^ (2 * δ) ≤ w χ T d := by
    filter_upwards [eventually_all.mpr fun χ ↦
      eventually_rpow_lt_legendreTwist_primitive_thetaTail χ (j χ) (hj χ) H hδ]
      with T hT d hd _ hsize
    obtain ⟨hda, hp, χ, s, hs, him, hz⟩ := mem_quadraticTwistBadPrimes_iff.mp hd
    obtain ⟨hcop, hmod⟩ := hprime d hp hda
    let : Fact d.Prime := ⟨hp⟩
    rw [LFunction_mul_jacobiChar_eq_legendreTwist χ hcop] at hz
    exact ⟨χ, (hT χ hcop hmod hsize hs him hz).le⟩
  have hcount := S.isBigO_ncard_of_threshold_sums w (q : ℝ) (2 + δ) (2 * δ)
    (Eventually.of_forall fun T _ _ _ ↦ quadraticTwistGaussianThetaTailIntegral_nonneg T)
    havg hdetect
  have hset (x : ℝ) : {d ∈ S | 1 ≤ d ∧ (d : ℝ) ≤ x} = {d ∈ S | (d : ℝ) ≤ x} := by
    refine Set.ext fun d ↦ ⟨fun hd ↦ ⟨hd.1, hd.2.2⟩, fun hd ↦ ?_⟩
    obtain ⟨_, hp, _⟩ := mem_quadraticTwistBadPrimes_iff.mp hd.1
    exact ⟨hd.1, hp.pos, hd.2⟩
  have hexp : (2 + δ - 2 * δ) / 2 = 1 - δ / 2 := by ring
  simpa only [hset, S, hexp] using hcount

end TauCeti
