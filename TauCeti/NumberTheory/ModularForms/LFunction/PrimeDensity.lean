/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.PrimeDensity
public import TauCeti.NumberTheory.ArithmeticFunction.HeckeEigensequence
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.MultiplicativeBound
import TauCeti.NumberTheory.ModularForms.LFunction.Basic

/-!
# The mean square of the Hecke eigenvalues at the primes

Let `f` be a cusp form of weight `k` whose `q`-expansion is a normalised Hecke eigensequence, for
example a newform, and let `λ(n) = a(n) / n ^ ((k - 1) / 2)` be its unitarily normalised
eigenvalues. By the mean-square bound `∑_{n < M} |a(n)|² = O(M ^ k)`, the series
`∑ |λ(n)|² n ^ (-s)` is `O(1 / (s - 1))` as `s → 1⁺`. As `|λ(n)|²` is multiplicative, it follows
that `|λ(p)|²` is at most `1` on average over the primes: a function on the primes that is bounded
above and at most `|λ(p)|²` at almost every `p` has prime density at most `1`
(`CuspForm.re_le_one_of_hasPrimeDensity_of_le_norm_sq`).

For a newform the mean of `|λ(p)|²` is in fact equal to `1`; this is not proved here. The upper
bound is enough to distinguish the form from an Eisenstein series, for which the mean is at least
`2`.

## References

* R. A. Rankin, *Contributions to the theory of Ramanujan's function `τ(n)` and similar
  arithmetical functions, II*, Proc. Cambridge Philos. Soc. 35 (1939).
* D. Bump, *Automorphic Forms and Representations* (1997), §1.6.
-/

public section

open Filter IsDedekindDomain NumberField TauCeti Topology UpperHalfPlane

namespace CuspForm

variable {k : ℤ} {Γ : Subgroup (GL (Fin 2) ℝ)}
variable {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k]

/-- The Rankin–Selberg series in the unitary normalisation. -/
private theorem norm_sq_div_rpow_div_rpow_eq (f : F) (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) (s : ℝ)
    (n : ℕ) :
    ‖(qExpansion 1 f).coeff n / ((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ)‖ ^ 2 / (n : ℝ) ^ s =
      ‖(qExpansion 1 f).coeff n‖ ^ 2 / (n : ℝ) ^ (k + s - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [CuspFormClass.qExpansion_coeff_zero f one_pos hΓ]
  have hn' : (0 : ℝ) < n := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
    Real.rpow_div_two_sq hn'.le, div_div, ← Real.rpow_add hn']
  ring_nf

/-- **The mean square of the Hecke eigenvalues at the primes is at most one.** Let `f` be a cusp
form of weight `k` for an arithmetic group containing `z ↦ z + 1`, whose `q`-expansion is a
normalised Hecke eigensequence. If `a` is a function on the primes with prime density `l`, and
`Re a` is bounded above and at most `|a_p(f) / p ^ ((k - 1) / 2)|²` at almost every prime `p`,
then `Re l ≤ 1`. -/
theorem re_le_one_of_hasPrimeDensity_of_le_norm_sq [Γ.IsArithmetic] (f : F)
    (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) {e : ℕ → ℂ}
    (he : IsHeckeEigensequence e fun n ↦ (qExpansion 1 f).coeff n)
    {a : HeightOneSpectrum (𝓞 ℚ) → ℂ} {l : ℂ} (ha : HasPrimeDensity a l) {B : ℝ}
    (haB : ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in cofinite, (a v).re ≤ B)
    (haf : ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in cofinite, (a v).re ≤
      ‖(qExpansion 1 f).coeff (Ideal.absNorm v.asIdeal) /
        ((Ideal.absNorm v.asIdeal : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ)‖ ^ 2) :
    l.re ≤ 1 := by
  refine ha.re_le_of_le_multiplicative (g := fun n ↦
    ‖(qExpansion 1 f).coeff n / ((n : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ)‖ ^ 2)
    (by simp [he.apply_one]) (fun {m n} hmn ↦ ?_) (fun n ↦ sq_nonneg _) (fun s hs ↦ ?_) ?_ haB haf
  · rw [he.apply_mul_of_coprime hmn, Nat.cast_mul, Real.mul_rpow m.cast_nonneg n.cast_nonneg,
      Complex.ofReal_mul, mul_div_mul_comm, norm_mul, mul_pow]
  · simpa only [norm_sq_div_rpow_div_rpow_eq f hΓ] using
      summable_norm_sq_qExpansion_coeff_div_rpow f one_pos hΓ hs
  · simpa only [norm_sq_div_rpow_div_rpow_eq f hΓ, Real.rpow_neg_one] using
      tsum_norm_sq_qExpansion_coeff_div_rpow_isBigO f one_pos hΓ

end CuspForm
