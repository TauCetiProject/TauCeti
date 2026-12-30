/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.PrimeDensity
import Mathlib.NumberTheory.EulerProduct.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# Prime densities below a multiplicative function

Let `g : ℕ → ℝ` be nonnegative and multiplicative, and suppose that its Dirichlet series
`D(s) = ∑ g(n) n ^ (-s)` converges for `s > 1` and is `O((s - 1) ^ (-c))` as `s → 1⁺`. A function
`a` on the rational primes that is bounded above and at most `g(p)` at almost every prime `p` then
has prime density at most `c`, if it has a prime density
(`TauCeti.HasPrimeDensity.re_le_of_le_multiplicative`).

Indeed the factor of `D(s)` at `p` is at least `1 + g(p) p ^ (-s)`, so that

`∑_p a(p) p ^ (-s) ≤ ∑_p log (1 + g(p) p ^ (-s)) + O(1) ≤ log D(s) + O(1)`,

and `log D(s) ≤ c log (1 / (s - 1)) + O(1)`.

For example, `g(n) = |λ(n)|²` with the normalised Hecke eigenvalues `λ(n)` of a newform has `c = 1`,
by the mean-square bound for its Fourier coefficients.
-/

public section

open Filter IsDedekindDomain NumberField Topology

namespace TauCeti

variable {g : ℕ → ℝ} {a : HeightOneSpectrum (𝓞 ℚ) → ℂ}

/-- For a nonnegative multiplicative function, the product of the first two terms of finitely many
Euler factors is at most the Dirichlet series. -/
private theorem prod_one_add_div_rpow_le_tsum (hg₁ : g 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n) (hg₀ : ∀ n, 0 ≤ g n) {s : ℝ}
    (hs : 1 < s) (hsum : Summable fun n : ℕ ↦ g n / (n : ℝ) ^ s)
    (T : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    ∏ v ∈ T, (1 + g (Ideal.absNorm v.asIdeal) / (Ideal.absNorm v.asIdeal : ℝ) ^ s) ≤
      ∑' n : ℕ, g n / (n : ℝ) ^ s := by
  set f : ℕ → ℝ := fun n ↦ g n / (n : ℝ) ^ s
  have hf₀ (n : ℕ) : 0 ≤ f n := div_nonneg (hg₀ n) (by positivity)
  have hf₁ : f 1 = 1 := by simp [f, hg₁]
  have hprod := EulerProduct.eulerProduct_hasProd (f := f) hf₁
    (fun {m n} hmn ↦ by
      simp only [f, hmul hmn, Nat.cast_mul]
      rw [Real.mul_rpow m.cast_nonneg n.cast_nonneg, mul_div_mul_comm])
    (by simpa [Real.norm_of_nonneg (hf₀ _)] using hsum)
    (by simp [f, Real.zero_rpow (by linarith : s ≠ 0)])
  have hfac (p : Nat.Primes) : 1 + f p ≤ ∑' e : ℕ, f (p ^ e) := by
    have h := (hsum.comp_injective (Nat.pow_right_injective p.prop.two_le)).sum_le_tsum
      (Finset.range 2) fun e _ ↦ hf₀ _
    simpa [Finset.sum_range_succ, hf₁] using h
  -- the places of `ℚ` are the rational primes
  let P : HeightOneSpectrum (𝓞 ℚ) ↪ Nat.Primes :=
    ⟨fun v ↦ ⟨Ideal.absNorm v.asIdeal, Rat.HeightOneSpectrum.prime_absNorm_asIdeal v⟩,
      fun _ _ h ↦ Rat.HeightOneSpectrum.absNorm_asIdeal_injective (congrArg Subtype.val h)⟩
  calc ∏ v ∈ T, (1 + f (P v)) = ∏ p ∈ T.map P, (1 + f p) :=
        (Finset.prod_map T P fun p : Nat.Primes ↦ 1 + f p).symm
    _ ≤ ∏ p ∈ T.map P, ∑' e : ℕ, f (p ^ e) :=
        Finset.prod_le_prod₀ (fun p _ ↦ by linarith [hf₀ p]) fun p _ ↦ hfac p
    _ ≤ ∑' n, f n := prod_le_hasProd_of_nonneg (fun p _ ↦ by linarith [hf₀ p, hfac p])
        (fun p _ ↦ by linarith [hf₀ p, hfac p]) hprod

/-- The bound for finitely many primes: if `Re a ≤ min(B, g)` with `B ≥ 0`, the partial sums of
the series of `a` are at most `log D(s) + O(1)`. -/
private theorem sum_re_div_le_log_tsum_add (hg₁ : g 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n) (hg₀ : ∀ n, 0 ≤ g n) {s : ℝ}
    (hs : 1 < s) (hsum : Summable fun n : ℕ ↦ g n / (n : ℝ) ^ s) {B : ℝ} (hB : 0 ≤ B)
    (haB : ∀ v, (a v).re ≤ B) (hag : ∀ v, (a v).re ≤ g (Ideal.absNorm v.asIdeal))
    (T : Finset (HeightOneSpectrum (𝓞 ℚ))) :
    ∑ v ∈ T, (a v / (Ideal.absNorm v.asIdeal : ℂ) ^ (s : ℂ)).re ≤
      Real.log (∑' n : ℕ, g n / (n : ℝ) ^ s) +
        B ^ 2 / 2 * ∑' v : HeightOneSpectrum (𝓞 ℚ), (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
  let x (v : HeightOneSpectrum (𝓞 ℚ)) : ℝ := max (a v).re 0 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)
  have hN (v : HeightOneSpectrum (𝓞 ℚ)) : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal :=
    one_le_two.trans (two_le_absNorm_asIdeal_real v)
  have hx₀ (v) : 0 ≤ x v := by positivity
  -- one term: `Re a(v) N(v) ^ (-s) ≤ x ≤ log (1 + x) + x² / 2`
  have hterm (v : HeightOneSpectrum (𝓞 ℚ)) :
      (a v / (Ideal.absNorm v.asIdeal : ℂ) ^ (s : ℂ)).re ≤
        Real.log (1 + g (Ideal.absNorm v.asIdeal) / (Ideal.absNorm v.asIdeal : ℝ) ^ s) +
          B ^ 2 / 2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
    have hre : (a v / (Ideal.absNorm v.asIdeal : ℂ) ^ (s : ℂ)).re ≤ x v := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg _),
        Complex.div_ofReal_re, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hlog : x v - x v ^ 2 / 2 ≤ Real.log (1 + x v) := by
      refine le_trans ?_ (Real.le_log_one_add_of_nonneg (hx₀ v))
      rw [le_div_iff₀ (by linarith [hx₀ v])]
      nlinarith [pow_nonneg (hx₀ v) 3]
    have hxg : x v ≤ g (Ideal.absNorm v.asIdeal) / (Ideal.absNorm v.asIdeal : ℝ) ^ s := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (max_le (hag v) (hg₀ _)) (by positivity)
    have hsq : x v ^ 2 ≤ B ^ 2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      gcongr
      · exact max_le (haB v) hB
      · exact hN v
      · push_cast
        linarith
    have hmono : Real.log (1 + x v) ≤
        Real.log (1 + g (Ideal.absNorm v.asIdeal) / (Ideal.absNorm v.asIdeal : ℝ) ^ s) :=
      Real.log_le_log (by linarith [hx₀ v]) (by linarith)
    linarith
  have hpos (v : HeightOneSpectrum (𝓞 ℚ)) :
      0 < 1 + g (Ideal.absNorm v.asIdeal) / (Ideal.absNorm v.asIdeal : ℝ) ^ s :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (hg₀ _) (by positivity))
  refine (Finset.sum_le_sum fun v _ ↦ hterm v).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  gcongr
  · rw [← Real.log_prod fun v _ ↦ (hpos v).ne']
    exact Real.log_le_log (Finset.prod_pos fun v _ ↦ hpos v)
      (prod_one_add_div_rpow_le_tsum hg₁ hmul hg₀ hs hsum T)
  · exact (summable_absNorm_rpow_primes_of_one_lt one_lt_two).sum_le_tsum T
      fun v _ ↦ by positivity

/-- **A prime density is at most the order of the pole of a multiplicative majorant.** Let `g` be a
nonnegative multiplicative function whose Dirichlet series converges for `s > 1` and is
`O((s - 1) ^ (-c))` as `s → 1⁺`. If `a` has prime density `l`, and `Re a` is bounded above and at
most `g(p)` at almost every prime `p`, then `Re l ≤ c`. -/
theorem HasPrimeDensity.re_le_of_le_multiplicative {l : ℂ} (ha : HasPrimeDensity a l)
    (hg₁ : g 1 = 1) (hmul : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n)
    (hg₀ : ∀ n, 0 ≤ g n) (hsum : ∀ s : ℝ, 1 < s → Summable fun n : ℕ ↦ g n / (n : ℝ) ^ s) {c : ℝ}
    (hc : (fun s : ℝ ↦ ∑' n : ℕ, g n / (n : ℝ) ^ s) =O[𝓝[>] 1] fun s ↦ (s - 1) ^ (-c)) {B : ℝ}
    (haB : ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in cofinite, (a v).re ≤ B)
    (hag : ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in cofinite, (a v).re ≤ g (Ideal.absNorm v.asIdeal)) :
    l.re ≤ c := by
  classical
  -- replace `a` by `0` at the finitely many exceptional primes and at the primes of higher degree
  set S : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v | (a v).re ≤ B ∧ (a v).re ≤ g (Ideal.absNorm v.asIdeal)}
  have hb : HasPrimeDensity (S.indicator a) l := ha.congr_cofinite <| by
    filter_upwards [haB, hag] with v h1 h2 _
    exact (Set.indicator_of_mem (show v ∈ S from ⟨h1, h2⟩) a).symm
  set b := (higherDegreePrimes ℚ)ᶜ.indicator (S.indicator a)
  have hbre {C : HeightOneSpectrum (𝓞 ℚ) → ℝ} (hC : ∀ v, 0 ≤ C v)
      (h : ∀ v ∈ S, (a v).re ≤ C v) (v) : (b v).re ≤ C v := by
    simp only [b, Set.indicator_apply]
    split_ifs with h1 h2
    exacts [h v h2, hC v, hC v]
  obtain ⟨C, hC, hbound⟩ := hc.exists_pos
  refine hb.re_le_of_eventually_re_degreeOnePrimeSum_le (C := Real.log C + max B 0 ^ 2 / 2 *
    ∑' v : HeightOneSpectrum (𝓞 ℚ), (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ))) ?_
  filter_upwards [hbound.bound, (hasPrimeDensity_iff.mp hb).1, self_mem_nhdsWithin]
    with s hD hbs (hs : 1 < s)
  have hs₀ : 0 < s - 1 := sub_pos.mpr hs
  have hD₁ : 1 ≤ ∑' n : ℕ, g n / (n : ℝ) ^ s := by
    simpa using prod_one_add_div_rpow_le_tsum hg₁ hmul hg₀ hs (hsum s hs) ∅
  have hlog : Real.log (∑' n : ℕ, g n / (n : ℝ) ^ s) ≤
      Real.log C + c * Real.log (1 / (s - 1)) := by
    have hle := Real.log_le_log (by linarith) ((Real.le_norm_self _).trans hD)
    rwa [Real.norm_of_nonneg (by positivity), Real.log_mul hC.ne' (by positivity),
      Real.log_rpow hs₀, neg_mul, ← mul_neg, ← Real.log_inv, ← one_div] at hle
  rw [degreeOnePrimeSum_def, Complex.re_tsum hbs]
  refine (Complex.hasSum_re hbs.hasSum).summable.tsum_le_of_sum_le fun T ↦ ?_
  have hT := sum_re_div_le_log_tsum_add hg₁ hmul hg₀ hs (hsum s hs) (le_max_right B 0)
    (hbre (fun _ ↦ le_max_right B 0) fun v hv ↦ hv.1.trans (le_max_left B 0))
    (hbre (fun _ ↦ hg₀ _) fun v hv ↦ hv.2) T
  linarith

end TauCeti
