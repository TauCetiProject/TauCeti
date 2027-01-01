/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.NumberTheory.Padics.Measure.MahlerDuality
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
import Mathlib.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Data.Nat.Digits
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# The dual stage norms and the disc norms of Amice transforms

A locally analytic distribution `μ` on `ℤ_p` is recorded by its moments
`bₙ = μ (x ↦ (x choose n))`, the coefficients of its Amice transform `F = ∑ bₙ Tⁿ`. Restricted to
the functions analytic on the discs of radius `p⁻ʰ`, `μ` has the dual stage norm

`D_h(F) = supₙ ‖bₙ‖ ‖⌊n / pʰ⌋!‖`,

computed in `ℚ_p`: Amice's basis of that stage consists of the polynomials
`⌊n / pʰ⌋! (x choose n)`. On the analytic side, `F` has the Gauss norm
`S_h(F) = supₙ ‖bₙ‖ r_hⁿ` at the radius

`r_h = p ^ (-1 / ((p - 1) pʰ))`,

which is the `pʰ`-th root of the radius `p ^ (-1 / (p - 1))` of convergence of the `p`-adic
exponential. Legendre's formula `(p - 1) v_p(m!) = m - s_p(m)` compares the two weights:
`r_hⁿ ≤ ‖⌊n / pʰ⌋!‖ ≤ p r_{h+1}ⁿ`. Hence

`S_h(F) ≤ D_h(F) ≤ p S_{h+1}(F)`,

each inequality holding as soon as its right-hand side is a supremum of a bounded family.

Since `r_h` increases to `1`, every `D_h(F)` is finite exactly when every `S_h(F)` is finite,
exactly when `F` converges on the open unit disc, that is, is restricted at every radius
`0 < ρ < 1` (`PowerSeries.OnOpenDisc`). By Amice's theorem these are the coefficient conditions
for `F` to be the Amice transform of a distribution. A bound at a single level does not
suffice: the moments `1 / n!` of the exponential series have finite level-zero norm but infinite
level-one norm. The series `log (1 + T)`, with coefficients `(-1) ^ (n + 1) / n`, lies on the
open unit disc (`PowerSeries.onOpenDisc_log`), but its coefficients are unbounded, so it is not
the Amice transform of a measure. Informally, it is the transform of the derivative at zero, a
distribution that is not a measure.

The supremum `amiceDualNorm` is a real `iSup`, so its value is meaningful only for bounded
families; every statement assumes the relevant boundedness. The disc norm `S_h` is Mathlib's
`PowerSeries.gaussNorm` at the radius `TauCeti.amiceRadius p h`.

## Main definitions

* `TauCeti.amiceRadius p h`: the radius `p ^ (-1 / ((p - 1) pʰ))`.
* `TauCeti.amiceDualNorm p h F`: the dual stage norm `supₙ ‖coeff n F‖ ‖⌊n / pʰ⌋!‖`, with the
  basic API `TauCeti.le_amiceDualNorm` and `TauCeti.amiceDualNorm_le`.

## Main results

* `TauCeti.inv_lt_amiceRadius_zero_iff`: `p⁻¹ < r_0` exactly when `p ≠ 2`,
  `TauCeti.rpow_neg_div_lt_amiceRadius_zero_iff`: `p ^ (-r / e) < r_0` exactly when
  `e < (p - 1) r`, and `TauCeti.zpow_neg_lt_amiceRadius_zero`: `p ^ (-i) < r_0` whenever
  `1 < (p - 1) i`.
* `TauCeti.eventually_norm_sub_one_lt_amiceRadius_zero`: near `1` the values of a continuous
  multiplicative map from a topological monoid to a normed ring are within `r_0` of `1`.
* `TauCeti.exists_forall_norm_sub_one_lt_amiceRadius_of_generators`: a common radius for a
  compact family of characters controlled on finitely many topological generators.
* `TauCeti.amiceRadius_zero_pow_sub_one_le_norm_factorial`: the sharp bound `r_0 ^ (n - 1) ≤ ‖n!‖`
  for `n ≠ 0`, in every normed algebra over `ℚ_[p]`, and its consequence
  `TauCeti.amiceRadius_zero_pow_sub_one_le_norm_natCast`: `r_0 ^ (n - 1) ≤ ‖n‖`.
* `TauCeti.amiceRadius_pow_le_norm_factorial`,
  `TauCeti.norm_factorial_le_mul_amiceRadius_succ_pow`: `r_hⁿ ≤ ‖⌊n / pʰ⌋!‖ ≤ p r_{h+1}ⁿ`.
* `TauCeti.norm_factorial_pow_eq_mul_amiceRadius_pow`: along `n = p^(h + k)` the lower bound is
  sharp up to the factor `p ^ (1 / (p - 1))`.
* `TauCeti.exists_rpow_length_digits_mul_norm_factorial_le`: for `r ≥ 0`, the digit weights
  `p ^ (r ℓ(n))` are `O(p ^ (r h))` against the factorial weights: there is `B` with
  `p ^ (r ℓ(n)) ‖⌊n / pʰ⌋!‖ ≤ B p ^ (r h)`, where `ℓ(n)` is the number of base-`p` digits of `n`.
* `TauCeti.gaussNorm_amiceRadius_le_amiceDualNorm`: `S_h(F) ≤ D_h(F)`.
* `TauCeti.amiceDualNorm_le_mul_gaussNorm_amiceRadius_succ`: `D_h(F) ≤ p S_{h+1}(F)`.
* `TauCeti.onOpenDisc_iff_forall_hasGaussNorm_amiceRadius` and
  `TauCeti.onOpenDisc_iff_forall_bddAbove_norm_coeff_mul_norm_factorial`: all disc norms,
  equivalently all dual stage norms, are finite exactly when the series lies on the open unit
  disc.
* `TauCeti.memℓp_factorial_mul_coeff_of_onOpenDisc`: on the open unit disc of a normed
  `ℚ_p`-algebra, the weighted coefficients `⌊n / pʰ⌋! coeff n F` are bounded at every level.
* `TauCeti.bddAbove_norm_coeff_mul_norm_factorial_zero_exp` and
  `TauCeti.not_bddAbove_norm_coeff_mul_norm_factorial_one_exp`: the exponential series has finite
  dual stage norm at level zero but not at level one.
* `TauCeti.pow_mul_amiceRadius_zero_le_gaussNorm_log`: `pʰ r_0 ≤ S_h(log (1 + T))`.
* `TauCeti.not_bddAbove_norm_coeff_log` and `TauCeti.log_notMem_range_amiceTransform`: the
  coefficients of `log (1 + T)` are unbounded in `ℚ_p`, so it is not the Amice transform of a
  measure.

## References

* Y. Amice, *Interpolation p-adique*, Bull. Soc. Math. France 92 (1964), 117–180.
* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.4, §II.1 (Lemma II.1.1)
  and §II.2.
* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, §3,
  Theorem 3.43.
-/

public section

open Filter Topology Nat

namespace TauCeti

variable (p : ℕ) [hp : Fact p.Prime]

/-! ### The radii `r_h` -/

/-- The radius `r_h = p ^ (-1 / ((p - 1) pʰ))` attached to the analytic level `h`: the `pʰ`-th
root of the radius of convergence `p ^ (-1 / (p - 1))` of the `p`-adic exponential. The Gauss
norm of an Amice transform at this radius is comparable with its dual stage norm at level `h`. -/
noncomputable def amiceRadius (h : ℕ) : ℝ :=
  (p : ℝ) ^ (-(1 / (((p : ℝ) - 1) * (p : ℝ) ^ h)))

omit hp in
/-- The closed form of the radius `r_h`. -/
theorem amiceRadius_def (h : ℕ) :
    amiceRadius p h = (p : ℝ) ^ (-(1 / (((p : ℝ) - 1) * (p : ℝ) ^ h))) :=
  (rfl)

variable {p}

private theorem sub_one_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (one_lt_natCast_p (p := p))

/-- The radii `r_h` are positive. -/
theorem amiceRadius_pos (h : ℕ) : 0 < amiceRadius p h :=
  Real.rpow_pos_of_pos natCast_p_pos _

/-- The radii `r_h` are smaller than `1`. -/
theorem amiceRadius_lt_one (h : ℕ) : amiceRadius p h < 1 := by
  refine Real.rpow_lt_one_of_one_lt_of_neg one_lt_natCast_p (neg_neg_of_pos ?_)
  have := sub_one_pos (p := p)
  have := natCast_p_pos (p := p)
  positivity

omit hp in
/-- The `n`-th power of `r_h` is `p ^ (-n / ((p - 1) pʰ))`. -/
theorem amiceRadius_pow (h n : ℕ) :
    amiceRadius p h ^ n = (p : ℝ) ^ (-((n : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ h))) := by
  rw [amiceRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- `r_0 ^ (p - 1) = p⁻¹`: the radius `r_0 = p ^ (-1 / (p - 1))` is the radius of convergence of
the `p`-adic exponential. -/
theorem amiceRadius_zero_pow_sub_one : amiceRadius p 0 ^ (p - 1) = (p : ℝ)⁻¹ := by
  rw [amiceRadius_pow, Nat.cast_sub hp.out.one_le, Nat.cast_one, pow_zero, mul_one,
    div_self (sub_one_pos (p := p)).ne', Real.rpow_neg_one]

/-- The prime `p` lies strictly inside the disc of convergence of the `p`-adic exponential,
`‖p‖ = p⁻¹ < r_0 = p ^ (-1 / (p - 1))`, exactly when `p` is odd. At `p = 2` the two are equal. -/
theorem inv_lt_amiceRadius_zero_iff : (p : ℝ)⁻¹ < amiceRadius p 0 ↔ p ≠ 2 := by
  have h2 := hp.out.two_le
  have h := pow_lt_pow_iff_right_of_lt_one₀ (amiceRadius_pos (p := p) 0) (amiceRadius_lt_one 0)
    (m := p - 1) (n := 1)
  rw [pow_one, amiceRadius_zero_pow_sub_one] at h
  rw [h]
  omega

/-- For `e > 0`, the radius `p ^ (-r / e)` lies strictly inside the disc of convergence
`r_0 = p ^ (-1 / (p - 1))` of the `p`-adic exponential exactly when `e < (p - 1) r`. In a finite
extension of `ℚ_[p]` with absolute ramification index `e`, `p ^ (-r / e)` is the `p`-adic norm of
the elements of normalised valuation `r`. -/
theorem rpow_neg_div_lt_amiceRadius_zero_iff {e : ℝ} (he : 0 < e) (r : ℝ) :
    (p : ℝ) ^ (-r / e) < amiceRadius p 0 ↔ e < ((p : ℝ) - 1) * r := by
  rw [amiceRadius_def, Real.rpow_lt_rpow_left_iff one_lt_natCast_p, pow_zero, mul_one, neg_div,
    neg_lt_neg_iff, div_lt_div_iff₀ sub_one_pos he]
  constructor <;> intro h <;> linarith

/-- For a depth `i` with `1 < (p - 1) i`, the closed disc of radius `p ^ (-i)` lies inside the
open disc of radius `r_0 = p ^ (-1 / (p - 1))`: `p ^ (-i) < r_0`. -/
theorem zpow_neg_lt_amiceRadius_zero {i : ℕ} (hi : 1 < (p - 1) * i) :
    (p : ℝ) ^ (-(i : ℤ)) < amiceRadius p 0 := by
  have hi' : (1 : ℝ) < ((p : ℝ) - 1) * i := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hi
    push_cast [Nat.cast_sub hp.out.one_le] at h
    exact h
  rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast, ← div_one (-(i : ℝ))]
  exact (rpow_neg_div_lt_amiceRadius_zero_iff one_pos (i : ℝ)).mpr hi'

/-- For a depth `i` with `1 < (p - 1) i`, the power `pⁱ` lies in the disc of convergence of the
`p`-adic exponential: `‖pⁱ‖ < r_0`. -/
theorem norm_p_pow_lt_amiceRadius_zero {i : ℕ} (hi : 1 < (p - 1) * i) :
    ‖(p : ℚ_[p]) ^ i‖ < amiceRadius p 0 := by
  rw [Padic.norm_p_pow]
  exact zpow_neg_lt_amiceRadius_zero hi

/-- For a depth `i` with `1 < (p - 1) i`, the disc `pⁱ ℤ_p` lies in the disc of convergence of the
`p`-adic exponential: `‖pⁱ w‖ < r_0` for every `w ∈ ℤ_p`. -/
theorem norm_p_pow_mul_lt_amiceRadius_zero {i : ℕ} (hi : 1 < (p - 1) * i) (w : ℤ_[p]) :
    ‖(p : ℚ_[p]) ^ i * w‖ < amiceRadius p 0 := by
  rw [norm_mul, ← PadicInt.norm_def]
  exact (mul_le_of_le_one_right (norm_nonneg _) w.norm_le_one).trans_lt
    (norm_p_pow_lt_amiceRadius_zero hi)

/-- `r_{h+1} ^ p = r_h`: each radius is the `p`-th root of the previous one. -/
theorem amiceRadius_succ_pow (h : ℕ) : amiceRadius p (h + 1) ^ p = amiceRadius p h := by
  have := natCast_p_pos (p := p)
  have := sub_one_pos (p := p)
  rw [amiceRadius_pow, amiceRadius_def, pow_succ]
  congr 1
  field_simp

/-- The radii `r_h` increase strictly with the level `h`. -/
theorem strictMono_amiceRadius : StrictMono (amiceRadius p) := by
  refine strictMono_nat_of_lt_succ fun h ↦ Real.rpow_lt_rpow_of_exponent_lt one_lt_natCast_p ?_
  have := sub_one_pos (p := p)
  have := natCast_p_pos (p := p)
  rw [neg_lt_neg_iff, pow_succ]
  gcongr
  exact lt_mul_of_one_lt_right (by positivity) one_lt_natCast_p

/-- Near `1` the values of a continuous character are within `r_0` of `1`. -/
theorem eventually_norm_sub_one_lt_amiceRadius_zero {A : Type*} [Monoid A] [TopologicalSpace A]
    {R : Type*} [NormedRing R] {χ : A →* R} (hχ : Continuous χ) :
    ∀ᶠ a in 𝓝 (1 : A), ‖χ a - 1‖ < amiceRadius p 0 :=
  (continuous_norm.comp (hχ.sub continuous_const)).continuousAt.eventually_lt continuousAt_const
    (by simpa using amiceRadius_pos 0)

omit hp in
/-- The radii `r_h` tend to `1`. -/
theorem tendsto_amiceRadius : Tendsto (amiceRadius p) atTop (𝓝 1) := by
  rcases lt_or_ge 1 p with hp1 | hp1
  · have h1 : (1 : ℝ) < p := by exact_mod_cast hp1
    refine (tendsto_const_rpow_div_pow_atTop (zero_lt_one.trans h1).ne' h1
      (-(1 / ((p : ℝ) - 1)))).congr fun h ↦ ?_
    simp only [amiceRadius_def, neg_div, div_mul_eq_div_div]
  · -- The degenerate values `p = 0` and `p = 1`: the radii are eventually constant `1`.
    interval_cases p
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with h hh
      simp [amiceRadius, zero_pow (Nat.pos_iff_ne_zero.mp hh)]
    · exact tendsto_const_nhds.congr fun h ↦ by simp [amiceRadius]

omit hp in
/-- Every radius below `1` is exceeded by some radius `r_h`. -/
theorem exists_lt_amiceRadius {r : ℝ} (hr : r < 1) : ∃ h, r < amiceRadius p h :=
  (tendsto_amiceRadius.eventually (lt_mem_nhds hr)).exists

omit hp in
/-- A compact family of continuous characters admits a common Amice bound if the distances
from one on finitely many topological generators vary continuously and are less than one. -/
theorem exists_forall_norm_sub_one_lt_amiceRadius_of_generators
    {G R ι X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SeminormedRing R] [IsUltrametricDist R] [Finite ι] [TopologicalSpace X] [CompactSpace X]
    {u : ι → G} (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤)
    (χ : X → G →* R) (hχ : ∀ x, Continuous (χ x))
    (hc : ∀ i, Continuous fun x ↦ ‖χ x (u i) - 1‖)
    (hlt : ∀ i x, ‖χ x (u i) - 1‖ < 1) :
    ∃ h, ∀ x g, ‖χ x g - 1‖ < amiceRadius p h := by
  obtain ⟨B, _, hB, hbound⟩ :=
    exists_forall_norm_sub_one_le_of_generators hu χ hχ hc hlt
  obtain ⟨h, hh⟩ := exists_lt_amiceRadius (p := p) hB
  exact ⟨h, fun x g ↦ (hbound x g).trans_lt hh⟩

/-! ### The weights `‖⌊n / pʰ⌋!‖` -/

/-- **Lower weight bound.** `r_hⁿ ≤ ‖⌊n / pʰ⌋!‖`: the weight `r_hⁿ` of the Gauss norm at the
radius `r_h` is at most the weight of the dual stage norm at level `h`. -/
theorem amiceRadius_pow_le_norm_factorial (h n : ℕ) :
    amiceRadius p h ^ n ≤ ‖((n / p ^ h)! : ℚ_[p])‖ := by
  rw [amiceRadius_pow]
  refine le_trans (Real.rpow_le_rpow_of_exponent_le one_lt_natCast_p.le (neg_le_neg ?_))
    (Padic.rpow_neg_div_le_norm_factorial (n / p ^ h))
  have hdiv : ((n / p ^ h : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) ^ h := by
    rw [le_div_iff₀ (pow_pos natCast_p_pos _)]
    exact_mod_cast Nat.div_mul_le_self n (p ^ h)
  simpa only [div_div, mul_comm] using
    div_le_div_of_nonneg_right hdiv (sub_one_pos (p := p)).le

/-- **The sharp factorial bound.** In every normed algebra over `ℚ_[p]`,
`r_0 ^ (n - 1) ≤ ‖n!‖` for `n ≠ 0`, where `r_0 = p ^ (-1 / (p - 1))`. Equality holds when `n` is a
power of `p`. This sharpens the case `h = 0` of `TauCeti.amiceRadius_pow_le_norm_factorial`. -/
theorem amiceRadius_zero_pow_sub_one_le_norm_factorial {L : Type*} [SeminormedRing L]
    [NormOneClass L] [NormedAlgebra ℚ_[p] L] {n : ℕ} (hn : n ≠ 0) :
    amiceRadius p 0 ^ (n - 1) ≤ ‖(n ! : L)‖ := by
  rw [norm_natCast_eq_norm_padic (p := p), amiceRadius_pow,
    Padic.norm_natCast_eq_rpow (factorial_ne_zero n)]
  refine Real.rpow_le_rpow_of_exponent_le one_lt_natCast_p.le ?_
  -- Legendre's formula: `(p - 1) v_p(n!) = n - s_p(n) < n`.
  have hleg : (((p - 1) * padicValNat p n ! : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hn
    rw [← Nat.padicValNat_def] at h
    exact_mod_cast Nat.le_sub_one_of_lt h
  push_cast [Nat.cast_sub hp.out.one_le] at hleg
  rw [pow_zero, mul_one, neg_le_neg_iff, le_div_iff₀ sub_one_pos]
  linarith

/-- In every normed algebra over `ℚ_[p]`, `r_0 ^ (n - 1) ≤ ‖n‖` for `n ≠ 0`, where
`r_0 = p ^ (-1 / (p - 1))`: the factor `n` of `n!` has norm at least `‖n!‖`. This bounds the
coefficients `(-1) ^ (n + 1) / n` of the logarithm series. -/
theorem amiceRadius_zero_pow_sub_one_le_norm_natCast {L : Type*} [SeminormedRing L]
    [NormOneClass L] [NormedAlgebra ℚ_[p] L] {n : ℕ} (hn : n ≠ 0) :
    amiceRadius p 0 ^ (n - 1) ≤ ‖(n : L)‖ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine (amiceRadius_zero_pow_sub_one_le_norm_factorial (L := ℚ_[p]) hn).trans ?_
  rw [norm_natCast_eq_norm_padic (p := p) (K := L), factorial_succ, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one ℚ_[p] _)

/-- **Upper weight bound.** `‖⌊n / pʰ⌋!‖ ≤ p r_{h+1}ⁿ`: the weight of the dual stage norm at
level `h` is at most `p` times the weight `r_{h+1}ⁿ` of the Gauss norm at the radius `r_{h+1}`. -/
theorem norm_factorial_le_mul_amiceRadius_succ_pow (h n : ℕ) :
    ‖((n / p ^ h)! : ℚ_[p])‖ ≤ p * amiceRadius p (h + 1) ^ n := by
  rw [amiceRadius_pow, Padic.norm_natCast_eq_rpow (factorial_ne_zero _)]
  have hp0 := natCast_p_pos (p := p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  -- Compare both sides through `k = ⌊n / p^(h+1)⌋`.
  set k := n / p ^ (h + 1)
  -- `v_p(⌊n / pʰ⌋!) ≥ ⌊⌊n / pʰ⌋ / p⌋ = k`
  have hk : k ≤ padicValNat p (n / p ^ h)! := by
    rw [Nat.padicValNat_def, ← multiplicity_mul_div_factorial, multiplicity_factorial_mul,
      Nat.div_div_eq_div_mul,
      ← pow_succ]
    exact Nat.le_add_left _ _
  have hkv : (k : ℝ) ≤ padicValNat p (n / p ^ h)! := by exact_mod_cast hk
  -- `n < p^(h+1) (k + 1)`
  have hn : (n : ℝ) < (p : ℝ) ^ (h + 1) * (k + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ n (pow_pos hp.out.pos _)
  have hP : (0 : ℝ) < (p : ℝ) ^ (h + 1) := by positivity
  have hdiv : (n : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ (h + 1)) ≤ k + 1 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ p - 2) hP.le)
      (by positivity : (0 : ℝ) ≤ k + 1)]
  calc (p : ℝ) ^ (-(padicValNat p (n / p ^ h)! : ℝ))
      ≤ (p : ℝ) ^ (1 + -((n : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ (h + 1)))) :=
        Real.rpow_le_rpow_of_exponent_le one_lt_natCast_p.le (by linarith)
    _ = p * (p : ℝ) ^ (-((n : ℝ) / (((p : ℝ) - 1) * (p : ℝ) ^ (h + 1)))) := by
        rw [Real.rpow_add hp0, Real.rpow_one]

/-- **The lower weight bound is sharp up to a constant.** Along `n = p^(h + k)`, where
`⌊n / pʰ⌋ = pᵏ`, the weight `‖(pᵏ)!‖` is `p ^ (1 / (p - 1)) r_hⁿ`. So `r_hⁿ / ‖⌊n / pʰ⌋!‖` does not
tend to zero, and no bound `ρⁿ ≤ ‖⌊n / pʰ⌋!‖` holds for all `n` with `ρ > r_h`. -/
theorem norm_factorial_pow_eq_mul_amiceRadius_pow (h k : ℕ) :
    ‖((p ^ k)! : ℚ_[p])‖ = (p : ℝ) ^ (1 / ((p : ℝ) - 1)) * amiceRadius p h ^ p ^ (h + k) := by
  have hsub := sub_one_pos (p := p)
  have hp0 := natCast_p_pos (p := p)
  rw [Padic.norm_natCast_eq_rpow (factorial_ne_zero _), Nat.padicValNat_def,
    cast_multiplicity_factorial_pow, amiceRadius_pow, ← Real.rpow_add hp0]
  congr 1
  push_cast
  rw [pow_add]
  field_simp
  ring

/-- The level-zero case of `TauCeti.exists_rpow_length_digits_mul_norm_factorial_le`:
`p ^ (r ℓ(m)) ‖m!‖` is bounded, since `p ^ (r ℓ(m)) ≤ (p m) ^ ⌈r⌉₊` grows polynomially while
`‖m!‖ ≤ p r_1 ^ m` decays geometrically. -/
private theorem exists_rpow_length_digits_mul_norm_factorial_le_of_zero (r : ℝ) :
    ∃ B, ∀ m : ℕ, (p : ℝ) ^ (r * (p.digits m).length) * ‖(m ! : ℚ_[p])‖ ≤ B := by
  have hp1 := one_lt_natCast_p (p := p)
  set N := ⌈r⌉₊
  have hr₁ : |amiceRadius p 1| < 1 :=
    abs_lt.mpr ⟨by linarith [amiceRadius_pos (p := p) 1], amiceRadius_lt_one (p := p) 1⟩
  obtain ⟨B₀, hB₀⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one N hr₁).bddAbove_range
  refine ⟨max 1 ((p : ℝ) ^ (N + 1) * B₀), fun m ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hdig : (p : ℝ) ^ (r * (p.digits m).length) ≤ (p : ℝ) ^ N * (m : ℝ) ^ N := by
    calc (p : ℝ) ^ (r * (p.digits m).length)
        ≤ (p : ℝ) ^ ((N : ℝ) * (p.digits m).length) :=
          Real.rpow_le_rpow_of_exponent_le hp1.le
            (mul_le_mul_of_nonneg_right (Nat.le_ceil r) (Nat.cast_nonneg _))
      _ = (((p ^ (p.digits m).length : ℕ) : ℝ)) ^ N := by
          rw [mul_comm, Real.rpow_mul_natCast natCast_p_pos.le, Real.rpow_natCast]
          push_cast
          ring
      _ ≤ ((p * m : ℕ) : ℝ) ^ N := by
          gcongr
          exact Nat.base_pow_length_digits_le p m hp.out.one_lt hm0
      _ = (p : ℝ) ^ N * (m : ℝ) ^ N := by push_cast; ring
  have hfac : ‖(m ! : ℚ_[p])‖ ≤ p * amiceRadius p 1 ^ m := by
    simpa using norm_factorial_le_mul_amiceRadius_succ_pow (p := p) 0 m
  refine le_max_of_le_right ?_
  calc (p : ℝ) ^ (r * (p.digits m).length) * ‖(m ! : ℚ_[p])‖
      ≤ ((p : ℝ) ^ N * (m : ℝ) ^ N) * (p * amiceRadius p 1 ^ m) :=
        mul_le_mul hdig hfac (norm_nonneg _) (by positivity)
    _ = (p : ℝ) ^ (N + 1) * ((m : ℝ) ^ N * amiceRadius p 1 ^ m) := by ring
    _ ≤ (p : ℝ) ^ (N + 1) * B₀ := by gcongr; exact hB₀ ⟨m, rfl⟩

variable (p) in
/-- **Digit weights against factorial weights.** Write `ℓ(n)` for the number of base-`p` digits
of `n`. For `r ≥ 0` there is a constant `B` with `p ^ (r ℓ(n)) ‖⌊n / pʰ⌋!‖ ≤ B p ^ (r h)` for all
`n` and `h`. This is the weight comparison behind the description of the distributions of order
`r` by their moments (Colmez, Lemma II.1.1): a polynomial weight in `n` loses against the
factorial weight, which decays geometrically. -/
theorem exists_rpow_length_digits_mul_norm_factorial_le {r : ℝ} (hr : 0 ≤ r) :
    ∃ B, ∀ n h : ℕ, (p : ℝ) ^ (r * (p.digits n).length) * ‖((n / p ^ h)! : ℚ_[p])‖ ≤
      B * (p : ℝ) ^ (r * h) := by
  obtain ⟨B, hB⟩ := exists_rpow_length_digits_mul_norm_factorial_le_of_zero (p := p) r
  refine ⟨B, fun n h ↦ ?_⟩
  -- Split off the `h` digits removed by dividing by `pʰ` and apply the level-zero bound.
  calc (p : ℝ) ^ (r * (p.digits n).length) * ‖((n / p ^ h)! : ℚ_[p])‖
      ≤ (p : ℝ) ^ (r * h) * ((p : ℝ) ^ (r * (p.digits (n / p ^ h)).length) *
          ‖((n / p ^ h)! : ℚ_[p])‖) := by
        rw [← mul_assoc, ← Real.rpow_add natCast_p_pos, ← mul_add]
        gcongr
        · exact one_lt_natCast_p.le
        · exact_mod_cast Nat.length_digits_le_add_length_digits_div_pow hp.out.one_lt n h
    _ ≤ (p : ℝ) ^ (r * h) * B := by gcongr; exact hB _
    _ = _ := mul_comm _ _

/-! ### The dual stage norm and its comparison with the disc norms -/

variable (p) {K : Type*} [NormedRing K]

/-- The dual stage norm `D_h(F) = supₙ ‖coeff n F‖ ‖⌊n / pʰ⌋!‖` of a power series `F`, the
factorials being taken in `ℚ_p`. When `F` is the Amice transform of a distribution, Amice's basis
theorem identifies it with the norm of the distribution on the functions analytic on the discs of
radius `p⁻ʰ`. As a real
supremum it is meaningful only when the family is bounded above. -/
noncomputable def amiceDualNorm (h : ℕ) (F : PowerSeries K) : ℝ :=
  ⨆ n, ‖F.coeff n‖ * ‖((n / p ^ h)! : ℚ_[p])‖

variable {p} in
/-- The dual stage norm is the supremum of the terms `‖coeff n F‖ ‖⌊n / pʰ⌋!‖`. -/
theorem amiceDualNorm_def (h : ℕ) (F : PowerSeries K) :
    amiceDualNorm p h F = ⨆ n, ‖F.coeff n‖ * ‖((n / p ^ h)! : ℚ_[p])‖ :=
  (rfl)

variable {p} {F : PowerSeries K}

/-- The lower weight bound, multiplied by the norm of a coefficient: the term of the Gauss norm at
the radius `r_h` is at most the term of the dual stage norm at level `h`. -/
theorem norm_coeff_mul_amiceRadius_pow_le (F : PowerSeries K) (h n : ℕ) :
    ‖F.coeff n‖ * amiceRadius p h ^ n ≤ ‖F.coeff n‖ * ‖((n / p ^ h)! : ℚ_[p])‖ :=
  mul_le_mul_of_nonneg_left (amiceRadius_pow_le_norm_factorial h n) (norm_nonneg _)

/-- The upper weight bound, multiplied by the norm of a coefficient: the term of the dual stage
norm at level `h` is at most `p` times the term of the Gauss norm at the radius `r_{h+1}`. -/
theorem norm_coeff_mul_norm_factorial_le (F : PowerSeries K) (h n : ℕ) :
    ‖F.coeff n‖ * ‖((n / p ^ h)! : ℚ_[p])‖ ≤ p * (‖F.coeff n‖ * amiceRadius p (h + 1) ^ n) :=
  (mul_le_mul_of_nonneg_left (norm_factorial_le_mul_amiceRadius_succ_pow h n)
    (norm_nonneg _)).trans_eq (mul_left_comm _ _ _)

/-- Each term of a bounded family is at most the dual stage norm. -/
theorem le_amiceDualNorm {h : ℕ}
    (hF : BddAbove (Set.range fun n ↦ ‖F.coeff n‖ * ‖((n / p ^ h)! : ℚ_[p])‖)) (n : ℕ) :
    ‖F.coeff n‖ * ‖((n / p ^ h)! : ℚ_[p])‖ ≤ amiceDualNorm p h F :=
  le_ciSup hF n

/-- A common bound on the terms bounds the dual stage norm. -/
theorem amiceDualNorm_le {h : ℕ} {C : ℝ}
    (hC : ∀ n, ‖F.coeff n‖ * ‖((n / p ^ h)! : ℚ_[p])‖ ≤ C) : amiceDualNorm p h F ≤ C :=
  ciSup_le hC

/-- The dual stage norm is nonnegative. -/
theorem amiceDualNorm_nonneg (h : ℕ) (F : PowerSeries K) : 0 ≤ amiceDualNorm p h F :=
  Real.iSup_nonneg fun _ ↦ by positivity

/-- A bounded dual stage norm at level `h` bounds the Gauss norm at the radius `r_h`. -/
theorem hasGaussNorm_amiceRadius_of_bddAbove {h : ℕ}
    (hF : BddAbove (Set.range fun n ↦ ‖F.coeff n‖ * ‖((n / p ^ h)! : ℚ_[p])‖)) :
    F.HasGaussNorm norm (amiceRadius p h) := by
  obtain ⟨B, hB⟩ := hF
  exact ⟨B, Set.forall_mem_range.mpr fun n ↦
    (hB ⟨n, rfl⟩).trans' (norm_coeff_mul_amiceRadius_pow_le F h n)⟩

/-- A bounded Gauss norm at the radius `r_{h+1}` bounds the dual stage norm at level `h`. -/
theorem bddAbove_norm_coeff_mul_norm_factorial_of_hasGaussNorm {h : ℕ}
    (hF : F.HasGaussNorm norm (amiceRadius p (h + 1))) :
    BddAbove (Set.range fun n ↦ ‖F.coeff n‖ * ‖((n / p ^ h)! : ℚ_[p])‖) := by
  obtain ⟨B, hB⟩ := hF
  have := natCast_p_pos (p := p)
  exact ⟨p * B, Set.forall_mem_range.mpr fun n ↦ (norm_coeff_mul_norm_factorial_le F h n).trans
    (mul_le_mul_of_nonneg_left (hB ⟨n, rfl⟩) (by positivity))⟩

/-- **`S_h ≤ D_h`.** The Gauss norm at the radius `r_h` is at most the dual stage norm at level
`h`, provided the latter is the supremum of a bounded family. -/
theorem gaussNorm_amiceRadius_le_amiceDualNorm {h : ℕ}
    (hF : BddAbove (Set.range fun n ↦ ‖F.coeff n‖ * ‖((n / p ^ h)! : ℚ_[p])‖)) :
    F.gaussNorm norm (amiceRadius p h) ≤ amiceDualNorm p h F := by
  rw [PowerSeries.gaussNorm_eq]
  exact ciSup_le fun n ↦ (norm_coeff_mul_amiceRadius_pow_le F h n).trans (le_amiceDualNorm hF n)

/-- **`D_h ≤ p S_{h+1}`.** The dual stage norm at level `h` is at most `p` times the Gauss norm at
the radius `r_{h+1}`, provided the latter is the supremum of a bounded family. -/
theorem amiceDualNorm_le_mul_gaussNorm_amiceRadius_succ {h : ℕ}
    (hF : F.HasGaussNorm norm (amiceRadius p (h + 1))) :
    amiceDualNorm p h F ≤ p * F.gaussNorm norm (amiceRadius p (h + 1)) :=
  amiceDualNorm_le fun n ↦ (norm_coeff_mul_norm_factorial_le F h n).trans
    (mul_le_mul_of_nonneg_left (PowerSeries.le_gaussNorm _ _ _ hF n) natCast_p_pos.le)

/-! ### Finiteness at every level -/

/-- A series lies on the open unit disc exactly when it is restricted at every radius `r_h`. -/
theorem onOpenDisc_iff_forall_isRestricted_amiceRadius :
    F.OnOpenDisc 1 ↔ ∀ h, F.IsRestricted (amiceRadius p h) :=
  PowerSeries.onOpenDisc_iff_of_tendsto
    (fun h ↦ (abs_of_pos (amiceRadius_pos h)).trans_lt (amiceRadius_lt_one h)) tendsto_amiceRadius

/-- **All disc norms are finite exactly on the open unit disc.** A series has a finite Gauss norm
at every radius `r_h` exactly when it is restricted at every radius `0 < ρ < 1`. -/
theorem onOpenDisc_iff_forall_hasGaussNorm_amiceRadius :
    F.OnOpenDisc 1 ↔ ∀ h, F.HasGaussNorm norm (amiceRadius p h) := by
  rw [onOpenDisc_iff_forall_isRestricted_amiceRadius (p := p)]
  refine ⟨fun hF h ↦ TauCeti.PowerSeries.hasGaussNorm_of_isRestricted (hF h), fun hF h ↦ ?_⟩
  exact (hF (h + 1)).isRestricted_of_abs_lt
    ((abs_of_pos (amiceRadius_pos h)).trans_lt (strictMono_amiceRadius h.lt_succ_self))

/-- **All dual stage norms are finite exactly on the open unit disc.** The families
`‖coeff n F‖ ‖⌊n / pʰ⌋!‖` are bounded for every level `h` exactly when `F` is restricted at every
radius `0 < ρ < 1`. -/
theorem onOpenDisc_iff_forall_bddAbove_norm_coeff_mul_norm_factorial :
    F.OnOpenDisc 1 ↔
      ∀ h, BddAbove (Set.range fun n ↦ ‖F.coeff n‖ * ‖((n / p ^ h)! : ℚ_[p])‖) := by
  rw [onOpenDisc_iff_forall_hasGaussNorm_amiceRadius (p := p)]
  exact ⟨fun hF h ↦ bddAbove_norm_coeff_mul_norm_factorial_of_hasGaussNorm (hF (h + 1)),
    fun hF h ↦ hasGaussNorm_amiceRadius_of_bddAbove (hF h)⟩

open scoped ENNReal in
variable (p) in
/-- **Weighted coefficients on the open unit disc are bounded.** If `F` lies on the open unit disc
of a normed `ℚ_p`-algebra `K`, then at every level `h` the family `⌊n / pʰ⌋! coeff n F`, the
factorials being taken in `K`, is bounded. -/
theorem memℓp_factorial_mul_coeff_of_onOpenDisc [NormedAlgebra ℚ_[p] K]
    (hF : F.OnOpenDisc 1) (h : ℕ) : Memℓp (fun n ↦ ((n / p ^ h)! : K) * F.coeff n) ∞ := by
  obtain ⟨B, hB⟩ := (onOpenDisc_iff_forall_bddAbove_norm_coeff_mul_norm_factorial (p := p)).mp hF h
  refine memℓp_infty ⟨B * ‖(1 : K)‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn : ‖((n / p ^ h)! : K)‖ = ‖((n / p ^ h)! : ℚ_[p])‖ * ‖(1 : K)‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] K), Algebra.algebraMap_eq_smul_one, norm_smul]
  calc ‖((n / p ^ h)! : K) * F.coeff n‖
      ≤ ‖((n / p ^ h)! : K)‖ * ‖F.coeff n‖ := norm_mul_le _ _
    _ = ‖F.coeff n‖ * ‖((n / p ^ h)! : ℚ_[p])‖ * ‖(1 : K)‖ := by rw [hn]; ring
    _ ≤ B * ‖(1 : K)‖ := mul_le_mul_of_nonneg_right (hB ⟨n, rfl⟩) (norm_nonneg _)

/-! ### Examples: the exponential and the logarithm -/

/-- A family taking every value `pᵏ` is unbounded. -/
private theorem not_bddAbove_range_of_eq_pow {f : ℕ → ℝ} (g : ℕ → ℕ)
    (hf : ∀ k, f (g k) = (p : ℝ) ^ k) : ¬ BddAbove (Set.range f) := by
  refine fun hB ↦ not_bddAbove_of_tendsto_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_natCast_p (p := p))) (hB.mono ?_)
  rintro _ ⟨k, rfl⟩
  exact ⟨g k, hf k⟩

/-- The moments `1 / n!` of the exponential series have a finite dual stage norm at level zero:
every term `‖1 / n!‖ ‖n!‖` is `1`. -/
theorem bddAbove_norm_coeff_mul_norm_factorial_zero_exp :
    BddAbove (Set.range fun n ↦
      ‖(PowerSeries.exp ℚ_[p]).coeff n‖ * ‖((n / p ^ 0)! : ℚ_[p])‖) :=
  ⟨1, Set.forall_mem_range.mpr fun n ↦ by simp [PowerSeries.coeff_exp, factorial_ne_zero]⟩

/-- **A bound at one level does not suffice.** The moments `1 / n!` of the exponential series have
an infinite dual stage norm at level one: the term at `n = p k` is `‖k!‖ / ‖(p k)!‖ = pᵏ`. -/
theorem not_bddAbove_norm_coeff_mul_norm_factorial_one_exp :
    ¬ BddAbove (Set.range fun n ↦
      ‖(PowerSeries.exp ℚ_[p]).coeff n‖ * ‖((n / p ^ 1)! : ℚ_[p])‖) :=
  not_bddAbove_range_of_eq_pow (p := p) (p * ·) fun k ↦ by
    have hk : ‖(k ! : ℚ_[p])‖ ≠ 0 := by simp [factorial_ne_zero]
    simp [PowerSeries.coeff_exp, Nat.mul_div_cancel_left _ hp.out.pos, Padic.norm_factorial_mul]
    field_simp

/-- The exponential series does not lie on the open unit disc of `ℚ_p`: its dual stage norm at
level one is infinite. -/
theorem not_onOpenDisc_exp : ¬ (PowerSeries.exp ℚ_[p]).OnOpenDisc 1 := fun h ↦
  not_bddAbove_norm_coeff_mul_norm_factorial_one_exp
    ((onOpenDisc_iff_forall_bddAbove_norm_coeff_mul_norm_factorial (p := p)).mp h 1)

/-- The Gauss norm of `log (1 + T)` at the radius `r_h` is at least `pʰ r_0`, the contribution of
the term of degree `pʰ`: its coefficient has norm `pʰ`, and `r_h ^ pʰ = r_0`. -/
theorem pow_mul_amiceRadius_zero_le_gaussNorm_log (K : Type*) [NormedField K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] (h : ℕ) :
    (p : ℝ) ^ h * amiceRadius p 0 ≤ (PowerSeries.log K).gaussNorm norm (amiceRadius p h) := by
  have hcoeff : ‖(PowerSeries.log K).coeff (p ^ h)‖ = (p : ℝ) ^ h := by
    simp [PowerSeries.coeff_log, hp.out.ne_zero, norm_natCast_p (p := p)]
  have hpow : amiceRadius p h ^ p ^ h = amiceRadius p 0 := by
    have := natCast_p_pos (p := p)
    rw [amiceRadius_pow, amiceRadius_def]
    congr 2
    push_cast
    field_simp
  rw [← hcoeff, ← hpow]
  exact PowerSeries.le_gaussNorm _ _ _
    (onOpenDisc_iff_forall_hasGaussNorm_amiceRadius.mp PowerSeries.onOpenDisc_log h) _

/-- The coefficients of `log (1 + T)` are unbounded in `ℚ_p`: the coefficient of `T ^ (p ^ k)`
has norm `pᵏ`. By contrast, `log (1 + T)` lies on the open unit disc
(`PowerSeries.onOpenDisc_log`). -/
theorem not_bddAbove_norm_coeff_log :
    ¬ BddAbove (Set.range fun n ↦ ‖(PowerSeries.log ℚ_[p]).coeff n‖) :=
  not_bddAbove_range_of_eq_pow (p := p) (p ^ ·) fun k ↦ by
    simp [PowerSeries.coeff_log, hp.out.ne_zero]

/-- **`log (1 + T)` is not the Amice transform of a measure.** The series `log (1 + T)` is not the
Amice transform of a bounded measure on `ℤ_p` with values in `ℚ_p`, its coefficients being
unbounded. Informally, it is the transform of the derivative at zero, which is therefore a
distribution but not a measure. -/
theorem log_notMem_range_amiceTransform :
    PowerSeries.log ℚ_[p] ∉
      LinearMap.range (AbstractMeasure.amiceTransform (p := p) (R := ℚ_[p])) := fun h ↦
  not_bddAbove_norm_coeff_log ((AbstractMeasure.mem_range_amiceTransform_iff _).mp h)

end TauCeti
