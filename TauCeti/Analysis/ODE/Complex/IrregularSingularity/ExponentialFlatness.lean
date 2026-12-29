/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Sectorial
public import TauCeti.Analysis.Asymptotics.Gevrey.Sector
public import TauCeti.Analysis.ODE.Complex.IrregularSingularity.FundamentalSolution
public import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.CompareExp
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential

/-!
# Flatness of the exponentials of an irregular singular point

The diagonal entries of the factor `z^L exp Q` of a formal fundamental solution of Poincaré rank
`r`, and their quotients, are the exponentials `exp (irregularExponent r p ζ)`, `z = exp ζ`, where
`p` is a polynomial with coefficients in a commutative Banach algebra `B`. In terms of `z` this is
`exp (q (1 / z)) z^μ`, with `q` a polynomial of degree at most `r` whose coefficient of degree `r`
is `-p₀ / r`. This file decides on which sectors such an exponential is flat, that is `O(|z|^N)` for
every `N`, when `B` is a finite-dimensional local algebra with a character `χ : B → ℂ`.

Only the scalar part matters: `exp (irregularExponent r p ζ)` is flat along a closed subsector
exactly when `exp (irregularExponent r (χ p) ζ)` is, because the quotient of the two is the
exponential of a nilpotent element and grows at most like a power of `1 / z`. If `χ p₀ ≠ 0`, the
exponential is flat on all closed subsectors of an open sector `a < arg z < b` exactly when
`re (χ p₀ exp (-i r φ)) > 0` for every direction `φ ∈ (a, b)`, and it is then exponentially flat of
order `r`. This real part changes sign after a rotation by `π / r`, so no open sector of opening
larger than `π / r` has this property. This is what makes the solutions of a linear system with
separated leading eigenvalues that are asymptotic to a given formal solution unique on such sectors.

The criterion concerns open sectors. On a closed sector the condition is sufficient but not
necessary: `exp (i / z² - 1 / z)` is flat on the ray `arg z = 0`, where the real part of the leading
term is zero.

## Main results

* `TauCeti.isLittleO_irregularExponent_add`: the leading term of the exponent is
  `-z^(-r) p₀ / r`.
* `TauCeti.isFlat_exp_irregularExponent_iff`: flatness is decided by the scalar part.
* `TauCeti.exists_isBigO_exp_irregularExponent`, `TauCeti.isExpFlat_exp_irregularExponent`:
  exponential flatness of order `r` on closed and on open sectors.
* `TauCeti.isFlat_exp_irregularExponent_mul_iff`: the flatness criterion on an open sector, for the
  product of the exponential with a constant of `B`.
* `TauCeti.sub_le_pi_div_of_forall_re_mul_cexp_pos`: the sectors of the criterion have opening at
  most `π / r`.

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II: Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016: Section 3.3, pp. 77-79, and
  p. 103.
-/

public section

open Asymptotics Complex Filter Polynomial Set
open scoped Real Topology

namespace TauCeti

/-! ### Growth of the exponent -/

section Growth

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- The reflection of a closed subsector filter is a filter on which powers and exponentials can be
compared. -/
private lemma isExpCmpFilter_map_neg (φ₁ φ₂ : ℝ) :
    IsExpCmpFilter (map Neg.neg (logSubsectorFilter φ₁ φ₂)) := by
  refine .of_boundedUnder_abs_im (tendsto_map'_iff.2 ?_)
    (isBoundedUnder_map_iff.2 ⟨max |φ₁| |φ₂|, eventually_map.2 ?_⟩)
  · simpa [Function.comp_def] using
      tendsto_neg_atBot_atTop.comp (tendsto_re_logSubsectorFilter φ₁ φ₂)
  · exact mem_logSubsectorFilter_iff.2 ⟨0, fun ζ _ h ↦ by
      simpa using abs_le_max_abs_abs h.1 h.2⟩

/-- `(log z) ^ m z ^ (-n)` is negligible against `z ^ (-s)` for `n < s`. -/
private lemma isLittleO_pow_mul_cexp_smul (m : ℕ) {n s : ℕ} (hn : n < s) (b : B) (φ₁ φ₂ : ℝ) :
    (fun ζ : ℂ ↦ (ζ ^ m * cexp (-(n * ζ))) • b)
      =o[logSubsectorFilter φ₁ φ₂] fun ζ ↦ cexp (-(s * ζ)) := by
  have h := ((isExpCmpFilter_map_neg φ₁ φ₂).isLittleO_pow_mul_exp
    (Nat.cast_lt (α := ℝ).2 hn) m 0).comp_tendsto tendsto_map
  refine ((h.const_mul_left ((-1) ^ m)).smul_isBigO (isBigO_const_const b (one_ne_zero (α := ℂ))
    (logSubsectorFilter φ₁ φ₂))).congr (fun ζ ↦ ?_) fun ζ ↦ ?_
  · simp [← mul_assoc, ← mul_pow]
  · simp

/-- The term `z ^ (-(r - k)) b / (r - k)` of the exponent is negligible against `z ^ (-s)` for
`r - k < s`. -/
private lemma isLittleO_cexp_div_smul {r k s : ℕ} (hk : r - k < s) (b : B) (φ₁ φ₂ : ℝ) :
    (fun ζ : ℂ ↦ (cexp (-((r - k : ℕ) * ζ)) / (r - k : ℕ)) • b)
      =o[logSubsectorFilter φ₁ φ₂] fun ζ ↦ cexp (-(s * ζ)) := by
  simpa [smul_smul, div_eq_mul_inv] using
    isLittleO_pow_mul_cexp_smul 0 hk (((r - k : ℕ) : ℂ)⁻¹ • b) φ₁ φ₂

/-- **The leading term of the exponent.** For `r ≠ 0`, `irregularExponent r p ζ` is
`-z ^ (-r) p₀ / r + o(z ^ (-r))` as `z = exp ζ` tends to `0` in a closed sector. -/
theorem isLittleO_irregularExponent_add {r : ℕ} (hr : r ≠ 0) (p : B[X]) (φ₁ φ₂ : ℝ) :
    (fun ζ ↦ irregularExponent r p ζ + (cexp (-(r * ζ)) / r) • p.coeff 0)
      =o[logSubsectorFilter φ₁ φ₂] fun ζ ↦ cexp (-(r * ζ)) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  have hsum : (fun ζ ↦ ζ • p.coeff (s + 1) - ∑ k ∈ Finset.range s,
      (cexp (-((s + 1 - (k + 1) : ℕ) * ζ)) / (s + 1 - (k + 1) : ℕ)) • p.coeff (k + 1))
      =o[logSubsectorFilter φ₁ φ₂] fun ζ ↦ cexp (-((s + 1 : ℕ) * ζ)) :=
    .sub (by simpa using isLittleO_pow_mul_cexp_smul 1 s.succ_pos (p.coeff (s + 1)) φ₁ φ₂)
      (.fun_sum fun k _ ↦ isLittleO_cexp_div_smul (by lia) _ φ₁ φ₂)
  refine hsum.congr_left fun ζ ↦ ?_
  rw [irregularExponent_def, Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  abel

/-- The exponent is `O(z ^ (-(r + 1)))`, for every rank `r`. -/
private lemma isBigO_irregularExponent (r : ℕ) (p : B[X]) (φ₁ φ₂ : ℝ) :
    irregularExponent r p =O[logSubsectorFilter φ₁ φ₂] fun ζ ↦ cexp (-((r + 1 : ℕ) * ζ)) := by
  rw [funext (irregularExponent_def r p)]
  exact (IsLittleO.sub (by
    simpa using isLittleO_pow_mul_cexp_smul 1 r.succ_pos (p.coeff r) φ₁ φ₂)
      (.fun_sum fun k _ ↦ isLittleO_cexp_div_smul (by lia) _ φ₁ φ₂)).isBigO

/-- `exp (-A |z| ^ (-r))` is flat. -/
private lemma isBigO_exp_neg_mul_exp {r : ℕ} (hr : r ≠ 0) {A : ℝ} (hA : 0 < A) (φ₁ φ₂ : ℝ)
    (N : ℕ) : (fun ζ : ℂ ↦ Real.exp (-A * Real.exp (-r * ζ.re)))
      =O[logSubsectorFilter φ₁ φ₂] fun ζ ↦ cexp (N * ζ) := by
  have hr₀ : (1 : ℝ) ≤ r := by exact_mod_cast hr.bot_lt
  have hu : Tendsto (fun ζ : ℂ ↦ Real.exp (-r * ζ.re)) (logSubsectorFilter φ₁ φ₂) atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_re_logSubsectorFilter φ₁ φ₂).const_mul_atBot_of_neg (by linarith))
  have h := ((isLittleO_pow_exp_pos_mul_atTop N hA).comp_tendsto hu).bound one_pos
  refine .of_bound' ?_
  filter_upwards [h, (tendsto_re_logSubsectorFilter φ₁ φ₂).eventually_le_atBot 0] with ζ hζ hre
  simp only [Function.comp_apply, one_mul, Real.norm_eq_abs, Real.abs_exp,
    ← Real.exp_natCast_mul, Real.exp_le_exp] at hζ
  rw [Real.norm_eq_abs, Real.abs_exp, norm_exp, Real.exp_le_exp,
    show (N * ζ).re = N * ζ.re by simp]
  nlinarith [mul_nonneg N.cast_nonneg (mul_nonneg (sub_nonneg.2 hr₀) (neg_nonneg.2 hre))]

/-- If `re (p₀ exp (-i r φ)) ≥ c > 0` on the arc `[φ₁, φ₂]`, the real part of the exponent of a
complex polynomial `p` is eventually at most `-(c / (2 r)) |z| ^ (-r)`. -/
private lemma eventually_re_irregularExponent_le {r : ℕ} (hr : r ≠ 0) {p : ℂ[X]} {φ₁ φ₂ c : ℝ}
    (hc : 0 < c) (h : ∀ φ ∈ Icc φ₁ φ₂, c ≤ (p.coeff 0 * cexp (-(r * φ * I))).re) :
    ∀ᶠ ζ in logSubsectorFilter φ₁ φ₂,
      (irregularExponent r p ζ).re ≤ -(c / (2 * r)) * Real.exp (-r * ζ.re) := by
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr.bot_lt
  filter_upwards [(isLittleO_irregularExponent_add hr p φ₁ φ₂).def
    (c := c / (2 * r)) (by positivity),
    eventually_im_mem_logSubsectorFilter φ₁ φ₂] with ζ hζ him
  have he : cexp (-(r * ζ)) = (Real.exp (-r * ζ.re) : ℂ) * cexp (-(r * ζ.im * I)) := by
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [← re_add_im ζ]
    push_cast
    ring
  have hlead : (cexp (-(r * ζ)) / r * p.coeff 0).re =
      Real.exp (-r * ζ.re) / r * (p.coeff 0 * cexp (-(r * ζ.im * I))).re := by
    rw [← re_ofReal_mul, he]
    congr 1
    push_cast
    ring
  have h₁ := (re_le_norm _).trans hζ
  rw [smul_eq_mul, add_re, hlead, norm_exp, show (-(r * ζ)).re = -r * ζ.re by simp] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (h _ him)
    (div_nonneg (Real.exp_pos (-r * ζ.re)).le hr₀.le)
  have h₃ : Real.exp (-r * ζ.re) / r * c = 2 * (c / (2 * r)) * Real.exp (-r * ζ.re) := by
    field_simp
  linarith

end Growth

/-! ### Reduction to the scalar part and exponential flatness -/

section Local

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [FiniteDimensional ℂ B]
  [IsLocalRing B]

/-- The exponential with coefficients in `B` is at most its scalar part times a power of `1 / z`. -/
private lemma exists_isBigO_exp_irregularExponent_map (χ : B →ₐ[ℂ] ℂ) (r : ℕ) (p : B[X])
    (φ₁ φ₂ : ℝ) : ∃ M : ℕ, (fun ζ ↦ NormedSpace.exp (irregularExponent r p ζ))
      =O[logSubsectorFilter φ₁ φ₂] fun ζ ↦
        cexp (irregularExponent r (p.map (χ : B →+* ℂ)) ζ) * cexp (-(M * ζ)) := by
  obtain ⟨C, k, hC⟩ := NormedSpace.exists_norm_exp_le_of_isLocalRing χ
  have hone : (fun _ ↦ (1 : ℝ)) =O[logSubsectorFilter φ₁ φ₂]
      fun ζ ↦ cexp (-((r + 1 : ℕ) * ζ)) := by
    simpa using
      (isLittleO_pow_mul_cexp_smul 0 r.succ_pos (1 : ℂ) φ₁ φ₂).isBigO.norm_left
  have hpow := (hone.add (isBigO_irregularExponent r p φ₁ φ₂).norm_left).pow k
  refine ⟨k * (r + 1), (IsBigO.of_bound |C| (.of_forall fun ζ ↦ ?_)).trans
    (((isBigO_refl (fun ζ ↦ cexp (irregularExponent r (p.map (χ : B →+* ℂ)) ζ)) _).norm_left.mul
      hpow).congr_right fun ζ ↦ ?_)⟩
  · refine (hC _).trans ?_
    rw [irregularExponent_map, norm_mul, norm_norm, norm_pow, Real.norm_of_nonneg (by positivity),
      ← mul_assoc]
    gcongr
    exact le_abs_self C
  · rw [← Complex.exp_natCast_mul]
    push_cast
    ring_nf

/-- **Flatness is decided by the scalar part.** Let `χ` be a character of a finite-dimensional
commutative local algebra `B`. Along a closed sector, `exp (irregularExponent r p ζ)` is
`O(|z|^N)` for every `N` exactly when the complex exponential attached to the image of `p` under `χ`
is. -/
theorem isFlat_exp_irregularExponent_iff (χ : B →ₐ[ℂ] ℂ) (r : ℕ) (p : B[X]) (φ₁ φ₂ : ℝ) :
    (∀ N : ℕ, (fun ζ ↦ NormedSpace.exp (irregularExponent r p ζ))
      =O[logSubsectorFilter φ₁ φ₂] fun ζ ↦ cexp (N * ζ)) ↔
    ∀ N : ℕ, (fun ζ ↦ cexp (irregularExponent r (p.map (χ : B →+* ℂ)) ζ))
      =O[logSubsectorFilter φ₁ φ₂] fun ζ ↦ cexp (N * ζ) := by
  constructor <;> intro h N
  · have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
    let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
    let χ' : B →L[ℂ] ℂ := LinearMap.toContinuousLinearMap χ.toLinearMap
    refine ((χ'.isBigO_comp _ _).trans (h N)).congr_left fun ζ ↦ ?_
    rw [irregularExponent_map, Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp χ χ'.continuous _
  · obtain ⟨M, hM⟩ := exists_isBigO_exp_irregularExponent_map χ r p φ₁ φ₂
    refine hM.trans (((h (N + M)).mul (isBigO_refl _ _)).congr_right fun ζ ↦ ?_)
    rw [← Complex.exp_add]
    push_cast
    ring_nf

/-- **Exponential flatness on a closed sector.** If `re (χ p₀ exp (-i r φ)) > 0` for every direction
`φ` of the closed arc `[φ₁, φ₂]`, then `exp (irregularExponent r p ζ)` is
`O(exp (-A |z| ^ (-r)))` along that sector for some `A > 0`. -/
theorem exists_isBigO_exp_irregularExponent {r : ℕ} (hr : r ≠ 0) {χ : B →ₐ[ℂ] ℂ} {p : B[X]}
    {φ₁ φ₂ : ℝ} (h : ∀ φ ∈ Icc φ₁ φ₂, 0 < (χ (p.coeff 0) * cexp (-(r * φ * I))).re) :
    ∃ A > 0, (fun ζ ↦ NormedSpace.exp (irregularExponent r p ζ))
      =O[logSubsectorFilter φ₁ φ₂] fun ζ ↦ Real.exp (-A * Real.exp (-r * ζ.re)) := by
  obtain ⟨c, hc, hc'⟩ := isCompact_Icc.exists_forall_le' (f := fun φ : ℝ ↦
    (χ (p.coeff 0) * cexp (-(r * φ * I))).re) (by fun_prop) (a := 0) h
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr.bot_lt
  set A := c / (2 * r) / 2 with hA_def
  have hA : 0 < A := half_pos (div_pos hc (mul_pos two_pos hr₀))
  obtain ⟨M, hM⟩ := exists_isBigO_exp_irregularExponent_map χ r p φ₁ φ₂
  -- half of the decay of the scalar part absorbs the power `z ^ (-M)`
  have hscalar : (fun ζ ↦ cexp (irregularExponent r (p.map (χ : B →+* ℂ)) ζ))
      =O[logSubsectorFilter φ₁ φ₂] fun ζ ↦
        Real.exp (-A * Real.exp (-r * ζ.re)) * Real.exp (-A * Real.exp (-r * ζ.re)) := by
    refine .of_bound' ?_
    filter_upwards [eventually_re_irregularExponent_le hr (p := p.map (χ : B →+* ℂ)) hc
      (by simpa using hc')] with ζ hζ
    rw [norm_exp, ← Real.exp_add, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    refine hζ.trans_eq ?_
    rw [hA_def]
    ring
  have hpow : (fun ζ : ℂ ↦ cexp (-(M * ζ)))
      =O[logSubsectorFilter φ₁ φ₂] fun ζ ↦ Real.exp (-(M * ζ.re)) :=
    isBigO_of_le _ fun ζ ↦ by simp [norm_exp]
  have habsorb : (fun ζ : ℂ ↦ Real.exp (-A * Real.exp (-r * ζ.re)) * Real.exp (-(M * ζ.re)))
      =O[logSubsectorFilter φ₁ φ₂] fun _ ↦ (1 : ℝ) :=
    ((isBigO_exp_neg_mul_exp hr hA φ₁ φ₂ M).norm_right.mul (isBigO_refl _ _)).congr_right
      fun ζ ↦ by simp [norm_exp, ← Real.exp_add]
  refine ⟨A, hA, hM.trans ((hscalar.mul hpow).trans ?_)⟩
  simpa only [mul_assoc, mul_one] using (isBigO_refl (fun ζ : ℂ ↦
    Real.exp (-A * Real.exp (-r * ζ.re))) (logSubsectorFilter φ₁ φ₂)).mul habsorb

/-- **Exponential flatness on an open sector.** If `re (χ p₀ exp (-i r φ)) > 0` for every direction
`φ` of the open arc `(a, b)`, then `exp (irregularExponent r p ζ)` is exponentially flat of order
`r` on the sector `a < arg z < b`, of any radius. -/
theorem isExpFlat_exp_irregularExponent {r : ℕ} (hr : r ≠ 0) {χ : B →ₐ[ℂ] ℂ} {p : B[X]}
    {a b : ℝ} (h : ∀ φ ∈ Ioo a b, 0 < (χ (p.coeff 0) * cexp (-(r * φ * I))).re) (ρ : ℝ) :
    IsExpFlat r (fun ζ ↦ NormedSpace.exp (irregularExponent r p ζ)) a b ρ := by
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  refine isExpFlat_iff.2 fun a' b' ρ' ha hb _ _ ↦ ?_
  obtain ⟨A, hA, hO⟩ := exists_isBigO_exp_irregularExponent hr (φ₁ := a') (φ₂ := b')
    fun φ hφ ↦ h φ ⟨ha.trans_le hφ.1, hφ.2.trans_lt hb⟩
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨X, hX⟩ := mem_logSubsectorFilter_iff.1 hC
  -- between `re ζ = X` and `re ζ = log ρ'` the exponential is bounded on a compact rectangle
  have hcont : Continuous fun ζ ↦ NormedSpace.exp (irregularExponent r p ζ) := by
    refine NormedSpace.exp_continuous.comp ?_
    simp only [funext (irregularExponent_def r p)]
    fun_prop
  obtain ⟨C', hC'⟩ := (isCompact_Icc.reProdIm (isCompact_Icc (a := a') (b := b'))
    (s := Icc X (Real.log ρ'))).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C (C' * Real.exp (A * Real.exp (-r * X))), A, hA, fun ζ hre him ↦ ?_⟩
  rcases le_or_gt ζ.re X with hζ | hζ
  · refine (hX ζ hζ him).trans ?_
    rw [Real.norm_eq_abs, Real.abs_exp]
    gcongr
    exact le_max_left _ _
  · have h₁ := hC' ζ (mem_reProdIm.2 ⟨⟨hζ.le, hre⟩, him⟩)
    have h₂ : Real.exp (-r * ζ.re) ≤ Real.exp (-r * X) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hζ.le (by simp))
    calc _ ≤ C' * 1 := by rwa [mul_one]
      _ ≤ C' * (Real.exp (A * Real.exp (-r * X)) * Real.exp (-A * Real.exp (-r * ζ.re))) := by
        refine mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans h₁)
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        exact le_max_right _ _

end Local

/-! ### The directions of decay -/

section Direction

variable {r : ℕ} {w : ℂ} {a b : ℝ}

/-- The zeros of `φ ↦ re (w exp (-i r φ))` are simple: near a direction where it is not positive
there is one where it is negative. -/
private lemma exists_mem_Ioo_re_mul_cexp_neg (hr : r ≠ 0) (hw : w ≠ 0) {φ₀ : ℝ}
    (hφ₀ : φ₀ ∈ Ioo a b) (h : (w * cexp (-(r * φ₀ * I))).re ≤ 0) :
    ∃ φ ∈ Ioo a b, (w * cexp (-(r * φ * I))).re < 0 := by
  by_contra! hpos
  -- otherwise `φ₀` is a local minimum with value `0`, where the real and imaginary parts vanish
  have hmin : IsLocalMin (fun φ : ℝ ↦ (w * cexp (-(r * φ * I))).re) φ₀ := by
    filter_upwards [Ioo_mem_nhds hφ₀.1 hφ₀.2] with φ hφ using h.trans (hpos φ hφ)
  have hd : HasDerivAt (fun φ : ℝ ↦ (w * cexp (-(r * φ * I))).re)
      (w * (cexp (-(r * φ₀ * I)) * (-(r * I)))).re φ₀ := by
    have h₁ : HasDerivAt (fun z : ℂ ↦ w * cexp (-(r * z * I)))
        (w * (cexp (-(r * φ₀ * I)) * (-(r * I)))) (φ₀ : ℂ) := by
      convert ((((hasDerivAt_id' (φ₀ : ℂ)).const_mul (r : ℂ)).mul_const I).fun_neg.cexp).const_mul
        w using 1
      simp
    exact h₁.real_of_complex
  have him := hmin.hasDerivAt_eq_zero hd
  have hrw : w * (cexp (-(r * φ₀ * I)) * (-(r * I))) =
      (r : ℝ) * (-(w * cexp (-(r * φ₀ * I))) * I) := by push_cast; ring
  rw [hrw, re_ofReal_mul, mul_I_re, neg_im, neg_neg] at him
  exact mul_ne_zero hw (Complex.exp_ne_zero _) (Complex.ext (h.antisymm (hpos φ₀ hφ₀))
    ((mul_eq_zero.1 him).resolve_left (by exact_mod_cast hr)))

/-- An open arc on which `re (w exp (-i r φ))` is positive has length at most `π / r`: this real
part changes sign under `φ ↦ φ + π / r`. -/
theorem sub_le_pi_div_of_forall_re_mul_cexp_pos (hr : r ≠ 0)
    (h : ∀ φ ∈ Ioo a b, 0 < (w * cexp (-(r * φ * I))).re) : b - a ≤ π / r := by
  by_contra! hab
  have hpi : 0 < π / r := div_pos Real.pi_pos (by exact_mod_cast hr.bot_lt)
  have h₁ := h ((a + b - π / r) / 2) ⟨by linarith, by linarith⟩
  have h₂ := h ((a + b - π / r) / 2 + π / r) ⟨by linarith, by linarith⟩
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [show -(r * (((a + b - π / r) / 2 + π / r : ℝ) : ℂ) * I) =
    -(r * (((a + b - π / r) / 2 : ℝ) : ℂ) * I) - π * I by push_cast; field_simp; ring,
    exp_sub_pi_mul_I, mul_neg, neg_re] at h₂
  linarith

end Direction

/-! ### The criterion on an open sector -/

section Criterion

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [FiniteDimensional ℂ B]
  [IsLocalRing B]

/-- If `re (χ p₀ exp (-i r φ)) < 0`, a constant `c` for which `exp (irregularExponent r p ζ) c`
is bounded on the ray `arg z = φ` is zero. -/
private lemma eq_zero_of_isBigO_exp_irregularExponent_mul {r : ℕ} (hr : r ≠ 0) {χ : B →ₐ[ℂ] ℂ}
    {p : B[X]} {c : B} {φ : ℝ} (hneg : (χ (p.coeff 0) * cexp (-(r * φ * I))).re < 0)
    (hO : (fun ζ ↦ NormedSpace.exp (irregularExponent r p ζ) * c)
      =O[logSubsectorFilter φ φ] fun _ ↦ (1 : ℂ)) : c = 0 := by
  have : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  have hNe := logSubsectorFilter_neBot (le_refl φ)
  -- the inverse exponential is flat on the ray
  obtain ⟨A, hA, hO'⟩ := exists_isBigO_exp_irregularExponent hr (χ := χ) (p := -p)
    (φ₁ := φ) (φ₂ := φ) fun ψ hψ ↦ by
      obtain rfl : ψ = φ := le_antisymm hψ.2 hψ.1
      simpa using hneg
  have hprod := (hO'.trans (isBigO_exp_neg_mul_exp hr hA φ φ 1)).mul hO
  have hconst (ζ : ℂ) : NormedSpace.exp (irregularExponent r (-p) ζ) *
      (NormedSpace.exp (irregularExponent r p ζ) * c) = c := by
    rw [← mul_assoc, ← NormedSpace.exp_add, irregularExponent_neg, neg_add_cancel,
      NormedSpace.exp_zero, one_mul]
  simp only [hconst, Nat.cast_one, one_mul, mul_one] at hprod
  exact tendsto_nhds_unique tendsto_const_nhds
    (hprod.trans_tendsto (tendsto_cexp_logSubsectorFilter φ φ))

/-- **Flatness criterion on an open sector.** Let `χ` be a character of a finite-dimensional
commutative local algebra `B` and let `χ p₀ ≠ 0`. For `c : B`, the function
`exp (irregularExponent r p ζ) c` is `O(|z|^N)` for every `N` on every closed subsector of
`a < arg z < b` exactly when `c = 0` or `re (χ p₀ exp (-i r φ)) > 0` for every direction
`φ ∈ (a, b)`. -/
theorem isFlat_exp_irregularExponent_mul_iff {r : ℕ} (hr : r ≠ 0) {χ : B →ₐ[ℂ] ℂ} {p : B[X]}
    (hp : χ (p.coeff 0) ≠ 0) (a b : ℝ) (c : B) :
    (∀ a' b', a < a' → b' < b → ∀ N : ℕ,
      (fun ζ ↦ NormedSpace.exp (irregularExponent r p ζ) * c) =O[logSubsectorFilter a' b']
        fun ζ ↦ cexp (N * ζ)) ↔
      c = 0 ∨ ∀ φ ∈ Ioo a b, 0 < (χ (p.coeff 0) * cexp (-(r * φ * I))).re := by
  constructor
  · intro hflat
    by_contra! hne
    obtain ⟨hc, φ₀, hφ₀, hle⟩ := hne
    obtain ⟨φ, hφ, hneg⟩ := exists_mem_Ioo_re_mul_cexp_neg hr hp hφ₀ hle
    exact hc (eq_zero_of_isBigO_exp_irregularExponent_mul hr hneg
      (by simpa using hflat φ φ hφ.1 hφ.2 0))
  · rintro (rfl | h) a' b' ha hb N
    · simpa using isBigO_zero _ _
    · obtain ⟨A, hA, hO⟩ := exists_isBigO_exp_irregularExponent hr (φ₁ := a') (φ₂ := b')
        fun φ hφ ↦ h φ ⟨ha.trans_le hφ.1, hφ.2.trans_lt hb⟩
      simpa using (hO.trans (isBigO_exp_neg_mul_exp hr hA a' b' N)).mul
        (isBigO_const_const c (one_ne_zero (α := ℂ)) _)

end Criterion

end TauCeti
