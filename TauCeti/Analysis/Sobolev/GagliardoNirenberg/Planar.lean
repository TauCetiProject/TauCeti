/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Embedding
public import TauCeti.Data.ENNReal.Inv
import Mathlib.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Parabolic
import TauCeti.Analysis.Sobolev.GraphStep.Density
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Basic
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Curry
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# The `L²`-based Gagliardo–Nirenberg inequality in dimension two

Let `E` be a two-dimensional real inner product space with its Lebesgue measure. For every finite
`q ≥ 2` this file proves the Gagliardo–Nirenberg inequality

`‖u‖_q ≤ C(q) ‖u‖₂ ^ (2 / q) ‖∇u‖₂ ^ (1 - 2 / q)`,

where `C(q) = TauCeti.planarGagliardoNirenbergConst q` is the explicit constant
`max 1 (S q / 2) ^ (1 - 2 / q)` and `S = TauCeti.sobolevConst 2 1` is the constant of the planar
Sobolev inequality `‖v‖₂ ≤ S ‖∇v‖₁`. This constant is not sharp. The exponent `q = ∞` is excluded,
since `W^{1,2}(E)` contains unbounded functions. Dimensions `d ≥ 3` are treated in
`TauCeti/Analysis/Sobolev/GagliardoNirenberg/L2.lean`.

The inequality holds in three settings.

* For compactly supported `C¹` maps `u : E → F` into a real inner product space, where `‖∇u‖₂` is
  the `L²` norm of the pointwise operator norm of the derivative. The operator norm is at most the
  Hilbert–Schmidt norm, so the inequality also holds with the Hilbert–Schmidt norm.
* For `u ∈ L²(E, F)`, with `F` a real inner product space, that has a weak derivative in `L²`,
  again with the pointwise operator norm of the derivative.
* For real-valued `u` in `W^{1,2}_0(Ω)`, where `Ω ⊆ E` is any open set. For `Ω = E` this is all of
  `W^{1,2}(E)` (`TauCeti.W1p.mem_w1p0Submodule_top`).

So `W^{1,2}_0(Ω)` embeds in `L^q(Ω)` for every finite `q ≥ 2`, with no condition on the open set
`Ω`. If `1 / r + 1 / q = 1 / 2`, Hölder's inequality in time gives the parabolic interpolation
inequality

`‖u‖_{L^r(L^q)} ≤ C(q) ‖u‖_{L^∞(L²)} ^ (2 / q) ‖∇u‖_{L²(L²)} ^ (1 - 2 / q)`

for families `u(t)` in `W^{1,2}_0(Ω)`. At `r = q = 4`, a family with `u ∈ L^∞(L²)` and
`∇u ∈ L²(L²)` is represented by a real-valued `L⁴` function on the product of the index space
and `Ω`.

## The argument

For `2 ≤ q ≤ 4`, interpolate between `L²` and Ladyzhenskaya's inequality `‖u‖₄² ≤ ‖u‖₂ ‖∇u‖₂`. For
`q = 2m ≥ 4`, apply the planar Sobolev inequality to `‖u‖ ^ m`, and then the Cauchy–Schwarz
inequality:

`‖u‖_{2m} ^ m ≤ S m ‖u‖_{2(m - 1)} ^ (m - 1) ‖∇u‖₂`.

Since `2 ≤ 2(m - 1) ≤ 2m`, the norm `‖u‖_{2(m - 1)}` is bounded by interpolation between
`‖u‖₂` and `‖u‖_{2m}`, and the resulting power of `‖u‖_{2m}` is absorbed into the left side. The
inequality passes to `W^{1,2}_0(Ω)` by
`TauCeti.W1p.eLpNorm_value_le_mul_rpow_mul_rpow_of_forall_testFunction`, and to vector-valued
fields with a weak derivative by
`TauCeti.HasWeakFDerivOn.eLpNorm_le_mul_rpow_mul_rpow_of_forall_contDiff`. The time integration is
in `TauCeti/Analysis/Sobolev/GagliardoNirenberg/Parabolic.lean`.

## Main results

* `TauCeti.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_fderiv_rpow_of_finrank_eq_two`: the inequality
  for compactly supported `C¹` maps.
* In the namespace `TauCeti`,
  `HasWeakFDerivOn.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_finrank_eq_two` is the
  inequality for vector-valued fields with a weak derivative in `L²`.
* `TauCeti.W1p.eLpNorm_value_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow_of_finrank_eq_two`:
  the inequality on `W^{1,2}_0(Ω)`.
* `TauCeti.W1p0.planarLpEmbeddingL`: the embedding `W^{1,2}_0(Ω) →L[ℝ] L^q(Ω)`.
* In the namespace `TauCeti`,
  `W1p0.eLpNorm_eLpNorm_value_le_mul_eLpNorm_value_rpow_mul_eLpNorm_gradient_rpow_of_finrank_eq_two`
  is the parabolic interpolation inequality.
* `TauCeti.W1p0.memLp_planarLpEmbeddingL_comp`: the energy class lies in `L^r(L^q)`.
* `TauCeti.W1p0.exists_memLp_four_prod_ae_ae_eq_value_of_finrank_eq_two`: the energy class lies in
  `L⁴` of time and space.

## References

* L. Nirenberg, *On elliptic partial differential equations*, Ann. Scuola Norm. Sup. Pisa 13
  (1959), Lecture II.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and Navier–Stokes
  Equations*, Theorem A.26.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The constant `C(q) = max 1 (S q / 2) ^ (1 - 2 / q)` of the planar Gagliardo–Nirenberg inequality
`‖u‖_q ≤ C(q) ‖u‖₂ ^ (2 / q) ‖∇u‖₂ ^ (1 - 2 / q)`, with `S = TauCeti.sobolevConst 2 1`. It depends
on `q` alone. -/
def planarGagliardoNirenbergConst (q : ℝ≥0) : ℝ≥0 :=
  max 1 (sobolevConst 2 1 * (q / 2)) ^ (1 - 2 / q : ℝ)

/-- The defining formula of `TauCeti.planarGagliardoNirenbergConst`. -/
theorem planarGagliardoNirenbergConst_def (q : ℝ≥0) :
    planarGagliardoNirenbergConst q = max 1 (sobolevConst 2 1 * (q / 2)) ^ (1 - 2 / q : ℝ) :=
  (rfl)

/-- For `2 ≤ q` the exponent `1 - 2 / q` lies in `[0, 1]`. -/
private theorem one_sub_two_div_mem_Icc {q : ℝ≥0} (hq : 2 ≤ q) :
    (1 - 2 / q : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨by simpa using one_sub_two_div_toReal_nonneg (q := q) (by exact_mod_cast hq),
    sub_le_self _ (by positivity)⟩

/-- The planar Sobolev inequality `‖v‖₂ ≤ C ‖∇v‖₁`, `C = TauCeti.sobolevConst 2 1`, applied to the
power `v = ‖u‖ ^ m`, whose gradient is at most `m ‖u‖ ^ (m - 1) ‖∇u‖`, and followed by the
Cauchy–Schwarz inequality: `‖u‖_{2m} ^ m ≤ C m ‖u‖_{2(m - 1)} ^ (m - 1) ‖∇u‖₂`. -/
private theorem eLpNorm_rpow_le_mul_eLpNorm_rpow_mul (hE : finrank ℝ E = 2) {u : E → F}
    (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) {m : ℝ≥0} (hm : 1 < m) :
    eLpNorm u (2 * ENNReal.ofReal m) volume ^ (m : ℝ) ≤ (sobolevConst 2 1 * m : ℝ≥0) *
      (eLpNorm u (2 * ENNReal.ofReal (m - 1)) volume ^ (m - 1 : ℝ) *
        eLpNorm (fderiv ℝ u) 2 volume) := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hum := hu.continuous.aestronglyMeasurable (μ := volume)
  have hDu := hu.continuous_fderiv one_ne_zero
  have hv : ContDiff ℝ 1 fun x ↦ ‖u x‖ ^ (m : ℝ) := hu.norm_rpow hm'
  have hpow : Continuous fun x ↦ ‖u x‖ ^ (m - 1 : ℝ) :=
    hu.continuous.norm.rpow_const fun _ ↦ .inr (sub_pos.2 hm').le
  have hS := eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv (p := 1) (p' := 2) hv
    (h2u.norm.rpow_const (by positivity)) le_rfl (by omega) (by rw [hE]; norm_num)
  have hgrad : eLpNorm (fderiv ℝ fun x ↦ ‖u x‖ ^ (m : ℝ)) 1 volume ≤
      m * (eLpNorm (fun x ↦ ‖u x‖ ^ (m - 1 : ℝ)) 2 volume * eLpNorm (fderiv ℝ u) 2 volume) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable]
    calc ∫⁻ x, ‖fderiv ℝ (fun x ↦ ‖u x‖ ^ (m : ℝ)) x‖ₑ
        ≤ ∫⁻ x, m * (‖‖u x‖ ^ (m - 1 : ℝ)‖ₑ * ‖fderiv ℝ u x‖ₑ) := by
          refine lintegral_mono fun x ↦ ?_
          rw [Real.eNorm_rpow_of_nonneg (norm_nonneg _) (sub_pos.2 hm').le, eNorm_norm,
            ← mul_assoc]
          exact eNorm_fderiv_norm_rpow_le (hu.differentiable one_ne_zero) hm
      _ = m * ∫⁻ x, ‖‖u x‖ ^ (m - 1 : ℝ)‖ₑ * ‖fderiv ℝ u x‖ₑ :=
          lintegral_const_mul _ (hpow.eNorm.measurable.mul hDu.eNorm.measurable)
      _ ≤ _ := by
          gcongr
          exact lintegral_enorm_mul_enorm_le hpow.aestronglyMeasurable hDu.aestronglyMeasurable
  rw [← eLpNorm_norm_rpow u hum (sub_pos.2 hm'), ← eLpNorm_norm_rpow u hum (by positivity),
    ENNReal.coe_mul, mul_assoc]
  rw [hE] at hS
  exact hS.trans (by simpa using mul_le_mul_right hgrad (sobolevConst 2 1 : ℝ≥0∞))

/-- Absorbing a power of `a` into the left side of `a ^ m ≤ K (b ^ (1 - t) a ^ t) ^ (m - 1) g`,
where `t` is the interpolation parameter of `1 / (2(m - 1)) = (1 - t) / 2 + t / (2m)`. -/
private theorem le_rpow_mul_rpow_mul_rpow {a b g K : ℝ≥0∞} (ha : a ≠ ∞) {m t : ℝ} (hm : 1 < m)
    (ht : t = m * (m - 2) / (m - 1) ^ 2)
    (h : a ^ m ≤ K * ((b ^ (1 - t) * a ^ t) ^ (m - 1) * g)) :
    a ≤ K ^ (1 - 1 / m) * b ^ (1 / m) * g ^ (1 - 1 / m) := by
  have hm1 : 0 < m - 1 := sub_pos.2 hm
  have hm0 : 0 < m := by linarith
  have hθ : 0 ≤ 1 - 1 / m := by
    rw [sub_nonneg, div_le_one hm0]
    exact hm.le
  have he : m⁻¹⁻¹ = m / (m - 1) + t * (m - 1) := by
    rw [inv_inv, ht]
    field_simp
    ring
  have hb : (1 - t) * (m - 1) = 1 / (m - 1) := by
    rw [ht]
    field_simp
    ring
  -- Cancel `a ^ (t (m - 1))`.
  have key : a ^ (m / (m - 1)) ≤ K * b ^ (1 / (m - 1)) * g := by
    refine ENNReal.rpow_le_of_le_rpow_mul_rpow (by positivity) (inv_pos.2 hm0) he ha ?_
    rw [ENNReal.le_rpow_inv_iff hm0]
    refine h.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hm1.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hb]
    ring
  -- Raise to the power `1 - 1 / m = (m - 1) / m`.
  have h1 : m / (m - 1) * (1 - 1 / m) = 1 := by field_simp
  have h2 : 1 / (m - 1) * (1 - 1 / m) = 1 / m := by field_simp
  calc a = (a ^ (m / (m - 1))) ^ (1 - 1 / m) := by rw [← ENNReal.rpow_mul, h1, ENNReal.rpow_one]
    _ ≤ (K * b ^ (1 / (m - 1)) * g) ^ (1 - 1 / m) := ENNReal.rpow_le_rpow key hθ
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hθ, ENNReal.mul_rpow_of_nonneg _ _ hθ,
        ← ENNReal.rpow_mul, h2]

/-- The planar Gagliardo–Nirenberg inequality for `4 ≤ q`, with the constant
`(C q / 2) ^ (1 - 2 / q)`, `C = TauCeti.sobolevConst 2 1`. -/
private theorem eLpNorm_le_of_finrank_eq_two_of_four_le (hE : finrank ℝ E = 2) {u : E → F}
    (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) {q : ℝ≥0} (hq : 4 ≤ q) :
    eLpNorm u q volume ≤ ((sobolevConst 2 1 * (q / 2) : ℝ≥0) : ℝ≥0∞) ^ (1 - 2 / q : ℝ) *
      eLpNorm u 2 volume ^ (2 / q : ℝ) * eLpNorm (fderiv ℝ u) 2 volume ^ (1 - 2 / q : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℝ≥0, q = 2 * m := ⟨q / 2, (mul_div_cancel₀ q two_ne_zero).symm⟩
  have hm2 : (2 : ℝ) ≤ m := by
    have : (4 : ℝ) ≤ 2 * m := by exact_mod_cast hq
    linarith
  have hm : 1 < m := by exact_mod_cast (by linarith : (1 : ℝ) < m)
  have hm1 : (0 : ℝ) < m - 1 := by linarith
  set t : ℝ := m * (m - 2) / (m - 1) ^ 2 with ht
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg m.coe_nonneg (by linarith)) (by positivity)
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]
    nlinarith
  have hexp : 2 * ENNReal.ofReal m = ((2 * m : ℝ≥0) : ℝ≥0∞) := by simp
  have hinterp : eLpNorm u (2 * ENNReal.ofReal (m - 1)) volume ≤
      eLpNorm u 2 volume ^ (1 - t) * eLpNorm u (2 * m : ℝ≥0) volume ^ t := by
    refine eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨ht0, ht1⟩ <|
      inv_eq_of_inv_toReal_eq ?_ two_ne_zero ?_ ⟨ht0, ht1⟩ ?_
    · simp [hm]
    · exact_mod_cast (by positivity : (2 * m : ℝ≥0) ≠ 0)
    · have key : (2 * (m - 1) : ℝ)⁻¹ = (1 - t) * 2⁻¹ + t * (2 * m : ℝ)⁻¹ := by
        rw [ht]
        field_simp
        ring
      simpa [ENNReal.toReal_ofReal hm1.le] using key
  have hpow := eLpNorm_rpow_le_mul_eLpNorm_rpow_mul hE hu h2u hm
  rw [hexp] at hpow
  have h := le_rpow_mul_rpow_mul_rpow
    (hu.continuous.memLp_of_hasCompactSupport h2u).eLpNorm_ne_top (by linarith) ht
    (hpow.trans (by gcongr))
  have hdiv : (2 : ℝ) / (2 * m : ℝ≥0) = 1 / m := by
    push_cast
    field_simp
  rwa [hdiv, mul_div_cancel_left₀ m two_ne_zero]

/-- The planar Gagliardo–Nirenberg inequality for `2 ≤ q ≤ 4`, with constant `1`: interpolation
between `L²` and Ladyzhenskaya's inequality in `L⁴`. -/
private theorem eLpNorm_le_of_finrank_eq_two_of_le_four (hE : finrank ℝ E = 2) {u : E → F}
    (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) {q : ℝ≥0} (h2q : 2 ≤ q) (hq : q ≤ 4) :
    eLpNorm u q volume ≤
      eLpNorm u 2 volume ^ (2 / q : ℝ) * eLpNorm (fderiv ℝ u) 2 volume ^ (1 - 2 / q : ℝ) := by
  have h2q' : (2 : ℝ) ≤ q := by exact_mod_cast h2q
  have hq' : (q : ℝ) ≤ 4 := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set θ : ℝ := 1 - 2 / q with hθ
  have hθ0 : 0 ≤ θ := (one_sub_two_div_mem_Icc h2q).1
  have hθ1 : 2 * θ ≤ 1 := by
    have : 1 / 2 ≤ 2 / (q : ℝ) := by rw [div_le_div_iff₀ two_pos hq0]; linarith
    linarith
  have hmem : 2 * θ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, hθ1⟩
  calc eLpNorm u q volume
      ≤ eLpNorm u 2 volume ^ (1 - 2 * θ) * eLpNorm u 4 volume ^ (2 * θ) := by
        refine eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hmem <|
          inv_eq_of_inv_toReal_eq ?_ two_ne_zero four_ne_zero hmem ?_
        · exact_mod_cast hq0.ne'
        · have key : (q : ℝ)⁻¹ = (1 - 2 * θ) * 2⁻¹ + 2 * θ * 4⁻¹ := by
            rw [hθ]
            field_simp
            ring
          simpa using key
    _ = eLpNorm u 2 volume ^ (1 - 2 * θ) * (eLpNorm u 4 volume ^ 2) ^ θ := by
        rw [ENNReal.rpow_mul, ENNReal.rpow_ofNat]
    _ ≤ eLpNorm u 2 volume ^ (1 - 2 * θ) *
          (eLpNorm u 2 volume * eLpNorm (fderiv ℝ u) 2 volume) ^ θ := by
        gcongr
        exact eLpNorm_four_sq_le_of_finrank_eq_two hE h2u hu
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0, ← mul_assoc,
          ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hθ0]
        congr 2
        linarith

/-- **The Gagliardo–Nirenberg inequality in dimension two**, `L²` form. Let `E` be a two-dimensional
real inner product space with its Lebesgue measure, and let `2 ≤ q < ∞`. A compactly supported `C¹`
map `u` from `E` to a real inner product space satisfies

`‖u‖_q ≤ C(q) ‖u‖₂ ^ (2 / q) ‖∇u‖₂ ^ (1 - 2 / q)`

with `C(q) = TauCeti.planarGagliardoNirenbergConst q`, where `∇u = fderiv ℝ u` carries the
operator norm. -/
theorem eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_fderiv_rpow_of_finrank_eq_two
    (hE : finrank ℝ E = 2) {u : E → F} (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u)
    {q : ℝ≥0} (hq : 2 ≤ q) :
    eLpNorm u q volume ≤ planarGagliardoNirenbergConst q *
      eLpNorm u 2 volume ^ (2 / q : ℝ) * eLpNorm (fderiv ℝ u) 2 volume ^ (1 - 2 / q : ℝ) := by
  have hθ := (one_sub_two_div_mem_Icc hq).1
  rw [planarGagliardoNirenbergConst_def, ENNReal.coe_rpow_of_nonneg _ hθ]
  rcases le_total 4 q with h4 | h4
  · refine (eLpNorm_le_of_finrank_eq_two_of_four_le hE hu h2u h4).trans ?_
    gcongr
    exact le_max_right _ _
  · refine (eLpNorm_le_of_finrank_eq_two_of_le_four hE hu h2u hq h4).trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_left' ?_
    rw [← ENNReal.one_rpow (1 - 2 / q : ℝ)]
    exact ENNReal.rpow_le_rpow (by simp) hθ

/-- **The Gagliardo–Nirenberg inequality for weak derivatives** in dimension two. For
`2 ≤ q < ∞`, a field `u ∈ L²` with values in a real inner product space and with a weak derivative
`U ∈ L²` satisfies

`‖u‖_q ≤ C(q) ‖u‖₂ ^ (2 / q) ‖U‖₂ ^ (1 - 2 / q)`

with `C(q) = TauCeti.planarGagliardoNirenbergConst q`, where `‖U‖₂` is the `L²` norm of the
pointwise operator norm. -/
theorem HasWeakFDerivOn.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_finrank_eq_two
    (hE : finrank ℝ E = 2) {q : ℝ≥0} (hq : 2 ≤ q) {u : E → F} {U : E → E →L[ℝ] F}
    (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU : MemLp U 2) :
    eLpNorm u q volume ≤ planarGagliardoNirenbergConst q *
      eLpNorm u 2 volume ^ (2 / q : ℝ) * eLpNorm U 2 volume ^ (1 - 2 / q : ℝ) := by
  have h := hu.eLpNorm_le_mul_rpow_mul_rpow_of_forall_contDiff one_le_two ENNReal.ofNat_ne_top
    (one_sub_two_div_mem_Icc hq) (C := planarGagliardoNirenbergConst q) (q := q)
    (fun φ hφ hφc ↦ by
      simpa only [sub_sub_cancel] using
        eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_fderiv_rpow_of_finrank_eq_two hE
          (hφ.of_le (by exact_mod_cast le_top)) hφc hq) hu2 hU
  rwa [sub_sub_cancel] at h

/-! ### The inequality on `W^{1,2}_0(Ω)` -/

/-- **The Gagliardo–Nirenberg inequality on `W^{1,2}_0(Ω)`** in dimension two. For `2 ≤ q < ∞`,
every real-valued `u ∈ W^{1,2}_0(Ω)` on an open set `Ω ⊆ E` satisfies

`‖u‖_{L^q(Ω)} ≤ C(q) ‖u‖_{L²(Ω)} ^ (2 / q) ‖∇u‖_{L²(Ω)} ^ (1 - 2 / q)`

with `C(q) = TauCeti.planarGagliardoNirenbergConst q`. For `Ω = E` the hypothesis holds for every
`u ∈ W^{1,2}(E)` by `TauCeti.W1p.mem_w1p0Submodule_top`. -/
theorem W1p.eLpNorm_value_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow_of_finrank_eq_two
    (hE : finrank ℝ E = 2) {q : ℝ≥0} (hq : 2 ≤ q) {Ω : Opens E}
    {u : W1p (volume : Measure E) Ω 2} (hu : u ∈ w1p0Submodule volume Ω 2) :
    eLpNorm (W1p.value u : E → ℝ) q (volume.restrict Ω) ≤ planarGagliardoNirenbergConst q *
      ‖W1p.value u‖ₑ ^ (2 / q : ℝ) * ‖W1p.gradient u‖ₑ ^ (1 - 2 / q : ℝ) :=
  W1p.eLpNorm_value_le_mul_rpow_mul_rpow_of_forall_testFunction (by positivity)
    (one_sub_two_div_mem_Icc hq).1 (fun phi ↦
      eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_fderiv_rpow_of_finrank_eq_two hE
        (phi.contDiff.of_le (by simp)) phi.hasCompactSupport hq) hu

/-- In dimension two, every `u ∈ W^{1,2}_0(Ω)` satisfies
`‖u‖_{L^q(Ω)} ≤ C(q) ‖u‖_{W^{1,2}(Ω)}` for `2 ≤ q < ∞`, with
`C(q) = TauCeti.planarGagliardoNirenbergConst q`. -/
theorem W1p.eLpNorm_value_le_mul_enorm_of_finrank_eq_two (hE : finrank ℝ E = 2) {q : ℝ≥0}
    (hq : 2 ≤ q) {Ω : Opens E} {u : W1p (volume : Measure E) Ω 2}
    (hu : u ∈ w1p0Submodule volume Ω 2) :
    eLpNorm (W1p.value u : E → ℝ) q (volume.restrict Ω) ≤
      planarGagliardoNirenbergConst q * ‖u‖ₑ := by
  have hθ := (one_sub_two_div_mem_Icc hq).1
  calc eLpNorm (W1p.value u : E → ℝ) q (volume.restrict Ω)
      ≤ planarGagliardoNirenbergConst q * ‖W1p.value u‖ₑ ^ (2 / q : ℝ) *
          ‖W1p.gradient u‖ₑ ^ (1 - 2 / q : ℝ) :=
        W1p.eLpNorm_value_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow_of_finrank_eq_two
          hE hq hu
    _ ≤ planarGagliardoNirenbergConst q * ‖u‖ₑ ^ (2 / q : ℝ) * ‖u‖ₑ ^ (1 - 2 / q : ℝ) := by
        gcongr
        · exact W1p.enorm_value_le u
        · exact W1p.enorm_gradient_le u
    _ = planarGagliardoNirenbergConst q * ‖u‖ₑ := by
        rw [mul_assoc, ENNReal.rpow_mul_rpow_one_sub _ (by positivity) (sub_nonneg.1 hθ)]

/-- **The embedding `W^{1,2}_0(Ω) → L^q(Ω)` in dimension two**, for `2 ≤ q < ∞` and any open set
`Ω`, as a continuous linear map. It sends `u` to its own class in `L^q(Ω)`
(`TauCeti.W1p0.coeFn_planarLpEmbeddingL`). The `Fact (1 ≤ q)` instance in its type comes from
`ENNReal.one_le_coe_of_two_le`. -/
def W1p0.planarLpEmbeddingL (hE : finrank ℝ E = 2) {q : ℝ≥0} (hq : 2 ≤ q) {Ω : Opens E} :
    letI := Fact.mk (ENNReal.one_le_coe_of_two_le hq)
    W1p0 (volume : Measure E) Ω 2 →L[ℝ] Lp ℝ q (volume.restrict (Ω : Set E)) := by
  letI := Fact.mk (ENNReal.one_le_coe_of_two_le hq)
  exact W1p0.toLpL fun u ↦ W1p.eLpNorm_value_le_mul_enorm_of_finrank_eq_two hE hq
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.property)

/-- The embedding `TauCeti.W1p0.planarLpEmbeddingL` does not change the function. -/
theorem W1p0.coeFn_planarLpEmbeddingL (hE : finrank ℝ E = 2) {q : ℝ≥0} (hq : 2 ≤ q)
    {Ω : Opens E} (u : W1p0 (volume : Measure E) Ω 2) :
    W1p0.planarLpEmbeddingL hE hq u =ᵐ[volume.restrict Ω]
      (W1p.value (u : W1p volume Ω 2) : E → ℝ) := by
  let _ := Fact.mk (ENNReal.one_le_coe_of_two_le hq)
  rw [W1p0.planarLpEmbeddingL]
  exact W1p0.coeFn_toLpL _ u

/-- The embedding `TauCeti.W1p0.planarLpEmbeddingL` is bounded by
`TauCeti.planarGagliardoNirenbergConst q` times the graph norm. -/
theorem W1p0.norm_planarLpEmbeddingL_le (hE : finrank ℝ E = 2) {q : ℝ≥0} (hq : 2 ≤ q)
    {Ω : Opens E} (u : W1p0 (volume : Measure E) Ω 2) :
    ‖W1p0.planarLpEmbeddingL hE hq u‖ ≤ planarGagliardoNirenbergConst q * ‖u‖ := by
  let _ := Fact.mk (ENNReal.one_le_coe_of_two_le hq)
  rw [W1p0.planarLpEmbeddingL]
  exact ContinuousLinearMap.le_of_opNorm_le _ (W1p0.norm_toLpL_le _) u

/-! ### Parabolic interpolation -/

section Parabolic

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {q : ℝ≥0} {r : ℝ≥0∞} {Ω : Opens E}
  {u : α → W1p0 (volume : Measure E) Ω 2}

/-- The relation `1 / r + 1 / q = 1 / 2` gives `2 ≤ q` and `1 / r = θ / 2` with
`θ = 1 - 2 / q`. -/
private theorem two_le_and_inv_eq_of_inv_add_inv_eq (hr : r⁻¹ + (q : ℝ≥0∞)⁻¹ = 2⁻¹) :
    2 ≤ q ∧ r⁻¹ = ENNReal.ofReal ((1 - 2 / q) / 2) := by
  have hq : (2 : ℝ≥0∞) ≤ q := ENNReal.inv_le_inv.1 (hr ▸ le_add_self)
  have hq2 : 2 ≤ q := by exact_mod_cast hq
  have hq0 : q ≠ 0 := (two_pos.trans_le hq2).ne'
  have hr0 : r⁻¹ ≠ ∞ := ne_top_of_le_ne_top (by simp) (hr ▸ le_self_add : r⁻¹ ≤ 2⁻¹)
  refine ⟨hq2, ?_⟩
  have hreal : r⁻¹.toReal + (q : ℝ)⁻¹ = 2⁻¹ := by
    simpa [ENNReal.toReal_add hr0, hq0] using congrArg ENNReal.toReal hr
  rw [← ENNReal.ofReal_toReal hr0, eq_sub_of_add_eq hreal]
  congr 1
  field_simp

/-- **Parabolic interpolation** in dimension two. Let `1 / r + 1 / q = 1 / 2` with `q < ∞`, so that
`2 / r + d / q = d / 2` for `d = 2`. For an almost everywhere strongly measurable family `u` of
elements of `W^{1,2}_0(Ω)`, `Ω ⊆ E` open, indexed by a measure space,

`‖u‖_{L^r(L^q)} ≤ C(q) ‖u‖_{L^∞(L²)} ^ (2 / q) ‖∇u‖_{L²(L²)} ^ (1 - 2 / q)`

with `C(q) = TauCeti.planarGagliardoNirenbergConst q` and all spatial norms over `Ω`. The
exponents are `2 / q = 1 - 2 / r` and `1 - 2 / q = 2 / r`. -/
theorem
    W1p0.eLpNorm_eLpNorm_value_le_mul_eLpNorm_value_rpow_mul_eLpNorm_gradient_rpow_of_finrank_eq_two
    (hE : finrank ℝ E = 2) (hr : r⁻¹ + (q : ℝ≥0∞)⁻¹ = 2⁻¹) (hu : AEStronglyMeasurable u ν) :
    eLpNorm (fun t ↦ eLpNorm (W1p.value (u t : W1p volume Ω 2) : E → ℝ) q (volume.restrict Ω))
        r ν ≤
      planarGagliardoNirenbergConst q *
        eLpNorm (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ∞ ν ^ (2 / q : ℝ) *
        eLpNorm (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) 2 ν ^ (1 - 2 / q : ℝ) := by
  obtain ⟨hq, hr'⟩ := two_le_and_inv_eq_of_inv_add_inv_eq hr
  have h := W1p0.eLpNorm_le_mul_eLpNorm_value_rpow_mul_eLpNorm_gradient_rpow_of_ae_le
    (C := planarGagliardoNirenbergConst q)
    (one_sub_two_div_mem_Icc hq) hr' hu
    ((W1p0.aestronglyMeasurable_value hu).aemeasurable_eLpNorm_Lp .rfl
      (q : ℝ≥0∞)).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  · rwa [sub_sub_cancel] at h
  · rw [eNorm_eq_self, sub_sub_cancel]
    exact W1p.eLpNorm_value_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow_of_finrank_eq_two
      hE hq ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 (u t).property)

/-- **The energy class lies in `L^r(L^q)`** in dimension two. Let `1 / r + 1 / q = 1 / 2` with
`q < ∞`. An almost everywhere strongly measurable family `u` in `W^{1,2}_0(Ω)` has its image under
the embedding `TauCeti.W1p0.planarLpEmbeddingL : W^{1,2}_0(Ω) → L^q(Ω)` in `L^r`, provided
`u ∈ L^∞(L²)` and, when `2 < q`, `∇u ∈ L²(L²)`. -/
theorem W1p0.memLp_planarLpEmbeddingL_comp (hE : finrank ℝ E = 2) (hq : 2 ≤ q)
    (hr : r⁻¹ + (q : ℝ≥0∞)⁻¹ = 2⁻¹) (hu : AEStronglyMeasurable u ν)
    (hvalue : eLpNorm (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ∞ ν ≠ ∞)
    (hgradient : 2 < q → eLpNorm (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) 2 ν ≠ ∞) :
    letI := Fact.mk (ENNReal.one_le_coe_of_two_le hq)
    MemLp (fun t ↦ W1p0.planarLpEmbeddingL hE hq (u t)) r ν := by
  let _ := Fact.mk (ENNReal.one_le_coe_of_two_le hq)
  refine W1p0.memLp_of_ae_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow
    (C := planarGagliardoNirenbergConst q)
    (one_sub_two_div_mem_Icc hq)
    (two_le_and_inv_eq_of_inv_add_inv_eq hr).2 hu
    ((W1p0.planarLpEmbeddingL hE hq).continuous.comp_aestronglyMeasurable hu)
    (.of_forall fun t ↦ ?_) (fun _ ↦ hvalue) fun hθ ↦ hgradient ?_
  · rw [Lp.eNorm_def, eLpNorm_congr_ae (W1p0.coeFn_planarLpEmbeddingL hE hq (u t)),
      sub_sub_cancel]
    exact W1p.eLpNorm_value_le_mul_enorm_value_rpow_mul_enorm_gradient_rpow_of_finrank_eq_two
      hE hq ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 (u t).property)
  · refine hq.lt_of_ne ?_
    rintro rfl
    norm_num at hθ

/-- **The energy class lies in `L⁴` of time and space** in dimension two. Let `u` be an almost
everywhere strongly measurable family in `W^{1,2}_0(Ω)`, indexed by a measure space `α`, with
`u ∈ L^∞(L²)` and `∇u ∈ L²(L²)`. Then `u` is represented by a function `w ∈ L⁴(α × Ω)`, and

`‖w‖₄ ≤ C(4) ‖u‖_{L^∞(L²)} ^ (1 / 2) ‖∇u‖_{L²(L²)} ^ (1 / 2)`

with `C(4) = TauCeti.planarGagliardoNirenbergConst 4`. -/
theorem W1p0.exists_memLp_four_prod_ae_ae_eq_value_of_finrank_eq_two
    (hE : finrank ℝ E = 2) (hu : AEStronglyMeasurable u ν)
    (hvalue : eLpNorm (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ∞ ν ≠ ∞)
    (hgradient : eLpNorm (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) 2 ν ≠ ∞) :
    ∃ w : α × E → ℝ, MemLp w 4 (ν.prod (volume.restrict Ω)) ∧
      (∀ᵐ t ∂ν, (fun x ↦ w (t, x)) =ᵐ[volume.restrict Ω]
        (W1p.value (u t : W1p volume Ω 2) : E → ℝ)) ∧
      eLpNorm w 4 (ν.prod (volume.restrict Ω)) ≤
        planarGagliardoNirenbergConst 4 *
          eLpNorm (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ∞ ν ^ (1 / 2 : ℝ) *
          eLpNorm (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) 2 ν ^ (1 / 2 : ℝ) := by
  have hr : ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = 2⁻¹ := by
    rw [ENNReal.coe_ofNat, ENNReal.inv_four_add_inv_four]
  have h4 : (2 : ℝ≥0) ≤ 4 := by norm_num
  let _ := Fact.mk (ENNReal.one_le_coe_of_two_le h4)
  have hT := W1p0.memLp_planarLpEmbeddingL_comp hE h4 hr hu hvalue fun _ ↦ hgradient
  obtain ⟨w, hw, hwu, hwnorm⟩ := hT.exists_memLp_prod_ae_ae_eq ENNReal.coe_ne_top
    (.of_forall fun t ↦ W1p0.coeFn_planarLpEmbeddingL hE h4 (u t))
  have hhalf : (2 / (4 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hhalf' : (1 - 2 / (4 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have h := hwnorm.trans_le <|
    W1p0.eLpNorm_eLpNorm_value_le_mul_eLpNorm_value_rpow_mul_eLpNorm_gradient_rpow_of_finrank_eq_two
      hE hr hu
  rw [hhalf', hhalf, ENNReal.coe_ofNat] at h
  rw [ENNReal.coe_ofNat] at hw
  exact ⟨w, hw, hwu, h⟩

end Parabolic

end TauCeti
