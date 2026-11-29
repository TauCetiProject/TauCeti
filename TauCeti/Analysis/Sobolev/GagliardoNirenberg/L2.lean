/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.FunctionalSpaces.SobolevInequality
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# The `L²`-based Gagliardo–Nirenberg inequality in dimension at least three

Let `E` be a real inner product space of dimension `d ≥ 3` with its Lebesgue measure. For
`0 ≤ θ ≤ 1` and the exponent `q` with `1 / q = 1 / 2 - θ / d`, that is `2 ≤ q ≤ 2 d / (d - 2)` and
`θ = d (1 / 2 - 1 / q)`, this file proves the Gagliardo–Nirenberg inequality

`‖u‖_q ≤ C(d) ^ θ ‖u‖₂ ^ (1 - θ) ‖∇u‖₂ ^ θ`.

It holds for compactly supported `C¹` maps `u : E → F` into a real inner product space, and for
real-valued `u` in the zero-boundary Sobolev space `W^{1,2}_0(Ω)` of any open set `Ω ⊆ E`, with
the norms taken over `Ω`. Every `u ∈ W^{1,2}(E)` lies in `W^{1,2}_0(E)`
(`TauCeti.W1p.mem_w1p0Submodule_top`), so the case `Ω = E` is the inequality on `W^{1,2}(E)`; a
vector field is handled componentwise. The constant `C(d) = TauCeti.sobolevConst d 2` depends on
the dimension alone. In dimension three with `q = 4` and `θ = 3 / 4` this is Ladyzhenskaya's
inequality `‖u‖₄ ≤ C ‖u‖₂ ^ (1 / 4) ‖∇u‖₂ ^ (3 / 4)` with an absolute constant `C`.

Integrating the inequality in time gives the parabolic interpolation inequality. Let
`2 ≤ r ≤ ∞` and `2 ≤ q ≤ 2 d / (d - 2)` satisfy `2 / r + d / q = d / 2`, and set `θ = 2 / r`. A
family `u(t)` in `W^{1,2}_0(Ω)` with `u ∈ L^∞(L²)` and `∇u ∈ L²(L²)` lies in `L^r(L^q)`, with

`‖u‖_{L^r(L^q)} ≤ C(d) ^ θ ‖u‖_{L^∞(L²)} ^ (1 - θ) ‖∇u‖_{L²(L²)} ^ θ`.

The time variable ranges over an arbitrary measure space. These are the bounds through which the
energy class `L^∞(0,T; L²) ∩ L²(0,T; H¹)` of the Navier–Stokes equations controls the convective
term, for instance `L⁴(0,T; L³)` and `L^{10/3}` in dimension three.

## The argument

The inequality interpolates between the trivial endpoint `θ = 0` and the Sobolev inequality
`‖u‖_{2⋆} ≤ C(d) ‖∇u‖₂`, `1 / 2⋆ = 1 / 2 - 1 / d`, at `θ = 1`: logarithmic convexity of the `Lᵖ`
norms (`MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow`) gives
`‖u‖_q ≤ ‖u‖₂ ^ (1 - θ) ‖u‖_{2⋆} ^ θ`. The Sobolev inequality for test functions is Mathlib's
`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner`; its constant depends on the chosen space and
measure, so `TauCeti.eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv` transports it from
`EuclideanSpace ℝ (Fin d)` along a linear isometry, which preserves Lebesgue measure and operator
norms. On `W^{1,2}_0(Ω)` the Sobolev inequality passes from test functions by
`TauCeti.W1p.eLpNorm_value_le_of_forall_testFunction`, since test functions are dense in
`W^{1,2}_0(Ω)` by definition.

## Main results

* `TauCeti.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_fderiv_rpow`: the Gagliardo–Nirenberg
  inequality for compactly supported `C¹` maps, and `TauCeti.eLpNorm_four_le_of_finrank_eq_three`
  its case `d = 3`, `q = 4`.
* `TauCeti.W1p.eLpNorm_value_le_mul_enorm_rpow_mul_enorm_gradient_rpow`: the inequality on
  `W^{1,2}_0(Ω)`, with `TauCeti.W1p.eLpNorm_value_four_le_of_finrank_eq_three` its case `d = 3`,
  `q = 4`.
* `TauCeti.W1p.eLpNorm_value_le_max_mul_enorm`: the uniform bound
  `‖u‖_q ≤ max(1, C(d)) ‖u‖_{W^{1,2}}` on `W^{1,2}_0(Ω)` for `2 ≤ q ≤ 2 d / (d - 2)`, with
  `TauCeti.W1p.memLp_value_of_three_le_finrank` the inclusion `W^{1,2}_0(Ω) ⊆ L^q(Ω)` and
  `TauCeti.W1p0.exists_lpEmbeddingL_of_three_le_finrank` the continuous linear embedding
  `W^{1,2}_0(Ω) → L^q(Ω)`.
* `TauCeti.W1p0.eLpNorm_eLpNorm_value_le_mul_eLpNorm_rpow_mul_eLpNorm_gradient_rpow`: the
  parabolic interpolation inequality, and `TauCeti.W1p0.memLp_comp_of_three_le_finrank` the
  membership of the `L^q(Ω)`-valued family in `L^r`.

## References

* E. Gagliardo, *Ulteriori proprietà di alcune classi di funzioni in più variabili*, Ricerche Mat.
  8 (1959).
* L. Nirenberg, *On elliptic partial differential equations*, Ann. Scuola Norm. Sup. Pisa 13
  (1959), Lecture II.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and Navier–Stokes
  Equations*, Theorem A.26.
* O. A. Ladyzhenskaya, *The Mathematical Theory of Viscous Incompressible Flow*, 2nd ed., Chapter 1,
  §1.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The reciprocal exponents `1 / q = 1 / 2 - θ / d`, `0 ≤ θ ≤ 1`, of the `L²`-based
Gagliardo–Nirenberg inequality in dimension `d ≥ 3` fill the interval
`0 < 1 / 2 - 1 / d ≤ 1 / q ≤ 1 / 2`. -/
private theorem inv_mem_Icc_of_eq_sub_div {d : ℕ} (hd : 3 ≤ d) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {x : ℝ} (hx : x = 2⁻¹ - θ / d) :
    0 < 2⁻¹ - (d : ℝ)⁻¹ ∧ x ∈ Icc (2⁻¹ - (d : ℝ)⁻¹) 2⁻¹ := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hθd : θ / d ≤ (d : ℝ)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) hθ.2
  have hd3 : (d : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) hd'
  have hθ0 : 0 ≤ θ / d := div_nonneg hθ.1 (by positivity)
  subst hx
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The exponent `2⋆` of the Sobolev embedding of `W^{1,2}` in dimension `d ≥ 3`, with
`1 / 2⋆ = 1 / 2 - 1 / d`. -/
private theorem exists_sobolevExponent_two {d : ℕ} (hd : 3 ≤ d) :
    ∃ s : ℝ≥0, (s : ℝ)⁻¹ = 2⁻¹ - (d : ℝ)⁻¹ := by
  have hpos := (inv_mem_Icc_of_eq_sub_div hd (θ := 0) ⟨le_rfl, zero_le_one⟩ rfl).1
  refine ⟨((2 : ℝ)⁻¹ - (d : ℝ)⁻¹)⁻¹.toNNReal, ?_⟩
  rw [Real.coe_toNNReal _ (inv_pos.2 hpos).le, inv_inv]

/-- The exponent relation `1 / q = (1 - θ) / 2 + θ / 2⋆` behind the interpolation between `L²`
and `L^{2⋆}`, read in `ℝ≥0∞`. -/
private theorem inv_coe_eq_of_inv_eq {d : ℕ} (hd : 3 ≤ d) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {q s : ℝ≥0} (hq : (q : ℝ)⁻¹ = 2⁻¹ - θ / d) (hs : (s : ℝ)⁻¹ = 2⁻¹ - (d : ℝ)⁻¹) :
    (q : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * (s : ℝ≥0∞)⁻¹ := by
  obtain ⟨hpos, hq1, -⟩ := inv_mem_Icc_of_eq_sub_div hd hθ hq
  have hq0 : 0 < (q : ℝ)⁻¹ := hpos.trans_le hq1
  have hs0 : 0 < (s : ℝ)⁻¹ := hs ▸ hpos
  have hcoe : ∀ t : ℝ≥0, 0 < (t : ℝ)⁻¹ → (t : ℝ≥0∞)⁻¹ = ENNReal.ofReal (t : ℝ)⁻¹ := fun t ht ↦ by
    rw [ENNReal.ofReal_inv_of_pos (inv_pos.1 ht), ENNReal.ofReal_coe_nnreal]
  rw [hcoe q hq0, hcoe s hs0, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_mul (by linarith [hθ.2]), ← ENNReal.ofReal_mul hθ.1,
    ← ENNReal.ofReal_add (mul_nonneg (by linarith [hθ.2]) (by norm_num)) (mul_nonneg hθ.1 hs0.le),
    hq, hs]
  congr 1
  ring

/-- **The Gagliardo–Nirenberg inequality**, `L²` form, in dimension `d ≥ 3`. Let `E` be a real
inner product space of dimension `d ≥ 3` with its Lebesgue measure, `0 ≤ θ ≤ 1` and
`1 / q = 1 / 2 - θ / d`, so that `2 ≤ q ≤ 2 d / (d - 2)`. A compactly supported `C¹` map `u` from
`E` to a real inner product space satisfies

`‖u‖_q ≤ C(d) ^ θ ‖u‖₂ ^ (1 - θ) ‖Du‖₂ ^ θ`

with `C(d) = TauCeti.sobolevConst d 2`. The exponent `θ = d (1 / 2 - 1 / q)` is the one forced by
the dilations `u ↦ u (λ ·)`. -/
theorem eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_fderiv_rpow (hd : 3 ≤ finrank ℝ E) {u : E → F}
    (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {q : ℝ≥0} (hq : (q : ℝ)⁻¹ = 2⁻¹ - θ / finrank ℝ E) :
    eLpNorm u q volume ≤ (sobolevConst (finrank ℝ E) 2 : ℝ≥0∞) ^ θ *
      eLpNorm u 2 volume ^ (1 - θ) * eLpNorm (fderiv ℝ u) 2 volume ^ θ := by
  obtain ⟨s, hs⟩ := exists_sobolevExponent_two hd
  have hS := eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv (p := 2) hu h2u one_le_two (by omega)
    (by rw [hs, NNReal.coe_inv, NNReal.coe_ofNat])
  rw [NNReal.coe_ofNat, ENNReal.coe_ofNat] at hS
  calc eLpNorm u q volume ≤ eLpNorm u 2 volume ^ (1 - θ) * eLpNorm u s volume ^ θ :=
        eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ (inv_coe_eq_of_inv_eq hd hθ hq hs)
    _ ≤ eLpNorm u 2 volume ^ (1 - θ) *
          ((sobolevConst (finrank ℝ E) 2 : ℝ≥0∞) * eLpNorm (fderiv ℝ u) 2 volume) ^ θ := by
        gcongr
        exact hθ.1
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.1]; ring

/-- **Ladyzhenskaya's inequality in dimension three.** On a three-dimensional real inner product
space, a compactly supported `C¹` map `u` into a real inner product space satisfies
`‖u‖₄ ≤ C ‖u‖₂ ^ (1 / 4) ‖Du‖₂ ^ (3 / 4)` with the absolute constant
`C = TauCeti.sobolevConst 3 2 ^ (3 / 4)`. -/
theorem eLpNorm_four_le_of_finrank_eq_three (hE : finrank ℝ E = 3) {u : E → F}
    (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u) :
    eLpNorm u 4 volume ≤ (sobolevConst 3 2 : ℝ≥0∞) ^ (3 / 4 : ℝ) *
      eLpNorm u 2 volume ^ (1 / 4 : ℝ) * eLpNorm (fderiv ℝ u) 2 volume ^ (3 / 4 : ℝ) := by
  have h := eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_fderiv_rpow (q := 4) hE.ge hu h2u
    (θ := 3 / 4) ⟨by norm_num, by norm_num⟩ (by rw [hE]; norm_num)
  rw [hE] at h
  norm_num at h ⊢
  exact h

/-! ### The inequality on `W^{1,2}_0(Ω)` -/

/-- The Sobolev inequality `‖u‖_{2⋆} ≤ C(d) ‖∇u‖₂` on `W^{1,2}_0(Ω)`, transferred from test
functions. -/
private theorem W1p.eLpNorm_value_le_sobolevConst_mul_enorm_gradient (hd : 3 ≤ finrank ℝ E)
    {s : ℝ≥0} (hs : (s : ℝ)⁻¹ = 2⁻¹ - (finrank ℝ E : ℝ)⁻¹) {Ω : Opens E}
    {u : W1p (volume : Measure E) Ω 2} (hu : u ∈ w1p0Submodule volume Ω 2) :
    eLpNorm (W1p.value u : E → ℝ) s (volume.restrict Ω) ≤
      sobolevConst (finrank ℝ E) 2 * ‖W1p.gradient u‖ₑ := by
  refine W1p.eLpNorm_value_le_of_forall_testFunction (fun φ ↦ ?_) hu
  have hφ := eLpNorm_le_sobolevConst_mul_eLpNorm_fderiv (p := 2) (φ.contDiff.of_le (by simp))
    φ.hasCompactSupport one_le_two (by omega) (by rw [hs, NNReal.coe_inv, NNReal.coe_ofNat])
  rwa [NNReal.coe_ofNat, ENNReal.coe_ofNat] at hφ

/-- **The Gagliardo–Nirenberg inequality on `W^{1,2}_0(Ω)`** in dimension `d ≥ 3`. For
`0 ≤ θ ≤ 1` and `1 / q = 1 / 2 - θ / d`, every real-valued `u ∈ W^{1,2}_0(Ω)` on an open set
`Ω ⊆ E` satisfies

`‖u‖_{L^q(Ω)} ≤ C(d) ^ θ ‖u‖_{L²(Ω)} ^ (1 - θ) ‖∇u‖_{L²(Ω)} ^ θ`

with `C(d) = TauCeti.sobolevConst d 2`. For `Ω = E` the hypothesis holds for every
`u ∈ W^{1,2}(E)` by `TauCeti.W1p.mem_w1p0Submodule_top`. -/
theorem W1p.eLpNorm_value_le_mul_enorm_rpow_mul_enorm_gradient_rpow (hd : 3 ≤ finrank ℝ E)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {q : ℝ≥0} (hq : (q : ℝ)⁻¹ = 2⁻¹ - θ / finrank ℝ E)
    {Ω : Opens E} {u : W1p (volume : Measure E) Ω 2} (hu : u ∈ w1p0Submodule volume Ω 2) :
    eLpNorm (W1p.value u : E → ℝ) q (volume.restrict Ω) ≤
      (sobolevConst (finrank ℝ E) 2 : ℝ≥0∞) ^ θ *
        ‖W1p.value u‖ₑ ^ (1 - θ) * ‖W1p.gradient u‖ₑ ^ θ := by
  obtain ⟨s, hs⟩ := exists_sobolevExponent_two hd
  calc eLpNorm (W1p.value u : E → ℝ) q (volume.restrict Ω)
      ≤ ‖W1p.value u‖ₑ ^ (1 - θ) * eLpNorm (W1p.value u : E → ℝ) s (volume.restrict Ω) ^ θ := by
        rw [Lp.eNorm_def]
        exact eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow hθ (inv_coe_eq_of_inv_eq hd hθ hq hs)
    _ ≤ ‖W1p.value u‖ₑ ^ (1 - θ) *
          ((sobolevConst (finrank ℝ E) 2 : ℝ≥0∞) * ‖W1p.gradient u‖ₑ) ^ θ := by
        gcongr
        · exact hθ.1
        · exact W1p.eLpNorm_value_le_sobolevConst_mul_enorm_gradient hd hs hu
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.1]; ring

/-- **Ladyzhenskaya's inequality on `W^{1,2}_0(Ω)` in dimension three**: every real-valued
`u ∈ W^{1,2}_0(Ω)` on an open set `Ω ⊆ E` satisfies
`‖u‖_{L⁴(Ω)} ≤ C ‖u‖_{L²(Ω)} ^ (1 / 4) ‖∇u‖_{L²(Ω)} ^ (3 / 4)` with the absolute constant
`C = TauCeti.sobolevConst 3 2 ^ (3 / 4)`. -/
theorem W1p.eLpNorm_value_four_le_of_finrank_eq_three (hE : finrank ℝ E = 3) {Ω : Opens E}
    {u : W1p (volume : Measure E) Ω 2} (hu : u ∈ w1p0Submodule volume Ω 2) :
    eLpNorm (W1p.value u : E → ℝ) 4 (volume.restrict Ω) ≤
      (sobolevConst 3 2 : ℝ≥0∞) ^ (3 / 4 : ℝ) *
        ‖W1p.value u‖ₑ ^ (1 / 4 : ℝ) * ‖W1p.gradient u‖ₑ ^ (3 / 4 : ℝ) := by
  have h := W1p.eLpNorm_value_le_mul_enorm_rpow_mul_enorm_gradient_rpow (q := 4) hE.ge
    (θ := 3 / 4) ⟨by norm_num, by norm_num⟩ (by rw [hE]; norm_num) hu
  rw [hE] at h
  norm_num at h ⊢
  exact h

/-- **The Sobolev embedding of `W^{1,2}_0(Ω)` into `L^q(Ω)` with an explicit constant** in
dimension `d ≥ 3`: for `2 ≤ q ≤ 2 d / (d - 2)`, that is `1 / 2 - 1 / d ≤ 1 / q ≤ 1 / 2`, every
real-valued `u ∈ W^{1,2}_0(Ω)` on an open set `Ω ⊆ E` satisfies
`‖u‖_{L^q(Ω)} ≤ max(1, C(d)) ‖u‖_{W^{1,2}(Ω)}` with `C(d) = TauCeti.sobolevConst d 2`. -/
theorem W1p.eLpNorm_value_le_max_mul_enorm (hd : 3 ≤ finrank ℝ E) {q : ℝ≥0} (hq2 : 2 ≤ q)
    (hq : 2⁻¹ - (finrank ℝ E : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) {Ω : Opens E}
    {u : W1p (volume : Measure E) Ω 2} (hu : u ∈ w1p0Submodule volume Ω 2) :
    eLpNorm (W1p.value u : E → ℝ) q (volume.restrict Ω) ≤
      (max 1 (sobolevConst (finrank ℝ E) 2) : ℝ≥0) * ‖u‖ₑ := by
  obtain ⟨s, hs⟩ := exists_sobolevExponent_two hd
  have hs0 : 0 < (s : ℝ)⁻¹ :=
    hs ▸ (inv_mem_Icc_of_eq_sub_div hd (θ := 0) ⟨le_rfl, zero_le_one⟩ rfl).1
  have hqs : (q : ℝ≥0∞) ≤ s := by
    have hq0 : (0 : ℝ) < q := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
      linarith
    exact_mod_cast (inv_le_inv₀ (inv_pos.1 hs0) hq0).1 (hs ▸ hq)
  refine (eLpNorm_le_max_of_le_of_le two_ne_zero (by exact_mod_cast hq2) hqs).trans
    (max_le ?_ ?_)
  · calc eLpNorm (W1p.value u : E → ℝ) 2 (volume.restrict Ω) = 1 * ‖W1p.value u‖ₑ := by
          rw [one_mul, Lp.eNorm_def]
      _ ≤ (max 1 (sobolevConst (finrank ℝ E) 2) : ℝ≥0) * ‖u‖ₑ := by
          gcongr
          · exact_mod_cast le_max_left _ _
          · exact W1p.enorm_value_le u
  · refine (W1p.eLpNorm_value_le_sobolevConst_mul_enorm_gradient hd hs hu).trans ?_
    gcongr
    · exact le_max_right _ _
    · exact W1p.enorm_gradient_le u

/-- **The Sobolev embedding `W^{1,2}_0(Ω) ⊆ L^q(Ω)`** in dimension `d ≥ 3`, for every
`2 ≤ q ≤ 2 d / (d - 2)`, that is `1 / 2 - 1 / d ≤ 1 / q ≤ 1 / 2`. -/
theorem W1p.memLp_value_of_three_le_finrank (hd : 3 ≤ finrank ℝ E) {q : ℝ≥0} (hq2 : 2 ≤ q)
    (hq : 2⁻¹ - (finrank ℝ E : ℝ)⁻¹ ≤ (q : ℝ)⁻¹) {Ω : Opens E}
    {u : W1p (volume : Measure E) Ω 2} (hu : u ∈ w1p0Submodule volume Ω 2) :
    MemLp (W1p.value u : E → ℝ) q (volume.restrict Ω) :=
  memLp_iff.mpr <| (W1p.eLpNorm_value_le_max_mul_enorm hd hq2 hq hu).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)

/-- **The Sobolev embedding `W^{1,2}_0(Ω) → L^q(Ω)` as a continuous linear map** in dimension
`d ≥ 3`, for `2 ≤ q ≤ 2 d / (d - 2)`: it sends `u` to its value, viewed in `L^q(Ω)`. -/
theorem W1p0.exists_lpEmbeddingL_of_three_le_finrank (hd : 3 ≤ finrank ℝ E) {q : ℝ≥0}
    [Fact (1 ≤ (q : ℝ≥0∞))] (hq2 : 2 ≤ q) (hq : 2⁻¹ - (finrank ℝ E : ℝ)⁻¹ ≤ (q : ℝ)⁻¹)
    (Ω : Opens E) :
    ∃ S : W1p0 (volume : Measure E) Ω 2 →L[ℝ] Lp ℝ q (volume.restrict Ω),
      ∀ u, S u =ᵐ[volume.restrict Ω] W1p.value (u : W1p volume Ω 2) := by
  -- Embed `W^{1,2}(E)`, then precompose with the extension by zero `W^{1,2}_0(Ω) → W^{1,2}(E)`.
  obtain ⟨S, hS⟩ := W1p.exists_lpEmbeddingL_of_eLpNorm_value_le
    (Omega := ⊤) (V := ((⊤ : Opens E) : Set E)) subset_rfl
    ⟨_, fun v ↦
      W1p.eLpNorm_value_le_max_mul_enorm hd hq2 hq (W1p.mem_w1p0Submodule_top (by simp) v)⟩
  have hΩ : (Ω : Set E) ⊆ ((⊤ : Opens E) : Set E) := SetLike.coe_subset_coe.mpr le_top
  refine ⟨(Lp.restrictOfSubsetL hΩ).comp
    (S.comp ((w1p0Submodule volume ⊤ 2).toSubmodule.subtypeL.comp (W1p0.extendByZeroL le_top))),
    fun u ↦ ?_⟩
  have h : (S (W1p0.extendByZeroL le_top u) : E → ℝ) =ᵐ[volume.restrict Ω]
      (Ω : Set E).indicator (W1p.value (u : W1p volume Ω 2)) :=
    ae_restrict_of_ae_restrict_of_subset hΩ ((hS _).trans (W1p0.value_extendByZeroL_ae le_top u))
  exact (Lp.coeFn_restrictOfSubsetL hΩ _).trans
    (h.trans (indicator_ae_eq_restrict Ω.isOpen.measurableSet.nullMeasurableSet))

/-! ### Parabolic interpolation -/

/-- **Parabolic interpolation** in dimension `d ≥ 3`. Let `0 ≤ θ ≤ 1`, `1 / q = 1 / 2 - θ / d` and
`1 / r = θ / 2`, so that `2 / r + d / q = d / 2` with `2 ≤ r ≤ ∞` and `2 ≤ q ≤ 2 d / (d - 2)`.
For an almost everywhere strongly measurable family `u` of elements of `W^{1,2}_0(Ω)`, `Ω ⊆ E`
open, indexed by a measure space,

`‖u‖_{L^r(L^q)} ≤ C(d) ^ θ ‖u‖_{L^∞(L²)} ^ (1 - θ) ‖∇u‖_{L²(L²)} ^ θ`

with `C(d) = TauCeti.sobolevConst d 2` and all spatial norms over `Ω`. -/
theorem W1p0.eLpNorm_eLpNorm_value_le_mul_eLpNorm_rpow_mul_eLpNorm_gradient_rpow {α : Type*}
    [MeasurableSpace α] {ν : Measure α} (hd : 3 ≤ finrank ℝ E) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) {q : ℝ≥0} (hq : (q : ℝ)⁻¹ = 2⁻¹ - θ / finrank ℝ E) {r : ℝ≥0∞}
    (hr : r⁻¹ = ENNReal.ofReal (θ / 2)) {Ω : Opens E} {u : α → W1p0 (volume : Measure E) Ω 2}
    (hu : AEStronglyMeasurable u ν) :
    eLpNorm (fun t ↦ eLpNorm (W1p.value (u t : W1p volume Ω 2) : E → ℝ) q (volume.restrict Ω))
        r ν ≤
      (sobolevConst (finrank ℝ E) 2 : ℝ≥0∞) ^ θ *
        eLpNorm (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ∞ ν ^ (1 - θ) *
        eLpNorm (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) 2 ν ^ θ := by
  set C := sobolevConst (finrank ℝ E) 2
  obtain ⟨hpos, hqd, hq2⟩ := inv_mem_Icc_of_eq_sub_div hd hθ hq
  have hq2 : 2 ≤ q := by
    have h := (inv_le_inv₀ (inv_pos.1 (hpos.trans_le hqd)) two_pos).1 hq2
    exact_mod_cast h
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast one_le_two.trans hq2⟩
  -- The `L^q` norm of `u t` is the norm of its image under the embedding
  -- `W^{1,2}_0(Ω) → L^q(Ω)`, hence measurable in `t`.
  obtain ⟨S, hS⟩ := W1p0.exists_lpEmbeddingL_of_three_le_finrank hd hq2 hqd Ω
  have hf : (fun t ↦ eLpNorm (W1p.value (u t : W1p volume Ω 2) : E → ℝ) q (volume.restrict Ω)) =
      fun t ↦ ‖S (u t)‖ₑ := by
    ext t
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hS (u t))]
  have hval : AEStronglyMeasurable (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ν := by
    simpa only [W1p0.valueL_apply] using W1p0.valueL.continuous.comp_aestronglyMeasurable hu
  have hgrad : AEStronglyMeasurable (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) ν := by
    simpa only [Function.comp_apply, W1p.gradientL_apply] using
      (W1p.gradientL.continuous.comp continuous_subtypeVal).comp_aestronglyMeasurable hu
  -- Hölder's inequality for the pointwise Gagliardo–Nirenberg bound, with `L^∞` and `L²` in time.
  have h := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le (p₀ := ∞) (p₁ := 2) hθ
    (by rw [hr, ENNReal.inv_top, mul_zero, zero_add, ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_ofNat, div_eq_mul_inv])
    (hf ▸ (continuous_eNorm.comp S.continuous).comp_aestronglyMeasurable hu) hval
    (hgrad.const_smul (C : ℝ)) (.of_forall fun t ↦ ?_)
  · rw [eLpNorm_const_smul, ENNReal.mul_rpow_of_nonneg _ _ hθ.1] at h
    refine h.trans_eq ?_
    rw [Real.eNorm_eq_ofReal C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    ring
  · rw [eNorm_eq_self, Pi.smul_apply, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hθ.1,
      Real.eNorm_eq_ofReal C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    refine (W1p.eLpNorm_value_le_mul_enorm_rpow_mul_enorm_gradient_rpow hd hθ hq
      (u t).property).trans_eq ?_
    ring

/-- **The energy class lies in `L^r(L^q)`** in dimension `d ≥ 3`. Let `0 ≤ θ ≤ 1`,
`1 / q = 1 / 2 - θ / d` and `1 / r = θ / 2`, and let `S : W^{1,2}_0(Ω) → L^q(Ω)` be the Sobolev
embedding (`TauCeti.W1p0.exists_lpEmbeddingL_of_three_le_finrank`). An almost everywhere strongly
measurable family `u` in `W^{1,2}_0(Ω)` with `u ∈ L^∞(L²)` and `∇u ∈ L²(L²)` has its
`L^q(Ω)`-valued image `S ∘ u` in `L^r`. -/
theorem W1p0.memLp_comp_of_three_le_finrank {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (hd : 3 ≤ finrank ℝ E) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (hq : (q : ℝ)⁻¹ = 2⁻¹ - θ / finrank ℝ E) {r : ℝ≥0∞} (hr : r⁻¹ = ENNReal.ofReal (θ / 2))
    {Ω : Opens E} {S : W1p0 (volume : Measure E) Ω 2 →L[ℝ] Lp ℝ q (volume.restrict Ω)}
    (hS : ∀ v, S v =ᵐ[volume.restrict Ω] W1p.value (v : W1p volume Ω 2))
    {u : α → W1p0 (volume : Measure E) Ω 2} (hu : AEStronglyMeasurable u ν)
    (hvalue : eLpNorm (fun t ↦ W1p.value (u t : W1p volume Ω 2)) ∞ ν ≠ ∞)
    (hgradient : eLpNorm (fun t ↦ W1p.gradient (u t : W1p volume Ω 2)) 2 ν ≠ ∞) :
    MemLp (fun t ↦ S (u t)) r ν := by
  have hf : (fun t ↦ ‖S (u t)‖ₑ) =
      fun t ↦ eLpNorm (W1p.value (u t : W1p volume Ω 2) : E → ℝ) q (volume.restrict Ω) := by
    ext t
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hS (u t))]
  refine memLp_iff.mpr ?_
  rw [← eLpNorm_eNorm _ (S.continuous.comp_aestronglyMeasurable hu), hf]
  refine (W1p0.eLpNorm_eLpNorm_value_le_mul_eLpNorm_rpow_mul_eLpNorm_gradient_rpow hd hθ hq hr
    hu).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_ne_top_of_nonneg hθ.1 ENNReal.coe_ne_top).lt_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith [hθ.2]) hvalue).lt_top)
    (ENNReal.rpow_ne_top_of_nonneg hθ.1 hgradient).lt_top

end TauCeti
