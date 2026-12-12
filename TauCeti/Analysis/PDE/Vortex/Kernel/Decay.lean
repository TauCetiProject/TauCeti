/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.FiniteKernel
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Truncation
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Exp
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.SoftMin
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Lebesgue.Truncation

/-!
# Exponential decay of the kernel of the gauge-fixed vortex operator

Let `x` be a plane vortex, in the coordinates of `TauCeti.Vortex.equation`, with `|α| → 1` and
`∇₁ α → 0` at infinity, and let `L_x = d₀* ⊕ d₁` be its gauge-fixed operator
(`TauCeti.Vortex.gaugeFixedOperator`). The `C²` square-integrable solutions of `L_x y = 0`
(`TauCeti.Vortex.gaugeFixedKernel`) form the tangent space of the vortex moduli space. This file
proves that they decay exponentially at every rate below the vacuum mass `1 / 2`: with
`ρ(z) = √(1 + |z|²)` and `c < 1 / 2`, there is `K`, depending only on the vortex and `c`, such
that every kernel element satisfies

`‖exp(c ρ) y‖₂ ≤ K ‖y‖₂`

(`TauCeti.Vortex.exists_eLpNorm_exp_mul_smul_le_of_mem_gaugeFixedKernel`). In particular
`exp(c ρ) y` is square integrable
(`TauCeti.Vortex.memLp_exp_mul_smul_of_mem_gaugeFixedKernel`). This is the decay that the kernel
projections need in the exponentially weighted estimates for the complement inverse, whose output
estimate is `TauCeti.Vortex.exists_eLpNorm_exp_mul_smul_le_of_integral_inner_gaugeFixedAdjoint_eq`:
for an orthonormal basis `(eᵢ)` of the finite-dimensional kernel and `c ≥ 0`, the projection
`Π f = ∑ ⟪f, eᵢ⟫ eᵢ` satisfies `‖exp(c ρ) Π f‖₂ ≤ (∑ᵢ ‖exp(c ρ) eᵢ‖₂) ‖f‖₂`, and the bound here
makes the right side finite. The projection itself is not constructed here.

The proof is an Agmon-type estimate (Agmon 1982), which uses `ρ` only as a smooth function with
gradient at most one, so it is carried out for any such `Φ` in place of `ρ`. Suppose the exterior
coercivity of `L_x` holds at a mass `c₁` for variations vanishing where `|Φ - s₀| ≤ r`; for `Φ = ρ`
this region contains the disc of radius `R` outside which
`TauCeti.Vortex.exists_exterior_integral_norm_sq_gaugeFixedOperator_ge` gives it, at every mass
`c₁ < 1 / 2`. Since `L_x (χ y) = σ(dχ) y` for a kernel element `y`, it gives
`c₁² ∫ |χ y|² ≤ ∫ |dχ|² |y|²` for every bounded weight `χ` vanishing on that region
(`TauCeti.Vortex.mul_integral_norm_sq_smul_le_of_mem_gaugeFixedKernel`). Take `χ = (1 - b) V` for
a cutoff `b` along `Φ`, equal to one where `|Φ - s₀| ≤ r` and vanishing where `|Φ - s₀|` exceeds a
larger `R₂` (`TauCeti.exists_contDiff_cutoff_comp_sub`), and the bounded weights
`V = W / (1 + ε W)`, `W = exp(c (Φ - s₀))`, whose logarithmic gradient is at most `c ≥ 0`. Then
`|dχ|² ≤ c² χ² + K₀`, where `K₀` collects the terms carrying `db`, which live where
`|Φ - s₀| ≤ R₂`. Since `c < c₁`, the term `c² χ²` is absorbed on the left, leaving a bound on
`∫ V² |y|²` that is uniform in `ε`, and Fatou's lemma
(`TauCeti.lintegral_ofReal_sq_mul_le_of_forall_lintegral_div_one_add_mul_le`) lets `ε → 0`. This
gives `‖exp(c (Φ - s₀)) y‖₂ ≤ K ‖y‖₂` with `K` depending only on `c`, `c₁` and `r`
(`exists_forall_eLpNorm_exp_mul_sub_smul_le_of_mul_integral_norm_sq_le`). For `Φ = ρ` this gives
the bound above with a constant depending only on `c`, the mass `c₁` and the radius `R` of the
exterior estimate (`exists_forall_eLpNorm_exp_mul_smul_le_of_mul_integral_norm_sq_le`). For the
smooth framed vortices of degree `m` whose zeros lie in a fixed disc, the exterior estimate holds
with a common radius
(`exists_forall_exterior_integral_norm_sq_gaugeFixedOperator_ge_of_forall_mem_norm_le`), so
the decay bound holds with one constant over every compact window of divisors, collisions of zeros
included (`exists_forall_eLpNorm_exp_mul_smul_le_of_mem_gaugeFixedKernel_of_forall_mem_norm_le`).

**Weights centred on the zeros.** The weight `exp(c ρ)` is centred at the origin, so it is large at
a zero far from the origin, and no constant serves the whole noncompact moduli space. Centring
the weight on the zeros instead does. At a fixed distance from every zero the exterior estimate
holds with constants depending only on the degree `m`
(`exists_forall_integral_norm_sq_gaugeFixedOperator_ge_of_forall_le_norm_sub`), and the smooth soft
minimum `Φ` of the regularized distances to the zeros (`TauCeti.softMinDist`), which is within
`1 + log m` of the distance to the zeros, takes the place of `ρ`. So, with `d_D(z)` the distance
from `z` to the zeros of a vortex with divisor `D`, every kernel element satisfies
`‖exp(c d_D) y‖₂ ≤ K ‖y‖₂` with `K` depending only on `m` and `c`, uniformly over all of
`Sym ℂ m`, including clusters of zeros that separate or move off to infinity
(`exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_gaugeFixedKernel`).

## Main results

* `TauCeti.Vortex.exists_eLpNorm_exp_mul_smul_le_of_mem_gaugeFixedKernel`: the weighted bound on
  the kernel.
* `TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_smul_le_of_mul_integral_norm_sq_le`: the same
  bound for every field satisfying a given exterior estimate, with a constant depending only on
  the rate and the exterior estimate.
* `TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_sub_smul_le_of_mul_integral_norm_sq_le`: the
  bound with the weight `exp(c (Φ - s₀))` for a smooth `Φ` with gradient at most one, from an
  exterior estimate outside the region where `|Φ - s₀| ≤ r`.
* `exists_forall_eLpNorm_exp_mul_smul_le_of_mem_gaugeFixedKernel_of_forall_mem_norm_le`: the
  bound with one constant for all vortices of degree `m` whose zeros lie in a fixed disc.
* `exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_gaugeFixedKernel`: the bound with weights
  centred on the zeros, with one constant for all vortices of degree `m`.
* `TauCeti.Vortex.memLp_exp_mul_smul_of_mem_gaugeFixedKernel`: kernel elements decay
  exponentially in `L²`.

## References

* S. Agmon, *Lectures on Exponential Decay of Solutions of Second-Order Elliptic Equations:
  Bounds on Eigenfunctions of N-Body Schrödinger Operators*, Mathematical Notes 29, Princeton
  University Press, 1982.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)}

/-! ### Pointwise bounds for the weight `(1 - b) V` -/

/-- The derivative `(1 - β) dV - V db` of the weight `(1 - b) V` at a point, where
`|dV| ≤ d V` and `|db| ≤ a`, is bounded by `d² ((1 - β) V)² + (2 d a + a²) E²`, provided
`V ≤ E` wherever `db ≠ 0`. -/
private theorem norm_sq_smul_add_smul_neg_le {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] {β v d a E : ℝ} {p q : F} (hβ0 : 0 ≤ 1 - β) (hβ1 : 1 - β ≤ 1)
    (hv : 0 ≤ v) (hd : 0 ≤ d) (hp : ‖p‖ ≤ d * v) (hq : ‖q‖ ≤ a) (hqE : q ≠ 0 → v ≤ E) :
    ‖(1 - β) • p + v • -q‖ ^ 2 ≤ d ^ 2 * ((1 - β) * v) ^ 2 + (2 * d * a + a ^ 2) * E ^ 2 := by
  have hp' : ‖(1 - β) • p‖ ≤ d * ((1 - β) * v) := by
    rw [norm_smul, Real.norm_of_nonneg hβ0]
    nlinarith [mul_le_mul_of_nonneg_left hp hβ0]
  have hq' : ‖v • -q‖ = v * ‖q‖ := by rw [norm_smul, norm_neg, Real.norm_of_nonneg hv]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add hp' hq'.le)) 2
  have hdχ : d * ((1 - β) * v) ≤ d * v :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hv hβ1) hd
  have hcross : v * ‖q‖ * (2 * (d * v) + v * ‖q‖) ≤ (2 * d * a + a ^ 2) * E ^ 2 := by
    have ha : 0 ≤ a := (norm_nonneg _).trans hq
    rcases eq_or_ne q 0 with rfl | hq0
    · simp only [norm_zero, mul_zero, zero_mul]
      exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hd) ha) (sq_nonneg a))
        (sq_nonneg E)
    have hvE := hqE hq0
    have hE : 0 ≤ E := hv.trans hvE
    have hvq : v * ‖q‖ ≤ E * a := mul_le_mul hvE hq (norm_nonneg _) hE
    calc v * ‖q‖ * (2 * (d * v) + v * ‖q‖) ≤ E * a * (2 * (d * E) + E * a) :=
          mul_le_mul hvq (add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hvE hd) zero_le_two) hvq)
            (add_nonneg (by positivity) (mul_nonneg hv (norm_nonneg _))) (mul_nonneg hE ha)
      _ = (2 * d * a + a ^ 2) * E ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg hv (norm_nonneg q)) (sub_nonneg.2 hdχ)]

/-- Writing `v = (1 - β) v + β v`, with `β v ≤ E`, gives `v² ≤ 2 ((1 - β) v)² + 2 E²`. -/
private theorem sq_le_two_mul_sq_add_two_mul_sq {β v E : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hv : 0 ≤ v) (hβE : β ≠ 0 → v ≤ E) (hE : 0 ≤ E) :
    v ^ 2 ≤ 2 * ((1 - β) * v) ^ 2 + 2 * E ^ 2 := by
  have hbv : β * v ≤ E := by
    rcases eq_or_ne β 0 with rfl | hβ
    · simpa using hE
    · exact (mul_le_of_le_one_left hv hβ1).trans (hβE hβ)
  have hbv2 : (β * v) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (mul_nonneg hβ0 hv) hbv 2
  nlinarith [sq_nonneg ((1 - β) * v - β * v)]

/-! ### The weighted estimate -/

/-- `|χ y|²` is integrable for a kernel element `y` and a continuous weight with `χ² ≤ C`. -/
private theorem integrable_norm_smul_sq_of_mem_gaugeFixedKernel {χ : ℂ → ℝ} (hχ : Continuous χ)
    {C : ℝ} (hχC : ∀ z, χ z ^ 2 ≤ C) {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hyK : y ∈ gaugeFixedKernel x) : Integrable fun z ↦ ‖χ z • y z‖ ^ 2 :=
  ((mem_gaugeFixedKernel.1 hyK).2.1.integrable_sq_mul_norm_sq hχ.aestronglyMeasurable
    (ae_of_all _ hχC)).congr (ae_of_all _ fun z ↦ by
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs])

/-- **Agmon's absorption.** If `L_x` satisfies the exterior estimate with mass `c₁` for variations
vanishing on a set `S`, a kernel element `y` and a bounded `C²` weight `χ` vanishing on `S`, with
`|dχ|² ≤ d² χ² + K₀` and `d² < c₁²`, satisfy `(c₁² - d²) ∫ |χ y|² ≤ K₀ ∫ |y|²`. -/
private theorem sub_mul_integral_norm_sq_smul_le (hx : Continuous x) {S : Set ℂ} {c₁ d K₀ M : ℝ}
    (hR : ∀ u : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 u → HasCompactSupport u →
      (∀ z ∈ S, u z = 0) → c₁ ^ 2 * (∫ z, ‖u z‖ ^ 2) ≤ ∫ z, ‖gaugeFixedOperator x u z‖ ^ 2)
    {χ : ℂ → ℝ} {χ' : ℂ → ℂ →L[ℝ] ℝ} (hχ : ContDiff ℝ 2 χ) (hχM : ∀ z, |χ z| ≤ M)
    (hχ0 : ∀ z ∈ S, χ z = 0) (hχd : ∀ z, HasFDerivAt χ (χ' z) z) (hχ'c : Continuous χ')
    (hχ' : ∀ z, ‖χ' z‖ ^ 2 ≤ d ^ 2 * χ z ^ 2 + K₀) {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hyK : y ∈ gaugeFixedKernel x) :
    (c₁ ^ 2 - d ^ 2) * ∫ z, ‖χ z • y z‖ ^ 2 ≤ K₀ * ∫ z, ‖y z‖ ^ 2 := by
  have hn : Integrable fun z ↦ ‖y z‖ ^ 2 :=
    (mem_gaugeFixedKernel.1 hyK).2.1.integrable_norm_pow two_ne_zero
  have hχ2 (z : ℂ) : χ z ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 (hχM z)).1 (abs_le.1 (hχM z)).2
  have hχy := integrable_norm_smul_sq_of_mem_gaugeFixedKernel hχ.continuous hχ2 hyK
  have hB : Integrable fun z ↦ ‖χ' z‖ ^ 2 * ‖y z‖ ^ 2 :=
    Integrable.mono' (hn.const_mul (d ^ 2 * M ^ 2 + K₀))
      ((hχ'c.norm.pow 2).aestronglyMeasurable.mul hn.aestronglyMeasurable)
      (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ((hχ' z).trans ?_) (sq_nonneg _)
        nlinarith [hχ2 z, sq_nonneg d])
  have hext := mul_integral_norm_sq_smul_le_of_mem_gaugeFixedKernel hx hR hχ hχM hχ0 hχd hyK hB
  have hRHS : ∫ z, ‖χ' z‖ ^ 2 * ‖y z‖ ^ 2 ≤
      d ^ 2 * (∫ z, ‖χ z • y z‖ ^ 2) + K₀ * ∫ z, ‖y z‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hχy.const_mul _)
      (hn.const_mul _)]
    refine integral_mono hB ((hχy.const_mul _).add (hn.const_mul _)) fun z ↦ ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_right (hχ' z) (sq_nonneg ‖y z‖)]
  linarith

/-- **The absorption for the weight `(1 - b) V`.** Let `b` be a cutoff equal to one on the set `S`
of the exterior estimate (mass `c₁`), whose derivative `db` is continuous, vanishes outside a set
`T` and satisfies `|db| ≤ a`, and let `V ≥ 0` be a bounded `C²` weight with `|dV| ≤ d V` and
`V ≤ E` on `T`. Then `(c₁² - d²) ∫ |(1 - b) V y|² ≤ (2 d a + a²) E² ∫ |y|²` on kernel
elements. -/
private theorem sub_mul_integral_norm_sq_cutoff_smul_le (hx : Continuous x) {S T : Set ℂ}
    {c₁ d a E B : ℝ}
    (hR : ∀ u : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 u → HasCompactSupport u →
      (∀ z ∈ S, u z = 0) → c₁ ^ 2 * (∫ z, ‖u z‖ ^ 2) ≤ ∫ z, ‖gaugeFixedOperator x u z‖ ^ 2)
    (hd : 0 ≤ d) {b : ℂ → ℝ} {b' : ℂ → ℂ →L[ℝ] ℝ} (hb : ContDiff ℝ 2 b)
    (hb01 : ∀ z, 0 ≤ b z ∧ b z ≤ 1) (hb1 : ∀ z ∈ S, b z = 1)
    (hbd : ∀ z, HasFDerivAt b (b' z) z) (hbb : ∀ z, ‖b' z‖ ≤ a) (hb'c : Continuous b')
    (hb'0 : ∀ z ∉ T, b' z = 0) {V : ℂ → ℝ} (hV : ContDiff ℝ 2 V) (hV0 : ∀ z, 0 ≤ V z)
    (hVB : ∀ z, V z ≤ B) (hdV : ∀ z, ‖fderiv ℝ V z‖ ≤ d * V z)
    (hVE : ∀ z ∈ T, V z ≤ E) {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hyK : y ∈ gaugeFixedKernel x) :
    (c₁ ^ 2 - d ^ 2) * ∫ z, ‖((1 - b z) * V z) • y z‖ ^ 2 ≤
      (2 * d * a + a ^ 2) * E ^ 2 * ∫ z, ‖y z‖ ^ 2 := by
  exact sub_mul_integral_norm_sq_smul_le (χ := fun z ↦ (1 - b z) * V z) (M := B) hx hR
    ((contDiff_const.sub hb).mul hV)
    (fun z ↦ by
      rw [abs_of_nonneg (mul_nonneg (by linarith [hb01 z]) (hV0 z))]
      exact (mul_le_of_le_one_left (hV0 z) (by linarith [hb01 z])).trans (hVB z))
    (fun z hz ↦ by simp [hb1 z hz])
    (fun z ↦ ((hbd z).const_sub 1).mul (hV.differentiable two_ne_zero z).hasFDerivAt)
    (((continuous_const.sub hb.continuous).smul (hV.continuous_fderiv two_ne_zero)).add
      (hV.continuous.smul hb'c.neg))
    (fun z ↦ norm_sq_smul_add_smul_neg_le (by linarith [hb01 z]) (by linarith [hb01 z])
      (hV0 z) hd (hdV z) (hbb z) fun hq ↦ hVE z (by_contra fun hz ↦ hq (hb'0 z hz))) hyK

/-- **The estimate for a bounded weight.** Under the hypotheses of
`sub_mul_integral_norm_sq_cutoff_smul_le`, with `d < c₁`, every kernel element satisfies
`∫ V² |y|² ≤ K ∫ |y|²`, with `K` independent of the bound on `V`. -/
private theorem lintegral_ofReal_sq_mul_norm_sq_le (hx : Continuous x) {S T : Set ℂ}
    {c₁ d a E B : ℝ}
    (hR : ∀ u : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 u → HasCompactSupport u →
      (∀ z ∈ S, u z = 0) → c₁ ^ 2 * (∫ z, ‖u z‖ ^ 2) ≤ ∫ z, ‖gaugeFixedOperator x u z‖ ^ 2)
    (hd : 0 ≤ d) (hdc₁ : d < c₁) (hE : 0 ≤ E) {b : ℂ → ℝ} {b' : ℂ → ℂ →L[ℝ] ℝ}
    (hb : ContDiff ℝ 2 b) (hb01 : ∀ z, 0 ≤ b z ∧ b z ≤ 1) (hb1 : ∀ z ∈ S, b z = 1)
    (hb0 : ∀ z ∉ T, b z = 0) (hbd : ∀ z, HasFDerivAt b (b' z) z)
    (hbb : ∀ z, ‖b' z‖ ≤ a) (hb'c : Continuous b') (hb'0 : ∀ z ∉ T, b' z = 0)
    {V : ℂ → ℝ} (hV : ContDiff ℝ 2 V) (hV0 : ∀ z, 0 ≤ V z)
    (hVB : ∀ z, V z ≤ B) (hdV : ∀ z, ‖fderiv ℝ V z‖ ≤ d * V z)
    (hVE : ∀ z ∈ T, V z ≤ E) {y : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hyK : y ∈ gaugeFixedKernel x) :
    ∫⁻ z, ENNReal.ofReal (V z ^ 2 * ‖y z‖ ^ 2) ≤ ENNReal.ofReal
      ((2 * ((2 * d * a + a ^ 2) * E ^ 2 / (c₁ ^ 2 - d ^ 2)) + 2 * E ^ 2) * ∫ z, ‖y z‖ ^ 2) := by
  have hy₂ := (mem_gaugeFixedKernel.1 hyK).2.1
  have hn : Integrable fun z ↦ ‖y z‖ ^ 2 := hy₂.integrable_norm_pow two_ne_zero
  have hgap : 0 < c₁ ^ 2 - d ^ 2 := by nlinarith
  have hχ := sub_mul_integral_norm_sq_cutoff_smul_le hx hR hd hb hb01 hb1 hbd hbb hb'c hb'0 hV
    hV0 hVB hdV hVE hyK
  have hχy := integrable_norm_smul_sq_of_mem_gaugeFixedKernel (χ := fun z ↦ (1 - b z) * V z)
    ((continuous_const.sub hb.continuous).mul hV.continuous) (fun z ↦ pow_le_pow_left₀
      (mul_nonneg (by linarith [hb01 z]) (hV0 z))
      ((mul_le_of_le_one_left (hV0 z) (by linarith [hb01 z])).trans (hVB z)) 2) hyK
  have hVy : Integrable fun z ↦ V z ^ 2 * ‖y z‖ ^ 2 :=
    hy₂.integrable_sq_mul_norm_sq hV.continuous.aestronglyMeasurable
      (ae_of_all _ fun z ↦ pow_le_pow_left₀ (hV0 z) (hVB z) 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hVy (.of_forall fun z ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- `V² ≤ 2 ((1 - b) V)² + 2 E²`, since `b V ≤ E`.
  calc ∫ z, V z ^ 2 * ‖y z‖ ^ 2
      ≤ ∫ z, (2 * ‖((1 - b z) * V z) • y z‖ ^ 2 + 2 * E ^ 2 * ‖y z‖ ^ 2) :=
        integral_mono hVy ((hχy.const_mul _).add (hn.const_mul _)) fun z ↦ by
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          nlinarith [mul_le_mul_of_nonneg_right (sq_le_two_mul_sq_add_two_mul_sq (hb01 z).1
            (hb01 z).2 (hV0 z) (fun hβ ↦ hVE z (by_contra fun hz ↦ hβ (hb0 z hz))) hE)
            (sq_nonneg ‖y z‖)]
    _ = 2 * (∫ z, ‖((1 - b z) * V z) • y z‖ ^ 2) + 2 * E ^ 2 * ∫ z, ‖y z‖ ^ 2 := by
      rw [integral_add (hχy.const_mul _) (hn.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ 2 * ((2 * d * a + a ^ 2) * E ^ 2 * (∫ z, ‖y z‖ ^ 2) / (c₁ ^ 2 - d ^ 2)) +
          2 * E ^ 2 * ∫ z, ‖y z‖ ^ 2 := by
      gcongr
      rw [le_div_iff₀ hgap]
      linarith
    _ = _ := by ring

/-! ### Exponential decay of the kernel -/

/-- **Exponential decay of the vortex kernel from an exterior estimate, along a phase.** Let
`0 ≤ c < c₁` and `0 ≤ r`. There is a constant `K`, depending only on `c`, `c₁` and `r`, with the
following property. Let `Φ` be a smooth function with gradient at most one, `s₀` a real number, and
`x` a continuous field for which `L_x` satisfies the exterior estimate `c₁² ∫ |u|² ≤ ∫ |L_x u|²`
for every compactly supported `C²` variation `u` vanishing where `|Φ - s₀| ≤ r`. Then every `C²`
square-integrable solution `y` of `L_x y = 0` satisfies

`‖exp(c (Φ - s₀)) y‖₂ ≤ K ‖y‖₂`.

For `Φ(z) = √(1 + |z|²)` the region where `|Φ - s₀| ≤ r` can be taken to contain a given disc; for
a smooth distance to the zeros of a vortex, a neighbourhood of the zeros. -/
theorem exists_forall_eLpNorm_exp_mul_sub_smul_le_of_mul_integral_norm_sq_le {c c₁ r : ℝ}
    (hc : 0 ≤ c) (hcc₁ : c < c₁) (hr : 0 ≤ r) :
    ∃ K : ℝ≥0, ∀ Φ : ℂ → ℝ, ContDiff ℝ ∞ Φ → (∀ z, ‖fderiv ℝ Φ z‖ ≤ 1) → ∀ (s₀ : ℝ)
      (x : ℂ → EuclideanSpace ℝ (Fin 4)), Continuous x →
      (∀ u : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 u → HasCompactSupport u →
        (∀ z, |Φ z - s₀| ≤ r → u z = 0) →
        c₁ ^ 2 * (∫ z, ‖u z‖ ^ 2) ≤ ∫ z, ‖gaugeFixedOperator x u z‖ ^ 2) →
      ∀ y ∈ gaugeFixedKernel x,
        eLpNorm (fun z ↦ Real.exp (c * (Φ z - s₀)) • y z) 2 ≤ K * eLpNorm y 2 := by
  -- The cutoffs along `Φ` are one where `|Φ - s₀| ≤ r` and vanish where `R₂ < |Φ - s₀|`.
  obtain ⟨R₂, -, hcut⟩ := exists_contDiff_cutoff_comp_sub (E := ℂ) hr one_pos
  set E := Real.exp (c * R₂)
  set K := 2 * ((2 * c * 1 + 1 ^ 2) * E ^ 2 / (c₁ ^ 2 - c ^ 2)) + 2 * E ^ 2
  have hK : 0 ≤ K := by
    have : 0 < c₁ ^ 2 - c ^ 2 := by nlinarith
    positivity
  refine ⟨NNReal.mk √K (Real.sqrt_nonneg K), fun Φ hΦ hΦd s₀ x hx hR y hyK ↦ ?_⟩
  obtain ⟨hy, hy₂, -⟩ := mem_gaugeFixedKernel.1 hyK
  obtain ⟨b, hb, hb01, hb1, hbout, hbb⟩ := hcut hΦ hΦd s₀
  have hbout' (z : ℂ) (hz : z ∉ {z | |Φ z - s₀| ≤ R₂}) : b =ᶠ[𝓝 z] fun _ ↦ 0 :=
    hbout z (lt_of_not_ge hz)
  -- The weight `W = exp (c (Φ - s₀))` has logarithmic gradient at most `c`.
  set W : ℂ → ℝ := fun z ↦ Real.exp (c * (Φ z - s₀))
  have hW : ContDiff ℝ ∞ W := (contDiff_const.mul (hΦ.sub contDiff_const)).exp
  have hdW (z : ℂ) : ‖fderiv ℝ W z‖ ≤ c * W z := by
    have hd := (((hΦ.differentiable (by simp) z).hasFDerivAt.sub_const s₀).const_mul c).exp
    rw [hd.fderiv, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg hc]
    calc Real.exp (c * (Φ z - s₀)) * (c * ‖fderiv ℝ Φ z‖)
        ≤ Real.exp (c * (Φ z - s₀)) * (c * 1) := by gcongr; exact hΦd z
      _ = c * W z := by simp only [W]; ring
  -- The estimate for the bounded weights `V_n = W / (1 + W / (n + 1))`, and Fatou's lemma.
  have hVn (n : ℕ) : ∫⁻ z, ENNReal.ofReal ((W z / (1 + 1 / ((n : ℝ) + 1) * W z)) ^ 2 *
      ‖y z‖ ^ 2) ≤ ENNReal.ofReal (K * ∫ z, ‖y z‖ ^ 2) := by
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    refine lintegral_ofReal_sq_mul_norm_sq_le (S := {z | |Φ z - s₀| ≤ r})
      (T := {z | |Φ z - s₀| ≤ R₂}) hx hR hc hcc₁ (Real.exp_pos _).le (hb.of_le (by simp)) hb01
      hb1 (fun z hz ↦ (hbout' z hz).eq_of_nhds)
      (fun z ↦ (hb.differentiable (by simp) z).hasFDerivAt) hbb (hb.continuous_fderiv (by simp))
      (fun z hz ↦ by rw [(hbout' z hz).fderiv_eq, fderiv_const_apply])
      ((hW.of_le (by simp)).div_one_add_mul (fun _ ↦ (Real.exp_pos _).le) hε.le)
      (fun z ↦ div_one_add_mul_nonneg (Real.exp_pos _).le hε.le)
      (fun _ ↦ div_one_add_mul_le_one_div (Real.exp_pos _).le hε)
      (fun z ↦ norm_fderiv_div_one_add_mul_le (hW.differentiable (by simp) z) (Real.exp_pos _)
        hε.le (hdW z)) (fun z hz ↦ ?_) hyK
    have hz' : |Φ z - s₀| ≤ R₂ := hz
    exact (div_one_add_mul_le_self (Real.exp_pos _).le hε.le).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hz') hc))
  refine (hy₂.eLpNorm_two_smul_le_of_lintegral_le
    (hW.continuous.smul hy.continuous).aestronglyMeasurable hK
    (lintegral_ofReal_sq_mul_le_of_forall_lintegral_div_one_add_mul_le
      hW.continuous.aemeasurable (hy.continuous.norm.pow 2).aemeasurable hVn)).trans_eq ?_
  rw [ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg K)]

/-- **Exponential decay of the vortex kernel from an exterior estimate.** Let `c` be a rate, `c₁`
a mass with `max c 0 < c₁`, and `R` a radius, and put `ρ(z) = √(1 + |z|²)`. There is a constant
`K`, depending only on `c`, `c₁` and `R`, with the following property. Let `x` be a continuous
field for which `L_x` satisfies the exterior estimate `c₁² ∫ |u|² ≤ ∫ |L_x u|²` for every
compactly supported `C²` variation `u` vanishing on the closed disc of radius `R`. Then every `C²`
square-integrable solution `y` of `L_x y = 0` satisfies `‖exp(c ρ) y‖₂ ≤ K ‖y‖₂`. -/
theorem exists_forall_eLpNorm_exp_mul_smul_le_of_mul_integral_norm_sq_le {c c₁ R : ℝ}
    (hc₁ : max c 0 < c₁) :
    ∃ K : ℝ≥0, ∀ x : ℂ → EuclideanSpace ℝ (Fin 4), Continuous x →
      (∀ u : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 u → HasCompactSupport u →
        (∀ z, ‖z‖ ≤ R → u z = 0) →
        c₁ ^ 2 * (∫ z, ‖u z‖ ^ 2) ≤ ∫ z, ‖gaugeFixedOperator x u z‖ ^ 2) →
      ∀ y ∈ gaugeFixedKernel x,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z) 2 ≤ K * eLpNorm y 2 := by
  -- `ρ` is the soft minimum of the distances to `{0}`, smooth with gradient at most one, and
  -- `ρ ≤ √(1 + R²)` on the disc of radius `R`. Work with the rate `max c 0 ≥ c`, as `ρ ≥ 0`.
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_sub_smul_le_of_mul_integral_norm_sq_le
    (le_max_right c 0) hc₁ (Real.sqrt_nonneg (1 + R ^ 2))
  have hρ (z : ℂ) : softMinDist 1 {0} z - 0 = √(1 + ‖z‖ ^ 2) := by simp
  have hdisc (z : ℂ) (hz : ‖z‖ ≤ R) : |softMinDist 1 {0} z - 0| ≤ √(1 + R ^ 2) := by
    rw [hρ, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by gcongr)
  refine ⟨K, fun x hx hR y hyK ↦ ?_⟩
  have h := hK (softMinDist 1 {0}) (contDiff_softMinDist one_pos _)
    (norm_fderiv_softMinDist_le_one one_pos _) 0 x hx
    (fun u hu huc hu0 ↦ hR u hu huc fun z hz ↦ hu0 z (hdisc z hz)) y hyK
  refine (eLpNorm_mono (f := fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z)
    ((continuous_exp_mul_sqrt_add_norm_sq (b := 1) c).smul
      (mem_gaugeFixedKernel.1 hyK).1.continuous).aestronglyMeasurable fun z ↦ ?_).trans h
  rw [hρ, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr
  exact le_max_left c 0

/-- **Exponential decay of the vortex kernel, quantitatively.** Let `x` be a `C¹` plane vortex
with `|α| → 1` and `∇₁ α → 0` at infinity, let `ρ(z) = √(1 + |z|²)` and `c < 1 / 2`. There is `K`
such that every `C²` square-integrable solution `y` of `L_x y = 0` satisfies

`‖exp(c ρ) y‖₂ ≤ K ‖y‖₂`. -/
theorem exists_eLpNorm_exp_mul_smul_le_of_mem_gaugeFixedKernel (hx : ContDiff ℝ 1 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hcov : Tendsto (fun z ↦ covariantDerivative x z 1) (cocompact ℂ) (𝓝 0))
    {c : ℝ} (hc : c < 1 / 2) :
    ∃ K : ℝ≥0, ∀ y ∈ gaugeFixedKernel x,
      eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z) 2 ≤ K * eLpNorm y 2 := by
  -- An exterior mass strictly between `max c 0` and `1 / 2`.
  have hd : max c 0 < 1 / 2 := max_lt hc (by norm_num)
  obtain ⟨R, -, hR⟩ := exists_exterior_integral_norm_sq_gaugeFixedOperator_ge (μ := volume)
    hx hsol hlim hcov (c := (max c 0 + 1 / 2) / 2) (by linarith [le_max_right c 0])
    (by linarith)
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_smul_le_of_mul_integral_norm_sq_le (c := c)
    (c₁ := (max c 0 + 1 / 2) / 2) (by linarith)
  exact ⟨K, hK x hx.continuous hR⟩

/-- **Exponential decay of the vortex kernel, uniformly over a window of divisors.** For every
degree `m`, radius `R₀` and rate `c < 1 / 2` there is a constant `K` with the following property,
where `ρ(z) = √(1 + |z|²)`. Let `x` be a smooth plane vortex with the degree-`m` end framing whose
zeros lie in the closed disc of radius `R₀`. Then every `C²` square-integrable solution `y` of
`L_x y = 0` satisfies

`‖exp(c ρ) y‖₂ ≤ K ‖y‖₂`.

The constant depends only on `m`, `R₀` and `c`, not on the vortex or on the position of its zeros
in the disc, collisions included. Every compact window of `Sym ℂ m` lies in such a disc. -/
theorem exists_forall_eLpNorm_exp_mul_smul_le_of_mem_gaugeFixedKernel_of_forall_mem_norm_le
    (m : ℕ) (R₀ : ℝ) {c : ℝ} (hc : c < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) → (∀ b ∈ D, ‖b‖ ≤ R₀) →
      ∀ y ∈ gaugeFixedKernel x,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z) 2 ≤ K * eLpNorm y 2 := by
  -- The exterior estimate at a mass strictly between `max c 0` and `1 / 2`, with a common radius.
  have hd : max c 0 < 1 / 2 := max_lt hc (by norm_num)
  have hc₁ : |(max c 0 + 1 / 2) / 2| < 1 / 2 := by
    rw [abs_of_pos (by linarith [le_max_right c 0])]
    linarith
  obtain ⟨R, -, hR⟩ :=
    exists_forall_exterior_integral_norm_sq_gaugeFixedOperator_ge_of_forall_mem_norm_le
      (μ := volume) m R₀ hc₁
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_smul_le_of_mul_integral_norm_sq_le (c := c)
    (c₁ := (max c 0 + 1 / 2) / 2) (by linarith)
  exact ⟨K, fun x D hx hsol hframe hD hD₀ ↦ hK x hx.continuous (hR x D hx hsol hframe hD hD₀)⟩

/-- **Exponential decay of the vortex kernel away from the zeros, uniformly over the moduli
space.** For every degree `m` and rate `c < 1 / 2` there is a constant `K` with the following
property, where `d_D(z)` is the distance from `z` to the zeros. Let `x` be a smooth plane vortex
with the degree-`m` end framing and zero divisor `D`. Then every `C²` square-integrable solution
`y` of `L_x y = 0` satisfies

`‖exp(c d_D) y‖₂ ≤ K ‖y‖₂`.

The constant depends only on `m` and `c`, not on the vortex: unlike the weight `exp(c ρ)` of
`exists_forall_eLpNorm_exp_mul_smul_le_of_mem_gaugeFixedKernel_of_forall_mem_norm_le`, centred at
the origin and uniform only over compact windows of divisors, this weight follows the zeros, and
the bound holds over the whole noncompact moduli space, including clusters of zeros that collide,
separate or move off to infinity. -/
theorem exists_forall_eLpNorm_exp_mul_infDist_smul_le_of_mem_gaugeFixedKernel (m : ℕ) {c : ℝ}
    (hc : c < 1 / 2) :
    ∃ K : ℝ≥0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ y ∈ gaugeFixedKernel x,
        eLpNorm (fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • y z) 2 ≤
          K * eLpNorm y 2 := by
  -- At distance `ρ` from every zero the exterior estimate holds with a mass `c₁ > max c 0`; the
  -- soft minimum `Φ` of the regularized distances to the zeros is at most `r` away from `s₀`
  -- within distance `ρ` of a zero, and within `1 + log m` of the distance `d_D` to the zeros.
  set d := max c 0
  have hd0 : 0 ≤ d := le_max_right _ _
  have hd : d < 1 / 2 := max_lt hc (by norm_num)
  set c₁ : ℝ := (d + 1 / 2) / 2
  have hc₁ : |c₁| < 1 / 2 := by
    rw [abs_of_pos (by simp only [c₁]; linarith)]
    simp only [c₁]
    linarith
  obtain ⟨ρ, hρ⟩ :=
    exists_forall_integral_norm_sq_gaugeFixedOperator_ge_of_forall_le_norm_sub (μ := volume) m hc₁
  -- `s₀` keeps the `√b + r` form, with `b = 1`, of `le_norm_sub_of_lt_abs_softMinDist_sub`; `ρ`
  -- may be negative, so `A` below uses `|s₀|`.
  set s₀ : ℝ := √1 + ρ
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_sub_smul_le_of_mul_integral_norm_sq_le hd0
    (show d < c₁ by simp only [c₁]; linarith) (le_max_right (ρ + Real.log m) 0)
  set A : ℝ := |s₀| + (√1 + Real.log m)
  refine ⟨Real.toNNReal (Real.exp (d * A)) * K, fun x D hx hsol hframe hD y hyK ↦ ?_⟩
  have hcard : D.toFinset.card ≤ m := hD.card_toFinset_le_of_tendsto_mul_inv_pow hframe
  set Φ : ℂ → ℝ := softMinDist 1 D.toFinset
  have h := hK Φ (contDiff_softMinDist one_pos _) (norm_fderiv_softMinDist_le_one one_pos _) s₀ x
    hx.continuous (fun u hu huc hu0 ↦ hρ x D hx hsol hframe hD u hu huc fun z hz a ha ↦
      le_norm_sub_of_lt_abs_softMinDist_sub hcard
        ((le_max_left _ 0).trans_lt (lt_of_not_ge fun h ↦ hz (hu0 z h)))
        (Multiset.mem_toFinset.2 ha)) y hyK
  -- Pointwise, `exp (c d_D) ≤ exp (d A) exp (d (Φ - s₀))`.
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (f := fun z ↦ Real.exp (c * infDist z (D.toFinset : Set ℂ)) • y z)
    (g := fun z ↦ Real.exp (d * (Φ z - s₀)) • y z) (c := Real.exp (d * A))
    (((continuous_const.mul (continuous_infDist_pt _)).rexp).smul
      (mem_gaugeFixedKernel.1 hyK).1.continuous).aestronglyMeasurable
    (.of_forall fun z ↦ ?_) 2).trans ?_
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
    have hA : |infDist z (D.toFinset : Set ℂ) - (Φ z - s₀)| ≤ A := by
      have := abs_softMinDist_sub_infDist_le zero_le_one hcard z
      rw [abs_sub_comm] at this
      calc _ = |(infDist z (D.toFinset : Set ℂ) - Φ z) + s₀| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ A := by simp only [A, Φ] at this ⊢; linarith
    refine mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_max_left c 0) infDist_nonneg)).trans ?_) (norm_nonneg _)
    simpa only [abs_of_nonneg hd0] using exp_mul_le_exp_abs_mul_mul_exp_of_abs_sub_le (c := d) hA
  · rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right h _

/-- **Kernel elements of the vortex operator decay exponentially.** Let `x` be a `C¹` plane vortex
with `|α| → 1` and `∇₁ α → 0` at infinity, let `ρ(z) = √(1 + |z|²)` and `c < 1 / 2`. Every `C²`
square-integrable solution `y` of `L_x y = 0` has `exp(c ρ) y` square integrable. -/
theorem memLp_exp_mul_smul_of_mem_gaugeFixedKernel (hx : ContDiff ℝ 1 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hcov : Tendsto (fun z ↦ covariantDerivative x z 1) (cocompact ℂ) (𝓝 0))
    {c : ℝ} (hc : c < 1 / 2) {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : y ∈ gaugeFixedKernel x) :
    MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • y z) 2 := by
  obtain ⟨K, hK⟩ := exists_eLpNorm_exp_mul_smul_le_of_mem_gaugeFixedKernel hx hsol hlim hcov hc
  obtain ⟨-, hy₂, -⟩ := mem_gaugeFixedKernel.1 hy
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((hK y hy).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hy₂.eLpNorm_lt_top))

end TauCeti.Vortex
