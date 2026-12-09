/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Cluster.UnitaryGauge
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basis.Basic
import TauCeti.Analysis.PDE.Regularity.PlanarGradientEstimate
import TauCeti.Analysis.PDE.Vortex.UniformDerivativeBound
import TauCeti.Analysis.PDE.Vortex.UniformDerivativeDecay
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Overlap
import TauCeti.Analysis.SpecialFunctions.Log.NormSq

/-!
# A split plane vortex is exponentially close to its clusters in every `Cⁿ` norm

In the coordinates of `TauCeti.Vortex.equation`, a field `x = (b₁, b₂, p, q)` has connection
`a = i (b₁ ds + b₂ dt)` and section `α = 2 (p + i q)`. Let `x`, `y₁`, `y₂` be plane vortices with
zero divisors `D₁ + D₂`, `D₁` and `D₂`, with every zero of `D₁` at distance at least `δ` from every
zero of `D₂`. Then `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing factor `h`, and in the gauge
`u h = |h|` the field `u · x` is compared with the product field `mulField y₁ y₂`, of connection
`a_{y₁} + a_{y₂}` and section `α_{y₁} α_{y₂}` (`TauCeti.Analysis.PDE.Vortex.Cluster.UnitaryGauge`).
Both differences are governed by `log |h|²`: the connection difference is `i ⋆d log |h|`
(`TauCeti.Vortex.connectionDifferenceCLM_gaugeTransform_mulField_eq`), and the section difference
is `(|h| - 1) α_{y₁} α_{y₂}`. This file proves that, for every rate `0 < c < 1 / 2` and every
order `n`, all these quantities are at most `K exp (-(c δ))` together with their derivatives of
order `n`, at every point and uniformly over the clusters of given degrees whose derivatives of
order `1` to `n` are bounded by a given constant.

**The ratio.** With `L = log |h|²` and `sᵢ = |α_{yᵢ}|²`, the scalar equation of the ratio is

`4 Δ L = (exp L - 1) s₁ s₂ + (1 - s₁) (1 - s₂)`

(`TauCeti.Vortex.laplacian_log_norm_sq_eq_of_sectionValue_eq_mul`). Suppose the derivatives of `L`
of order at most `n` are at most `K exp (-(c δ))`. By the Leibniz rule, the derivative of order
`n` of the first term is small, since `exp L - 1` and all its derivatives are
(`ContDiffAt.norm_iteratedFDeriv_exp_sub_one_le`). The derivative of order `n` of the second
term is a sum of products `Dⁱ (1 - s₁) Dⁿ⁻ⁱ (1 - s₂)`, each of which is small because the
derivatives of `1 - s₁` decay exponentially away from the zeros of `D₁`
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub`),
those of `1 - s₂` away from the zeros of `D₂`, and the two zero sets are at distance at least `δ`
(`TauCeti.mul_le_mul_mul_card_mul_exp_of_forall_le_norm_sub`); near the zeros, where the decay
estimates do not apply, the derivatives of `sᵢ` are bounded by hypothesis. The interior estimate
for Poisson's equation in the plane
(`TauCeti.norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_laplacian_le`) then bounds the
derivative of order `n + 1` of `L`. By induction on `n`, starting from the bound on `L` itself
(`TauCeti.Vortex.exists_abs_log_norm_sq_le_mul_exp`), every derivative of `L` is at most a
constant times `exp (-(c δ))`
(`TauCeti.Vortex.exists_forall_le_norm_iteratedFDeriv_log_norm_sq_le_mul_exp`).

**The fields.** The connection difference is a fixed linear image of `D L`, so its derivatives
of order `n` are bounded by those of `L` of order `n + 1` (`TauCeti.Vortex.`
`exists_norm_iteratedFDeriv_connectionDifferenceCLM_gaugeTransform_mulField_le_mul_exp`).
The section difference is `(exp (L / 2) - 1) α_{y₁} α_{y₂}`, whose derivatives the Leibniz rule
bounds once the derivatives of the cluster sections are
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_sectionValue_gaugeTransform_sub_mulField_le_mul_exp`).
Together they bound the derivatives of order `n` of the whole field difference
`u · x - mulField y₁ y₂`
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_gaugeTransform_sub_mulField_le_mul_exp`): a split
vortex in the unitary gauge of its clusters is exponentially close in the separation to the
product field in every `Cⁿ` norm.

The hypotheses bound the derivatives of the cluster sections in the gauge in which the clusters
are given, which is the gauge of the product field. The constants depend only on the degrees, the
order, the rate and these bounds, so the estimates are uniform over every family of clusters
sharing them.

Every smooth framed vortex has a smooth framed gauge in which the derivatives of its section of
each order are bounded by a constant depending only on its degree and the order
(`TauCeti.Vortex.exists_framedGaugeGroup_norm_iteratedFDeriv_sectionValue_le`). Moving both
clusters into such gauges removes the bounds from the hypotheses: a split vortex, in a gauge
determined by its clusters, is within `K exp (-(c δ))` of the product of its clusters in every `Cⁿ`
norm, with `K` depending only on the degrees, the order and the rate
(`TauCeti.Vortex.exists_framedGaugeGroup_norm_iteratedFDeriv_sub_mulField_le_mul_exp`).

## References

* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open Complex ComplexConjugate Filter Topology Laplacian
open scoped ContDiff Nat

namespace TauCeti.Vortex

/-! ### Derivatives of the section and of the modulus of a vortex -/

variable {y : ℂ → EuclideanSpace ℝ (Fin 4)}

/-- If the derivatives of order `1` to `n` of the section `α` of a `C²` vortex with `|α| → 1` at
infinity are at most `B` everywhere, its derivatives of order at most `n` are at most `max 1 B`,
since `|α| ≤ 1`. -/
private theorem norm_iteratedFDeriv_sectionValue_le_max_one {n : ℕ} {B : ℝ} (hy : ContDiff ℝ 2 y)
    (hysol : ∀ z, equation y z = 0)
    (hylim : Tendsto (fun z ↦ 4 * (y z 2 ^ 2 + y z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hB : ∀ j, 1 ≤ j → j ≤ n → ∀ z, ‖iteratedFDeriv ℝ j (sectionValue y) z‖ ≤ B) (z : ℂ)
    (p : ℕ) (hp : p ≤ n) :
    ‖iteratedFDeriv ℝ p (sectionValue y) z‖ ≤ max 1 B :=
  (norm_iteratedFDeriv_le_max_of_norm_le (norm_sectionValue_le_one hy hysol hylim z)
    (fun j hj hjn ↦ hB j hj hjn z) hp).trans_eq (max_comm _ _)

/-- If the derivatives of order `1` to `n` of the section `α` of a smooth vortex with `|α| → 1` at
infinity are at most `B` everywhere, those of `|α|²` of order at most `n` are at most
`2 ⁿ max 1 B ²`, by the Leibniz rule. -/
private theorem norm_iteratedFDeriv_sq_norm_sectionValue_le {n : ℕ} {B : ℝ}
    (hy : ContDiff ℝ ∞ y) (hysol : ∀ z, equation y z = 0)
    (hylim : Tendsto (fun z ↦ 4 * (y z 2 ^ 2 + y z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hB : ∀ j, 1 ≤ j → j ≤ n → ∀ z, ‖iteratedFDeriv ℝ j (sectionValue y) z‖ ≤ B) (z : ℂ)
    (j : ℕ) (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y w‖ ^ 2) z‖ ≤ 2 ^ n * (max 1 B * max 1 B) := by
  have hα : ContDiff ℝ n (sectionValue y) :=
    contDiff_sectionValue_of_contDiff (contDiff_infty.1 hy _)
  have hC := norm_iteratedFDeriv_sectionValue_le_max_one (hy.of_le (by simp)) hysol hylim hB z
  have hfun : (fun w ↦ ‖sectionValue y w‖ ^ 2) = fun w ↦ innerSL ℝ (sectionValue y w)
      (sectionValue y w) :=
    funext fun w ↦ by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  rw [hfun]
  refine ((innerSL ℝ).norm_iteratedFDeriv_le_two_pow_mul_of_bilinear (norm_innerSL_le ℝ) hα hα
    hC hC hj).trans ?_
  gcongr
  exact one_le_two

/-- If the derivatives of order `1` to `n` of `s = |α|²`, for the section `α` of a `C²` vortex with
`|α| → 1` at infinity, are at most `B` everywhere, the derivatives of order at most `n` of `s` and
of `1 - s` are at most `max 1 B`, since `0 ≤ s ≤ 1`. -/
private theorem norm_iteratedFDeriv_sq_norm_sectionValue_le_max_one {n : ℕ} {B : ℝ}
    (hy : ContDiff ℝ 2 y) (hysol : ∀ z, equation y z = 0)
    (hylim : Tendsto (fun z ↦ 4 * (y z 2 ^ 2 + y z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hB : ∀ j, 1 ≤ j → j ≤ n → ∀ z,
      ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y w‖ ^ 2) z‖ ≤ B) (z : ℂ) (j : ℕ) (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y w‖ ^ 2) z‖ ≤ max 1 B ∧
      ‖iteratedFDeriv ℝ j (fun w ↦ 1 - ‖sectionValue y w‖ ^ 2) z‖ ≤ max 1 B := by
  have hs₀ := sq_nonneg ‖sectionValue y z‖
  have hs₁ := sq_norm_sectionValue_le_one hy hysol hylim z
  rcases j with _ | j
  · simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact ⟨(abs_le.2 ⟨by linarith, hs₁⟩).trans (le_max_left 1 B),
      (abs_le.2 ⟨by linarith, by linarith⟩).trans (le_max_left 1 B)⟩
  · refine ⟨(hB (j + 1) (by omega) hj z).trans (le_max_right 1 B), ?_⟩
    have hfun : (fun w ↦ 1 - ‖sectionValue y w‖ ^ 2) = fun w ↦ -‖sectionValue y w‖ ^ 2 + 1 :=
      funext fun w ↦ by ring
    rw [hfun, TauCeti.iteratedFDeriv_succ_add_const, TauCeti.norm_iteratedFDeriv_fun_neg]
    exact (hB (j + 1) (by omega) hj z).trans (le_max_right 1 B)

/-! ### Overlap of the defects of separated clusters -/

/-- **Uniform decay of the derivatives of the defect up to a given order.** For every degree `m`,
order `n` and rate `0 ≤ b < 1 / 2` there are constants `K ≥ 0` and `R` such that every smooth
plane vortex with the degree-`m` end framing and zero divisor `D` satisfies
`‖Dⁱ (1 - |α|²)‖ ≤ K exp (-(b ρ))` for every `i ≤ n`, at every point whose distance to every zero
is at least `ρ ≥ R`. -/
private theorem exists_forall_le_norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_le_mul_exp
    (m n : ℕ) {b : ℝ} (hb₀ : 0 ≤ b) (hb : b < 1 / 2) :
    ∃ K R, 0 ≤ K ∧ ∀ (y : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ y →
      (∀ z, equation y z = 0) →
      Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y) (Multiset.count · D) →
      ∀ z ρ, R ≤ ρ → (∀ a ∈ D, ρ ≤ ‖z - a‖) → ∀ i ≤ n,
        ‖iteratedFDeriv ℝ i (fun w ↦ 1 - ‖sectionValue y w‖ ^ 2) z‖ ≤
          K * Real.exp (-(b * ρ)) := by
  have hfun (y : ℂ → EuclideanSpace ℝ (Fin 4)) :
      (fun w ↦ 1 - ‖sectionValue y w‖ ^ 2) = fun w ↦ 1 - 4 * (y w 2 ^ 2 + y w 3 ^ 2) :=
    funext fun w ↦ by rw [sq_norm_sectionValue]
  induction n with
  | zero =>
    obtain ⟨K, R, hK, h⟩ :=
      exists_norm_iteratedFDeriv_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub m 0 hb₀ hb
    refine ⟨K, R, hK, fun y D hy hsol hframe hD z ρ hR hρ i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    rw [hfun]
    exact h y D hy hsol hframe hD z ρ hR hρ
  | succ n ih =>
    obtain ⟨K, R, hK, h⟩ := ih
    obtain ⟨K', R', -, h'⟩ :=
      exists_norm_iteratedFDeriv_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub m (n + 1) hb₀ hb
    refine ⟨max K K', max R R', le_max_of_le_left hK,
      fun y D hy hsol hframe hD z ρ hR hρ i hi ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · exact (h y D hy hsol hframe hD z ρ (le_of_max_le_left hR) hρ i (by omega)).trans
        (mul_le_mul_of_nonneg_right (le_max_left K K') (Real.exp_pos _).le)
    · rw [hfun]
      exact (h' y D hy hsol hframe hD z ρ (le_of_max_le_right hR) hρ).trans
        (mul_le_mul_of_nonneg_right (le_max_right K K') (Real.exp_pos _).le)

/-- **Overlap of the derivatives of the defects.** For all degrees `m₁` and `m₂`, every order `n`,
every rate `0 ≤ c < 1 / 2` and every bound `B` there is a constant `K` with the following property.
Let `y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end framings and
zero divisors `D₁` and `D₂`, whose defects `tᵢ = 1 - |α_{yᵢ}|²` have derivatives of order at most
`n` bounded by `B` everywhere. If every zero of `D₁` is at distance at least `δ` from every zero of
`D₂`, then `‖Dⁱ t₁‖ ‖Dʲ t₂‖ ≤ K exp (-(c δ))` at every point, for all `i, j ≤ n`. -/
private theorem exists_norm_iteratedFDeriv_mul_norm_iteratedFDeriv_le_mul_exp (m₁ m₂ n : ℕ)
    {c : ℝ} (B : ℝ) (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, ∀ (y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ i ≤ n, ∀ z, ‖iteratedFDeriv ℝ i (fun w ↦ 1 - ‖sectionValue y₁ w‖ ^ 2) z‖ ≤ B) →
      (∀ i ≤ n, ∀ z, ‖iteratedFDeriv ℝ i (fun w ↦ 1 - ‖sectionValue y₂ w‖ ^ 2) z‖ ≤ B) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z, ∀ i ≤ n, ∀ j ≤ n,
        ‖iteratedFDeriv ℝ i (fun w ↦ 1 - ‖sectionValue y₁ w‖ ^ 2) z‖ *
            ‖iteratedFDeriv ℝ j (fun w ↦ 1 - ‖sectionValue y₂ w‖ ^ 2) z‖ ≤
          K * Real.exp (-(c * δ)) := by
  -- A rate `c < b < 1 / 2` at which the derivatives of the defects decay.
  obtain ⟨b, hcb, hb, -⟩ := exists_rate_one_sub_sq_norm_sectionValue_le_mul_exp hc₀ hc
  have hb₀ : 0 ≤ b := hc₀.trans hcb.le
  obtain ⟨K₁, R₁, hK₁, h₁⟩ :=
    exists_forall_le_norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_le_mul_exp m₁ n hb₀ hb
  obtain ⟨K₂, R₂, hK₂, h₂⟩ :=
    exists_forall_le_norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_le_mul_exp m₂ n hb₀ hb
  refine ⟨(K₁ + max B 0 * Real.exp (b * R₁)) * (K₂ + max B 0 * Real.exp (b * R₂)) * m₁,
    fun y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ δ hδ z i hi j hj ↦ ?_⟩
  have h := mul_le_mul_mul_card_mul_exp_of_forall_le_norm_sub hc₀ hcb (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _)
    (le_mul_exp_of_forall_le_norm_sub hb₀ hK₁
      (fun z ρ hR hρ ↦ h₁ y₁ D₁ hy₁ hy₁sol hframe₁ hD₁ z ρ hR hρ i hi) (hB₁ i hi))
    (le_mul_exp_of_forall_le_norm_sub hb₀ hK₂
      (fun z ρ hR hρ ↦ h₂ y₂ D₂ hy₂ hy₂sol hframe₂ hD₂ z ρ hR hρ j hj) (hB₂ j hj)) hδ z
  rwa [hD₁.card_eq_of_tendsto_mul_inv_pow hframe₁] at h

/-! ### Derivatives of the logarithm of the ratio -/

/-- **The Leibniz bound for the right side of the scalar equation.** Let `L`, `s₁`, `s₂` be `Cⁿ`
real functions with `L z ≤ 0`, whose derivatives of order at most `n` at `z` are at most `K ε`,
`S` and `S`, with `0 ≤ ε ≤ 1`, and suppose `‖Dⁱ (1 - s₁)‖ ‖Dⁿ⁻ⁱ (1 - s₂)‖ ≤ P ε` at `z` for every
`i ≤ n`. Then the derivative of order `n` at `z` of
`(exp L s₁ s₂ - s₁ - s₂ + 1) / 4 = ((exp L - 1) s₁ s₂ + (1 - s₁) (1 - s₂)) / 4` is at most
`2 ⁿ (n! max 1 K ^ (n + 1) 2 ⁿ S² + P) ε / 4`. -/
private theorem norm_iteratedFDeriv_exp_mul_mul_sub_sub_add_one_div_four_le {L s₁ s₂ : ℂ → ℝ}
    {n : ℕ} (hL : ContDiff ℝ n L) (hs₁ : ContDiff ℝ n s₁) (hs₂ : ContDiff ℝ n s₂) {z : ℂ}
    (hL₀ : L z ≤ 0) {K ε S P : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hLz : ∀ i ≤ n, ‖iteratedFDeriv ℝ i L z‖ ≤ K * ε)
    (hS₁ : ∀ i ≤ n, ‖iteratedFDeriv ℝ i s₁ z‖ ≤ S) (hS₂ : ∀ i ≤ n, ‖iteratedFDeriv ℝ i s₂ z‖ ≤ S)
    (hP : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun w ↦ 1 - s₁ w) z‖ *
      ‖iteratedFDeriv ℝ (n - i) (fun w ↦ 1 - s₂ w) z‖ ≤ P * ε) :
    ‖iteratedFDeriv ℝ n (fun w ↦ (Real.exp (L w) * (s₁ w * s₂ w) - s₁ w - s₂ w + 1) / 4) z‖ ≤
      2 ^ n * (n ! * max 1 K ^ (n + 1) * (2 ^ n * (S * S)) + P) / 4 * ε := by
  have hE : ContDiff ℝ n fun w ↦ Real.exp (L w) - 1 :=
    (Real.contDiff_exp.comp hL).sub contDiff_const
  have hss : ContDiff ℝ n (s₁ * s₂) := hs₁.mul hs₂
  have ht₁ : ContDiff ℝ n fun w ↦ 1 - s₁ w := contDiff_const.sub hs₁
  have ht₂ : ContDiff ℝ n fun w ↦ 1 - s₂ w := contDiff_const.sub hs₂
  have hfun : (fun w ↦ (Real.exp (L w) * (s₁ w * s₂ w) - s₁ w - s₂ w + 1) / 4) =
      fun w ↦ (4⁻¹ : ℝ) • ((Real.exp (L w) - 1) * (s₁ * s₂) w + (1 - s₁ w) * (1 - s₂ w)) :=
    funext fun w ↦ by
      simp only [smul_eq_mul, Pi.mul_apply]
      ring
  -- The first product: all derivatives of `exp L - 1` are small.
  have h₁ : ‖iteratedFDeriv ℝ n (fun w ↦ (Real.exp (L w) - 1) * (s₁ * s₂) w) z‖ ≤
      2 ^ n * (n ! * max 1 K ^ (n + 1) * ε * (2 ^ n * (S * S))) := by
    refine ContDiff.norm_iteratedFDeriv_mul_le_two_pow hE hss (fun p hp ↦ ?_)
      (ContDiff.norm_iteratedFDeriv_mul_le_two_pow hs₁ hs₂ hS₁ hS₂) n le_rfl
    refine ((hL.contDiffAt.of_le (by exact_mod_cast hp)).norm_iteratedFDeriv_exp_sub_one_le hL₀
      hε₀ hε₁ fun j hj ↦ hLz j (hj.trans hp)).trans ?_
    gcongr
    exact le_max_left 1 K
  -- The second product: each term of the Leibniz expansion is an overlap.
  have h₂ : ‖iteratedFDeriv ℝ n (fun w ↦ (1 - s₁ w) * (1 - s₂ w)) z‖ ≤ 2 ^ n * (P * ε) := by
    refine (norm_iteratedFDeriv_mul_le ht₁ ht₂ z le_rfl).trans ?_
    calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun w ↦ 1 - s₁ w) z‖ *
              ‖iteratedFDeriv ℝ (n - i) (fun w ↦ 1 - s₂ w) z‖
        ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (P * ε) :=
          Finset.sum_le_sum fun i hi ↦ by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (hP i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (Nat.cast_nonneg _)
      _ = 2 ^ n * (P * ε) := by
          rw [← Finset.sum_mul]
          push_cast [← Nat.cast_sum, Nat.sum_range_choose]
          ring
  rw [hfun, iteratedFDeriv_const_smul_apply' ((hE.mul hss).add (ht₁.mul ht₂)).contDiffAt,
    norm_smul, Real.norm_of_nonneg (by norm_num),
    fun_iteratedFDeriv_add_apply (hE.mul hss).contDiffAt (ht₁.mul ht₂).contDiffAt]
  calc 4⁻¹ * ‖_ + _‖
      ≤ 4⁻¹ * (2 ^ n * (n ! * max 1 K ^ (n + 1) * ε * (2 ^ n * (S * S))) + 2 ^ n * (P * ε)) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
    _ = _ := by ring

/-- **The derivatives of the Laplacian of the ratio.** For all degrees `m₁` and `m₂`, every order
`n`, every rate `0 ≤ c < 1 / 2` and every bound `B` there is a constant `P` with the following
property. Let `y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end
framings and zero divisors `D₁` and `D₂`, such that the derivatives of order `1` to `n` of
`|α_{y₁}|²` and `|α_{y₂}|²` are at most `B` everywhere, let `x` be a `C²` vortex with `|α| → 1` at
infinity, and let `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `Cⁿ⁺²` factor `h`. Let every
zero of `D₁` be at distance at least `δ ≥ 0` from every zero of `D₂`. If the derivatives of
`log |h|²` of order at most `n` are at most `K exp (-(c δ))` everywhere, then everywhere

`‖Dⁿ (Δ log |h|²)‖ ≤ 2 ⁿ (n! max 1 K ^ (n + 1) 2 ⁿ max 1 B ² + P) exp (-(c δ)) / 4`. -/
private theorem exists_norm_iteratedFDeriv_laplacian_log_norm_sq_le_mul_exp (m₁ m₂ n : ℕ)
    {c : ℝ} (B : ℝ) (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ P, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ z,
        ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y₁ w‖ ^ 2) z‖ ≤ B) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ z,
        ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y₂ w‖ ^ 2) z‖ ≤ B) →
      ContDiff ℝ (n + 2) h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, 0 ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ K,
      (∀ z, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ ≤
        K * Real.exp (-(c * δ))) → ∀ z,
        ‖iteratedFDeriv ℝ n (Δ fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ ≤
          2 ^ n * (n ! * max 1 K ^ (n + 1) * (2 ^ n * (max 1 B * max 1 B)) + P) / 4 *
            Real.exp (-(c * δ)) := by
  obtain ⟨Kp, hKp⟩ :=
    exists_norm_iteratedFDeriv_mul_norm_iteratedFDeriv_le_mul_exp m₁ m₂ n (max 1 B) hc₀ hc
  refine ⟨max Kp 0, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁
    hD₂ hB₁ hB₂ hh hh₀ hα δ hδ₀ hδ K hD z ↦ ?_⟩
  set ε := Real.exp (-(c * δ))
  have hε₀ : 0 ≤ ε := (Real.exp_pos _).le
  have hε₁ : ε ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc₀ hδ₀))
  have hh₂ : ContDiff ℝ 2 h := hh.of_le (by exact_mod_cast (by omega : 2 ≤ n + 2))
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hlim₁ := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁
  have hlim₂ := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂
  have hσ {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : ContDiff ℝ ∞ y) :
      ContDiff ℝ n (fun w ↦ ‖sectionValue y w‖ ^ 2) :=
    (contDiff_sectionValue_of_contDiff (contDiff_infty.1 hy _)).norm_sq ℝ
  have hs₁ := norm_iteratedFDeriv_sq_norm_sectionValue_le_max_one hy₁' hy₁sol hlim₁ hB₁
  have hs₂ := norm_iteratedFDeriv_sq_norm_sectionValue_le_max_one hy₂' hy₂sol hlim₂ hB₂
  set f := fun w ↦ Real.log (‖h w‖ ^ 2)
  -- By the scalar equation, `Δ log |h|² = (exp (log |h|²) s₁ s₂ - s₁ - s₂ + 1) / 4`.
  have hΔ : Δ f = fun w ↦ (Real.exp (f w) * (‖sectionValue y₁ w‖ ^ 2 *
      ‖sectionValue y₂ w‖ ^ 2) - ‖sectionValue y₁ w‖ ^ 2 - ‖sectionValue y₂ w‖ ^ 2 + 1) / 4 := by
    rw [laplacian_log_norm_sq_eq_of_sectionValue_eq_mul hx hy₁' hy₂' hxsol hy₁sol hy₂sol hh₂
      hh₀ hα (dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂)]
    funext w
    rw [Real.exp_log (pow_pos (norm_pos_iff.2 (hh₀ w)) 2)]
  rw [hΔ]
  refine (norm_iteratedFDeriv_exp_mul_mul_sub_sub_add_one_div_four_le
    ((hh.log_norm_sq ℝ hh₀).of_le
      (by exact_mod_cast (by omega : n ≤ n + 2))) (hσ hy₁) (hσ hy₂)
    (Real.log_nonpos (sq_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (norm_le_one_of_sectionValue_eq_mul hx hy₁' hy₂' hxsol hy₁sol hy₂sol hxlim hlim₁ hlim₂ hh₂
        hh₀ hα (dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂) z)))
    hε₀ hε₁ (hD z) (fun i hi ↦ (hs₁ z i hi).1) (fun i hi ↦ (hs₂ z i hi).1) (P := max Kp 0)
    (fun i hi ↦ (hKp y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂
      (fun i hi w ↦ (hs₁ w i hi).2) (fun i hi w ↦ (hs₂ w i hi).2) δ hδ z i hi (n - i)
      (Nat.sub_le n i)).trans (mul_le_mul_of_nonneg_right (le_max_left Kp 0) hε₀))).trans_eq
    (by ring)

/-- **Uniform pointwise bound on the derivatives of the ratio.** For all degrees `m₁` and `m₂`,
every order `n`, every rate `0 < c < 1 / 2` and every bound `B` there are constants `K` and `δ₀`
with the following property. Let `y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and
degree-`m₂` end framings and zero divisors `D₁` and `D₂`, such that the derivatives of order `j`
of `|α_{y₁}|²` and `|α_{y₂}|²` are at most `B` everywhere for `1 ≤ j < n`, let `x` be a `C²`
vortex with `|α| → 1` at infinity, and let `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing
`Cⁿ⁺³` factor `h`. If every zero of `D₁` is at distance at least `δ ≥ δ₀` from every zero of
`D₂`, then at every point and for every `j ≤ n`

`‖Dʲ (log |h|²)‖ ≤ K exp (-(c δ))`.

The constants depend only on `m₁`, `m₂`, `n`, `c` and `B`. -/
theorem exists_forall_le_norm_iteratedFDeriv_log_norm_sq_le_mul_exp (m₁ m₂ n : ℕ) {c : ℝ}
    (B : ℝ) (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ j, 1 ≤ j → j < n → ∀ z,
        ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y₁ w‖ ^ 2) z‖ ≤ B) →
      (∀ j, 1 ≤ j → j < n → ∀ z,
        ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y₂ w‖ ^ 2) z‖ ≤ B) →
      ContDiff ℝ (n + 3) h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z, ∀ j ≤ n,
        ‖iteratedFDeriv ℝ j (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ ≤ K * Real.exp (-(c * δ)) := by
  induction n with
  | zero =>
    obtain ⟨K, δ₀, hK⟩ := exists_abs_log_norm_sq_le_mul_exp m₁ m₂ hc₀ hc
    refine ⟨K, δ₀, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁
      hD₂ _ _ hh hh₀ hα δ hδ₀δ hδ z j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact hK x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
      (hh.of_le (by norm_num)) hh₀ hα δ hδ₀δ hδ z
  | succ n ih =>
    obtain ⟨K, δ₀, hK⟩ := ih
    obtain ⟨P, hP⟩ :=
      exists_norm_iteratedFDeriv_laplacian_log_norm_sq_le_mul_exp m₁ m₂ n B hc₀.le hc
    set Kl := 2 ^ n * (n ! * max 1 (max K 0) ^ (n + 1) * (2 ^ n * (max 1 B * max 1 B)) + P) / 4
    refine ⟨max (max K 0) (8 * max K 0 + 340 * Kl), max δ₀ 0,
      fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂
        hh hh₀ hα δ hδ₀δ hδ z j hj ↦ ?_⟩
    set ε := Real.exp (-(c * δ))
    have hε₀ : 0 ≤ ε := (Real.exp_pos _).le
    set f := fun w ↦ Real.log (‖h w‖ ^ 2)
    -- The bounds of order at most `n`, from the induction hypothesis.
    have hD (y : ℂ) (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i f y‖ ≤ max K 0 * ε :=
      (hK x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
        (fun j h1 hj ↦ hB₁ j h1 (by omega)) (fun j h1 hj ↦ hB₂ j h1 (by omega))
        (hh.of_le (by exact_mod_cast (by omega : n + 3 ≤ n + 1 + 3))) hh₀ hα δ
        ((le_max_left δ₀ 0).trans hδ₀δ) hδ y i hi).trans
        (mul_le_mul_of_nonneg_right (le_max_left K 0) hε₀)
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact (hD z j (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε₀)
    have hf : ContDiff ℝ (n + 4) f :=
      (hh.log_norm_sq ℝ hh₀).of_le
        (by exact_mod_cast (by omega : n + 4 ≤ n + 1 + 3))
    -- The interior estimate for Poisson's equation on discs of radius one, with the bound on the
    -- derivative of order `n` of `Δ log |h|²`.
    calc ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ 8 * (max K 0 * ε) / 1 + 340 * (Kl * ε) * 1 :=
          norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_laplacian_le
            (fun y _ ↦ hf.contDiffAt) one_pos (fun y _ ↦ hD y n le_rfl)
            (fun y _ ↦ hP x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂
              hD₁ hD₂ (fun j h1 hj ↦ hB₁ j h1 (by omega)) (fun j h1 hj ↦ hB₂ j h1 (by omega))
              (hh.of_le (by exact_mod_cast (by omega : n + 2 ≤ n + 1 + 3))) hh₀ hα δ
              ((le_max_right δ₀ 0).trans hδ₀δ) hδ (max K 0) hD y)
      _ = (8 * max K 0 + 340 * Kl) * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hε₀

/-! ### Derivatives of the field difference -/

/-- The linear map `φ ↦ (φ 1 dt - φ i ds) / 2` on the real covectors of the plane, half the Hodge
star: the connection difference in the unitary gauge is its value on `D log |h|²`. -/
private def halfHodgeStar : (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (2⁻¹ : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).smulRight imCLM -
    (ContinuousLinearMap.apply ℝ ℝ I).smulRight reCLM)

private theorem norm_halfHodgeStar_le : ‖halfHodgeStar‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  have h₁ : ‖ψ 1‖ ≤ ‖ψ‖ := by simpa using ψ.le_opNorm 1
  have hI : ‖ψ I‖ ≤ ‖ψ‖ := by simpa using ψ.le_opNorm I
  calc ‖halfHodgeStar ψ‖ = ‖(2⁻¹ : ℝ) • (ψ 1 • imCLM - ψ I • reCLM)‖ := by simp [halfHodgeStar]
    _ ≤ 2⁻¹ * (‖ψ 1‖ * ‖imCLM‖ + ‖ψ I‖ * ‖reCLM‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      gcongr
      exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, norm_smul])
    _ ≤ 1 * ‖ψ‖ := by
      rw [imCLM_norm, reCLM_norm]
      linarith

/-- In the unitary gauge `u h = |h|`, the connection difference of `u · x` and the product field
is `halfHodgeStar (D log |h|²)`
(`TauCeti.Vortex.connectionDifferenceCLM_gaugeTransform_mulField_eq`). -/
private theorem connectionDifferenceCLM_gaugeTransform_mulField_eq_halfHodgeStar
    {x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)} {D₁ D₂ : Multiset ℂ} {h : ℂ → ℂ} {u : ℂ → Circle}
    (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ ∞ y₁) (hy₂ : ContDiff ℝ ∞ y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) :
    (fun w ↦ connectionDifferenceCLM (gaugeTransform u x w, mulField y₁ y₂ w)) =
      fun w ↦ halfHodgeStar (fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) w) := funext fun w ↦ by
  rw [connectionDifferenceCLM_gaugeTransform_mulField_eq (hx.of_le (by norm_num))
    (hy₁.of_le (by simp)) (hy₂.of_le (by simp)) (fun w ↦ by simp [hxsol w])
    (fun w ↦ by simp [hy₁sol w]) (fun w ↦ by simp [hy₂sol w]) hD₁ hD₂ hh hh₀ hα hu w]
  simp [halfHodgeStar]

/-- In the unitary gauge `u h = |h|`, the section difference of `u · x` and the product field is
`(|h| - 1) α_{y₁} α_{y₂}`. -/
private theorem sectionValue_gaugeTransform_sub_mulField_eq
    {x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)} {h : ℂ → ℂ} {u : ℂ → Circle}
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) :
    sectionValue (gaugeTransform u x - mulField y₁ y₂) =
      fun w ↦ ((‖h w‖ : ℂ) - 1) * (sectionValue y₁ w * sectionValue y₂ w) := funext fun w ↦ by
  rw [sectionValue_sub, sectionValue_gaugeTransform_eq_norm_mul_sectionValue_mulField hα hu w,
    sectionValue_mulField]
  ring

/-- At a point where `|h| ≤ 1` and the derivatives of `log |h|²` of order at most `n` are at most
`K ε`, with `0 ≤ ε ≤ 1`, the derivatives of `|h| - 1 = exp (log |h|² / 2) - 1` of order at most `n`
are at most `n! max 1 K ^ (n + 1) ε`. -/
private theorem norm_iteratedFDeriv_norm_sub_one_le {h : ℂ → ℂ} {n : ℕ} (hh : ContDiff ℝ n h)
    (hh₀ : ∀ z, h z ≠ 0) {z : ℂ} (hz : ‖h z‖ ≤ 1) {K ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hL : ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ ≤ K * ε) (p : ℕ)
    (hp : p ≤ n) :
    ‖iteratedFDeriv ℝ p (fun w ↦ (‖h w‖ : ℂ) - 1) z‖ ≤ n ! * max 1 (max K 0) ^ (n + 1) * ε := by
  set f := fun w ↦ Real.log (‖h w‖ ^ 2)
  have hf : ContDiff ℝ n f := hh.log_norm_sq ℝ hh₀
  have hφ : ContDiff ℝ n fun w ↦ Real.exp ((2⁻¹ : ℝ) • f w) - 1 :=
    (Real.contDiff_exp.comp (hf.const_smul (2⁻¹ : ℝ))).sub contDiff_const
  -- `|h| - 1 = exp (log |h|² / 2) - 1`, as a complex function.
  have hfun : (fun w ↦ (‖h w‖ : ℂ) - 1) =
      ofRealCLM ∘ fun w ↦ Real.exp ((2⁻¹ : ℝ) • f w) - 1 := funext fun w ↦ by
    have hexp : Real.exp ((2⁻¹ : ℝ) • f w) = ‖h w‖ := by
      simp only [f, smul_eq_mul]
      rw [Real.log_pow, Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul,
        Real.exp_log (norm_pos_iff.2 (hh₀ w))]
    rw [Function.comp_apply, ofRealCLM_apply, hexp, ofReal_sub, ofReal_one]
  have hL₀ : (2⁻¹ : ℝ) • f z ≤ 0 := smul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (Real.log_nonpos (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hz))
  rw [hfun]
  refine (ofRealCLM.norm_iteratedFDeriv_comp_left hφ.contDiffAt (by exact_mod_cast hp)).trans ?_
  rw [ofRealCLM_norm, one_mul]
  refine ((hf.const_smul (2⁻¹ : ℝ)).contDiffAt.of_le (by exact_mod_cast hp)
    |>.norm_iteratedFDeriv_exp_sub_one_le (K := max K 0) hL₀ hε₀ hε₁ fun j hj ↦ ?_).trans ?_
  · rw [TauCeti.iteratedFDeriv_fun_const_smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ((hL j (hj.trans hp)).trans
      (mul_le_mul_of_nonneg_right (le_max_left K 0) hε₀))
  · gcongr
    exact le_max_left 1 _

/-- A field `d` whose connection rows are the values `G w 1` and `G w i` of a `Cⁿ` family `G` of
real covectors, and whose section is `Cⁿ`, is `Cⁿ`, and its derivative of order `n` is at most
`4 (‖Dⁿ G‖ + ‖Dⁿ α_d‖)`. -/
private theorem contDiff_and_norm_iteratedFDeriv_le {d : ℂ → EuclideanSpace ℝ (Fin 4)}
    {G : ℂ → ℂ →L[ℝ] ℝ} {n : ℕ} (hG : ContDiff ℝ n G) (hS : ContDiff ℝ n (sectionValue d))
    (h0 : ∀ w, d w 0 = G w 1) (h1 : ∀ w, d w 1 = G w I) (z : ℂ) :
    ContDiff ℝ n d ∧ ‖iteratedFDeriv ℝ n d z‖ ≤
      4 * (‖iteratedFDeriv ℝ n G z‖ + ‖iteratedFDeriv ℝ n (sectionValue d) z‖) := by
  replace h0 : (fun w ↦ d w 0) = fun w ↦ G w 1 := funext h0
  replace h1 : (fun w ↦ d w 1) = fun w ↦ G w I := funext h1
  have h2 : (fun w ↦ d w 2) = fun w ↦ ((2⁻¹ : ℝ) • reCLM) (sectionValue d w) :=
    funext fun w ↦ by simp [sectionValue_apply]
  have h3 : (fun w ↦ d w 3) = fun w ↦ ((2⁻¹ : ℝ) • imCLM) (sectionValue d w) :=
    funext fun w ↦ by simp [sectionValue_apply]
  have hS₂ (Λ : ℂ →L[ℝ] ℝ) : ContDiff ℝ n fun w ↦ ((2⁻¹ : ℝ) • Λ) (sectionValue d w) :=
    ((2⁻¹ : ℝ) • Λ).contDiff.comp hS
  have hd : ContDiff ℝ n d := contDiff_euclidean.2 fun l ↦ by
    fin_cases l
    · simpa [h0] using hG.clm_apply contDiff_const
    · simpa [h1] using hG.clm_apply contDiff_const
    · simpa [h2] using hS₂ reCLM
    · simpa [h3] using hS₂ imCLM
  set T := ‖iteratedFDeriv ℝ n G z‖ + ‖iteratedFDeriv ℝ n (sectionValue d) z‖
  -- Each row is at most `T`.
  have hrow (v : ℂ) (hv : ‖v‖ = 1) : ‖iteratedFDeriv ℝ n (fun w ↦ G w v) z‖ ≤ T := by
    refine (norm_iteratedFDeriv_clm_apply_const hG.contDiffAt le_rfl).trans ?_
    rw [hv, one_mul]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hsec (Λ : ℂ →L[ℝ] ℝ) (hΛ : ‖Λ‖ = 1) :
      ‖iteratedFDeriv ℝ n (fun w ↦ ((2⁻¹ : ℝ) • Λ) (sectionValue d w)) z‖ ≤ T := by
    refine (((2⁻¹ : ℝ) • Λ).norm_iteratedFDeriv_comp_left hS.contDiffAt le_rfl).trans ?_
    rw [norm_smul, hΛ, Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_nonneg (iteratedFDeriv ℝ n (sectionValue d) z),
      norm_nonneg (iteratedFDeriv ℝ n G z)]
  have hcomp (l : Fin 4) : ‖iteratedFDeriv ℝ n (fun w ↦ d w l) z‖ ≤ T := by
    fin_cases l
    · simpa [h0] using hrow 1 norm_one
    · simpa [h1] using hrow I norm_I
    · simpa [h2] using hsec reCLM reCLM_norm
    · simpa [h3] using hsec imCLM imCLM_norm
  refine ⟨hd, ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.norm_iteratedFDeriv_le_sum
    hd.contDiffAt).trans ?_⟩
  calc _ ≤ ∑ _l : Fin 4, T := Finset.sum_le_sum fun l _ ↦ by simpa using hcomp l
    _ = 4 * T := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **Uniform pointwise bound on the derivatives of the connection difference.** For all degrees
`m₁` and `m₂`, every order `n`, every rate `0 < c < 1 / 2` and every bound `B` there are constants
`K` and `δ₀` with the following property. Let `y₁` and `y₂` be smooth plane vortices with the
degree-`m₁` and degree-`m₂` end framings and zero divisors `D₁` and `D₂`, such that the derivatives
of order `1` to `n` of `|α_{y₁}|²` and `|α_{y₂}|²` are at most `B` everywhere, let `x` be a `C²`
vortex with `|α| → 1` at infinity, let `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `Cⁿ⁺⁴`
factor `h`, and let `u h = |h|`. If every zero of `D₁` is at distance at least `δ ≥ δ₀` from every
zero of `D₂`, then the connection difference `a - a'` of `u · x` and the product field
`mulField y₁ y₂` (`TauCeti.Vortex.connectionDifferenceCLM`) satisfies

`‖Dⁿ (a - a')‖ ≤ K exp (-(c δ))`

at every point. Since `a - a' = i ⋆d log |h|`, this is the bound of
`TauCeti.Vortex.exists_forall_le_norm_iteratedFDeriv_log_norm_sq_le_mul_exp` of order `n + 1`. The
constants depend only on `m₁`, `m₂`, `n`, `c` and `B`. -/
theorem exists_norm_iteratedFDeriv_connectionDifferenceCLM_gaugeTransform_mulField_le_mul_exp
    (m₁ m₂ n : ℕ) {c : ℝ} (B : ℝ) (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ)
      (u : ℂ → Circle),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ z,
        ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y₁ w‖ ^ 2) z‖ ≤ B) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ z,
        ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y₂ w‖ ^ 2) z‖ ≤ B) →
      ContDiff ℝ (n + 4) h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      (∀ z, (u z : ℂ) * h z = ‖h z‖) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖iteratedFDeriv ℝ n
            (fun w ↦ connectionDifferenceCLM (gaugeTransform u x w, mulField y₁ y₂ w)) z‖ ≤
          K * Real.exp (-(c * δ)) := by
  obtain ⟨K, δ₀, hK⟩ :=
    exists_forall_le_norm_iteratedFDeriv_log_norm_sq_le_mul_exp m₁ m₂ (n + 1) B hc₀ hc
  refine ⟨K, δ₀, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁
    hD₂ hB₁ hB₂ hh hh₀ hα hu δ hδ₀δ hδ z ↦ ?_⟩
  set f := fun w ↦ Real.log (‖h w‖ ^ 2)
  have hf : ContDiff ℝ (n + 4) f := hh.log_norm_sq ℝ hh₀
  have hdf : ContDiff ℝ n (fderiv ℝ f) :=
    hf.fderiv_right (by exact_mod_cast (by omega : n + 1 ≤ n + 4))
  rw [connectionDifferenceCLM_gaugeTransform_mulField_eq_halfHodgeStar hx hy₁ hy₂ hxsol hy₁sol
    hy₂sol hD₁ hD₂ (hh.of_le (by exact_mod_cast (by omega : 2 ≤ n + 4))) hh₀ hα hu]
  calc ‖iteratedFDeriv ℝ n (halfHodgeStar ∘ fderiv ℝ f) z‖
      ≤ ‖halfHodgeStar‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ f) z‖ :=
        halfHodgeStar.norm_iteratedFDeriv_comp_left hdf.contDiffAt le_rfl
    _ ≤ 1 * ‖iteratedFDeriv ℝ (n + 1) f z‖ := by
        rw [norm_iteratedFDeriv_fderiv]
        gcongr
        exact norm_halfHodgeStar_le
    _ ≤ K * Real.exp (-(c * δ)) := by
        rw [one_mul]
        exact hK x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
          (fun j h1 hj ↦ hB₁ j h1 (by omega)) (fun j h1 hj ↦ hB₂ j h1 (by omega))
          (hh.of_le (by exact_mod_cast (by omega : n + 1 + 3 ≤ n + 4))) hh₀ hα δ hδ₀δ hδ z
          (n + 1) le_rfl

/-- **Uniform pointwise bound on the derivatives of the section difference.** For all degrees `m₁`
and `m₂`, every order `n`, every rate `0 < c < 1 / 2` and every bound `B` there are constants `K`
and `δ₀` with the following property. Let `y₁` and `y₂` be smooth plane vortices with the
degree-`m₁` and degree-`m₂` end framings and zero divisors `D₁` and `D₂`, whose sections have
derivatives of order `1` to `n` at most `B` everywhere, let `x` be a `C²` vortex with `|α| → 1` at
infinity, let `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `Cⁿ⁺³` factor `h`, and let
`u h = |h|`. If every zero of `D₁` is at distance at least `δ ≥ δ₀` from every zero of `D₂`, then
at every point

`‖Dⁿ (α_{u · x} - α_{y₁} α_{y₂})‖ ≤ K exp (-(c δ))`.

The section difference is `(|h| - 1) α_{y₁} α_{y₂}` with `|h| = exp (log |h|² / 2)`, and every
derivative of `exp (log |h|² / 2) - 1` of order at most `n` is small by
`TauCeti.Vortex.exists_forall_le_norm_iteratedFDeriv_log_norm_sq_le_mul_exp`. The bound `B` is on
the derivatives of the cluster sections in the gauge in which they are given, which are the
derivatives that enter the difference. The constants depend only on `m₁`, `m₂`, `n`, `c` and
`B`. -/
theorem exists_norm_iteratedFDeriv_sectionValue_gaugeTransform_sub_mulField_le_mul_exp
    (m₁ m₂ n : ℕ) {c : ℝ} (B : ℝ) (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ)
      (u : ℂ → Circle),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ z, ‖iteratedFDeriv ℝ j (sectionValue y₁) z‖ ≤ B) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ z, ‖iteratedFDeriv ℝ j (sectionValue y₂) z‖ ≤ B) →
      ContDiff ℝ (n + 3) h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      (∀ z, (u z : ℂ) * h z = ‖h z‖) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖iteratedFDeriv ℝ n (sectionValue (gaugeTransform u x - mulField y₁ y₂)) z‖ ≤
          K * Real.exp (-(c * δ)) := by
  obtain ⟨K, δ₀, hK⟩ := exists_forall_le_norm_iteratedFDeriv_log_norm_sq_le_mul_exp m₁ m₂ n
    (2 ^ n * (max 1 B * max 1 B)) hc₀ hc
  refine ⟨2 ^ n * (n ! * max 1 (max K 0) ^ (n + 1) * (2 ^ n * (max 1 B * max 1 B))), max δ₀ 0,
    fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hh
      hh₀ hα hu δ hδ₀δ hδ z ↦ ?_⟩
  set ε := Real.exp (-(c * δ))
  have hε₀ : 0 ≤ ε := (Real.exp_pos _).le
  have hε₁ : ε ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2
    (mul_nonneg hc₀.le ((le_max_right δ₀ 0).trans hδ₀δ)))
  have hh₂ : ContDiff ℝ 2 h := hh.of_le (by exact_mod_cast (by omega : 2 ≤ n + 3))
  have hlim₁ := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁
  have hlim₂ := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂
  -- The derivatives of `log |h|²` of order at most `n`.
  have hL := hK x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
    (fun j _ hj w ↦ norm_iteratedFDeriv_sq_norm_sectionValue_le hy₁ hy₁sol hlim₁ hB₁ w j hj.le)
    (fun j _ hj w ↦ norm_iteratedFDeriv_sq_norm_sectionValue_le hy₂ hy₂sol hlim₂ hB₂ w j hj.le) hh
    hh₀ hα δ ((le_max_left δ₀ 0).trans hδ₀δ) hδ z
  -- The section difference is `(|h| - 1) α_{y₁} α_{y₂}`.
  rw [sectionValue_gaugeTransform_sub_mulField_eq hα hu]
  refine (ContDiff.norm_iteratedFDeriv_mul_le_two_pow
    ((ofRealCLM.contDiff.comp ((hh.norm ℝ hh₀).of_le
      (by exact_mod_cast (by omega : n ≤ n + 3)))).sub contDiff_const)
    ((contDiff_sectionValue_of_contDiff (contDiff_infty.1 hy₁ _)).mul
      (contDiff_sectionValue_of_contDiff (contDiff_infty.1 hy₂ _)))
    (norm_iteratedFDeriv_norm_sub_one_le (hh.of_le (by exact_mod_cast (by omega : n ≤ n + 3)))
      hh₀ (norm_le_one_of_sectionValue_eq_mul hx (hy₁.of_le (by simp)) (hy₂.of_le (by simp))
        hxsol hy₁sol hy₂sol hxlim hlim₁ hlim₂ hh₂ hh₀ hα
        (dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂) z) hε₀ hε₁ hL)
    (ContDiff.norm_iteratedFDeriv_mul_le_two_pow
      (contDiff_sectionValue_of_contDiff (contDiff_infty.1 hy₁ _))
      (contDiff_sectionValue_of_contDiff (contDiff_infty.1 hy₂ _))
      (norm_iteratedFDeriv_sectionValue_le_max_one (hy₁.of_le (by simp)) hy₁sol hlim₁ hB₁ z)
      (norm_iteratedFDeriv_sectionValue_le_max_one (hy₂.of_le (by simp)) hy₂sol hlim₂ hB₂ z))
    n le_rfl).trans_eq (by ring)

/-- **Uniform pointwise bound on the derivatives of the field difference.** For all degrees `m₁`
and `m₂`, every order `n`, every rate `0 < c < 1 / 2` and every bound `B` there are constants `K`
and `δ₀` with the following property. In the setting of
`exists_norm_iteratedFDeriv_sectionValue_gaugeTransform_sub_mulField_le_mul_exp`, with a `Cⁿ⁺⁴`
factor `h`, the whole fields, connections and sections together, satisfy

`‖Dⁿ (u · x - mulField y₁ y₂)‖ ≤ K exp (-(c δ))`

at every point: the split vortex in the unitary gauge of its clusters is exponentially close in
the separation to the product field in every `Cⁿ` norm. The connection rows are bounded by
`exists_norm_iteratedFDeriv_connectionDifferenceCLM_gaugeTransform_mulField_le_mul_exp`, whose
bounds on the derivatives of `|α_{yᵢ}|²` follow from those on the derivatives of `α_{yᵢ}` and
`|α_{yᵢ}| ≤ 1`, and the section rows by
`exists_norm_iteratedFDeriv_sectionValue_gaugeTransform_sub_mulField_le_mul_exp`. The constants
depend only on `m₁`, `m₂`, `n`, `c` and `B`. -/
theorem exists_norm_iteratedFDeriv_gaugeTransform_sub_mulField_le_mul_exp (m₁ m₂ n : ℕ) {c : ℝ}
    (B : ℝ) (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ)
      (u : ℂ → Circle),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ z, ‖iteratedFDeriv ℝ j (sectionValue y₁) z‖ ≤ B) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ z, ‖iteratedFDeriv ℝ j (sectionValue y₂) z‖ ≤ B) →
      ContDiff ℝ (n + 4) h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      (∀ z, (u z : ℂ) * h z = ‖h z‖) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖iteratedFDeriv ℝ n (gaugeTransform u x - mulField y₁ y₂) z‖ ≤
          K * Real.exp (-(c * δ)) := by
  obtain ⟨KS, δS, hKS⟩ :=
    exists_norm_iteratedFDeriv_sectionValue_gaugeTransform_sub_mulField_le_mul_exp m₁ m₂ n B hc₀ hc
  obtain ⟨KC, δC, hKC⟩ :=
    exists_norm_iteratedFDeriv_connectionDifferenceCLM_gaugeTransform_mulField_le_mul_exp m₁ m₂ n
      (2 ^ n * (max 1 B * max 1 B)) hc₀ hc
  refine ⟨4 * (max KC 0 + max KS 0), max δS δC, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol
    hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hh hh₀ hα hu δ hδ₀δ hδ z ↦ ?_⟩
  set ε := Real.exp (-(c * δ))
  have hε₀ : 0 ≤ ε := (Real.exp_pos _).le
  have hh₂ : ContDiff ℝ 2 h := hh.of_le (by exact_mod_cast (by omega : 2 ≤ n + 4))
  have hlim₁ := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁
  have hlim₂ := tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂
  -- The connection rows and the section of the difference are `Cⁿ`.
  set G := fun w ↦ connectionDifferenceCLM (gaugeTransform u x w, mulField y₁ y₂ w) with hG_def
  have hG : ContDiff ℝ n G := by
    rw [hG_def, connectionDifferenceCLM_gaugeTransform_mulField_eq_halfHodgeStar hx hy₁ hy₂ hxsol
      hy₁sol hy₂sol hD₁ hD₂ hh₂ hh₀ hα hu]
    exact halfHodgeStar.contDiff.comp
      ((hh.log_norm_sq ℝ hh₀).fderiv_right
        (by exact_mod_cast (by omega : n + 1 ≤ n + 4)))
  have hS : ContDiff ℝ n (sectionValue (gaugeTransform u x - mulField y₁ y₂)) := by
    rw [sectionValue_gaugeTransform_sub_mulField_eq hα hu]
    exact ((ofRealCLM.contDiff.comp ((hh.norm ℝ hh₀).of_le
      (by exact_mod_cast (by omega : n ≤ n + 4)))).sub contDiff_const).mul
        ((contDiff_sectionValue_of_contDiff (contDiff_infty.1 hy₁ _)).mul
          (contDiff_sectionValue_of_contDiff (contDiff_infty.1 hy₂ _)))
  -- The bounds on the connection and section differences.
  have hC : ‖iteratedFDeriv ℝ n G z‖ ≤ max KC 0 * ε :=
    (hKC x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
      (fun j _ hj w ↦ norm_iteratedFDeriv_sq_norm_sectionValue_le hy₁ hy₁sol hlim₁ hB₁ w j hj)
      (fun j _ hj w ↦ norm_iteratedFDeriv_sq_norm_sectionValue_le hy₂ hy₂sol hlim₂ hB₂ w j hj) hh
      hh₀ hα hu δ (le_of_max_le_right hδ₀δ) hδ z).trans
      (mul_le_mul_of_nonneg_right (le_max_left KC 0) hε₀)
  have hS' : ‖iteratedFDeriv ℝ n (sectionValue (gaugeTransform u x - mulField y₁ y₂)) z‖ ≤
      max KS 0 * ε :=
    (hKS x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂
      (hh.of_le (by exact_mod_cast (by omega : n + 3 ≤ n + 4))) hh₀ hα hu δ
      (le_of_max_le_left hδ₀δ) hδ z).trans (mul_le_mul_of_nonneg_right (le_max_left KS 0) hε₀)
  refine (contDiff_and_norm_iteratedFDeriv_le hG hS (fun w ↦ by simp [G])
    (fun w ↦ by simp [G]) z).2.trans ?_
  calc 4 * (‖iteratedFDeriv ℝ n G z‖ + _) ≤ 4 * (max KC 0 * ε + max KS 0 * ε) := by
        gcongr
    _ = _ := by ring

/-- **Changing the gauges of the clusters.** If `α_x = h α_{y₁} α_{y₂}` and `u h = |h|`, then for
gauges `g₁`, `g₂` the sections of `g₁ · y₁` and `g₂ · y₂` give `α_x = h' α_{g₁ · y₁} α_{g₂ · y₂}`
with `h' = h conj (g₁ g₂)`, and `u g₁ g₂ h' = |h'|`. -/
private theorem sectionValue_eq_conj_mul_and_mul_eq_norm {x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)}
    {h : ℂ → ℂ} {u g₁ g₂ : ℂ → Circle}
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) (z : ℂ) :
    sectionValue x z = h z * (conj (g₁ z : ℂ) * conj (g₂ z : ℂ)) *
        (sectionValue (gaugeTransform g₁ y₁) z * sectionValue (gaugeTransform g₂ y₂) z) ∧
      ((u * g₁ * g₂) z : ℂ) * (h z * (conj (g₁ z : ℂ) * conj (g₂ z : ℂ))) =
        ‖h z * (conj (g₁ z : ℂ) * conj (g₂ z : ℂ))‖ := by
  have hconj (g : ℂ → Circle) : conj (g z : ℂ) * g z = 1 := by
    rw [Complex.conj_mul', Circle.norm_coe]
    simp
  constructor
  · rw [sectionValue_gaugeTransform, sectionValue_gaugeTransform, hα z]
    linear_combination (-(h z * sectionValue y₁ z * sectionValue y₂ z)) *
      (conj (g₂ z : ℂ) * g₂ z * hconj g₁ + hconj g₂)
  · rw [Pi.mul_apply, Pi.mul_apply, Circle.coe_mul, Circle.coe_mul, norm_mul, norm_mul,
      Complex.norm_conj, Complex.norm_conj, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
      ← hu z]
    linear_combination (u z : ℂ) * h z * (conj (g₂ z : ℂ) * g₂ z * hconj g₁ + hconj g₂)

/-- **A split vortex is exponentially close to its clusters, with no bound on the clusters.** Let
`0 < c < 1 / 2`. There are constants `K` and `δ₀`, depending only on the degrees `m₁`, `m₂`, the
order `n` and `c`, with the following property. Let `x`, `y₁`, `y₂` be plane vortices, `y₁` and
`y₂` smooth with the end framings of degrees `m₁`, `m₂` and zero divisors `D₁`, `D₂`, and let
`α_x = h α_{y₁} α_{y₂}` with `h` nowhere zero and `u h = |h|`. Then there are smooth framed gauges
`g₁`, `g₂` such that, whenever every zero of `D₁` is at distance at least `δ ≥ δ₀` from every zero
of `D₂`, the derivatives of order `n` of `(u g₁ g₂) · x - mulField (g₁ · y₁) (g₂ · y₂)` are at
most `K exp (-(c δ))` everywhere.

The gauges `gᵢ` are those of
`TauCeti.Vortex.exists_framedGaugeGroup_norm_iteratedFDeriv_sectionValue_le`, in which the
sections of the clusters have derivatives bounded in terms of the degrees and the order alone, so
`exists_norm_iteratedFDeriv_gaugeTransform_sub_mulField_le_mul_exp` applies with such a bound.
In the new gauges `α_x = h' α_{g₁ · y₁} α_{g₂ · y₂}` with `h' = h conj (g₁ g₂)`, and
`u g₁ g₂ h' = |h'|`. -/
theorem exists_framedGaugeGroup_norm_iteratedFDeriv_sub_mulField_le_mul_exp
    (m₁ m₂ n : ℕ) {c : ℝ} (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ)
      (u : ℂ → Circle),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      ContDiff ℝ (n + 4) h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      (∀ z, (u z : ℂ) * h z = ‖h z‖) →
      ∃ g₁ ∈ framedGaugeGroup, ∃ g₂ ∈ framedGaugeGroup,
        ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
          ‖iteratedFDeriv ℝ n (gaugeTransform (u * g₁ * g₂) x -
            mulField (gaugeTransform g₁ y₁) (gaugeTransform g₂ y₂)) z‖ ≤
              K * Real.exp (-(c * δ)) := by
  obtain ⟨K₁, hK₁₀, hK₁⟩ := exists_framedGaugeGroup_norm_iteratedFDeriv_sectionValue_le m₁
  obtain ⟨K₂, hK₂₀, hK₂⟩ := exists_framedGaugeGroup_norm_iteratedFDeriv_sectionValue_le m₂
  set B := ∑ j ∈ Finset.range (n + 1), (K₁ j + K₂ j)
  have hB (j : ℕ) (hj : j ≤ n) : K₁ j + K₂ j ≤ B :=
    Finset.single_le_sum (f := fun j ↦ K₁ j + K₂ j) (fun j _ ↦ add_nonneg (hK₁₀ j) (hK₂₀ j))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  obtain ⟨K, δ₀, H⟩ := exists_norm_iteratedFDeriv_gaugeTransform_sub_mulField_le_mul_exp m₁ m₂ n
    B hc₀ hc
  refine ⟨K, δ₀, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁
    hD₂ hh hh₀ hα hu ↦ ?_⟩
  obtain ⟨g₁, hg₁, hb₁⟩ := hK₁ y₁ hy₁ hy₁sol hframe₁
  obtain ⟨g₂, hg₂, hb₂⟩ := hK₂ y₂ hy₂ hy₂sol hframe₂
  refine ⟨g₁, hg₁, g₂, hg₂, ?_⟩
  -- The clusters in the new gauges are again smooth framed vortices with the same divisors.
  have hd {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : ContDiff ℝ ∞ y) (i : Fin 4) (z : ℂ) :
      DifferentiableAt ℝ (fun w ↦ y w i) z :=
    ((contDiff_piLp 2).1 hy i).differentiable (by simp) z
  have hs₁ := (mem_framedGaugeGroup g₁).1 hg₁
  have hs₂ := (mem_framedGaugeGroup g₂).1 hg₂
  have hy₁' : ContDiff ℝ ∞ (gaugeTransform g₁ y₁) :=
    contDiff_framedGaugeGroup_smul (n := ⊤) ⟨g₁, hg₁⟩ hy₁
  have hy₂' : ContDiff ℝ ∞ (gaugeTransform g₂ y₂) :=
    contDiff_framedGaugeGroup_smul (n := ⊤) ⟨g₂, hg₂⟩ hy₂
  -- The factor relating the sections in the new gauges.
  have hconj_ne (g : ℂ → Circle) (z : ℂ) : conj (g z : ℂ) ≠ 0 :=
    (map_ne_zero _).2 (Circle.coe_ne_zero _)
  have hcd (g : ℂ → Circle) (hg : ContDiff ℝ ∞ fun z ↦ (g z : ℂ)) :
      ContDiff ℝ (n + 4) fun z ↦ conj (g z : ℂ) :=
    (conjCLE.contDiff.comp hg).of_le (by simp)
  refine H x (gaugeTransform g₁ y₁) (gaugeTransform g₂ y₂) D₁ D₂
    (fun z ↦ h z * (conj (g₁ z : ℂ) * conj (g₂ z : ℂ))) (u * g₁ * g₂) hx hy₁' hy₂' hxsol
    (fun z ↦ (equation_framedGaugeGroup_smul_eq_zero_iff ⟨g₁, hg₁⟩ (hd hy₁ · z)).2 (hy₁sol z))
    (fun z ↦ (equation_framedGaugeGroup_smul_eq_zero_iff ⟨g₂, hg₂⟩ (hd hy₂ · z)).2 (hy₂sol z))
    hxlim (tendsto_sectionValue_gaugeTransform hs₁.2 hframe₁)
    (tendsto_sectionValue_gaugeTransform hs₂.2 hframe₂)
    (isZeroMultiplicity_sectionValue_gaugeTransform hs₁.1.continuous hD₁)
    (isZeroMultiplicity_sectionValue_gaugeTransform hs₂.1.continuous hD₂)
    (fun j _ hj z ↦ (hb₁ j z).trans ((le_add_of_nonneg_right (hK₂₀ j)).trans (hB j hj)))
    (fun j _ hj z ↦ (hb₂ j z).trans ((le_add_of_nonneg_left (hK₁₀ j)).trans (hB j hj)))
    (hh.mul ((hcd g₁ hs₁.1).mul (hcd g₂ hs₂.1)))
    (fun z ↦ mul_ne_zero (hh₀ z) (mul_ne_zero (hconj_ne g₁ z) (hconj_ne g₂ z)))
    (fun z ↦ (sectionValue_eq_conj_mul_and_mul_eq_norm hα hu z).1)
    (fun z ↦ (sectionValue_eq_conj_mul_and_mul_eq_norm hα hu z).2)

end TauCeti.Vortex
