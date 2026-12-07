/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Cluster.UnitaryGauge
import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Basic
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.PDE.Regularity.PlanarGradientEstimate
import TauCeti.Analysis.PDE.Vortex.UniformDerivativeDecay
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Overlap

/-!
# Derivatives of every order of a split plane vortex in the unitary gauge of its clusters

In the coordinates of `TauCeti.Vortex.equation`, a field `x = (b₁, b₂, p, q)` has connection
`a = i (b₁ ds + b₂ dt)` and section `α = 2 (p + i q)`. Let `x`, `y₁`, `y₂` be plane vortices with
zero divisors `D₁ + D₂`, `D₁` and `D₂`, write `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing
factor `h`, and let `u h = |h|` be the unitary gauge of the clusters
(`TauCeti.Analysis.PDE.Vortex.Cluster.UnitaryGauge`). There `u · x` is exponentially close in the
separation `δ` of the clusters to the product field `mulField y₁ y₂`, pointwise and in `C¹`. This
file proves the same for derivatives of every order: for every order `n` and every rate
`0 < c < 1 / 2`, uniformly over the divisors of given degrees whose cluster vortices share bounds
on finitely many derivatives,

* `‖Dⁿ log |h|²‖ ≤ K exp (-(c δ))`
  (`TauCeti.Vortex.exists_norm_iteratedFDeriv_log_norm_sq_le_mul_exp`);
* the connection difference `a - a' = i ⋆d log |h|` of `u · x` and the product field satisfies
  `‖Dⁿ (a - a')‖ ≤ K exp (-(c δ))`
  (`exists_norm_iteratedFDeriv_connectionDifferenceCLM_gaugeTransform_mulField_le_mul_exp`);
* the section difference `α_{u · x} - α_{y₁} α_{y₂} = (|h| - 1) α_{y₁} α_{y₂}` satisfies
  `‖Dⁿ (α_{u · x} - α_{y₁} α_{y₂})‖ ≤ K exp (-(c δ))`
  (`exists_norm_iteratedFDeriv_sectionValue_gaugeTransform_sub_mulField_le_mul_exp`).

At order one the connection and section rows together bound the derivative of the whole field
difference (`TauCeti.Vortex.exists_norm_fderiv_gaugeTransform_sub_mulField_le_mul_exp`). These are
the cluster estimates of Taubes's gluing of plane vortices, in which a vortex with separated zeros
is compared with the product of its clusters.

**The ratio.** The bound on `Dⁿ log |h|²` is proved by induction on `n`. The scalar equation of the
ratio is `4 Δ log |h|² = (|h|² - 1) s₁ s₂ + (1 - s₁) (1 - s₂)`, with `sₖ = |α_{yₖ}|²`
(`TauCeti.Vortex.laplacian_log_norm_sq_eq_of_sectionValue_eq_mul`). By the Leibniz rule, its `n`-th
derivative is a sum of two kinds of terms. In the first, a derivative of
`|h|² - 1 = exp (log |h|²) - 1` of order at most `n` is `O(exp (-(c δ)))` by the bounds of
lower order, since `log |h|² ≤ 0` (`ContDiffAt.norm_iteratedFDeriv_exp_sub_one_le`), and
multiplies a bounded derivative of `s₁ s₂`.
In the second, a derivative of `1 - s₁`, which decays exponentially away from the zeros of `D₁`,
multiplies one of `1 - s₂`, which decays away from those of `D₂`
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub`); as
the two zero sets are at distance at least `δ`, the product is `O(exp (-(c δ)))`. The interior
estimate for Poisson's equation in the plane
(`TauCeti.norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_laplacian_le`), applied to
`Dⁿ log |h|²`, then bounds `Dⁿ⁺¹ log |h|²`. Near the zeros the decay gives nothing, so the
derivatives of the `sₖ` of orders `1` to `n - 1` are assumed bounded by a constant `B`; such a bound
holds for each smooth framed vortex, whose derivatives decay away from its zeros, and the constants
are uniform over every family of cluster vortices sharing it.

## References

* C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*,
  Comm. Math. Phys. 72 (1980), 277–292.
* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open Complex Filter Topology Laplacian
open scoped ContDiff Nat

namespace TauCeti.Vortex

variable {x y y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)}

/-! ### Overlaps of the derivatives of the defects -/

/-- The section of a smooth field is smooth. -/
private theorem contDiff_sectionValue_of_contDiff (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (sectionValue y) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_sectionValue_of_contDiffAt hy.contDiffAt

/-- The squared modulus `|α|²` of the section of a smooth field is smooth. -/
private theorem contDiff_sq_norm_sectionValue (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ fun w ↦ ‖sectionValue y w‖ ^ 2 :=
  (contDiff_sectionValue_of_contDiff hy).norm_sq ℝ

/-- Bounds `B` on the derivatives of `|α|²` of orders `1` to `n` bound those of the defect
`1 - |α|²` of every order up to `n` by `max B 1`, the order zero by `0 ≤ 1 - |α|² ≤ 1`. -/
private theorem norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_le (hy : ContDiff ℝ ∞ y)
    (hysol : ∀ z, equation y z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (y z 2 ^ 2 + y z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {B : ℝ} {n : ℕ}
    (hB : ∀ j, 1 ≤ j → j ≤ n → ∀ z,
      ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y w‖ ^ 2) z‖ ≤ B)
    {j : ℕ} (hj : j ≤ n) (z : ℂ) :
    ‖iteratedFDeriv ℝ j (fun w ↦ 1 - ‖sectionValue y w‖ ^ 2) z‖ ≤ max B 1 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg
      (sub_nonneg.2 (sq_norm_sectionValue_le_one (hy.of_le (by simp)) hysol hlim z))]
    exact (sub_le_self _ (sq_nonneg _)).trans (le_max_right _ _)
  · rw [fun_iteratedFDeriv_sub_apply contDiffAt_const
      ((contDiff_sq_norm_sectionValue hy).contDiffAt.of_le (by simp)),
      iteratedFDeriv_const_of_ne hj0, Pi.zero_apply, zero_sub, norm_neg]
    exact (hB j (Nat.one_le_iff_ne_zero.2 hj0) hj z).trans (le_max_left _ _)

/-- Bounds `B` on the derivatives of `|α|²` of orders `1` to `n` bound all its derivatives of order
at most `n` by `max B 1`, the order zero by `|α|² ≤ 1`. -/
private theorem norm_iteratedFDeriv_sq_norm_sectionValue_le_max (hy : ContDiff ℝ 2 y)
    (hysol : ∀ z, equation y z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (y z 2 ^ 2 + y z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) {B : ℝ} {n : ℕ}
    (hB : ∀ j, 1 ≤ j → j ≤ n → ∀ z,
      ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y w‖ ^ 2) z‖ ≤ B)
    (z : ℂ) {j : ℕ} (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y w‖ ^ 2) z‖ ≤ max B 1 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_norm_sectionValue_le_one hy hysol hlim z).trans (le_max_right _ _)
  · exact (hB j (Nat.one_le_iff_ne_zero.2 hj0) hj z).trans (le_max_left _ _)

/-- **Overlap of derivatives of two defects.** For all degrees `m₁` and `m₂`, orders `i` and `j`,
every rate `0 ≤ c < 1 / 2` and every bound `B` there is a constant `K` with the following
property. Let `y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and degree-`m₂` end
framings and zero divisors `D₁` and `D₂`, whose defects `1 - |α_{yₖ}|²` have `i`-th and `j`-th
derivatives bounded by `B`. If every zero of `D₁` is at distance at least `δ` from every zero of
`D₂`, then `‖Dⁱ (1 - |α_{y₁}|²)‖ ‖Dʲ (1 - |α_{y₂}|²)‖ ≤ K exp (-(c δ))` at every point: each
factor decays exponentially away from the zeros of its own divisor. -/
private theorem exists_norm_iteratedFDeriv_one_sub_mul_le_mul_exp (m₁ m₂ i j : ℕ) {c : ℝ}
    (B : ℝ) (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, ∀ (y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, ‖iteratedFDeriv ℝ i (fun w ↦ 1 - ‖sectionValue y₁ w‖ ^ 2) z‖ ≤ B) →
      (∀ z, ‖iteratedFDeriv ℝ j (fun w ↦ 1 - ‖sectionValue y₂ w‖ ^ 2) z‖ ≤ B) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖iteratedFDeriv ℝ i (fun w ↦ 1 - ‖sectionValue y₁ w‖ ^ 2) z‖ *
          ‖iteratedFDeriv ℝ j (fun w ↦ 1 - ‖sectionValue y₂ w‖ ^ 2) z‖ ≤
            K * Real.exp (-(c * δ)) := by
  -- A rate `c < b < 1 / 2` at which both factors decay.
  obtain ⟨b, hcb, hb, -⟩ := exists_rate_one_sub_sq_norm_sectionValue_le_mul_exp hc₀ hc
  have hb₀ : 0 ≤ b := hc₀.trans hcb.le
  -- A derivative of the defect is at most `L exp (-(b ρ))` wherever every zero is at distance at
  -- least `ρ`: beyond `R` by the uniform decay away from the zeros, and below `R` by the bound.
  have hdecay (m k : ℕ) : ∃ L, ∀ (y : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ),
      ContDiff ℝ ∞ y → (∀ z, equation y z = 0) →
      Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y) (Multiset.count · D) →
      (∀ z, ‖iteratedFDeriv ℝ k (fun w ↦ 1 - ‖sectionValue y w‖ ^ 2) z‖ ≤ B) →
      ∀ z ρ, (∀ a ∈ D, ρ ≤ ‖z - a‖) →
        ‖iteratedFDeriv ℝ k (fun w ↦ 1 - ‖sectionValue y w‖ ^ 2) z‖ ≤ L * Real.exp (-(b * ρ)) := by
    obtain ⟨K₁, R, hK₁₀, hK₁⟩ :=
      exists_norm_iteratedFDeriv_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub m k hb₀ hb
    refine ⟨K₁ + max B 0 * Real.exp (b * R), fun y D hy hysol hframe hD hB z ρ hρ ↦ ?_⟩
    rcases le_or_gt R ρ with hRρ | hρR
    · rw [funext fun w ↦ congrArg (1 - ·) (sq_norm_sectionValue y w)]
      exact (hK₁ y D hy hysol hframe hD z ρ hRρ hρ).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le)
    · calc _ ≤ max B 0 := (hB z).trans (le_max_left B 0)
        _ ≤ max B 0 * Real.exp (b * (R - ρ)) :=
          le_mul_of_one_le_right (le_max_right B 0)
            (Real.one_le_exp (mul_nonneg hb₀ (by linarith)))
        _ = max B 0 * Real.exp (b * R) * Real.exp (-(b * ρ)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
        _ ≤ (K₁ + max B 0 * Real.exp (b * R)) * Real.exp (-(b * ρ)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₁₀) (Real.exp_pos _).le
  obtain ⟨L₁, hL₁⟩ := hdecay m₁ i
  obtain ⟨L₂, hL₂⟩ := hdecay m₂ j
  refine ⟨L₁ * L₂ * m₁,
    fun y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ δ hδ z ↦ ?_⟩
  have h := mul_le_mul_mul_card_mul_exp_of_forall_le_norm_sub hc₀ hcb (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) (hL₁ y₁ D₁ hy₁ hy₁sol hframe₁ hD₁ hB₁)
    (hL₂ y₂ D₂ hy₂ hy₂sol hframe₂ hD₂ hB₂) hδ z
  rwa [hD₁.card_eq_of_tendsto_mul_inv_pow hframe₁] at h

/-- **One overlap constant for all orders.** For all degrees `m₁` and `m₂`, every order `n`, every
rate `0 ≤ c < 1 / 2` and every bound `B` there is a constant `K` such that, for cluster vortices as
in `exists_norm_iteratedFDeriv_one_sub_mul_le_mul_exp` whose squared moduli `|α_{yₖ}|²` have
derivatives of orders `1` to `n` bounded by `B`,
`‖Dⁱ (1 - |α_{y₁}|²)‖ ‖Dⁿ⁻ⁱ (1 - |α_{y₂}|²)‖ ≤ K exp (-(c δ))` for every `i ≤ n`. -/
private theorem exists_forall_le_norm_iteratedFDeriv_one_sub_mul_le_mul_exp (m₁ m₂ n : ℕ) {c : ℝ}
    (B : ℝ) (hc₀ : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ K, ∀ (y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ),
      ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ z,
        ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y₁ w‖ ^ 2) z‖ ≤ B) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ z,
        ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y₂ w‖ ^ 2) z‖ ≤ B) →
      ∀ δ, (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ i ≤ n, ∀ z,
        ‖iteratedFDeriv ℝ i (fun w ↦ 1 - ‖sectionValue y₁ w‖ ^ 2) z‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun w ↦ 1 - ‖sectionValue y₂ w‖ ^ 2) z‖ ≤
            K * Real.exp (-(c * δ)) := by
  choose K hK using fun i ↦
    exists_norm_iteratedFDeriv_one_sub_mul_le_mul_exp m₁ m₂ i (n - i) (max B 1) hc₀ hc
  refine ⟨∑ i ∈ Finset.range (n + 1), max (K i) 0, fun y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁
    hframe₂ hD₁ hD₂ hB₁ hB₂ δ hδ i hi z ↦ ?_⟩
  refine (hK i y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂
    (norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_le hy₁ hy₁sol
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁) hB₁ hi)
    (norm_iteratedFDeriv_one_sub_sq_norm_sectionValue_le hy₂ hy₂sol
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂) hB₂ (Nat.sub_le n i)) δ hδ
        z).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  exact (le_max_left _ _).trans (Finset.single_le_sum (f := fun i ↦ max (K i) 0)
    (fun i _ ↦ le_max_right _ _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))

/-- In the setting of the cluster estimates, `|h|² ≤ 1` at every point
(`TauCeti.Vortex.norm_le_one_of_sectionValue_eq_mul`). -/
private theorem sq_norm_le_one_of_sectionValue_eq_mul_mul {m₁ m₂ : ℕ} {D₁ D₂ : Multiset ℂ}
    {h : ℂ → ℂ} (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ ∞ y₁) (hy₂ : ContDiff ℝ ∞ y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hframe₁ : Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1))
    (hframe₂ : Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂)) (hh : ContDiff ℝ 2 h)
    (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) (z : ℂ) :
    ‖h z‖ ^ 2 ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (norm_le_one_of_sectionValue_eq_mul hx (hy₁.of_le (by simp))
    (hy₂.of_le (by simp)) hxsol hy₁sol hy₂sol hxlim
    (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁)
    (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂) hh hh₀ hα
    (dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂) z)

/-! ### Derivatives of every order of `log |h|²` -/

/-- **The derivatives of the right side of the scalar equation at a point.** Let `g > 0`, `s₁`,
`s₂` be `Cⁿ`, with `g z ≤ 1`. Suppose that at `z` the derivatives of `log g` of order at most `n`
are at most `K ε`, with `0 ≤ ε ≤ 1`, those of `s₁` and `s₂` at most `A`, and the products
`‖Dⁱ (1 - s₁)‖ ‖Dⁿ⁻ⁱ (1 - s₂)‖` at most `Ko ε`. Then the `n`-th derivative of
`(g s₁ s₂ - s₁ - s₂ + 1) / 4 = ((g - 1) s₁ s₂ + (1 - s₁) (1 - s₂)) / 4` at `z` is at most a constant
times `ε`. The derivatives of `g - 1 = exp (log g) - 1` are `O(ε)` since `log g ≤ 0` at `z`, and the
Leibniz rule expands both products. -/
private theorem norm_iteratedFDeriv_mul_mul_sub_sub_add_one_div_four_le {g s₁ s₂ : ℂ → ℝ}
    {n : ℕ} {z : ℂ} (hg : ContDiff ℝ n g) (hg₀ : ∀ w, 0 < g w) (hs₁ : ContDiff ℝ n s₁)
    (hs₂ : ContDiff ℝ n s₂) (hg₁ : g z ≤ 1) {K A Ko ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hD : ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun w ↦ Real.log (g w)) z‖ ≤ K * ε)
    (hA₁ : ∀ j ≤ n, ‖iteratedFDeriv ℝ j s₁ z‖ ≤ A) (hA₂ : ∀ j ≤ n, ‖iteratedFDeriv ℝ j s₂ z‖ ≤ A)
    (ho : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun w ↦ 1 - s₁ w) z‖ *
      ‖iteratedFDeriv ℝ (n - i) (fun w ↦ 1 - s₂ w) z‖ ≤ Ko * ε) :
    ‖iteratedFDeriv ℝ n (fun w ↦ (g w * (s₁ w * s₂ w) - s₁ w - s₂ w + 1) / 4) z‖ ≤
      4⁻¹ * (2 ^ n * (n ! * max 1 K ^ (n + 1)) * (2 ^ n * A ^ 2) + 2 ^ n * Ko) * ε := by
  have hM : (1 : ℝ) ≤ max 1 K := le_max_left 1 K
  have hlog : ContDiff ℝ n fun w ↦ Real.log (g w) := hg.log fun w ↦ (hg₀ w).ne'
  -- `g - 1 = exp (log g) - 1` has `i`-th derivative at most `i! Mⁱ⁺¹ ε ≤ n! Mⁿ⁺¹ ε`.
  have hDg (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i (fun w ↦ g w - 1) z‖ ≤ n ! * max 1 K ^ (n + 1) * ε := by
    rw [show (fun w ↦ g w - 1) = fun w ↦ Real.exp (Real.log (g w)) - 1 from
      funext fun w ↦ by rw [Real.exp_log (hg₀ w)]]
    refine ((hlog.contDiffAt.of_le (by exact_mod_cast hi)).norm_iteratedFDeriv_exp_sub_one_le
      (Real.log_nonpos (hg₀ z).le hg₁) hε₀ hε₁ fun j hj ↦ hD j (hj.trans hi)).trans ?_
    gcongr
  -- `s₁ s₂` has `k`-th derivative at most `2ᵏ A² ≤ 2ⁿ A²`.
  have hDs (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDeriv ℝ k (fun w ↦ s₁ w * s₂ w) z‖ ≤ 2 ^ n * A ^ 2 := by
    have h := (ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_le_of_bilinear_of_forall_le
      (hs₁.contDiffAt.of_le (by exact_mod_cast hk)) (hs₂.contDiffAt.of_le (by exact_mod_cast hk))
      (fun i hi ↦ hA₁ i (hi.trans hk)) fun i hi ↦ hA₂ i (hi.trans hk)
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.opNorm_mul, one_mul] at h
    refine h.trans ?_
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (sq_nonneg A)
  have hP : ContDiff ℝ n fun w ↦ g w - 1 := hg.sub contDiff_const
  have hS : ContDiff ℝ n fun w ↦ s₁ w * s₂ w := hs₁.mul hs₂
  have hQ₁ : ContDiff ℝ n fun w ↦ 1 - s₁ w := contDiff_const.sub hs₁
  have hQ₂ : ContDiff ℝ n fun w ↦ 1 - s₂ w := contDiff_const.sub hs₂
  -- The Leibniz rule for `(g - 1) s₁ s₂`.
  have h₁ := (ContinuousLinearMap.mul ℝ ℝ).norm_iteratedFDeriv_le_of_bilinear_of_forall_le
    hP.contDiffAt hS.contDiffAt hDg hDs
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.opNorm_mul, one_mul] at h₁
  -- The Leibniz rule for `(1 - s₁) (1 - s₂)`, whose terms are overlaps.
  have h₂ : ‖iteratedFDeriv ℝ n (fun w ↦ (1 - s₁ w) * (1 - s₂ w)) z‖ ≤ 2 ^ n * Ko * ε := by
    refine (norm_iteratedFDeriv_mul_le hQ₁ hQ₂ z le_rfl).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (Ko * ε) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (ho i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
            (Nat.cast_nonneg _)
      _ = _ := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
          push_cast
          ring
  rw [show (fun w ↦ (g w * (s₁ w * s₂ w) - s₁ w - s₂ w + 1) / 4) =
      fun w ↦ (4⁻¹ : ℝ) • ((g w - 1) * (s₁ w * s₂ w) + (1 - s₁ w) * (1 - s₂ w)) from
    funext fun w ↦ by rw [smul_eq_mul]; ring, iteratedFDeriv_fun_const_smul_apply,
    fun_iteratedFDeriv_add_apply (hP.mul hS).contDiffAt (hQ₁.mul hQ₂).contDiffAt, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  calc _ ≤ 4⁻¹ * (2 ^ n * (n ! * max 1 K ^ (n + 1) * ε) * (2 ^ n * A ^ 2) + 2 ^ n * Ko * ε) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
    _ = _ := by ring

/-- **The derivatives of the Laplacian of `log |h|²` at a point.** In the setting of the cluster
estimates, with derivatives of orders `1` to `n` of `|α_{yₖ}|²` bounded by `B`, suppose that at `y`
the derivatives of `log |h|²` of order at most `n` are at most `K ε`, with `0 ≤ ε ≤ 1`, and the
overlaps `‖Dⁱ (1 - |α_{y₁}|²)‖ ‖Dⁿ⁻ⁱ (1 - |α_{y₂}|²)‖` at most `Ko ε`. Then `‖Dⁿ (Δ log |h|²)‖` is
at most a constant times `ε` at `y`, through the scalar equation
`4 Δ log |h|² = (|h|² - 1) s₁ s₂ + (1 - s₁) (1 - s₂)`. -/
private theorem norm_iteratedFDeriv_laplacian_log_norm_sq_le {m₁ m₂ n : ℕ} {D₁ D₂ : Multiset ℂ}
    {h : ℂ → ℂ} (hx : ContDiff ℝ 2 x) (hy₁ : ContDiff ℝ ∞ y₁) (hy₂ : ContDiff ℝ ∞ y₂)
    (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hxlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hframe₁ : Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1))
    (hframe₂ : Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1))
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂)) {B : ℝ}
    (hB₁ : ∀ j, 1 ≤ j → j ≤ n → ∀ z,
      ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y₁ w‖ ^ 2) z‖ ≤ B)
    (hB₂ : ∀ j, 1 ≤ j → j ≤ n → ∀ z,
      ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y₂ w‖ ^ 2) z‖ ≤ B)
    (hh : ContDiff ℝ (n + 2) h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) {K Ko ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) {y : ℂ}
    (hlow : ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun w ↦ Real.log (‖h w‖ ^ 2)) y‖ ≤ K * ε)
    (ho : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun w ↦ 1 - ‖sectionValue y₁ w‖ ^ 2) y‖ *
      ‖iteratedFDeriv ℝ (n - i) (fun w ↦ 1 - ‖sectionValue y₂ w‖ ^ 2) y‖ ≤ Ko * ε) :
    ‖iteratedFDeriv ℝ n (Δ fun w ↦ Real.log (‖h w‖ ^ 2)) y‖ ≤
      4⁻¹ * (2 ^ n * (n ! * max 1 K ^ (n + 1)) * (2 ^ n * max B 1 ^ 2) + 2 ^ n * Ko) * ε := by
  have hy₁' : ContDiff ℝ 2 y₁ := hy₁.of_le (by simp)
  have hy₂' : ContDiff ℝ 2 y₂ := hy₂.of_le (by simp)
  have hh₂ : ContDiff ℝ 2 h := hh.of_le (by norm_cast; omega)
  rw [laplacian_log_norm_sq_eq_of_sectionValue_eq_mul hx hy₁' hy₂' hxsol hy₁sol hy₂sol hh₂
    hh₀ hα (dense_setOf_sectionValue_mul_ne_zero hD₁ hD₂)]
  exact norm_iteratedFDeriv_mul_mul_sub_sub_add_one_div_four_le
    ((hh.norm_sq ℝ).of_le (by norm_cast; omega)) (fun w ↦ pow_pos (norm_pos_iff.2 (hh₀ w)) 2)
    ((contDiff_sq_norm_sectionValue hy₁).of_le (by simp))
    ((contDiff_sq_norm_sectionValue hy₂).of_le (by simp))
    (sq_norm_le_one_of_sectionValue_eq_mul_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁
      hframe₂ hD₁ hD₂ hh₂ hh₀ hα y) hε₀ hε₁ hlow
    (fun j hj ↦ norm_iteratedFDeriv_sq_norm_sectionValue_le_max hy₁' hy₁sol
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₁) hB₁ y hj)
    (fun j hj ↦ norm_iteratedFDeriv_sq_norm_sectionValue_le_max hy₂' hy₂sol
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe₂) hB₂ y hj) ho

/-- The induction behind `exists_norm_iteratedFDeriv_log_norm_sq_le_mul_exp`: one pair of
constants for all orders at most `n`, with `δ₀ ≥ 0`. -/
private theorem exists_forall_le_norm_iteratedFDeriv_log_norm_sq_le_mul_exp (m₁ m₂ n : ℕ)
    {c : ℝ} (B : ℝ) (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, 0 ≤ δ₀ ∧ ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ)
      (h : ℂ → ℂ),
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
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ j ≤ n, ∀ z,
        ‖iteratedFDeriv ℝ j (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ ≤ K * Real.exp (-(c * δ)) := by
  induction n with
  | zero =>
    obtain ⟨K, δ₀, hK⟩ := exists_abs_log_norm_sq_le_mul_exp m₁ m₂ hc₀ hc
    refine ⟨K, max δ₀ 0, le_max_right _ _, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol
      hxlim hframe₁ hframe₂ hD₁ hD₂ _ _ hh hh₀ hα δ hδ₀δ hδ j hj z ↦ ?_⟩
    obtain rfl := Nat.le_zero.1 hj
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact hK x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
      (hh.of_le (by norm_num)) hh₀ hα δ (le_of_max_le_left hδ₀δ) hδ z
  | succ n ih =>
    obtain ⟨K, δ₀, hδ₀, hK⟩ := ih
    obtain ⟨Ko, hKo⟩ :=
      exists_forall_le_norm_iteratedFDeriv_one_sub_mul_le_mul_exp m₁ m₂ n B hc₀.le hc
    set KΔ := 4⁻¹ * (2 ^ n * (n ! * max 1 K ^ (n + 1)) * (2 ^ n * max B 1 ^ 2) + 2 ^ n * Ko)
    refine ⟨max K (8 * K + 340 * KΔ), δ₀, hδ₀, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol
      hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hh hh₀ hα δ hδ₀δ hδ j hj z ↦ ?_⟩
    set ε := Real.exp (-(c * δ))
    have hε₀ : 0 ≤ ε := (Real.exp_pos _).le
    have hε₁ : ε ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc₀.le (hδ₀.trans hδ₀δ)))
    have hB₁' (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) := hB₁ j hj (Nat.lt_succ_of_le hjn)
    have hB₂' (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) := hB₂ j hj (Nat.lt_succ_of_le hjn)
    -- The orders at most `n`, by the induction hypothesis.
    have hlow := hK x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
      (fun j hj hjn ↦ hB₁' j hj hjn.le) (fun j hj hjn ↦ hB₂' j hj hjn.le)
      (hh.of_le (by norm_cast; omega)) hh₀ hα δ hδ₀δ hδ
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact (hlow j (by omega) z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε₀)
    -- The order `n + 1`: the interior estimate for `Dⁿ log |h|²`, whose Laplacian is
    -- `Dⁿ (Δ log |h|²)`.
    have hg : ContDiff ℝ (n + 4) fun w ↦ ‖h w‖ ^ 2 := (hh.norm_sq ℝ).of_le (by norm_cast)
    have hLap (y : ℂ) :
        ‖iteratedFDeriv ℝ n (Δ fun w ↦ Real.log (‖h w‖ ^ 2)) y‖ ≤ KΔ * ε :=
      norm_iteratedFDeriv_laplacian_log_norm_sq_le hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁
        hframe₂ hD₁ hD₂ hB₁' hB₂' (hh.of_le (by norm_cast; omega)) hh₀ hα hε₀ hε₁
        (fun j hj ↦ hlow j hj y) fun i hi ↦
          hKo y₁ y₂ D₁ D₂ hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hD₁ hD₂ hB₁' hB₂' δ hδ i hi y
    calc ‖iteratedFDeriv ℝ (n + 1) (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖
        ≤ 8 * (K * ε) / 1 + 340 * (KΔ * ε) * 1 :=
          norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_laplacian_le
            (fun y _ ↦ (hg.log fun w ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hh₀ w))).contDiffAt)
            one_pos (fun y _ ↦ hlow n le_rfl y) (fun y _ ↦ hLap y)
      _ = (8 * K + 340 * KΔ) * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hε₀

/-- **Uniform pointwise bound on the derivatives of every order of the ratio.** For all degrees
`m₁` and `m₂`, every order `n`, every rate `0 < c < 1 / 2` and every bound `B` there are constants
`K` and `δ₀` with the following property. Let `y₁` and `y₂` be smooth plane vortices with the
degree-`m₁` and degree-`m₂` end framings and zero divisors `D₁` and `D₂`, whose squared moduli
`|α_{yₖ}|²` have derivatives of orders `1` to `n - 1` bounded by `B` everywhere, let `x` be a `C²`
vortex with `|α| → 1` at infinity, and let `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing
`Cⁿ⁺³` factor `h`. If every zero of `D₁` is at distance at least `δ ≥ δ₀` from every zero of `D₂`,
then at every point

`‖Dⁿ (log |h|²)‖ ≤ K exp (-(c δ))`.

The proof is an induction on `n` through the interior estimate for Poisson's equation
(`TauCeti.norm_iteratedFDeriv_succ_le_of_norm_iteratedFDeriv_laplacian_le`), applied to
`Dⁿ log |h|²`. Its Laplacian is `Dⁿ` of the right side of the scalar equation
`4 Δ log |h|² = (|h|² - 1) s₁ s₂ + (1 - s₁) (1 - s₂)`, with `sₖ = |α_{yₖ}|²`
(`TauCeti.Vortex.laplacian_log_norm_sq_eq_of_sectionValue_eq_mul`). By the Leibniz rule, the
derivatives of the first term are small through those of `|h|² - 1 = exp (log |h|²) - 1` of lower
order, and those of the second are sums of products of a derivative of `1 - s₁`, which decays away
from the zeros of `D₁`, and one of `1 - s₂`, which decays away from those of `D₂`
(`TauCeti.Vortex.exists_norm_iteratedFDeriv_one_sub_normSq_le_mul_exp_of_forall_le_norm_sub`).
The bound `B` is needed near the zeros, and is uniform over every family of cluster vortices sharing
it. The constants depend only on `m₁`, `m₂`, `n`, `c` and `B`. -/
theorem exists_norm_iteratedFDeriv_log_norm_sq_le_mul_exp (m₁ m₂ n : ℕ) {c : ℝ} (B : ℝ)
    (hc₀ : 0 < c) (hc : c < 1 / 2) :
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
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖iteratedFDeriv ℝ n (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨K, δ₀, -, hK⟩ :=
    exists_forall_le_norm_iteratedFDeriv_log_norm_sq_le_mul_exp m₁ m₂ n B hc₀ hc
  exact ⟨K, δ₀, fun x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
    hB₁ hB₂ hh hh₀ hα δ hδ₀δ hδ z ↦ hK x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim
      hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hh hh₀ hα δ hδ₀δ hδ n le_rfl z⟩

/-! ### The connection difference -/

/-- The connection difference of `u · x` and `mulField y₁ y₂` is the image of `D log |h|²` under a
fixed linear map of norm at most one, by
`TauCeti.Vortex.connectionDifferenceCLM_gaugeTransform_mulField_eq`. -/
private theorem exists_norm_le_one_and_connectionDifferenceCLM_eq {D₁ D₂ : Multiset ℂ}
    {h : ℂ → ℂ} {u : ℂ → Circle} (hx : ContDiff ℝ 1 x) (hy₁ : ContDiff ℝ 1 y₁)
    (hy₂ : ContDiff ℝ 1 y₂) (hxsol : ∀ z, equation x z = 0) (hy₁sol : ∀ z, equation y₁ z = 0)
    (hy₂sol : ∀ z, equation y₂ z = 0)
    (hD₁ : IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁))
    (hD₂ : IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂))
    (hh : ContDiff ℝ 2 h) (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) :
    ∃ T : (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ →L[ℝ] ℝ), ‖T‖ ≤ 1 ∧
      (fun w ↦ connectionDifferenceCLM (gaugeTransform u x w, mulField y₁ y₂ w)) =
        fun w ↦ T (fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) w) := by
  refine ⟨(2⁻¹ : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).smulRight imCLM -
    (ContinuousLinearMap.apply ℝ ℝ I).smulRight reCLM), ?_, funext fun w ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
    have h₁ : ‖ψ 1‖ ≤ ‖ψ‖ := by simpa using ψ.le_opNorm 1
    have hI : ‖ψ I‖ ≤ ‖ψ‖ := by simpa using ψ.le_opNorm I
    calc _ = ‖(2⁻¹ : ℝ) • (ψ 1 • imCLM - ψ I • reCLM)‖ := by simp
      _ ≤ 2⁻¹ * (‖ψ 1‖ * ‖imCLM‖ + ‖ψ I‖ * ‖reCLM‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        gcongr
        -- The triangle inequality, then `‖r • ψ‖ = ‖r‖ * ‖ψ‖` for both terms.
        exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, norm_smul])
      _ ≤ 1 * ‖ψ‖ := by
        rw [imCLM_norm, reCLM_norm]
        linarith
  · rw [connectionDifferenceCLM_gaugeTransform_mulField_eq hx hy₁ hy₂
      (fun w ↦ by simp [hxsol w]) (fun w ↦ by simp [hy₁sol w]) (fun w ↦ by simp [hy₂sol w]) hD₁
      hD₂ hh hh₀ hα hu w]
    simp

/-- **Uniform pointwise bound on the derivatives of every order of the connection difference.**
For all degrees `m₁` and `m₂`, every order `n`, every rate `0 < c < 1 / 2` and every bound `B`
there are constants `K` and `δ₀` with the following property. In the setting of
`exists_norm_iteratedFDeriv_log_norm_sq_le_mul_exp`, with derivatives of orders `1` to `n` of
`|α_{yₖ}|²` bounded by `B` and a `Cⁿ⁺⁴` factor `h`, let `u h = |h|`. Then the connection difference
`a - a'` of `u · x` and the product field `mulField y₁ y₂`
(`TauCeti.Vortex.connectionDifferenceCLM`) satisfies

`‖Dⁿ (a - a')‖ ≤ K exp (-(c δ))`

at every point. Since `a - a' = i ⋆d log |h|`
(`TauCeti.Vortex.connectionDifferenceCLM_gaugeTransform_mulField_eq`), this is the bound on
`Dⁿ⁺¹ log |h|²`. The constants depend only on `m₁`, `m₂`, `n`, `c` and `B`. -/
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
  obtain ⟨K, δ₀, hK⟩ := exists_norm_iteratedFDeriv_log_norm_sq_le_mul_exp m₁ m₂ (n + 1) B hc₀ hc
  refine ⟨K, δ₀, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁
    hD₂ hB₁ hB₂ hh hh₀ hα hu δ hδ₀δ hδ z ↦ ?_⟩
  obtain ⟨T, hT, hfun⟩ := exists_norm_le_one_and_connectionDifferenceCLM_eq
    (hx.of_le (by norm_num)) (hy₁.of_le (by simp)) (hy₂.of_le (by simp)) hxsol hy₁sol hy₂sol hD₁
    hD₂ (hh.of_le (by norm_cast; omega)) hh₀ hα hu
  have hf : ContDiff ℝ (n + 4) fun w ↦ Real.log (‖h w‖ ^ 2) :=
    (hh.norm_sq ℝ).log fun w ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hh₀ w))
  rw [hfun, show (fun w ↦ T (fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) w)) =
    T ∘ fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2)) from rfl]
  calc _ ≤ ‖T‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ (fun w ↦ Real.log (‖h w‖ ^ 2))) z‖ :=
        T.norm_iteratedFDeriv_comp_left (hf.fderiv_right (m := n) (by norm_cast; omega)).contDiffAt
          le_rfl
    _ ≤ 1 * ‖iteratedFDeriv ℝ (n + 1) (fun w ↦ Real.log (‖h w‖ ^ 2)) z‖ := by
        rw [norm_iteratedFDeriv_fderiv]
        gcongr
    _ ≤ K * Real.exp (-(c * δ)) := by
        rw [one_mul]
        exact hK x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
          (fun j hj hjn ↦ hB₁ j hj (by omega)) (fun j hj hjn ↦ hB₂ j hj (by omega))
          (hh.of_le (by norm_cast)) hh₀ hα δ hδ₀δ hδ z

/-! ### The section difference and the whole field -/

/-- The derivatives of order at most `n` of the section of a smooth plane vortex with an end
framing are at most `max B 1` when those of orders `1` to `n` are at most `B`, since `|α| ≤ 1`. -/
private theorem norm_iteratedFDeriv_sectionValue_le_max {m n : ℕ} (hy : ContDiff ℝ ∞ y)
    (hysol : ∀ z, equation y z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {B : ℝ} (hB : ∀ j, 1 ≤ j → j ≤ n → ∀ z, ‖iteratedFDeriv ℝ j (sectionValue y) z‖ ≤ B)
    (z : ℂ) {j : ℕ} (hj : j ≤ n) : ‖iteratedFDeriv ℝ j (sectionValue y) z‖ ≤ max B 1 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [norm_iteratedFDeriv_zero]
    exact (norm_sectionValue_le_one (hy.of_le (by simp)) hysol
      (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe) z).trans (le_max_right _ _)
  · exact (hB j (Nat.one_le_iff_ne_zero.2 hj0) hj z).trans (le_max_left _ _)

/-- Bounds `B` on the derivatives of orders `1` to `n` of the section of a smooth plane vortex with
an end framing bound the derivatives of order at most `n` of `|α|²` by `2ⁿ (max B 1)²`. -/
private theorem norm_iteratedFDeriv_sq_norm_sectionValue_le {m n : ℕ} (hy : ContDiff ℝ ∞ y)
    (hysol : ∀ z, equation y z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue y z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    {B : ℝ} (hB : ∀ j, 1 ≤ j → j ≤ n → ∀ z, ‖iteratedFDeriv ℝ j (sectionValue y) z‖ ≤ B)
    (z : ℂ) {j : ℕ} (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (fun w ↦ ‖sectionValue y w‖ ^ 2) z‖ ≤ 2 ^ n * max B 1 ^ 2 := by
  have hA (i : ℕ) (hi : i ≤ j) := norm_iteratedFDeriv_sectionValue_le_max hy hysol hframe hB z
    (hi.trans hj)
  -- The Leibniz bound for `|α|² = ⟪α, α⟫`, a bilinear form of norm at most one.
  have hα : ContDiffAt ℝ j (sectionValue y) z :=
    (contDiff_sectionValue_of_contDiff hy).contDiffAt.of_le (by simp)
  have h := (innerSL ℝ).norm_iteratedFDeriv_le_of_bilinear_of_forall_le hα hα hA hA
  rw [show (fun w ↦ ‖sectionValue y w‖ ^ 2) =
      fun w ↦ innerSL ℝ (sectionValue y w) (sectionValue y w) from
    funext fun w ↦ by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]]
  calc _ ≤ 1 * 2 ^ j * max B 1 * max B 1 := by
        refine h.trans ?_
        gcongr
        exact norm_innerSL_le ℝ
    _ ≤ 2 ^ n * max B 1 ^ 2 := by
        rw [one_mul, mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (sq_nonneg _)

/-- Bounds `B` on the derivatives of orders `1` to `n` of the sections of two smooth plane vortices
with end framings bound the derivatives of order at most `n` of their product by
`2ⁿ (max B 1)²`. -/
private theorem norm_iteratedFDeriv_sectionValue_mul_le {m₁ m₂ n : ℕ} (hy₁ : ContDiff ℝ ∞ y₁)
    (hy₂ : ContDiff ℝ ∞ y₂) (hy₁sol : ∀ z, equation y₁ z = 0) (hy₂sol : ∀ z, equation y₂ z = 0)
    (hframe₁ : Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1))
    (hframe₂ : Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1))
    {B : ℝ} (hB₁ : ∀ j, 1 ≤ j → j ≤ n → ∀ z, ‖iteratedFDeriv ℝ j (sectionValue y₁) z‖ ≤ B)
    (hB₂ : ∀ j, 1 ≤ j → j ≤ n → ∀ z, ‖iteratedFDeriv ℝ j (sectionValue y₂) z‖ ≤ B) (z : ℂ)
    {k : ℕ} (hk : k ≤ n) :
    ‖iteratedFDeriv ℝ k (fun w ↦ sectionValue y₁ w * sectionValue y₂ w) z‖ ≤
      2 ^ n * max B 1 ^ 2 := by
  have h := (ContinuousLinearMap.mul ℝ ℂ).norm_iteratedFDeriv_le_of_bilinear_of_forall_le
    ((contDiff_sectionValue_of_contDiff hy₁).contDiffAt.of_le (by simp))
    ((contDiff_sectionValue_of_contDiff hy₂).contDiffAt.of_le (by simp))
    (fun i hi ↦ norm_iteratedFDeriv_sectionValue_le_max hy₁ hy₁sol hframe₁ hB₁ z (hi.trans hk))
    fun i hi ↦ norm_iteratedFDeriv_sectionValue_le_max hy₂ hy₂sol hframe₂ hB₂ z (hi.trans hk)
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.opNorm_mul, one_mul] at h
  refine h.trans ?_
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (sq_nonneg _)

/-- In the unitary gauge `u h = |h|`, the section difference is
`α_{u · x} - α_{y₁} α_{y₂} = (exp (log |h|² / 2) - 1) α_{y₁} α_{y₂}`. -/
private theorem sectionValue_gaugeTransform_sub_mulField_eq {h : ℂ → ℂ} {u : ℂ → Circle}
    (hh₀ : ∀ z, h z ≠ 0)
    (hα : ∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z))
    (hu : ∀ z, (u z : ℂ) * h z = ‖h z‖) :
    sectionValue (gaugeTransform u x - mulField y₁ y₂) = fun w ↦
      (ofRealCLM ∘ fun w ↦ Real.exp (Real.log (‖h w‖ ^ 2) / 2) - 1) w *
        (sectionValue y₁ w * sectionValue y₂ w) := by
  funext w
  have hr : Real.exp (Real.log (‖h w‖ ^ 2) / 2) = ‖h w‖ := by
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero,
      Real.exp_log (norm_pos_iff.2 (hh₀ w))]
  rw [sectionValue_sub, sectionValue_gaugeTransform_eq_norm_mul_sectionValue_mulField hα hu w,
    sectionValue_mulField, Function.comp_apply, hr, ofRealCLM_apply, ofReal_sub, ofReal_one]
  ring

/-- **Uniform pointwise bound on the derivatives of every order of the section difference.** For
all degrees `m₁` and `m₂`, every order `n`, every rate `0 < c < 1 / 2` and every bound `B` there
are constants `K` and `δ₀` with the following property. Let `y₁` and `y₂` be smooth plane vortices
with the degree-`m₁` and degree-`m₂` end framings and zero divisors `D₁` and `D₂`, whose sections
have derivatives of orders `1` to `n` bounded by `B` everywhere, let `x` be a `C²` vortex with
`|α| → 1` at infinity, let `α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `Cⁿ⁺³` factor `h`, and
let `u h = |h|`. If every zero of `D₁` is at distance at least `δ ≥ δ₀` from every zero of `D₂`,
then at every point

`‖Dⁿ (α_{u · x} - α_{y₁} α_{y₂})‖ ≤ K exp (-(c δ))`.

The section difference is `(|h| - 1) α_{y₁} α_{y₂}`
(`TauCeti.Vortex.sectionValue_gaugeTransform_eq_norm_mul_sectionValue_mulField`), and
`|h| - 1 = exp (log |h|² / 2) - 1` has derivatives of order at most `n` that are `O(exp (-(c δ)))`,
by `exists_norm_iteratedFDeriv_log_norm_sq_le_mul_exp` and `log |h|² ≤ 0`; the Leibniz rule then
bounds the product. The bound `B` is on the derivatives of the cluster sections in the gauge in
which they are given, which are the derivatives that enter the difference. The constants depend
only on `m₁`, `m₂`, `n`, `c` and `B`. -/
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
  obtain ⟨K, δ₀, hδ₀, hK⟩ := exists_forall_le_norm_iteratedFDeriv_log_norm_sq_le_mul_exp m₁ m₂ n
    (2 ^ n * max B 1 ^ 2) hc₀ hc
  refine ⟨2 ^ n * (n ! * max 1 K ^ (n + 1)) * (2 ^ n * max B 1 ^ 2), δ₀, fun x y₁ y₂ D₁ D₂ h u hx
    hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hh hh₀ hα hu δ hδ₀δ hδ z ↦ ?_⟩
  set ε := Real.exp (-(c * δ))
  have hε₀ : 0 ≤ ε := (Real.exp_pos _).le
  have hε₁ : ε ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc₀.le (hδ₀.trans hδ₀δ)))
  have hlog := hK x y₁ y₂ D₁ D₂ h hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
    (fun _ _ hj w ↦ norm_iteratedFDeriv_sq_norm_sectionValue_le hy₁ hy₁sol hframe₁ hB₁ w hj.le)
    (fun _ _ hj w ↦ norm_iteratedFDeriv_sq_norm_sectionValue_le hy₂ hy₂sol hframe₂ hB₂ w hj.le)
    hh hh₀ hα δ hδ₀δ hδ
  -- The section difference is `(|h| - 1) α_{y₁} α_{y₂}`, with `|h| - 1 = exp (log |h|² / 2) - 1`.
  set ℓ : ℂ → ℝ := fun w ↦ Real.log (‖h w‖ ^ 2)
  have hℓ : ContDiff ℝ n ℓ :=
    ((hh.norm_sq ℝ).log fun w ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hh₀ w))).of_le
      (by norm_cast; omega)
  -- `|h| - 1` has derivatives of order at most `n` at most `n! Mⁿ⁺¹ ε`, as `log |h|² ≤ 0`.
  have hℓ₀ : ℓ z / 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (sq_nonneg _)
    (sq_norm_le_one_of_sectionValue_eq_mul_mul hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁
      hframe₂ hD₁ hD₂ (hh.of_le (by norm_cast; omega)) hh₀ hα z)) zero_le_two
  have hDℓ (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j (fun w ↦ ℓ w / 2) z‖ ≤ K * ε := by
    rw [show (fun w ↦ ℓ w / 2) = fun w ↦ (2⁻¹ : ℝ) • ℓ w from funext fun w ↦ by
      rw [smul_eq_mul]; ring, iteratedFDeriv_fun_const_smul_apply, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hlog j hj z)
  have hφ : ContDiff ℝ n (ofRealCLM ∘ fun w ↦ Real.exp (ℓ w / 2) - 1) :=
    ofRealCLM.contDiff.comp ((Real.contDiff_exp.comp (hℓ.div_const 2)).sub contDiff_const)
  have hDφ (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i (ofRealCLM ∘ fun w ↦ Real.exp (ℓ w / 2) - 1) z‖ ≤
        n ! * max 1 K ^ (n + 1) * ε := by
    refine (ofRealCLM.norm_iteratedFDeriv_comp_left
      ((Real.contDiff_exp.comp (hℓ.div_const 2)).sub contDiff_const).contDiffAt
        (by exact_mod_cast hi)).trans ?_
    rw [ofRealCLM_norm, one_mul]
    refine (((hℓ.div_const 2).contDiffAt.of_le
      (by exact_mod_cast hi)).norm_iteratedFDeriv_exp_sub_one_le hℓ₀ hε₀ hε₁
        fun j hj ↦ hDℓ j (hj.trans hi)).trans ?_
    gcongr
    exact le_max_left 1 K
  -- The Leibniz bound for the product of `|h| - 1` with `α_{y₁} α_{y₂}`.
  have h := (ContinuousLinearMap.mul ℝ ℂ).norm_iteratedFDeriv_le_of_bilinear_of_forall_le
    hφ.contDiffAt (((contDiff_sectionValue_of_contDiff hy₁).mul
      (contDiff_sectionValue_of_contDiff hy₂)).of_le (by simp)).contDiffAt hDφ
    fun _ hk ↦ norm_iteratedFDeriv_sectionValue_mul_le hy₁ hy₂ hy₁sol hy₂sol hframe₁ hframe₂ hB₁
      hB₂ z hk
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.opNorm_mul, one_mul] at h
  rw [sectionValue_gaugeTransform_sub_mulField_eq hh₀ hα hu]
  exact h.trans_eq (by ring)

/-- **Uniform pointwise bound on the derivative of the field difference.** For all degrees `m₁`
and `m₂`, every rate `0 < c < 1 / 2` and every bound `B` there are constants `K` and `δ₀` with the
following property. Let `y₁` and `y₂` be smooth plane vortices with the degree-`m₁` and
degree-`m₂` end framings and zero divisors `D₁` and `D₂`, with `|D α_{y₁}| ≤ B` and
`|D α_{y₂}| ≤ B` everywhere, let `x` be a `C²` vortex with `|α| → 1` at infinity, let
`α_x = h α_{y₁} α_{y₂}` for a nowhere-vanishing `C⁵` factor `h`, and let `u h = |h|`. If every
zero of `D₁` is at distance at least `δ ≥ δ₀` from every zero of `D₂`, the whole fields,
connections and sections together, satisfy

`‖D (u · x - mulField y₁ y₂)‖ ≤ K exp (-(c δ))`

at every point. The connection rows are bounded by
`exists_norm_iteratedFDeriv_connectionDifferenceCLM_gaugeTransform_mulField_le_mul_exp` at order
one, whose bound on `|∇ |α_{yₖ}|²|` follows from `|D α_{yₖ}| ≤ B` and `|α_{yₖ}| ≤ 1`, and the
section rows by `exists_norm_iteratedFDeriv_sectionValue_gaugeTransform_sub_mulField_le_mul_exp`
at order one. With `exists_norm_gaugeTransform_sub_mulField_le_mul_exp`, the split vortex in the
unitary gauge of its clusters is exponentially close in the separation to the product field in
`C¹`. The constants depend only on `m₁`, `m₂`, `c` and `B`. -/
theorem exists_norm_fderiv_gaugeTransform_sub_mulField_le_mul_exp (m₁ m₂ : ℕ) {c : ℝ} (B : ℝ)
    (hc₀ : 0 < c) (hc : c < 1 / 2) :
    ∃ K δ₀, ∀ (x y₁ y₂ : ℂ → EuclideanSpace ℝ (Fin 4)) (D₁ D₂ : Multiset ℂ) (h : ℂ → ℂ)
      (u : ℂ → Circle),
      ContDiff ℝ 2 x → ContDiff ℝ ∞ y₁ → ContDiff ℝ ∞ y₂ → (∀ z, equation x z = 0) →
      (∀ z, equation y₁ z = 0) → (∀ z, equation y₂ z = 0) →
      Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₁ z * ((z / (‖z‖ : ℂ)) ^ m₁)⁻¹) (cocompact ℂ) (𝓝 1) →
      Tendsto (fun z ↦ sectionValue y₂ z * ((z / (‖z‖ : ℂ)) ^ m₂)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue y₁) (Multiset.count · D₁) →
      IsZeroMultiplicity (sectionValue y₂) (Multiset.count · D₂) →
      (∀ z, ‖fderiv ℝ (sectionValue y₁) z‖ ≤ B) → (∀ z, ‖fderiv ℝ (sectionValue y₂) z‖ ≤ B) →
      ContDiff ℝ 5 h → (∀ z, h z ≠ 0) →
      (∀ z, sectionValue x z = h z * (sectionValue y₁ z * sectionValue y₂ z)) →
      (∀ z, (u z : ℂ) * h z = ‖h z‖) →
      ∀ δ, δ₀ ≤ δ → (∀ a ∈ D₁, ∀ a' ∈ D₂, δ ≤ ‖a - a'‖) → ∀ z,
        ‖fderiv ℝ (gaugeTransform u x - mulField y₁ y₂) z‖ ≤ K * Real.exp (-(c * δ)) := by
  obtain ⟨KS, δS, hKS⟩ :=
    exists_norm_iteratedFDeriv_sectionValue_gaugeTransform_sub_mulField_le_mul_exp m₁ m₂ 1 B hc₀
      hc
  obtain ⟨KC, δC, hKC⟩ :=
    exists_norm_iteratedFDeriv_connectionDifferenceCLM_gaugeTransform_mulField_le_mul_exp m₁ m₂ 1
      (2 ^ 1 * max B 1 ^ 2) hc₀ hc
  refine ⟨2 * KC + KS / 2, max δS δC, fun x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim
    hframe₁ hframe₂ hD₁ hD₂ hB₁ hB₂ hh hh₀ hα hu δ hδ₀δ hδ z ↦ ?_⟩
  -- The bounds of order one on the cluster sections.
  have hB {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hB : ∀ z, ‖fderiv ℝ (sectionValue y) z‖ ≤ B) :
      ∀ j, 1 ≤ j → j ≤ 1 → ∀ z, ‖iteratedFDeriv ℝ j (sectionValue y) z‖ ≤ B := by
    intro j hj hj' z
    obtain rfl : j = 1 := by omega
    rw [norm_iteratedFDeriv_one]
    exact hB z
  have hC := hKC x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
    (fun _ _ hj w ↦ norm_iteratedFDeriv_sq_norm_sectionValue_le hy₁ hy₁sol hframe₁ (hB hB₁) w hj)
    (fun _ _ hj w ↦ norm_iteratedFDeriv_sq_norm_sectionValue_le hy₂ hy₂sol hframe₂ (hB hB₂) w hj)
    hh hh₀ hα hu δ
    (le_of_max_le_right hδ₀δ) hδ z
  have hS := hKS x y₁ y₂ D₁ D₂ h u hx hy₁ hy₂ hxsol hy₁sol hy₂sol hxlim hframe₁ hframe₂ hD₁ hD₂
    (hB hB₁) (hB hB₂) (hh.of_le (by norm_num)) hh₀ hα hu δ (le_of_max_le_left hδ₀δ) hδ z
  rw [norm_iteratedFDeriv_one] at hC hS
  -- The connection rows of the difference are the values of the connection difference on `1`
  -- and `I`.
  set G := fun w ↦ connectionDifferenceCLM (gaugeTransform u x w, mulField y₁ y₂ w)
  have huc : ContDiff ℝ 2 fun w ↦ (u w : ℂ) :=
    Circle.contDiff_coe_of_mul_eq_norm (hh.of_le (by norm_num)) hh₀ hu
  have hx' : ContDiff ℝ 1 (gaugeTransform u x) :=
    contDiff_gaugeTransform (n := 1) huc (hx.of_le (by norm_num))
  have hm : ContDiff ℝ 1 (mulField y₁ y₂) :=
    contDiff_mulField (hy₁.of_le (by simp)) (hy₂.of_le (by simp))
  have hG : DifferentiableAt ℝ G z :=
    connectionDifferenceCLM.differentiableAt.comp z
      ((hx'.differentiable one_ne_zero z).prodMk (hm.differentiable one_ne_zero z))
  have h0 : (fun w ↦ (gaugeTransform u x - mulField y₁ y₂) w 0) = fun w ↦ G w 1 := by
    funext w
    simp [G]
  have h1 : (fun w ↦ (gaugeTransform u x - mulField y₁ y₂) w 1) = fun w ↦ G w I := by
    funext w
    simp [G]
  refine (norm_fderiv_le_add_norm_fderiv_sectionValue _ z).trans ?_
  rw [h0, h1]
  have hG1 := norm_fderiv_clm_apply_const_le hG 1
  have hGI := norm_fderiv_clm_apply_const_le hG I
  rw [norm_one, mul_one] at hG1
  rw [norm_I, mul_one] at hGI
  linarith

end TauCeti.Vortex
