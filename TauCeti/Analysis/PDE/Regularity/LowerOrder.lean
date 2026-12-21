/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Algebra.Order.Ring.MaxOneMul
import TauCeti.Analysis.PDE.EnergyForm.SmallDrift
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Hölder continuity of weak solutions with lower-order terms (De Giorgi)

Let `a` be measurable and uniformly elliptic on an open set `Ω ⊆ ℝⁿ`, with constants
`0 < λ ≤ Λ`, let `b` be a measurable drift with `‖b‖ ≤ β` and let `c` be a measurable mass
coefficient with `|c| ≤ γ` on `Ω`. This file extends De Giorgi's theorem
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative` to weak solutions `u ∈ H¹(Ω)` of the
full divergence-form equation

`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0` in `Ω`,

that is `a(u, v) = 0` for every `v ∈ H¹₀(Ω)`, where `a(·, ·)` is the energy form with drift `b`
and mass `c`. The drift is not invariant under dilations, so the constants depend on a bound `σ`
for `βR/λ`. The mass term enters the Hölder constant only through the dimensionless quantity
`γR²/λ`, and the Hölder exponent does not depend on `γ`: it depends only on `λ`, `Λ`, `σ`, the
dimension and the normalization of the Haar measure.

* For a solution with `|u| ≤ M` on the balls `B(x, R)`, `x ∈ K`, and `c` of either sign, the
  precise representative of `u` is `α`-Hölder on `K` with constant
  `C R^(-α) (R^(-n/2) ‖u‖_{L²(Ω)} + γ R² M / λ)`
  (`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_ae_abs_le`).
* For `c ≥ 0`, De Giorgi's local boundedness supplies `M`, and the constant becomes
  `C R^(-α) (1 + γR²/λ) R^(-n/2) ‖u‖_{L²(Ω)}`
  (`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_lowerOrder`).

Without a drift, `b = 0` and `σ = 0`; without a mass term, `c = 0` and `γ = 0`, which is
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_drift`.

The same holds with a right-hand side `f + ∂ᵢFⁱ`, `f ∈ Lʳ(Ω)` with `r ≥ 1`, `r > n/2`, and
`F ∈ L^q(Ω; ℝⁿ)` with `q > 2`, `q > n`, as in Gilbarg–Trudinger, Theorem 8.24: for weak solutions of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`, each datum enters the Hölder constant with its Morrey
gain, `R^(2 - n/r) ‖f‖_{Lʳ(Ω)} / λ` and `R^(1 - n/q) ‖F‖_{L^q(Ω)} / λ`, for bounded solutions and
`c` of either sign (in the namespace `TauCeti.PDE`,
`exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_ae_abs_le`) and,
through local boundedness with data
(`TauCeti.PDE.exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence`), for `c ≥ 0`
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence`). In
both, the Hölder exponent may be any `α < α₀` with `α ≤ 2 - n/r` and `α ≤ 1 - n/q`, where De
Giorgi's exponent `α₀` depends only on `λ`, `Λ`, the dimension and the normalization of the Haar
measure, and not on `σ`, `r` or `q`. The results for `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0` above are the
case `f = 0`, `F = 0`. Local boundedness and the Hölder estimate for `c` of either sign, and the
continuity of weak solutions that follows, are in
`TauCeti.Analysis.PDE.Regularity.LowerOrder.SignChangingMass`.

## The argument

The mass term is moved to the right-hand side: on a ball `B = B(x, ρ)` on which `|u| ≤ M`, `u` is
a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu = (f - c u) + ∂ᵢFⁱ`, and `‖c u‖_{Lʳ(B)} ≤ γ M |B|^(1/r)`.
If `2βρ ≤ λ`, the energy form of the drift operator is coercive on `H¹₀(B)`, and solving the
Dirichlet problem on `B` with the datum `f - c u`
(`TauCeti.PDE.exists_forall_energyFormH1_eq_setIntegral_ae_abs_le_lowerOrder`) and with the datum
`∂ᵢFⁱ` (`TauCeti.PDE.exists_forall_energyFormH1_eq_ae_abs_le_divergence_lowerOrder`) leaves a
solution of `-∂ᵢ(aⁱʲ ∂ⱼh) + bⁱ ∂ᵢh = 0` within
`K (ρ^(2 - n/r) ‖f‖_{Lʳ(B)} + ρ² γ M + ρ^(1 - n/q) ‖F‖_{L^q(B)}) / λ` of `u`. The smallness
`2βρ ≤ λ` holds on the balls of radius at most `R / (2σ + 1)`. On those balls the Hölder theorem
near solutions of the homogeneous equation
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_forall_ae_abs_sub_le_drift`) applies
with the smallest Morrey gain `min (2 - n/r) (1 - n/q)`, and passing from the radius
`R / (2σ + 1)` back to `R` costs a factor depending only on `σ` and the dimension. The sign
condition `c ≥ 0` is used only through local boundedness, which bounds `|u|` on the balls of half
that radius. Local boundedness on `B(x₀, R/2)` holds for every drift: with `N = 2 max σ 0 + 1`,
the drift is small on the balls of radius `R / (2N)` centred in `B(x₀, R/2)`, and the bound holds
on the balls of radius `R / (4N)` centred in `B(x₀, R/2)`, countably many of which cover it.

## Main declarations

* `TauCeti.PDE.exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence`: on a
  ball with `2βρ ≤ λ`, a bounded weak solution with datum `f + ∂ᵢFⁱ` and `c` of either sign lies
  within `K (ρ^(2 - n/r) ‖f‖_{Lʳ} + ρ² γ M + ρ^(1 - n/q) ‖F‖_{L^q}) / λ` of a solution of the
  homogeneous equation without mass term. For `c ≥ 0`,
  `TauCeti.PDE.exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg`
  keeps the mass term in the homogeneous equation.
* `TauCeti.PDE.exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence`: local
  boundedness with lower-order terms and data (Gilbarg–Trudinger, Theorem 8.17), for `c ≥ 0` and
  `βR ≤ σλ`.
* `exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_ae_abs_le` and
  `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence`:
  **De Giorgi's theorem with lower-order terms and a right-hand side** (Gilbarg–Trudinger,
  Theorem 8.24), for bounded solutions and `c` of either sign, and for `c ≥ 0`.
* `TauCeti.PDE.exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder`: on a ball on which
  `|u| ≤ M` and `2βρ ≤ λ`, a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0` lies within
  `K ρ² γ M / λ` of a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼh) + bⁱ ∂ᵢh = 0`.
* `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_ae_abs_le`: Hölder
  continuity of bounded weak solutions of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0`, for `c` of either
  sign.
* `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_lowerOrder`: **De Giorgi's theorem with
  lower-order terms**, for `c ≥ 0`.
* `TauCeti.PDE.exists_ae_abs_value_le_mul_add_of_memLp_add_divergence` and
  `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_memLp_add_divergence`: local
  boundedness and De Giorgi's theorem for `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ`, the case `b = 0`, `c = 0`.
* `TauCeti.PDE.mul_rpow_mul_sqrt_add_div_le_mul` and
  `TauCeti.PDE.mul_div_rpow_mul_add_le_mul_one_add`: the rescalings shared by these proofs, from a
  local bound at the radius `R / κ` on a smaller set to one at the radius `R`, and for the constant
  of the Hölder estimate at the radius `R / (2N)`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.17, 8.22 and 8.24.
* Q. Han, F. Lin, *Elliptic Partial Differential Equations*, Chapter 4.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {lam Lam : ℝ}

/-! ### Arithmetic of the rescalings -/

/-- `(R / N)^(-n/2) = N^(n/2) R^(-n/2)`. -/
private theorem div_rpow_neg_div_two {R N n : ℝ} (hR : 0 ≤ R) (hN : 0 < N) :
    (R / N) ^ (-n / 2) = N ^ (n / 2) * R ^ (-n / 2) := by
  rw [Real.div_rpow_eq_rpow_neg_mul_rpow hR hN, neg_div, neg_neg]

/-- The factor `N = 2 max σ 0 + 1` by which the radius shrinks is at least `1`. -/
private theorem one_le_two_mul_max_add_one (σ : ℝ) : 1 ≤ 2 * max σ 0 + 1 := by
  have := le_max_right σ 0
  linarith

/-- If `βR ≤ σλ`, the drift is small on the balls of radius `R / N`, `N = 2 max σ 0 + 1`:
`2β (R / N) ≤ λ`. -/
private theorem two_mul_mul_div_two_mul_max_add_one_le {σ beta R lam : ℝ} (hlam : 0 < lam)
    (hβR : beta * R ≤ σ * lam) : 2 * beta * (R / (2 * max σ 0 + 1)) ≤ lam := by
  rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le (one_le_two_mul_max_add_one σ))]
  have := hβR.trans (mul_le_mul_of_nonneg_right (le_max_left σ 0) hlam.le)
  linarith

/-- The exponents `r = q = n + 3` satisfy `r > 1`, `r > n/2`, `q > 2` and `q > n`, the
hypotheses of the results with a right-hand side. -/
private theorem one_lt_add_three_and_lt_two_mul_add_three (n : ℕ) :
    (1 : ℝ≥0) < n + 3 ∧ (n : ℝ) < 2 * ((n + 3 : ℝ≥0) : ℝ) ∧ (2 : ℝ) < ((n + 3 : ℝ≥0) : ℝ) ∧
      (n : ℝ) < ((n + 3 : ℝ≥0) : ℝ) := by
  have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]
    push_cast
    linarith
  all_goals push_cast; linarith

/-! ### Lower-order terms and a right-hand side `f + ∂ᵢFⁱ` -/

omit [DecidableEq ι] in
/-- On a ball `B ⊆ Ω`, a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ` with bounded
`c` is a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu = (f - c u) + ∂ᵢFⁱ` on `B`, when `f` and `c u`
lie in `Lʳ(B)` with `r ≥ 1` and `n (2 - r) < 2 r`, so that both pair with `H¹₀(B)`. -/
private theorem energyFormH1_restrictL_zero_mass_eq_setIntegral_sub_setIntegral_inner
    [Nonempty ι] {Omega U : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c f : EuclideanSpace ℝ ι → ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2} {r : ℝ≥0}
    (hU : U ≤ Omega) (hUfin : mu U ≠ ∞)
    (hab : MemLp (fun x => energyIntegrand (a x) (b x) 0) ⊤ (mu.restrict U))
    (hc : MemLp c ⊤ (mu.restrict U)) (hr : 1 ≤ r)
    (hrn : (Fintype.card ι : ℝ) * (2 - r) < 2 * r) (hf : MemLp f r (mu.restrict U))
    (hcu : MemLp (fun x => c x * W1p.value u x) r (mu.restrict U))
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
        ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu)
    (v : W1p0 mu U 2) :
    energyFormH1 a b 0 (W1p.restrictL hU u) (v : W1p mu U 2) =
      ∫ x in U, (f x - c x * W1p.value u x) * W1p.value (v : W1p mu U 2) x ∂mu -
        ∫ x in U, ⟪F x, W1p.gradient (v : W1p mu U 2) x⟫ ∂mu := by
  have h₁ := energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_inner hU hu v
  rw [energyFormH1_eq_energyFormH1_zero_add_setIntegral hab hc] at h₁
  have hmass : ∫ x in U, c x * W1p.value (W1p.restrictL hU u) x * W1p.value (v : W1p mu U 2) x ∂mu =
      ∫ x in U, c x * W1p.value u x * W1p.value (v : W1p mu U 2) x ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_restrictL_ae hU u] with x hx
    rw [hx]
  have hrn' : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) * (2 - r) < 2 * r := by
    rwa [finrank_euclideanSpace]
  simp only [sub_mul]
  rw [integral_sub (W1p0.integrable_mul_value_of_memLp hUfin hr hrn' hf v)
    (W1p0.integrable_mul_value_of_memLp hUfin hr hrn' hcu v)]
  linarith

omit [DecidableEq ι] in
/-- The datum `f - c g` on the ball `B = B(x₀, ρ)` when `‖c‖ ≤ γ` on `B` and `|g| ≤ M` almost
everywhere there: `c g ∈ Lʳ(B)`, and
`ρ^(2 - n/r) ‖f - c g‖_{Lʳ(B)} ≤ ρ^(2 - n/r) ‖f‖_{Lʳ(B)} + |B(0, 1)|^(1/r) ρ² γ M`. -/
private theorem memLp_mul_and_rpow_mul_toReal_eLpNorm_sub_le
    {c f g : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι} {ρ gamma M : ℝ} {r : ℝ≥0}
    (hρ : 0 < ρ) (hr : 1 ≤ r) (hf : MemLp f r (mu.restrict (ball x₀ ρ)))
    (hc : AEStronglyMeasurable c (mu.restrict (ball x₀ ρ)))
    (hg : AEStronglyMeasurable g (mu.restrict (ball x₀ ρ)))
    (hc_bound : ∀ x ∈ ball x₀ ρ, ‖c x‖ ≤ gamma)
    (hM : ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |g x| ≤ M) :
    MemLp (fun x => c x * g x) r (mu.restrict (ball x₀ ρ)) ∧
      ρ ^ (2 - (Fintype.card ι : ℝ) / r) *
          (eLpNorm (f - fun x => c x * g x) r (mu.restrict (ball x₀ ρ))).toReal ≤
        ρ ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal +
          mu.real (ball (0 : EuclideanSpace ℝ ι) 1) ^ (1 / (r : ℝ)) * (ρ ^ 2 * (gamma * M)) := by
  have : IsFiniteMeasure (mu.restrict (ball x₀ ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hgamma : 0 ≤ gamma := (norm_nonneg _).trans (hc_bound x₀ (mem_ball_self hρ))
  have hbound : ∀ᵐ x ∂mu.restrict (ball x₀ ρ), ‖c x * g x‖ ≤ gamma * M := by
    filter_upwards [hM, ae_restrict_mem measurableSet_ball] with x hx hxB
    rw [norm_mul, Real.norm_eq_abs (g x)]
    exact mul_le_mul (hc_bound x hxB) hx (abs_nonneg _) hgamma
  refine ⟨MemLp.of_bound (hc.mul hg) _ hbound, ?_⟩
  have hmass := Measure.rpow_sub_mul_toReal_eLpNorm_ball_le_of_ae_norm_le mu (p := r) 2 hρ
    (hc.mul hg) hbound
  rw [finrank_euclideanSpace, ENNReal.ofReal_coe_nnreal, Real.rpow_two] at hmass
  have hdatum : (eLpNorm (f - fun x => c x * g x) r (mu.restrict (ball x₀ ρ))).toReal ≤
      (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal +
        (eLpNorm (fun x => c x * g x) r (mu.restrict (ball x₀ ρ))).toReal :=
    lpNorm_sub_le hf (by exact_mod_cast hr)
  calc ρ ^ (2 - (Fintype.card ι : ℝ) / r) *
        (eLpNorm (f - fun x => c x * g x) r (mu.restrict (ball x₀ ρ))).toReal
      ≤ ρ ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal +
          ρ ^ (2 - (Fintype.card ι : ℝ) / r) *
            (eLpNorm (fun x => c x * g x) r (mu.restrict (ball x₀ ρ))).toReal := by
        rw [← mul_add]
        gcongr
    _ ≤ _ := add_le_add le_rfl hmass

/-- For `x ≤ X + ω y` and nonnegative `X, y, z, K`: `K (x + z) / λ ≤ K max 1 ω (X + y + z) / λ`. -/
private theorem mul_add_div_le_mul_max_mul_add {K ω lam x X y z : ℝ} (hK : 0 ≤ K)
    (hlam : 0 ≤ lam) (hX : 0 ≤ X) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x ≤ X + ω * y) :
    K * (x + z) / lam ≤ K * max 1 ω * (X + y + z) / lam := by
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left 1 ω) (add_nonneg hX hz)
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right 1 ω) hy
  rw [mul_assoc]
  gcongr
  linarith

/-- **Splitting off a right-hand side `f + ∂ᵢFⁱ` and the mass term on a ball.** Let `n ≥ 1` be
the dimension, let `r ≥ 1` with `r > n/2`, and let `q > 2` with `q > n`. There is `K > 0`,
depending only on `n`, `r`, `q` and the normalization of `mu`, such that the following holds. Let
`a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, let `b` and `c` be measurable
with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, `c` of either sign, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ` with `f ∈ Lʳ(B(x₀, ρ))` and `F ∈ L^q(B(x₀, ρ); ℝⁿ)`. If
`B(x₀, ρ) ⊆ Ω`, `2βρ ≤ λ` and `|u| ≤ M` almost everywhere on `B = B(x₀, ρ)`, then there is a weak
solution `h ∈ H¹(B)` of `-∂ᵢ(aⁱʲ ∂ⱼh) + bⁱ ∂ᵢh = 0` with

`|u - h| ≤ K (ρ^(2 - n/r) ‖f‖_{Lʳ(B)} + ρ² γ M + ρ^(1 - n/q) ‖F‖_{L^q(B)}) / λ`

almost everywhere on `B`. The mass term moves to the right-hand side as the datum `f - c u`, and
`TauCeti.PDE.exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg`
splits it off; `‖c u‖_{Lʳ(B)} ≤ γ M |B|^(1/r)` gives the term `ρ² γ M`. For `f = 0` and `F = 0`
this is `TauCeti.PDE.exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder`. -/
theorem exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {lam Lam beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {ρ M : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      MemLp f r (mu.restrict (ball x₀ ρ)) → MemLp F q (mu.restrict (ball x₀ ρ)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < ρ → ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → 2 * beta * ρ ≤ lam →
      (∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x| ≤ M) →
      ∃ h : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          energyFormH1 a b 0 h (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0) ∧
        ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x - W1p.value h x| ≤
          K * (ρ ^ (2 - (Fintype.card ι : ℝ) / r) *
              (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal + ρ ^ 2 * (gamma * M) +
            ρ ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal) / lam := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨K, hK, hsplit⟩ :=
    exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg
      (mu := mu) hr hrn hq hqn
  refine ⟨K * max 1 (mu.real (ball (0 : EuclideanSpace ℝ ι) 1) ^ (1 / (r : ℝ))), by positivity,
    ?_⟩
  intro Omega a b c lam Lam beta gamma f F u x₀ ρ M h ha hb hc hb_bound hc_bound hf hF hu hρ hball
    hsmall hM
  set B : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ ρ, isOpen_ball⟩
  have hB : B ≤ Omega := hball
  have hres : mu.restrict (ball x₀ ρ) ≤ mu.restrict Omega := Measure.restrict_mono hball le_rfl
  have hgamma : 0 ≤ gamma := (norm_nonneg _).trans (hc_bound x₀ (hball (mem_ball_self hρ)))
  have hM0 : 0 ≤ M := nonneg_of_ae_restrict_abs_le (measure_ball_pos mu x₀ hρ).ne' hM
  -- The mass term `c u` is a datum in `Lʳ(B)`.
  obtain ⟨hcuLp, hdatum⟩ := memLp_mul_and_rpow_mul_toReal_eLpNorm_sub_le hρ
    (by exact_mod_cast hr) hf (hc.mono_measure hres)
    ((Lp.aestronglyMeasurable (W1p.value u)).mono_measure hres)
    (fun y hy => hc_bound y (hball hy)) hM
  have hBell := h.mono_set hball
  have hcoeffB := memLp_energyIntegrand_of_bounds (Omega := B) (c := 0) (gamma := 0)
    hBell.upper_nonneg (ha.mono_measure hres) (hb.mono_measure hres) aestronglyMeasurable_const
    (fun _x hx eta xi => hBell.upper_bound hx eta xi) (fun y hy => hb_bound y (hball hy))
    (fun _ _ => by simp)
  have hcB : MemLp c ⊤ (mu.restrict B) := memLp_top_of_bound (hc.mono_measure hres) gamma
    ((ae_restrict_mem measurableSet_ball).mono fun y hy => hc_bound y (hball hy))
  obtain ⟨g, hg, hug⟩ := hsplit (Omega := B) (c := 0) (gamma := 0) (u := W1p.restrictL hB u)
    (x₀ := x₀) hBell (ha.mono_measure hres) (hb.mono_measure hres) aestronglyMeasurable_const
    (fun y hy => hb_bound y (hball hy)) (fun _ _ => by simp) (fun _ _ => le_rfl) (hf.sub hcuLp) hF
    (energyFormH1_restrictL_zero_mass_eq_setIntegral_sub_setIntegral_inner hB
      measure_ball_lt_top.ne hcoeffB hcB hr
      (mul_two_sub_lt_two_mul_of_lt_two_mul (Nat.cast_nonneg _) hr1 hrn) hf hcuLp hu)
    subset_rfl hsmall
  refine ⟨g, hg, ?_⟩
  filter_upwards [hug, W1p.value_restrictL_ae hB u] with y hy hyr
  rw [hyr] at hy
  exact hy.trans (mul_add_div_le_mul_max_mul_add hK.le h.pos.le (by positivity)
    (by positivity) (by positivity) hdatum)

/-- Local boundedness with lower-order terms and a right-hand side `f + ∂ᵢFⁱ` on a ball with a
small drift, `2βR ≤ λ`: almost everywhere on `B(x₀, R/2)`,

`|u| ≤ D (R^(-n/2) ‖u‖_{L²(B(x₀, R))} + (R^(2 - n/r) ‖f‖_{Lʳ(B(x₀, R))} +
  R^(1 - n/q) ‖F‖_{L^q(B(x₀, R))}) / λ)`.

The right-hand side is split off by
`TauCeti.PDE.exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg`,
and the homogeneous part is bounded by De Giorgi's theorem with lower-order terms. -/
private theorem exists_ae_abs_value_le_mul_add_lowerOrder_add_divergence_of_two_mul_mul_le
    [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict (ball x₀ R)) → MemLp F q (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → 2 * beta * R ≤ lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤
        D * (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam) := by
  obtain ⟨K, -, hsplit⟩ :=
    exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg
      (mu := mu) hr hrn hq hqn
  obtain ⟨D, hD, hbound⟩ :=
    exists_ae_abs_value_le_mul_add_of_ae_abs_sub_le_lowerOrder (mu := mu) (lam := lam)
      (Lam := Lam) (1 / 2)
  refine ⟨D * max 1 K, by positivity, ?_⟩
  intro Omega a b c beta gamma f F u x₀ R h ha hb hc hb_bound hc_bound hc_nonneg hf hF hu hR hball
    hsmall
  have hlam := h.pos
  obtain ⟨g, hg, hug⟩ :=
    hsplit h ha hb hc hb_bound hc_bound hc_nonneg hf hF hu hball hsmall
  set Q := R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu)
  set P := (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
    R ^ (1 - (Fintype.card ι : ℝ) / q) * (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam
  have hmax := add_mul_le_max_one_mul_add (c := K) (by positivity : 0 ≤ Q)
    (by positivity : 0 ≤ P)
  filter_upwards [hbound h ha hb hc hb_bound hc_bound hc_nonneg hg hug hR hball
    (by linarith)] with x hx
  calc |W1p.value u x| ≤ D * (Q + K * P) := hx.trans_eq (by simp only [P, Q]; ring)
    _ ≤ D * (max 1 K * (Q + P)) := by gcongr
    _ = _ := by ring

/-- On `0 < ρ ≤ R`, each power `ρ^δᵢ` with `δᵢ ≥ γ₀` is at most `R^(δᵢ - γ₀) ρ^γ₀`, so for
nonnegative `A₁, A₂, A₃` and `K`

`K (ρ^δ₁ A₁ + ρ^δ₂ A₂ + ρ^δ₃ A₃) / λ`
`  ≤ ρ^γ₀ K (R^(δ₁ - γ₀) A₁ + R^(δ₂ - γ₀) A₂ + R^(δ₃ - γ₀) A₃) / λ`. -/
private theorem mul_add_add_div_le_rpow_mul {K lam ρ R γ₀ δ₁ δ₂ δ₃ A₁ A₂ A₃ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ ≤ R) (hK : 0 ≤ K) (hlam : 0 ≤ lam) (h₁ : γ₀ ≤ δ₁) (h₂ : γ₀ ≤ δ₂) (h₃ : γ₀ ≤ δ₃)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃) :
    K * (ρ ^ δ₁ * A₁ + ρ ^ δ₂ * A₂ + ρ ^ δ₃ * A₃) / lam ≤
      ρ ^ γ₀ * (K * (R ^ (δ₁ - γ₀) * A₁ + R ^ (δ₂ - γ₀) * A₂ + R ^ (δ₃ - γ₀) * A₃) / lam) := by
  have hpow : ∀ δ, γ₀ ≤ δ → ρ ^ δ ≤ R ^ (δ - γ₀) * ρ ^ γ₀ := fun δ hδ =>
    Real.rpow_le_rpow_sub_mul_rpow hρ (Real.rpow_le_rpow hρ.le hρR (sub_nonneg.2 hδ))
  calc K * (ρ ^ δ₁ * A₁ + ρ ^ δ₂ * A₂ + ρ ^ δ₃ * A₃) / lam
      ≤ K * (R ^ (δ₁ - γ₀) * ρ ^ γ₀ * A₁ + R ^ (δ₂ - γ₀) * ρ ^ γ₀ * A₂ +
          R ^ (δ₃ - γ₀) * ρ ^ γ₀ * A₃) / lam := by
        gcongr K * (?_ * _ + ?_ * _ + ?_ * _) / _
        exacts [hpow _ h₁, hpow _ h₂, hpow _ h₃]
    _ = _ := by ring

/-- On every ball `B(x₀, ρ)`, `ρ ≤ R`, a bounded weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ` lies within `ρ^γ₀ A` of a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼh) + bⁱ ∂ᵢh = 0`, for the smallest Morrey gain `γ₀ = min (2 - n/r) (1 - n/q)` and
`A = K (R^(2 - n/r - γ₀) ‖f‖_{Lʳ(Ω)} + R^(2 - γ₀) γ M + R^(1 - n/q - γ₀) ‖F‖_{L^q(Ω)}) / λ`: the
comparison hypothesis of
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_forall_ae_abs_sub_le_drift`, from
`TauCeti.PDE.exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence`. -/
private theorem exists_forall_exists_ae_abs_sub_le_lowerOrder_add_divergence [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {lam Lam beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R M : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      MemLp f r (mu.restrict Omega) → MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → 2 * beta * R ≤ lam →
      (∀ᵐ y ∂mu.restrict (ball x₀ R), |W1p.value u y| ≤ M) →
      ∀ ρ, 0 < ρ → ρ ≤ R → ∃ g : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          energyFormH1 a b 0 g (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0) ∧
        ∀ᵐ y ∂mu.restrict (ball x₀ ρ), |W1p.value u y - W1p.value g y| ≤
          ρ ^ min (2 - (Fintype.card ι : ℝ) / r) (1 - (Fintype.card ι : ℝ) / q) *
            (K * (R ^ (2 - (Fintype.card ι : ℝ) / r -
                  min (2 - (Fintype.card ι : ℝ) / r) (1 - (Fintype.card ι : ℝ) / q)) *
                (eLpNorm f r (mu.restrict Omega)).toReal +
              R ^ ((2 : ℝ) - min (2 - (Fintype.card ι : ℝ) / r) (1 - (Fintype.card ι : ℝ) / q)) *
                (gamma * M) +
              R ^ (1 - (Fintype.card ι : ℝ) / q -
                  min (2 - (Fintype.card ι : ℝ) / r) (1 - (Fintype.card ι : ℝ) / q)) *
                (eLpNorm F q (mu.restrict Omega)).toReal) / lam) := by
  obtain ⟨K, hK, hsplit⟩ :=
    exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence (mu := mu) hr hrn
      hq hqn
  refine ⟨K, hK, ?_⟩
  intro Omega a b c lam Lam beta gamma f F u x₀ R M h ha hb hc hb_bound hc_bound hf hF hu hball
    hsmall hM ρ hρ hρR
  have hBΩ : ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := (ball_subset_ball hρR).trans hball
  have hres : mu.restrict (ball x₀ ρ) ≤ mu.restrict Omega := Measure.restrict_mono hBΩ le_rfl
  have hbeta : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₀ (hBΩ (mem_ball_self hρ)))
  have hgamma : 0 ≤ gamma := (norm_nonneg _).trans (hc_bound x₀ (hBΩ (mem_ball_self hρ)))
  have hMρ := ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρR) hM
  have hM0 : 0 ≤ M := nonneg_of_ae_restrict_abs_le (measure_ball_pos mu x₀ hρ).ne' hMρ
  obtain ⟨g, hg, hug⟩ := hsplit h ha hb hc hb_bound hc_bound (hf.mono_measure hres)
    (hF.mono_measure hres) hu hρ hBΩ
    ((mul_le_mul_of_nonneg_left hρR (by positivity)).trans hsmall) hMρ
  refine ⟨g, hg, hug.mono fun y hy => hy.trans ?_⟩
  have hγ₀2 : min (2 - (Fintype.card ι : ℝ) / r) (1 - (Fintype.card ι : ℝ) / q) ≤ 2 :=
    (min_le_left _ _).trans (by have : 0 ≤ (Fintype.card ι : ℝ) / r := (by positivity); linarith)
  refine le_trans ?_ (mul_add_add_div_le_rpow_mul hρ hρR hK.le h.pos.le (min_le_left _ _) hγ₀2
    (min_le_right _ _) ENNReal.toReal_nonneg (mul_nonneg hgamma hM0) ENNReal.toReal_nonneg)
  rw [← Real.rpow_two ρ]
  refine div_le_div_of_nonneg_right ?_ h.pos.le
  have i₁ := mul_le_mul_of_nonneg_left (lpNorm_mono_measure hf hres)
    (Real.rpow_nonneg hρ.le (2 - (Fintype.card ι : ℝ) / r))
  have i₂ := mul_le_mul_of_nonneg_left (lpNorm_mono_measure hF hres)
    (Real.rpow_nonneg hρ.le (1 - (Fintype.card ι : ℝ) / q))
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add i₁ le_rfl) i₂) hK.le

/-- Shrinking the radius from `R` to `R / N`, `N ≥ 1`, in the constant of the Hölder estimate for
bounded solutions with data: for `α ≤ 1`, `n ≥ 0`, `0 ≤ γ₀ ≤ e₁, e₃` and nonnegative
`C, K, Q₀, A₁, A₃, γ, M`,

`C (R/N)^(-α) ((R/N)^(-n/2) Q₀ +`
`  (R/N)^γ₀ K ((R/N)^(e₁ - γ₀) A₁ + (R/N)^(2 - γ₀) γ M + (R/N)^(e₃ - γ₀) A₃) / λ)`

is at most `C N^(1 + n/2) max 1 K R^(-α) (R^(-n/2) Q₀ + (γ R² M + R^e₁ A₁ + R^e₃ A₃) / λ)`. -/
private theorem mul_div_rpow_mul_add_rpow_mul_le {C K N R Q₀ A₁ A₃ gamma M lam n γ₀ e₁ e₃ : ℝ}
    {α : ℝ≥0} (hα1 : α ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K) (hN : 1 ≤ N) (hR : 0 < R) (hn : 0 ≤ n)
    (hQ₀ : 0 ≤ Q₀) (hA₁ : 0 ≤ A₁) (hA₃ : 0 ≤ A₃) (hgamma : 0 ≤ gamma) (hM : 0 ≤ M)
    (hlam : 0 < lam) (hγ₀ : 0 ≤ γ₀) (h₁ : γ₀ ≤ e₁) (h₃ : γ₀ ≤ e₃) :
    C * (R / N) ^ (-(α : ℝ)) * ((R / N) ^ (-n / 2) * Q₀ + (R / N) ^ γ₀ *
      (K * ((R / N) ^ (e₁ - γ₀) * A₁ + (R / N) ^ ((2 : ℝ) - γ₀) * (gamma * M) +
        (R / N) ^ (e₃ - γ₀) * A₃) / lam)) ≤
      C * N ^ (1 + n / 2) * max 1 K * R ^ (-(α : ℝ)) *
        (R ^ (-n / 2) * Q₀ + (gamma * R ^ 2 * M + R ^ e₁ * A₁ + R ^ e₃ * A₃) / lam) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hR' : 0 < R / N := div_pos hR hN0
  have hRα := Real.div_rpow_neg_le_mul_rpow_neg (α := α) (by exact_mod_cast hα1) hN hR.le
  have hRn : (R / N) ^ (-n / 2) = N ^ (n / 2) * R ^ (-n / 2) := div_rpow_neg_div_two hR.le hN0
  have hNn : 1 ≤ N ^ (n / 2) := Real.one_le_rpow hN (by positivity)
  have hpow : ∀ δ : ℝ, (R / N) ^ γ₀ * (R / N) ^ (δ - γ₀) = (R / N) ^ δ := fun δ => by
    rw [← Real.rpow_add hR', add_sub_cancel]
  have hmono : ∀ δ : ℝ, 0 ≤ δ → (R / N) ^ δ ≤ R ^ δ := fun δ hδ =>
    Real.rpow_le_rpow hR'.le (div_le_self hR.le hN) hδ
  -- The data term at the radius `R / N` is at most `K P`, its value `P` at the radius `R`.
  set P := (gamma * R ^ 2 * M + R ^ e₁ * A₁ + R ^ e₃ * A₃) / lam
  have hP : 0 ≤ P := by positivity
  have hdata : (R / N) ^ γ₀ * (K * ((R / N) ^ (e₁ - γ₀) * A₁ +
      (R / N) ^ ((2 : ℝ) - γ₀) * (gamma * M) + (R / N) ^ (e₃ - γ₀) * A₃) / lam) ≤ K * P := by
    have i₁ := mul_le_mul_of_nonneg_right (hmono _ (hγ₀.trans h₁)) hA₁
    have i₂ := mul_le_mul_of_nonneg_right (hmono _ zero_le_two) (mul_nonneg hgamma hM)
    have i₃ := mul_le_mul_of_nonneg_right (hmono _ (hγ₀.trans h₃)) hA₃
    calc _ = K * (((R / N) ^ e₁ * A₁ + (R / N) ^ (2 : ℝ) * (gamma * M) +
          (R / N) ^ e₃ * A₃) / lam) := by
          rw [← hpow e₁, ← hpow 2, ← hpow e₃]
          ring
      _ ≤ K * P := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hlam.le) hK
          simp only [Real.rpow_two] at i₂ ⊢
          linarith
  have hinner : (R / N) ^ (-n / 2) * Q₀ + K * P ≤
      N ^ (n / 2) * (max 1 K * (R ^ (-n / 2) * Q₀ + P)) := by
    rw [hRn, mul_assoc]
    have : K * P ≤ N ^ (n / 2) * (K * P) := le_mul_of_one_le_left (by positivity) hNn
    calc N ^ (n / 2) * (R ^ (-n / 2) * Q₀) + K * P
        ≤ N ^ (n / 2) * (R ^ (-n / 2) * Q₀ + K * P) := by rw [mul_add]; linarith
      _ ≤ N ^ (n / 2) * (max 1 K * (R ^ (-n / 2) * Q₀ + P)) := by
          gcongr
          exact add_mul_le_max_one_mul_add (by positivity) hP
  have hNpow : N ^ (1 + n / 2) = N * N ^ (n / 2) := by rw [Real.rpow_add hN0, Real.rpow_one]
  calc _ ≤ C * (N * R ^ (-(α : ℝ))) * (N ^ (n / 2) * (max 1 K * (R ^ (-n / 2) * Q₀ + P))) := by
        gcongr
        exact (add_le_add le_rfl hdata).trans hinner
    _ = _ := by rw [hNpow]; ring

/-- **De Giorgi's theorem for bounded solutions with lower-order terms and a right-hand side
`f + ∂ᵢFⁱ`** (Gilbarg–Trudinger, Theorem 8.24). Let `n ≥ 1` be the dimension. There is an
exponent `α₀ ∈ (0, 1]`, depending only on `λ`, `Λ`, `n` and the normalization of the additive Haar
measure `mu`, with the following property. Let `r ≥ 1` with `r > n/2`, let `q > 2` with `q > n`,
fix a bound `σ` for `βR/λ`, and let `0 < α < α₀` with `α ≤ 2 - n/r` and `α ≤ 1 - n/q`. There is
`C > 0`, depending only on these quantities, such that the following holds. Let `a` be measurable
and uniformly elliptic on `Ω` with constants `λ, Λ`, let `b` and `c` be measurable with `‖b‖ ≤ β`
and `|c| ≤ γ` on `Ω`, `c` of either sign, let `f ∈ Lʳ(Ω)` and `F ∈ L^q(Ω; ℝⁿ)`, and let
`u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`,

that is `a(u, v) = ∫_Ω f v - ∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`. If the closed `R`-thickening of
a set `K` lies in `Ω`, `βR ≤ σλ` and `|u| ≤ M` almost everywhere on every ball `B(x, R)`, `x ∈ K`,
then the precise representative of `u` is Hölder continuous on `K` with exponent `α` and constant

`C R^(-α) (R^(-n/2) ‖u‖_{L²(Ω)} +`
`  (γ R² M + R^(2 - n/r) ‖f‖_{Lʳ(Ω)} + R^(1 - n/q) ‖F‖_{L^q(Ω)}) / λ)`.

Neither `α` nor `C` depends on `γ`, and `α₀` depends neither on `σ` nor on the exponents `r` and
`q` of the data. On the balls of radius at most `R / N`, `N = 2 max σ 0 + 1`, on which `2βρ ≤ λ`,
the data and the mass term are split off by
`TauCeti.PDE.exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence`, and the
Hölder estimate near solutions of the homogeneous equation with a drift,
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_forall_ae_abs_sub_le_drift`, applies with
the smallest Morrey gain `min (2 - n/r) (1 - n/q)` and the bound `1/2` for the drift. -/
theorem exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_ae_abs_le
    [Nonempty ι] :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {r q : ℝ≥0}, 1 ≤ r → (Fintype.card ι : ℝ) < 2 * r →
    2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ (σ : ℝ) {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) ≤ 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) ≤ 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {K : Set (EuclideanSpace ℝ ι)} {R M : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      MemLp f r (mu.restrict Omega) → MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      (∀ x ∈ K, ∀ᵐ y ∂mu.restrict (ball x R), |W1p.value u y| ≤ M) →
        HolderOnWith (C * R ^ (-(α : ℝ)) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
            (gamma * R ^ 2 * M + R ^ (2 - (Fintype.card ι : ℝ) / r) *
                (eLpNorm f r (mu.restrict Omega)).toReal +
              R ^ (1 - (Fintype.card ι : ℝ) / q) *
                (eLpNorm F q (mu.restrict Omega)).toReal) / lam)).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  set n : ℝ := (Fintype.card ι : ℝ)
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_of_forall_ae_abs_sub_le_drift (mu := mu)
      (lam := lam) (Lam := Lam) (1 / 2)
  refine ⟨α₀, hα₀, hα₀1, fun {r q} hr hrn hq hqn σ {α} hα hαα₀ hαr hαq => ?_⟩
  -- The smallest Morrey gain `γ₀ = min (2 - n/r) (1 - n/q)` is positive and at least `α`.
  have hγ₀ : 0 < min (2 - n / r) (1 - n / q) :=
    min_sub_div_pos (Nat.cast_nonneg _) hrn hqn
  obtain ⟨Ks, hKs, hcmp⟩ :=
    exists_forall_exists_ae_abs_sub_le_lowerOrder_add_divergence (mu := mu) hr hrn hq hqn
  obtain ⟨C, hC, hhol⟩ := hhol hα hαα₀ (le_min hαr hαq)
  have hα1 : α ≤ 1 := NNReal.coe_le_one.1 (hαα₀.le.trans hα₀1)
  set N : ℝ := 2 * max σ 0 + 1
  have hN : 1 ≤ N := one_le_two_mul_max_add_one σ
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  refine ⟨C * N ^ (1 + n / 2) * max 1 Ks, by positivity, ?_⟩
  intro Omega a b c beta gamma f F u K R M h ha hb hc hb_bound hc_bound hf hF hu hR hRK hβR hM
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
  · exact holderOnWith_empty _ _ _
  have hlam : 0 < lam := h.pos
  have hball : ∀ x ∈ K, ball x R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := fun x hx =>
    (ball_subset_thickening hx R).trans ((thickening_subset_cthickening R K).trans hRK)
  have hx₁Ω : x₁ ∈ (Omega : Set (EuclideanSpace ℝ ι)) := hball x₁ hx₁ (mem_ball_self hR)
  -- On the balls of radius at most `R / N` the drift is small: `2βρ ≤ λ`.
  have hRN : R / N ≤ R := div_le_self hR.le hN
  have hβRN : 2 * beta * (R / N) ≤ lam := two_mul_mul_div_two_mul_max_add_one_le hlam hβR
  refine (hhol h ha hb hb_bound (fun x hx => hcmp h ha hb hc hb_bound hc_bound hf hF hu
    ((ball_subset_ball hRN).trans (hball x hx)) hβRN
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hRN) (hM x hx))) (div_pos hR hN0)
    ((cthickening_mono hRN K).trans hRK) (by linarith)).mono_const
    (Real.toNNReal_le_toNNReal ?_)
  exact mul_div_rpow_mul_add_rpow_mul_le hα1 hC.le hKs.le hN hR (by positivity)
    (Real.sqrt_nonneg _) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ((norm_nonneg _).trans (hc_bound x₁ hx₁Ω))
    (nonneg_of_ae_restrict_abs_le (measure_ball_pos mu x₁ hR).ne' (hM x₁ hx₁)) hlam hγ₀.le
    (min_le_left _ _) (min_le_right _ _)

/-- The constant of the Hölder estimate for bounded solutions at the radius `R / (2N)`, `N ≥ 1`,
with the bound `M = D N^(n/2) (R^(-n/2) Q₀ + P)` supplied by local boundedness, where
`P = (R^e₁ A₁ + R^e₂ A₂) / λ`, is at most
`C₁ 2N max ((2N)^(n/2)) (D N^(n/2)) R^(-α) (1 + γR²/λ) (R^(-n/2) Q₀ + P)`. -/
theorem mul_div_rpow_mul_add_le_mul_one_add
    {C₁ D N R Q₀ A₁ A₂ gamma lam n e₁ e₂ : ℝ} {α : ℝ≥0} (hα1 : α ≤ 1) (hC₁ : 0 ≤ C₁)
    (hD : 0 ≤ D) (hN : 1 ≤ N) (hR : 0 < R) (hn : 0 ≤ n) (hQ₀ : 0 ≤ Q₀) (hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂) (hgamma : 0 ≤ gamma) (hlam : 0 < lam) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) :
    C₁ * (R / (2 * N)) ^ (-(α : ℝ)) * ((R / (2 * N)) ^ (-n / 2) * Q₀ +
      (gamma * (R / (2 * N)) ^ 2 * (D * N ^ (n / 2) *
          (R ^ (-n / 2) * Q₀ + (R ^ e₁ * A₁ + R ^ e₂ * A₂) / lam)) +
        (R / (2 * N)) ^ e₁ * A₁ + (R / (2 * N)) ^ e₂ * A₂) / lam) ≤
      C₁ * (2 * N) * max ((2 * N) ^ (n / 2)) (D * N ^ (n / 2)) * R ^ (-(α : ℝ)) *
        (1 + gamma * R ^ 2 / lam) * (R ^ (-n / 2) * Q₀ + (R ^ e₁ * A₁ + R ^ e₂ * A₂) / lam) := by
  set R₂ := R / (2 * N)
  have h2N : 1 ≤ 2 * N := by linarith
  have hR₂R : R₂ ≤ R := div_le_self hR.le h2N
  have hRα := Real.div_rpow_neg_le_mul_rpow_neg (α := α) (by exact_mod_cast hα1) h2N hR.le
  have hR₂n : R₂ ^ (-n / 2) = (2 * N) ^ (n / 2) * R ^ (-n / 2) :=
    div_rpow_neg_div_two hR.le (by positivity)
  have h2Nn : 1 ≤ (2 * N) ^ (n / 2) := Real.one_le_rpow h2N (by positivity)
  set Q := R ^ (-n / 2) * Q₀
  set P := (R ^ e₁ * A₁ + R ^ e₂ * A₂) / lam
  set M := D * N ^ (n / 2) * (Q + P)
  set E := max ((2 * N) ^ (n / 2)) (D * N ^ (n / 2))
  have hQ : 0 ≤ Q := by positivity
  have hP : 0 ≤ P := by positivity
  have hQP : 0 ≤ Q + P := add_nonneg hQ hP
  have hPR₂ : (R₂ ^ e₁ * A₁ + R₂ ^ e₂ * A₂) / lam ≤ P := by
    simp only [P]
    gcongr
  have hmass : gamma * R₂ ^ 2 * M / lam ≤ gamma * R ^ 2 / lam * M := by
    rw [div_mul_eq_mul_div]
    gcongr
  have hE₁ : (2 * N) ^ (n / 2) ≤ E := le_max_left _ _
  have hME : M ≤ E * (Q + P) := mul_le_mul_of_nonneg_right (le_max_right _ _) hQP
  have hinner : R₂ ^ (-n / 2) * Q₀ + (gamma * R₂ ^ 2 * M + R₂ ^ e₁ * A₁ + R₂ ^ e₂ * A₂) / lam ≤
      E * ((1 + gamma * R ^ 2 / lam) * (Q + P)) :=
    calc R₂ ^ (-n / 2) * Q₀ + (gamma * R₂ ^ 2 * M + R₂ ^ e₁ * A₁ + R₂ ^ e₂ * A₂) / lam
        = (2 * N) ^ (n / 2) * Q + gamma * R₂ ^ 2 * M / lam +
            (R₂ ^ e₁ * A₁ + R₂ ^ e₂ * A₂) / lam := by
          rw [hR₂n]; ring
      _ ≤ (2 * N) ^ (n / 2) * Q + gamma * R ^ 2 / lam * M + (2 * N) ^ (n / 2) * P := by
          gcongr
          exact hPR₂.trans (le_mul_of_one_le_left hP h2Nn)
      _ ≤ E * (Q + P) + gamma * R ^ 2 / lam * (E * (Q + P)) := by
          rw [add_right_comm, ← mul_add]
          gcongr
      _ = E * ((1 + gamma * R ^ 2 / lam) * (Q + P)) := by ring
  calc C₁ * R₂ ^ (-(α : ℝ)) * (R₂ ^ (-n / 2) * Q₀ +
        (gamma * R₂ ^ 2 * M + R₂ ^ e₁ * A₁ + R₂ ^ e₂ * A₂) / lam)
      ≤ C₁ * (2 * N * R ^ (-(α : ℝ))) * (E * ((1 + gamma * R ^ 2 / lam) * (Q + P))) := by
        gcongr
    _ = _ := by ring

omit [DecidableEq ι] in
/-- Passing to a larger set and a larger radius in a local bound: if `T ⊆ S ⊆ Ω` and `κ ≥ 1`, then,
with the nonnegative Morrey gains `2 - n/r` and `1 - n/q`, the norms of `u`, `f` and `F` on `T`
scaled at the radius `R / κ` are at most `κ^(n/2)` times those on `S` scaled at `R`:

`D ((R/κ)^(-n/2) ‖u‖_{L²(T)} +`
`  ((R/κ)^(2 - n/r) ‖f‖_{Lʳ(T)} + (R/κ)^(1 - n/q) ‖F‖_{L^q(T)}) / λ)`
`  ≤ D κ^(n/2) (R^(-n/2) ‖u‖_{L²(S)} +`
`    (R^(2 - n/r) ‖f‖_{Lʳ(S)} + R^(1 - n/q) ‖F‖_{L^q(S)}) / λ)`. -/
theorem mul_rpow_mul_sqrt_add_div_le_mul {Omega : Opens (EuclideanSpace ℝ ι)}
    {u : W1p mu Omega 2} {f : EuclideanSpace ℝ ι → ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {r q : ℝ≥0} {T S : Set (EuclideanSpace ℝ ι)}
    {R κ D : ℝ} (hR : 0 < R) (hκ : 1 ≤ κ) (hlam : 0 < lam) (hD : 0 ≤ D)
    (he₁ : 0 ≤ 2 - (Fintype.card ι : ℝ) / r) (he₂ : 0 ≤ 1 - (Fintype.card ι : ℝ) / q)
    (hT : T ⊆ S) (hS : S ⊆ (Omega : Set (EuclideanSpace ℝ ι))) (hf : MemLp f r (mu.restrict S))
    (hF : MemLp F q (mu.restrict S)) :
    D * ((R / κ) ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in T, W1p.value u x ^ 2 ∂mu) +
      ((R / κ) ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict T)).toReal +
        (R / κ) ^ (1 - (Fintype.card ι : ℝ) / q) * (eLpNorm F q (mu.restrict T)).toReal) /
          lam) ≤
      D * κ ^ ((Fintype.card ι : ℝ) / 2) *
        (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in S, W1p.value u x ^ 2 ∂mu) +
          (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict S)).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict S)).toReal) / lam) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hRκ : R / κ ≤ R := div_le_self hR.le hκ
  have hRκ0 : 0 < R / κ := div_pos hR hκ0
  have hres : mu.restrict T ≤ mu.restrict S := Measure.restrict_mono hT le_rfl
  have hκn : 1 ≤ κ ^ (n / 2) := Real.one_le_rpow hκ (by positivity)
  have hQ : √(∫ x in T, W1p.value u x ^ 2 ∂mu) ≤ √(∫ x in S, W1p.value u x ^ 2 ∂mu) :=
    Real.sqrt_le_sqrt (setIntegral_mono_set
      ((Lp.memLp (W1p.value u)).integrable_sq.mono_measure (Measure.restrict_mono hS le_rfl))
      (ae_of_all _ fun x => sq_nonneg _) hT.eventuallySubset)
  have hP : ((R / κ) ^ (2 - n / r) * (eLpNorm f r (mu.restrict T)).toReal +
      (R / κ) ^ (1 - n / q) * (eLpNorm F q (mu.restrict T)).toReal) / lam ≤
      (R ^ (2 - n / r) * (eLpNorm f r (mu.restrict S)).toReal +
        R ^ (1 - n / q) * (eLpNorm F q (mu.restrict S)).toReal) / lam :=
    div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul (Real.rpow_le_rpow hRκ0.le hRκ he₁) (lpNorm_mono_measure hf hres)
        ENNReal.toReal_nonneg (Real.rpow_nonneg hR.le _))
      (mul_le_mul (Real.rpow_le_rpow hRκ0.le hRκ he₂) (lpNorm_mono_measure hF hres)
        ENNReal.toReal_nonneg (Real.rpow_nonneg hR.le _))) hlam.le
  rw [div_rpow_neg_div_two hR.le hκ0]
  calc D * (κ ^ (n / 2) * R ^ (-n / 2) * √(∫ x in T, W1p.value u x ^ 2 ∂mu) +
        ((R / κ) ^ (2 - n / r) * (eLpNorm f r (mu.restrict T)).toReal +
          (R / κ) ^ (1 - n / q) * (eLpNorm F q (mu.restrict T)).toReal) / lam)
      ≤ D * (κ ^ (n / 2) * R ^ (-n / 2) * √(∫ x in S, W1p.value u x ^ 2 ∂mu) +
          κ ^ (n / 2) * ((R ^ (2 - n / r) * (eLpNorm f r (mu.restrict S)).toReal +
            R ^ (1 - n / q) * (eLpNorm F q (mu.restrict S)).toReal) / lam)) := by
        gcongr
        exact hP.trans (le_mul_of_one_le_left (by positivity) hκn)
    _ = _ := by ring

/-- Local boundedness at the radius `R / (2N)`, `N ≥ 1`, from local boundedness with a small drift
on the ball of radius `R / N`, with the norms on `B(x₀, R / N)` bounded by those on a set
`S ⊇ B(x₀, R)` at the scale `R`:

`|u| ≤ D N^(n/2) (R^(-n/2) ‖u‖_{L²(S)} + (R^(2 - n/r) ‖f‖_{Lʳ(S)} + R^(1 - n/q) ‖F‖_{L^q(S)}) / λ)`
almost everywhere on `B(x₀, R / (2N))`. -/
private theorem exists_ae_abs_value_le_mul_rpow_mul_add_lowerOrder_add_divergence [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R N : ℝ} {S : Set (EuclideanSpace ℝ ι)},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict S) → MemLp F q (mu.restrict S) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < R → 1 ≤ N → ball x₀ R ⊆ S → S ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      2 * beta * (R / N) ≤ lam →
      ∀ᵐ y ∂mu.restrict (ball x₀ (R / (2 * N))), |W1p.value u y| ≤
        D * N ^ ((Fintype.card ι : ℝ) / 2) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in S, W1p.value u y ^ 2 ∂mu) +
            (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict S)).toReal +
              R ^ (1 - (Fintype.card ι : ℝ) / q) *
                (eLpNorm F q (mu.restrict S)).toReal) / lam) := by
  obtain ⟨D, hD, hbound⟩ :=
    exists_ae_abs_value_le_mul_add_lowerOrder_add_divergence_of_two_mul_mul_le (mu := mu)
      (lam := lam) (Lam := Lam) hr hrn hq hqn
  refine ⟨D, hD, ?_⟩
  intro Omega a b c beta gamma f F u x₀ R N S h ha hb hc hb_bound hc_bound hc_nonneg hf hF hu hR
    hN hball hS hsmall
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hlam := h.pos
  have hRN : R / N ≤ R := div_le_self hR.le hN
  have hB : ball x₀ (R / N) ⊆ S := (ball_subset_ball hRN).trans hball
  have hres : mu.restrict (ball x₀ (R / N)) ≤ mu.restrict S := Measure.restrict_mono hB le_rfl
  have hloc := hbound h ha hb hc hb_bound hc_bound hc_nonneg (hf.mono_measure hres)
    (hF.mono_measure hres) hu (div_pos hR hN0) (hB.trans hS) hsmall
  rw [div_div, mul_comm N] at hloc
  filter_upwards [hloc] with y hy
  obtain ⟨he₁, he₂⟩ := lt_min_iff.1 (min_sub_div_pos (Nat.cast_nonneg _) hrn hqn)
  exact hy.trans (mul_rpow_mul_sqrt_add_div_le_mul hR hN hlam hD.le he₁.le he₂.le hB hS hf hF)

/-- **Local boundedness of weak solutions with lower-order terms and a right-hand side
`f + ∂ᵢFⁱ`** (Gilbarg–Trudinger, Theorem 8.17). Let `n ≥ 1` be the dimension, let `r ≥ 1` with
`r > n/2`, let `q > 2` with `q > n`, and fix a bound `σ` for `βR/λ`. There is `D > 0`, depending
only on `λ`, `Λ`, `n`, `r`, `q`, `σ` and the normalization of `mu`, such that the following holds.
Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, let `b` be measurable
with `‖b‖ ≤ β` on `Ω`, let `c` be measurable, bounded and nonnegative on `Ω`, and let `u ∈ H¹(Ω)` be
a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ` with `f ∈ Lʳ(B(x₀, R))` and
`F ∈ L^q(B(x₀, R); ℝⁿ)`. If `B(x₀, R) ⊆ Ω` and `βR ≤ σλ`, then almost everywhere on `B(x₀, R/2)`

`|u| ≤ D (R^(-n/2) ‖u‖_{L²(B(x₀, R))} + (R^(2 - n/r) ‖f‖_{Lʳ(B(x₀, R))} +
  R^(1 - n/q) ‖F‖_{L^q(B(x₀, R))}) / λ)`.

The constant does not depend on the bound of `c`. On the balls of radius `R / (2N)` centred in
`B(x₀, R/2)`, `N = 2 max σ 0 + 1`, the drift is small, `2βρ ≤ λ`: there the right-hand side is split
off by
`TauCeti.PDE.exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence_of_nonneg`
and the homogeneous part is bounded by De Giorgi's theorem with lower-order terms, on the balls of
radius `R / (4N)`. Countably many of these cover `B(x₀, R/2)`. -/
theorem exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) (σ : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict (ball x₀ R)) → MemLp F q (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤
        D * (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  obtain ⟨D, hD, hloc⟩ :=
    exists_ae_abs_value_le_mul_rpow_mul_add_lowerOrder_add_divergence (mu := mu) (lam := lam)
      (Lam := Lam) hr hrn hq hqn
  set N : ℝ := 2 * max σ 0 + 1
  have hN : 1 ≤ N := one_le_two_mul_max_add_one σ
  refine ⟨D * N ^ (n / 2) * 2 ^ (n / 2), by positivity, ?_⟩
  intro Omega a b c beta gamma f F u x₀ R h ha hb hc hb_bound hc_bound hc_nonneg hf hF hu hR hball
    hβR
  have hlam : 0 < lam := h.pos
  have hbeta : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₀ (hball (mem_ball_self hR)))
  -- On the balls of radius `R / (2N)` the drift is small: `2β (R/2)/N ≤ 2β R/N ≤ λ`.
  have hsmall : 2 * beta * (R / 2 / N) ≤ lam :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (half_le_self hR.le)
      (zero_le_one.trans hN)) (by positivity)).trans
      (two_mul_mul_div_two_mul_max_add_one_le hlam hβR)
  -- The balls `B(x, R / (4N))`, `x ∈ B(x₀, R/2)`, cover `B(x₀, R/2)`.
  refine ae_restrict_of_subset_iUnion_isOpen
    (t := fun x : ball x₀ (R / 2) => ball (x : EuclideanSpace ℝ ι) (R / 2 / (2 * N)))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (by positivity)⟩)
    fun x => ?_
  -- On `B(x, R/2) ⊆ B(x₀, R)` the bound holds at the scale `R / 2`, with the norms on `B(x₀, R)`.
  filter_upwards [hloc h ha hb hc hb_bound hc_bound hc_nonneg hf hF hu (half_pos hR) hN
    (ball_subset_ball' (by linarith [mem_ball.1 x.property])) hball hsmall] with y hy
  obtain ⟨he₁, he₂⟩ := lt_min_iff.1 (min_sub_div_pos (Nat.cast_nonneg _) hrn hqn)
  exact hy.trans (mul_rpow_mul_sqrt_add_div_le_mul hR one_le_two hlam (by positivity) he₁.le
    he₂.le subset_rfl hball hf hF)

/-- **De Giorgi's theorem with lower-order terms and a right-hand side `f + ∂ᵢFⁱ`**
(Gilbarg–Trudinger, Theorem 8.24). Let `n ≥ 1` be the dimension. There is an exponent
`α₀ ∈ (0, 1]`, depending only on `λ`, `Λ`, `n` and the normalization of the additive Haar measure
`mu`, with the following property. Let `r ≥ 1` with `r > n/2`, let `q > 2` with `q > n`, fix a
bound `σ` for `βR/λ`, and let `0 < α < α₀` with `α ≤ 2 - n/r` and `α ≤ 1 - n/q`. There is
`C > 0`, depending only on these quantities, such that the following holds. Let `a` be measurable
and uniformly elliptic on `Ω` with constants `λ, Λ`, let `b` and `c` be measurable with `‖b‖ ≤ β`
and `0 ≤ c ≤ γ` on `Ω`, let `f ∈ Lʳ(Ω)` and `F ∈ L^q(Ω; ℝⁿ)`, and let `u ∈ H¹(Ω)` be a weak
solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`,

that is `a(u, v) = ∫_Ω f v - ∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`. If the closed `R`-thickening of
a set `K` lies in `Ω` and `βR ≤ σλ`, then the precise representative of `u` is Hölder continuous on
`K` with exponent `α` and constant

`C R^(-α) (1 + γR²/λ) (R^(-n/2) ‖u‖_{L²(Ω)} + (R^(2 - n/r) ‖f‖_{Lʳ(Ω)} +`
`  R^(1 - n/q) ‖F‖_{L^q(Ω)}) / λ)`.

The precise representative agrees with `u` almost everywhere on `Ω`
(`TauCeti.W1p.ae_eq_preciseRepresentative`). The sign condition enters only through the local
boundedness `TauCeti.PDE.exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence`, which
supplies the bound `M` of the form for bounded solutions,
`exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_ae_abs_le`, on the
balls of radius `R / (2N)`, `N = 2 max σ 0 + 1`. For `f = 0` and `F = 0` the estimate has the
form of `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_lowerOrder`. -/
theorem exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence
    [Nonempty ι] :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {r q : ℝ≥0}, 1 ≤ r → (Fintype.card ι : ℝ) < 2 * r →
    2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ (σ : ℝ) {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) ≤ 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) ≤ 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict Omega) → MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (1 + gamma * R ^ 2 / lam) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
            (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict Omega)).toReal +
              R ^ (1 - (Fintype.card ι : ℝ) / q) *
                (eLpNorm F q (mu.restrict Omega)).toReal) / lam)).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  set n : ℝ := (Fintype.card ι : ℝ)
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_ae_abs_le
      (mu := mu) (lam := lam) (Lam := Lam)
  refine ⟨α₀, hα₀, hα₀1, fun {r q} hr hrn hq hqn σ {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨he₁, he₂⟩ := lt_min_iff.1 (min_sub_div_pos (Nat.cast_nonneg _) hrn hqn)
  obtain ⟨C₁, hC₁, hhol⟩ := hhol hr hrn hq hqn σ hα hαα₀ hαr hαq
  have hα1 : α ≤ 1 := NNReal.coe_le_one.1 (hαα₀.le.trans hα₀1)
  obtain ⟨D, hD, hloc⟩ :=
    exists_ae_abs_value_le_mul_rpow_mul_add_lowerOrder_add_divergence (mu := mu) (lam := lam)
      (Lam := Lam) hr hrn hq hqn
  set N : ℝ := 2 * max σ 0 + 1
  have hN : 1 ≤ N := one_le_two_mul_max_add_one σ
  refine ⟨C₁ * (2 * N) * max ((2 * N) ^ (n / 2)) (D * N ^ (n / 2)), by positivity, ?_⟩
  intro Omega a b c beta gamma f F u K R h ha hb hc hb_bound hc_bound hc_nonneg hf hF hu hR hRK
    hβR
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
  · exact holderOnWith_empty _ _ _
  have hlam : 0 < lam := h.pos
  have hball : ∀ x ∈ K, ball x R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := fun x hx =>
    (ball_subset_thickening hx R).trans ((thickening_subset_cthickening R K).trans hRK)
  have hx₁Ω : x₁ ∈ (Omega : Set (EuclideanSpace ℝ ι)) := hball x₁ hx₁ (mem_ball_self hR)
  have hbeta : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₁ hx₁Ω)
  -- Local boundedness on the balls of radius `R / N`, on which `2βR/N ≤ λ`, bounds `u` on the
  -- balls of radius `R / (2N)`, where the estimate for bounded solutions applies.
  have hR₂R : R / (2 * N) ≤ R := div_le_self hR.le (by linarith)
  have hβRN : 2 * beta * (R / N) ≤ lam := two_mul_mul_div_two_mul_max_add_one_le hlam hβR
  exact (hhol h ha hb hc hb_bound hc_bound hf hF hu (div_pos hR (by positivity))
    ((cthickening_mono hR₂R K).trans hRK) ((mul_le_mul_of_nonneg_left hR₂R hbeta).trans hβR)
    fun x hx => hloc h ha hb hc hb_bound hc_bound hc_nonneg hf hF hu hR hN (hball x hx)
      subset_rfl hβRN).mono_const
    (Real.toNNReal_le_toNNReal (mul_div_rpow_mul_add_le_mul_one_add hα1 hC₁.le hD.le hN hR
      (by positivity) (Real.sqrt_nonneg _) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ((norm_nonneg _).trans (hc_bound x₁ hx₁Ω)) hlam he₁.le he₂.le))

/-! ### The homogeneous equation `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0` -/

/-- **Splitting off a mass term on a ball.** Let `n ≥ 1` be the dimension. There is `K > 0`,
depending only on `n` and the normalization of `mu`, such that the following holds. Let `a` be
measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, let `b` and `c` be measurable with
`‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0` with `|u| ≤ M` almost everywhere on `B = B(x₀, ρ) ⊆ Ω`, where
`2βρ ≤ λ`. Then there is a weak solution `h ∈ H¹(B)` of the homogeneous equation
`-∂ᵢ(aⁱʲ ∂ⱼh) + bⁱ ∂ᵢh = 0` with

`|u - h| ≤ K ρ² γ M / λ` almost everywhere on `B`.

This is the case `f = 0`, `F = 0` of
`TauCeti.PDE.exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence`. -/
theorem exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder [Nonempty ι] :
    ∃ K : ℝ, 0 < K ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {lam Lam beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {ρ M : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      0 < ρ → ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → 2 * beta * ρ ≤ lam →
      (∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x| ≤ M) →
      ∃ h : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
        (∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
          energyFormH1 a b 0 h (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0) ∧
        ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x - W1p.value h x| ≤
          K * ρ ^ 2 * (gamma * M) / lam := by
  obtain ⟨hr, hrn, hq, hqn⟩ := one_lt_add_three_and_lt_two_mul_add_three (Fintype.card ι)
  obtain ⟨K, hK, hsplit⟩ :=
    exists_forall_energyFormH1_eq_zero_ae_abs_sub_le_lowerOrder_add_divergence (mu := mu) hr.le hrn
      hq hqn
  refine ⟨K, hK, ?_⟩
  intro Omega a b c lam Lam beta gamma u x₀ ρ M h ha hb hc hb_bound hc_bound hu hρ hball hsmall
    hM
  obtain ⟨g, hg, hug⟩ := hsplit (f := 0) (F := 0) h ha hb hc hb_bound hc_bound MemLp.zero
    MemLp.zero (fun v => by simp [hu v]) hρ hball hsmall hM
  refine ⟨g, hg, hug.mono fun x hx => hx.trans_eq ?_⟩
  simp only [eLpNorm_zero, ENNReal.toReal_zero, mul_zero, zero_add, add_zero, mul_assoc]

/-- **De Giorgi's theorem for bounded solutions with lower-order terms.** Let `n` be the
dimension, and fix a bound `σ` for `βR/λ`. There are `α ∈ (0, 1]` and `C > 0`, depending only on
`λ`, `Λ`, `σ`, the dimension and the normalization of the additive Haar measure `mu`, such that
the following holds. Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`,
let `b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, `c` of either sign, and let
`u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0`, that is `a(u, v) = 0` for
every `v ∈ H¹₀(Ω)`, where `a(·, ·)` is the energy form with drift `b` and mass `c`. If the closed
`R`-thickening of a set `K` lies in `Ω`, `βR ≤ σλ` and `|u| ≤ M` almost everywhere on every ball
`B(x, R)`, `x ∈ K`, then the precise representative of `u` is Hölder continuous on `K` with
exponent `α` and constant

`C R^(-α) (R^(-n/2) ‖u‖_{L²(Ω)} + γ R² M / λ)`.

The precise representative agrees with `u` almost everywhere on `Ω`
(`TauCeti.W1p.ae_eq_preciseRepresentative`). Neither `α` nor `C` depends on `γ`. This is the case
`f = 0`, `F = 0` of
`exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_ae_abs_le`. -/
theorem exists_holderOnWith_preciseRepresentative_lowerOrder_of_ae_abs_le (σ : ℝ) :
    ∃ (α : ℝ≥0) (C : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)} {R M : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      (∀ x ∈ K, ∀ᵐ y ∂mu.restrict (ball x R), |W1p.value u y| ≤ M) →
        HolderOnWith (C * R ^ (-(α : ℝ)) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
            gamma * R ^ 2 * M / lam)).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, 1, zero_lt_one, le_rfl, zero_lt_one, ?_⟩
    intros
    exact Set.subsingleton_of_subsingleton.holderOnWith _ _ _
  obtain ⟨hr, hrn, hq, hqn⟩ := one_lt_add_three_and_lt_two_mul_add_three (Fintype.card ι)
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_ae_abs_le
      (mu := mu) (lam := lam) (Lam := Lam)
  obtain ⟨α, hα, hαα₀, hαr, hαq⟩ :=
    exists_pos_lt_and_lt_two_sub_div_and_lt_one_sub_div hα₀ (Nat.cast_nonneg _) hrn hqn
  obtain ⟨C, hC, hhol⟩ := hhol hr.le hrn hq hqn σ hα hαα₀ hαr.le hαq.le
  refine ⟨α, C, hα, NNReal.coe_le_one.1 (hαα₀.le.trans hα₀1), hC, ?_⟩
  intro Omega a b c beta gamma u K R M h ha hb hc hb_bound hc_bound hu hR hRK hβR hM
  have hhol₀ := hhol (f := 0) (F := 0) h ha hb hc hb_bound hc_bound MemLp.zero MemLp.zero
    (fun v => by simp [hu v]) hR hRK hβR hM
  simp only [eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero] at hhol₀
  exact hhol₀

/-- **De Giorgi's theorem with lower-order terms.** Let `n` be the dimension, and fix a bound `σ`
for `βR/λ`. There are `α ∈ (0, 1]` and `C > 0`, depending only on `λ`, `Λ`, `σ`, the dimension
and the normalization of the additive Haar measure `mu`, such that the following holds. Let `a` be
measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, let `b` and `c` be measurable with
`‖b‖ ≤ β` and `0 ≤ c ≤ γ` on `Ω`, and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0`, that is `a(u, v) = 0` for every `v ∈ H¹₀(Ω)`, where `a(·, ·)` is
the energy form with drift `b` and mass `c`. If the closed `R`-thickening of a set `K` lies in `Ω`
and `βR ≤ σλ`, then the precise representative of `u` is Hölder continuous on `K` with exponent
`α` and constant

`C R^(-α) (1 + γR²/λ) R^(-n/2) ‖u‖_{L²(Ω)}`.

The precise representative agrees with `u` almost everywhere on `Ω`
(`TauCeti.W1p.ae_eq_preciseRepresentative`). The sign condition enters only through De Giorgi's
local boundedness theorem; for bounded solutions and `c` of either sign, see
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_ae_abs_le`. This is the case
`f = 0`, `F = 0` of
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence`. -/
theorem exists_holderOnWith_preciseRepresentative_lowerOrder (σ : ℝ) :
    ∃ (α : ℝ≥0) (C : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (1 + gamma * R ^ 2 / lam) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) *
            √(∫ y in Omega, W1p.value u y ^ 2 ∂mu))).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, 1, zero_lt_one, le_rfl, zero_lt_one, ?_⟩
    intros
    exact Set.subsingleton_of_subsingleton.holderOnWith _ _ _
  obtain ⟨hr, hrn, hq, hqn⟩ := one_lt_add_three_and_lt_two_mul_add_three (Fintype.card ι)
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence (mu := mu)
      (lam := lam) (Lam := Lam)
  obtain ⟨α, hα, hαα₀, hαr, hαq⟩ :=
    exists_pos_lt_and_lt_two_sub_div_and_lt_one_sub_div hα₀ (Nat.cast_nonneg _) hrn hqn
  obtain ⟨C, hC, hhol⟩ := hhol hr.le hrn hq hqn σ hα hαα₀ hαr.le hαq.le
  refine ⟨α, C, hα, NNReal.coe_le_one.1 (hαα₀.le.trans hα₀1), hC, ?_⟩
  intro Omega a b c beta gamma u K R h ha hb hc hb_bound hc_bound hc_nonneg hu hR hRK hβR
  have hhol₀ := hhol (f := 0) (F := 0) (u := u) h ha hb hc hb_bound hc_bound hc_nonneg
    MemLp.zero MemLp.zero (fun v => by simp [hu v]) hR hRK hβR
  simp only [eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero, zero_div] at hhol₀
  exact hhol₀

/-! ### The equation `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` without lower-order terms -/

/-- **Local boundedness of weak solutions with a right-hand side `f + ∂ᵢFⁱ`.** Let `n ≥ 1` be the
dimension, let `r ≥ 1` with `r > n/2`, and let `q > 2` with `q > n`. There is `D > 0`, depending
only on `λ`, `Λ`, `n`, `r`, `q` and the normalization of `mu`, such that the following holds. Let
`a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, and let `u ∈ H¹(Ω)` be a
weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ` with `f ∈ Lʳ(B(x₀, R))` and
`F ∈ L^q(B(x₀, R); ℝⁿ)`. If `B(x₀, R) ⊆ Ω`, then almost everywhere on `B(x₀, R/2)`

`|u| ≤ D (R^(-n/2) ‖u‖_{L²(B(x₀, R))} + (R^(2 - n/r) ‖f‖_{Lʳ(B(x₀, R))} +
  R^(1 - n/q) ‖F‖_{L^q(B(x₀, R))}) / λ)`.

This is the case `b = 0`, `c = 0` of
`TauCeti.PDE.exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence`. -/
theorem exists_ae_abs_value_le_mul_add_of_memLp_add_divergence [Nonempty ι] {r q : ℝ≥0}
    (hr : 1 ≤ r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict (ball x₀ R)) → MemLp F q (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤
        D * (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam) := by
  obtain ⟨D, hD, hbound⟩ :=
    exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence (mu := mu) (lam := lam)
      (Lam := Lam) hr hrn hq hqn 0
  exact ⟨D, hD, fun h ha hf hF hu hR hball => hbound (b := 0) (c := 0) (beta := 0) (gamma := 0) h
    ha aestronglyMeasurable_const aestronglyMeasurable_const (fun _ _ => by simp)
    (fun _ _ => by simp) (fun _ _ => le_rfl) hf hF hu hR hball (by simp)⟩

/-- **De Giorgi's theorem with a right-hand side `f + ∂ᵢFⁱ`.** Let `n ≥ 1` be the dimension. There
is an exponent `α₀ ∈ (0, 1]`, depending only on `λ`, `Λ`, `n` and the normalization of the additive
Haar measure `mu`, with the following property. Let `r ≥ 1` with `r > n/2`, let `q > 2` with
`q > n`, and let `0 < α < α₀` with `α ≤ 2 - n/r` and `α ≤ 1 - n/q`. There is `C > 0`, depending
only on these quantities, such that the following holds. Let `a` be measurable and uniformly
elliptic on `Ω` with constants `λ, Λ`, let `f ∈ Lʳ(Ω)` and `F ∈ L^q(Ω; ℝⁿ)`, and let `u ∈ H¹(Ω)`
be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f + ∂ᵢFⁱ`, that is `a(u, v) = ∫_Ω f v - ∫_Ω ⟪F, ∇v⟫` for
every `v ∈ H¹₀(Ω)`. If the closed `R`-thickening of a set `K` lies in `Ω`, then the precise
representative of `u` is Hölder continuous on `K` with exponent `α` and constant

`C R^(-α) (R^(-n/2) ‖u‖_{L²(Ω)} + (R^(2 - n/r) ‖f‖_{Lʳ(Ω)} + R^(1 - n/q) ‖F‖_{L^q(Ω)}) / λ)`.

Each datum enters with its own Morrey gain, `2 - n/r` and `1 - n/q`, and these and De Giorgi's
exponent `α₀` of the homogeneous equation are the only limits on the Hölder exponent: `α₀` does not
depend on `r` and `q`. The precise representative
agrees with `u` almost everywhere on `Ω`
(`TauCeti.W1p.ae_eq_preciseRepresentative`). No regularity of the coefficients beyond
measurability is assumed. This is the case `b = 0`, `c = 0` of
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence`. -/
theorem exists_holderOnWith_preciseRepresentative_of_memLp_add_divergence [Nonempty ι] :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {r q : ℝ≥0}, 1 ≤ r → (Fintype.card ι : ℝ) < 2 * r →
    2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) ≤ 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) ≤ 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      MemLp f r (mu.restrict Omega) → MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        HolderOnWith (C * R ^ (-(α : ℝ)) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
            (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict Omega)).toReal +
              R ^ (1 - (Fintype.card ι : ℝ) / q) *
                (eLpNorm F q (mu.restrict Omega)).toReal) / lam)).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence (mu := mu)
      (lam := lam) (Lam := Lam)
  refine ⟨α₀, hα₀, hα₀1, fun {r q} hr hrn hq hqn {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, hhol⟩ := hhol hr hrn hq hqn 0 hα hαα₀ hαr hαq
  refine ⟨C, hC, fun h ha hf hF hu hR hRK => ?_⟩
  have hhol₀ := hhol (b := 0) (c := 0) (beta := 0) (gamma := 0) h ha aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => le_rfl) hf hF
    hu hR hRK (by simp)
  simp only [zero_mul, zero_div, add_zero, mul_one] at hhol₀
  exact hhol₀

end PDE

end TauCeti
