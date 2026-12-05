/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.SignChangingMass
public import TauCeti.Analysis.PDE.Regularity.LowerOrder
import TauCeti.Algebra.Order.Ring.MaxOneMul
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# De Giorgi's theorems with a right-hand side and a mass coefficient of either sign

Let `a` be measurable and uniformly elliptic on an open set `Ω ⊆ ℝⁿ` with constants
`0 < λ ≤ Λ`, let `b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, with no condition
on the sign of `c`, and let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ` in `Ω`,

with `f ∈ Lʳ`, `r > max(1, n/2)`, and `F ∈ L^q`, `q > max(2, n)`. This file proves De Giorgi's
local boundedness and Hölder continuity for `u` without the sign condition `c ≥ 0`, as in
Gilbarg–Trudinger, Theorems 8.17 and 8.24, on balls with `βR ≤ σλ` and `γR² ≤ σλ` for a fixed
`σ`; the constants depend on `σ`. All declarations named below are in the `TauCeti.PDE`
namespace.

* **Local boundedness**: if `B(x₀, R) ⊆ Ω`, then almost everywhere on `B(x₀, R/2)`

  `|u| ≤ D (R^(-n/2) ‖u‖_{L²(B(x₀, R))} + (R^(2 - n/r) ‖f‖_{Lʳ(B(x₀, R))} +`
  `  R^(1 - n/q) ‖F‖_{L^q(B(x₀, R))}) / λ)`

  (`exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence_of_mul_sq_le`).
* **Hölder continuity**: if the closed `R`-thickening of `K` lies in `Ω`, the precise
  representative of `u` is `α`-Hölder on `K` with constant
  `C R^(-α) (R^(-n/2) ‖u‖_{L²(Ω)} + (R^(2 - n/r) ‖f‖_{Lʳ(Ω)} + R^(1 - n/q) ‖F‖_{L^q(Ω)}) / λ)`
  (`exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_mul_sq_le`);
  for `f = 0` and `F = 0` this is
  `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_mul_sq_le`.

Under `c ≥ 0` the same estimates hold with constants that do not depend on `γ`
(`TauCeti.PDE.exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence` and
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence`). For
solutions already known to be bounded, Hölder continuity needs no sign condition
(`exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_ae_abs_le`);
the results here supply the bound.

## The argument

On a ball `B(x₀, ρ)` with `βρ ≤ ηλ` and `γρ² ≤ ηλ`, the Dirichlet problem with the datum
`f + ∂ᵢFⁱ` and the mass term has a solution `w ∈ H¹₀(B)` bounded by the data
(`exists_forall_energyFormH1_eq_setIntegral_sub_setIntegral_inner_ae_abs_le_of_mul_sq_le`).
Then `g = u - w` solves the homogeneous equation on `B`, which De Giorgi's local boundedness with
a mass coefficient of either sign
(`TauCeti.PDE.exists_ae_abs_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder`) bounds by
its `L²` norm, and `|u - g| = |w|`
(`TauCeti.PDE.exists_ae_abs_value_le_mul_add_of_ae_abs_sub_le_lowerOrder_of_mul_sq_le`). On a ball
`B(x₀, R)` with `βR ≤ σλ` and `γR² ≤ σλ`, the balls of radius `R / (2N)`,
`N = 1 + max σ 0 / η`, centred in `B(x₀, R/2)` are small in this sense, and those of half that
radius cover `B(x₀, R/2)`. The Hölder estimate is the one for bounded solutions, with the bound
given by local boundedness on the balls of radius `R` centred in `K`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 8.17 and 8.24.
* Q. Han, F. Lin, *Elliptic Partial Differential Equations*, Chapter 4.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {lam Lam : ℝ}

omit [DecidableEq ι] in
/-- A bound by the scaled `L²` norm passes to a function within `W` of the bounded one: if
`|g| ≤ D₀ R^(-n/2) ‖g‖_{L²(B(x₀, R))}` almost everywhere on `B(x₀, R/2)` and `|u - g| ≤ W` almost
everywhere on `B(x₀, R)`, then almost everywhere on `B(x₀, R/2)`

`|u| ≤ max (√2 D₀) (√2 D₀ |B(0, 1)|^(1/2) + 1) (R^(-n/2) ‖u‖_{L²(B(x₀, R))} + W)`. -/
private theorem ae_abs_le_mul_add_of_ae_abs_sub_le_of_ae_abs_le {u g : EuclideanSpace ℝ ι → ℝ}
    {x₀ : EuclideanSpace ℝ ι} {R W D₀ : ℝ} (hD₀ : 0 ≤ D₀) (hR : 0 < R)
    (hu : Integrable (fun x => u x ^ 2) (mu.restrict (ball x₀ R)))
    (hg : ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |g x| ≤
      D₀ * R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, g x ^ 2 ∂mu))
    (hug : ∀ᵐ x ∂mu.restrict (ball x₀ R), |u x - g x| ≤ W) :
    ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |u x| ≤
      max (√2 * D₀) (√2 * D₀ * √(mu.real (ball (0 : EuclideanSpace ℝ ι) 1)) + 1) *
        (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, u x ^ 2 ∂mu) + W) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set ω := mu.real (ball (0 : EuclideanSpace ℝ ι) 1)
  have hW : 0 ≤ W := nonneg_of_ae_restrict_abs_le (measure_ball_pos mu x₀ hR).ne' hug
  -- `‖g‖_{L²(B)} ≤ √2 ‖u‖_{L²(B)} + √2 W |B|^(1/2)`.
  have : IsFiniteMeasure (mu.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hsqrt := TauCeti.MeasureTheory.sqrt_integral_sq_le_of_ae_abs_sub_le hu hug
  rw [measureReal_restrict_apply_univ, Measure.sqrt_addHaar_real_ball mu x₀ hR,
    finrank_euclideanSpace] at hsqrt
  -- Combine: `|u| ≤ |g| + W`.
  have hR' : R ^ (-n / 2) * R ^ (n / 2) = 1 := by
    rw [← Real.rpow_add hR, neg_div, neg_add_cancel, Real.rpow_zero]
  filter_upwards [hg, ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (half_le_self hR.le)) hug] with x hx hxu
  set Q := R ^ (-n / 2) * √(∫ x in ball x₀ R, u x ^ 2 ∂mu)
  calc |u x| ≤ |g x| + |u x - g x| := by simpa using abs_add_le (g x) (u x - g x)
    _ ≤ D₀ * R ^ (-n / 2) * √(∫ x in ball x₀ R, g x ^ 2 ∂mu) + W := add_le_add hx hxu
    _ ≤ D₀ * R ^ (-n / 2) * (√2 * √(∫ x in ball x₀ R, u x ^ 2 ∂mu) +
          √2 * W * (R ^ (n / 2) * √ω)) + W := by gcongr
    _ = √2 * D₀ * Q + (√2 * D₀ * √ω + 1) * W := by
        linear_combination (√2 * D₀ * W * √ω) * hR'
    _ ≤ max (√2 * D₀) (√2 * D₀ * √ω + 1) * Q + max (√2 * D₀) (√2 * D₀ * √ω + 1) * W := by
        gcongr
        exacts [le_max_left _ _, le_max_right _ _]
    _ = _ := by ring

/-- **Local boundedness near a solution of the homogeneous equation with a mass coefficient of
either sign.** Let `n ≥ 1` be the dimension and fix a bound `σ` for `βR/λ` and `γR²/λ`. There is
`D > 0`, depending only on `λ`, `Λ`, `σ`, `n` and the normalization of `mu`, such that the
following holds. Let `a` be measurable and uniformly elliptic on `Ω` with constants `λ, Λ`, let
`b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, `c` of either sign, let
`B(x₀, R) ⊆ Ω` with `βR ≤ σλ` and `γR² ≤ σλ`, and let `u ∈ H¹(Ω)` lie within `W` of a weak
solution `h ∈ H¹(B)` of the homogeneous equation `-∂ᵢ(aⁱʲ ∂ⱼh) + bⁱ ∂ᵢh + c h = 0` on
`B = B(x₀, R)`, that is `|u - h| ≤ W` almost everywhere on `B`. Then almost everywhere on
`B(x₀, R/2)`

`|u| ≤ D (R^(-n/2) ‖u‖_{L²(B(x₀, R))} + W)`.

For `c ≥ 0` this holds without the condition on `γ`:
`TauCeti.PDE.exists_ae_abs_value_le_mul_add_of_ae_abs_sub_le_lowerOrder`. -/
theorem exists_ae_abs_value_le_mul_add_of_ae_abs_sub_le_lowerOrder_of_mul_sq_le [Nonempty ι]
    (σ : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R W : ℝ} {g : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu ⟨ball x₀ R, isOpen_ball⟩ 2,
        energyFormH1 a b c g (v : W1p mu ⟨ball x₀ R, isOpen_ball⟩ 2) = 0) →
      (∀ᵐ x ∂mu.restrict (ball x₀ R), |W1p.value u x - W1p.value g x| ≤ W) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      gamma * R ^ 2 ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤
        D * (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          W) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  obtain ⟨D₁, hD₁, hbound⟩ :=
    exists_ae_abs_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder (mu := mu)
      (lam := lam) (Lam := Lam)
  set D₀ := D₁ * (1 + σ ^ 2 + max σ 0) ^ Fintype.card ι
  set ω := mu.real (ball (0 : EuclideanSpace ℝ ι) 1)
  refine ⟨max (√2 * D₀) (√2 * D₀ * √ω + 1), lt_max_of_lt_left (by positivity), ?_⟩
  intro Omega a b c beta gamma u x₀ R W g h ha hb hc hb_bound hc_bound hg hug hR hball hβR hγR
  have hlam := h.pos
  have hbeta : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₀ (hball (mem_ball_self hR)))
  -- The lower-order factor `(1 + (βR/λ)² + γR²/λ)ⁿ` is at most `(1 + σ² + max σ 0)ⁿ`.
  have hfac : (1 + (beta * R / lam) ^ 2 + gamma * R ^ 2 / lam) ^ Fintype.card ι ≤
      (1 + σ ^ 2 + max σ 0) ^ Fintype.card ι := by
    have := (norm_nonneg _).trans (hc_bound x₀ (hball (mem_ball_self hR)))
    have := div_nonneg (mul_nonneg hbeta hR.le) hlam.le
    gcongr
    exacts [(div_le_iff₀ hlam).2 hβR, ((div_le_iff₀ hlam).2 hγR).trans (le_max_left _ _)]
  -- De Giorgi's bound for the homogeneous solution `g` on `B(x₀, R/2)`.
  have hgbound : ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value g x| ≤
      D₀ * R ^ (-n / 2) * √(∫ x in ball x₀ R, W1p.value g x ^ 2 ∂mu) := by
    filter_upwards [hbound (Omega := ⟨ball x₀ R, isOpen_ball⟩)
      (h.mono_set hball) (ha.mono_measure (Measure.restrict_mono hball le_rfl))
      (hb.mono_measure (Measure.restrict_mono hball le_rfl))
      (hc.mono_measure (Measure.restrict_mono hball le_rfl))
      (fun x hx => hb_bound x (hball hx)) (fun x hx => hc_bound x (hball hx)) hg
      (subset_refl _)] with x hx
    refine hx.trans ?_
    simp only [D₀]
    gcongr ?_ * _ * _
    exact mul_le_mul_of_nonneg_left hfac hD₁.le
  exact ae_abs_le_mul_add_of_ae_abs_sub_le_of_ae_abs_le (by positivity) hR
    (((Lp.memLp (W1p.value u)).integrable_sq).mono_measure (Measure.restrict_mono hball le_rfl))
    hgbound hug

/-- Local boundedness with a right-hand side `f + ∂ᵢFⁱ` and a mass coefficient of either sign on
a small ball: there are `η > 0` and `D > 0` such that on every ball `B(x₀, ρ) ⊆ Ω` with
`βρ ≤ ηλ` and `γρ² ≤ ηλ`, almost everywhere on `B(x₀, ρ/2)`,

`|u| ≤ D (ρ^(-n/2) ‖u‖_{L²(B(x₀, ρ))} + (ρ^(2 - n/r) ‖f‖_{Lʳ(B(x₀, ρ))} +`
`  ρ^(1 - n/q) ‖F‖_{L^q(B(x₀, ρ))}) / λ)`.

The datum is split off by the bounded solution of the Dirichlet problem on the ball, and the rest
is bounded by local boundedness near a solution of the homogeneous equation. -/
private theorem exists_ae_abs_value_le_mul_add_lowerOrder_add_divergence_of_mul_le [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ},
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
      0 < ρ → ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * ρ ≤ η * lam →
      gamma * ρ ^ 2 ≤ η * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ (ρ / 2)), |W1p.value u x| ≤
        D * (ρ ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ ρ, W1p.value u x ^ 2 ∂mu) +
          (ρ ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal +
            ρ ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal) / lam) := by
  obtain ⟨η, K, hη, -, hsolve⟩ :=
    exists_forall_energyFormH1_eq_setIntegral_sub_setIntegral_inner_ae_abs_le_of_mul_sq_le
      (mu := mu) hr hrn hq hqn
  obtain ⟨D, hD, hnear⟩ :=
    exists_ae_abs_value_le_mul_add_of_ae_abs_sub_le_lowerOrder_of_mul_sq_le (mu := mu)
      (lam := lam) (Lam := Lam) η
  refine ⟨η, D * max 1 K, hη, by positivity, ?_⟩
  intro Omega a b c beta gamma f F u x₀ ρ h ha hb hc hb_bound hc_bound hf hF hu hρ hball hβρ hγρ
  have hlam := h.pos
  have hU : (⟨ball x₀ ρ, isOpen_ball⟩ : Opens (EuclideanSpace ℝ ι)) ≤ Omega := hball
  have hres : mu.restrict (ball x₀ ρ) ≤ mu.restrict Omega := Measure.restrict_mono hball le_rfl
  have hB := h.mono_set hball
  obtain ⟨w, hw, hwb⟩ := hsolve hB (ha.mono_measure hres) (hb.mono_measure hres)
    (hc.mono_measure hres) (fun x hx => hb_bound x (hball hx)) (fun x hx => hc_bound x (hball hx))
    hβρ hγρ hf hF hρ
  -- `g = u - w` solves the homogeneous equation on the ball, and `u - g = w`.
  have hcoeff := memLp_energyIntegrand_of_bounds (Omega := ⟨ball x₀ ρ, isOpen_ball⟩)
    hB.upper_nonneg (ha.mono_measure hres) (hb.mono_measure hres) (hc.mono_measure hres)
    (fun _x hx eta xi => hB.upper_bound hx eta xi) (fun x hx => hb_bound x (hball hx))
    (fun x hx => hc_bound x (hball hx))
  have hg : ∀ v : W1p0 mu ⟨ball x₀ ρ, isOpen_ball⟩ 2,
      energyFormH1 a b c (W1p.restrictL hU u - (w : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2))
        (v : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2) = 0 := fun v => by
    rw [energyFormH1_sub_left hcoeff,
      energyFormH1_restrictL_eq_setIntegral_sub_setIntegral_inner hU hu v, hw v]
    exact sub_self _
  have hug : ∀ᵐ x ∂mu.restrict (ball x₀ ρ), |W1p.value u x -
      W1p.value (W1p.restrictL hU u - (w : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2)) x| ≤
      K * (ρ ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal +
        ρ ^ (1 - (Fintype.card ι : ℝ) / q) * (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal) /
        lam := by
    filter_upwards [W1p.value_sub_ae (W1p.restrictL hU u) (w : W1p mu ⟨ball x₀ ρ, isOpen_ball⟩ 2),
      W1p.value_restrictL_ae hU u, hwb] with x h₁ h₂ h₃
    rwa [h₁, Pi.sub_apply, h₂, sub_sub_cancel]
  filter_upwards [hnear h ha hb hc hb_bound hc_bound hg hug hρ hball hβρ hγρ] with x hx
  refine hx.trans ?_
  set Q := ρ ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ ρ, W1p.value u x ^ 2 ∂mu)
  set P := (ρ ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal +
    ρ ^ (1 - (Fintype.card ι : ℝ) / q) * (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal) / lam
  have hQ : 0 ≤ Q := mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.sqrt_nonneg _)
  have hP : 0 ≤ P := div_nonneg (add_nonneg
    (mul_nonneg (Real.rpow_nonneg hρ.le _) ENNReal.toReal_nonneg)
    (mul_nonneg (Real.rpow_nonneg hρ.le _) ENNReal.toReal_nonneg)) hlam.le
  calc D * (Q + K * (ρ ^ (2 - (Fintype.card ι : ℝ) / r) *
          (eLpNorm f r (mu.restrict (ball x₀ ρ))).toReal +
        ρ ^ (1 - (Fintype.card ι : ℝ) / q) * (eLpNorm F q (mu.restrict (ball x₀ ρ))).toReal) /
          lam)
      = D * (Q + K * P) := by rw [mul_div_assoc]
    _ ≤ D * (max 1 K * (Q + P)) := by gcongr; exact add_mul_le_max_one_mul_add hQ hP
    _ = _ := by ring

omit [DecidableEq ι] in
/-- Passing from a ball `B(y, R/κ) ⊆ B(x₀, R)`, `κ ≥ 1`, to `B(x₀, R)` in a local bound: with the
nonnegative Morrey gains `2 - n/r` and `1 - n/q`, the scaled norms of `u`, `f` and `F` on the small
ball are at most `κ^(n/2)` times those on the large one. -/
private theorem mul_rpow_mul_sqrt_add_div_le_mul [Nonempty ι] {Omega : Opens (EuclideanSpace ℝ ι)}
    {u : W1p mu Omega 2} {f : EuclideanSpace ℝ ι → ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {r q : ℝ≥0} {x₀ y : EuclideanSpace ℝ ι}
    {R κ D : ℝ} (hR : 0 < R) (hκ : 1 ≤ κ) (hlam : 0 < lam) (hD : 0 ≤ D)
    (hrn : (Fintype.card ι : ℝ) < 2 * r) (hqn : (Fintype.card ι : ℝ) < q)
    (hsub : ball y (R / κ) ⊆ ball x₀ R) (hball : ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    (hf : MemLp f r (mu.restrict (ball x₀ R))) (hF : MemLp F q (mu.restrict (ball x₀ R))) :
    D * ((R / κ) ^ (-(Fintype.card ι : ℝ) / 2) *
        √(∫ x in ball y (R / κ), W1p.value u x ^ 2 ∂mu) +
      ((R / κ) ^ (2 - (Fintype.card ι : ℝ) / r) *
          (eLpNorm f r (mu.restrict (ball y (R / κ)))).toReal +
        (R / κ) ^ (1 - (Fintype.card ι : ℝ) / q) *
          (eLpNorm F q (mu.restrict (ball y (R / κ)))).toReal) / lam) ≤
      D * κ ^ ((Fintype.card ι : ℝ) / 2) *
        (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  obtain ⟨he₁, he₂⟩ := lt_min_iff.1 (min_sub_div_pos (Nat.cast_nonneg _) hrn hqn)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
  have hRκ : R / κ ≤ R := div_le_self hR.le hκ
  have hRκ0 : 0 < R / κ := div_pos hR hκ0
  have hres : mu.restrict (ball y (R / κ)) ≤ mu.restrict (ball x₀ R) :=
    Measure.restrict_mono hsub le_rfl
  have hκn : 1 ≤ κ ^ (n / 2) := Real.one_le_rpow hκ (by positivity)
  have hneg : (R / κ) ^ (-n / 2) = κ ^ (n / 2) * R ^ (-n / 2) := by
    rw [Real.div_rpow_eq_rpow_neg_mul_rpow hR.le hκ0, neg_div, neg_neg]
  have hQ : √(∫ x in ball y (R / κ), W1p.value u x ^ 2 ∂mu) ≤
      √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) :=
    Real.sqrt_le_sqrt (setIntegral_mono_set
      ((Lp.memLp (W1p.value u)).integrable_sq.mono_measure (Measure.restrict_mono hball le_rfl))
      (ae_of_all _ fun x => sq_nonneg _) hsub.eventuallySubset)
  have hP : ((R / κ) ^ (2 - n / r) * (eLpNorm f r (mu.restrict (ball y (R / κ)))).toReal +
      (R / κ) ^ (1 - n / q) * (eLpNorm F q (mu.restrict (ball y (R / κ)))).toReal) / lam ≤
      (R ^ (2 - n / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
        R ^ (1 - n / q) * (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam :=
    div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul (Real.rpow_le_rpow hRκ0.le hRκ he₁.le) (lpNorm_mono_measure hf hres)
        ENNReal.toReal_nonneg (Real.rpow_nonneg hR.le _))
      (mul_le_mul (Real.rpow_le_rpow hRκ0.le hRκ he₂.le) (lpNorm_mono_measure hF hres)
        ENNReal.toReal_nonneg (Real.rpow_nonneg hR.le _))) hlam.le
  rw [hneg]
  calc D * (κ ^ (n / 2) * R ^ (-n / 2) * √(∫ x in ball y (R / κ), W1p.value u x ^ 2 ∂mu) +
        ((R / κ) ^ (2 - n / r) * (eLpNorm f r (mu.restrict (ball y (R / κ)))).toReal +
          (R / κ) ^ (1 - n / q) * (eLpNorm F q (mu.restrict (ball y (R / κ)))).toReal) / lam)
      ≤ D * (κ ^ (n / 2) * R ^ (-n / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          κ ^ (n / 2) * ((R ^ (2 - n / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
            R ^ (1 - n / q) * (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam)) := by
        gcongr
        exact hP.trans (le_mul_of_one_le_left (by positivity) hκn)
    _ = _ := by ring

/-- **Local boundedness of weak solutions with a right-hand side `f + ∂ᵢFⁱ` and a mass
coefficient of either sign** (Gilbarg–Trudinger, Theorem 8.17). Let `n ≥ 1` be the dimension, let
`r > 1` with `r > n/2`, let `q > 2` with `q > n`, and fix a bound `σ` for `βR/λ` and `γR²/λ`.
There is `D > 0`, depending only on `λ`, `Λ`, `n`, `r`, `q`, `σ` and the normalization of `mu`,
such that the following holds. Let `a` be measurable and uniformly elliptic on `Ω` with constants
`λ, Λ`, let `b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, `c` of either sign, and
let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ` with
`f ∈ Lʳ(B(x₀, R))` and `F ∈ L^q(B(x₀, R); ℝⁿ)`. If `B(x₀, R) ⊆ Ω`, `βR ≤ σλ` and `γR² ≤ σλ`, then
almost everywhere on `B(x₀, R/2)`

`|u| ≤ D (R^(-n/2) ‖u‖_{L²(B(x₀, R))} + (R^(2 - n/r) ‖f‖_{Lʳ(B(x₀, R))} +
  R^(1 - n/q) ‖F‖_{L^q(B(x₀, R))}) / λ)`.

For `c ≥ 0` the condition on `γ` is not needed and `D` does not depend on it:
`TauCeti.PDE.exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence`. -/
theorem exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence_of_mul_sq_le
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) (σ : ℝ) :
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
      MemLp f r (mu.restrict (ball x₀ R)) → MemLp F q (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      gamma * R ^ 2 ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤
        D * (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam) := by
  obtain ⟨η, D, hη, hD, hsmall⟩ :=
    exists_ae_abs_value_le_mul_add_lowerOrder_add_divergence_of_mul_le (mu := mu) (lam := lam)
      (Lam := Lam) hr hrn hq hqn
  set N : ℝ := 1 + max σ 0 / η
  have hN : 1 ≤ N := le_add_of_nonneg_right (div_nonneg (le_max_right _ _) hη.le)
  refine ⟨D * (2 * N) ^ ((Fintype.card ι : ℝ) / 2), by positivity, ?_⟩
  intro Omega a b c beta gamma f F u x₀ R h ha hb hc hb_bound hc_bound hf hF hu hR hball hβR hγR
  have hlam := h.pos
  have hbeta : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₀ (hball (mem_ball_self hR)))
  have hgamma : 0 ≤ gamma := (norm_nonneg _).trans (hc_bound x₀ (hball (mem_ball_self hR)))
  -- On the balls of radius `ρ = R / (2N)` the lower-order coefficients are small.
  set ρ := R / (2 * N)
  have hρ : 0 < ρ := div_pos hR (by linarith)
  have hρR : ρ ≤ R / 2 := div_le_div_of_nonneg_left hR.le two_pos (by linarith)
  have hσN : max σ 0 * lam / N ≤ η * lam := by
    rw [div_le_iff₀ (by linarith)]
    have : max σ 0 ≤ η * N := by
      have h₁ : max σ 0 / η ≤ N := by simp only [N]; linarith
      rwa [div_le_iff₀ hη, mul_comm] at h₁
    nlinarith
  have hρN : ρ * N ≤ R := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hβρ : beta * ρ ≤ η * lam := by
    refine le_trans ?_ hσN
    rw [le_div_iff₀ (by linarith)]
    calc beta * ρ * N = beta * (ρ * N) := by ring
      _ ≤ beta * R := mul_le_mul_of_nonneg_left hρN hbeta
      _ ≤ max σ 0 * lam := hβR.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlam.le)
  have hγρ : gamma * ρ ^ 2 ≤ η * lam := by
    refine le_trans ?_ hσN
    rw [le_div_iff₀ (by linarith)]
    calc gamma * ρ ^ 2 * N ≤ gamma * (ρ * N) ^ 2 := by
          rw [mul_pow, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith)
            (sq_nonneg _)) hgamma
      _ ≤ gamma * R ^ 2 := by gcongr
      _ ≤ max σ 0 * lam := hγR.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlam.le)
  -- The balls `B(x, ρ/2)`, `x ∈ B(x₀, R/2)`, cover `B(x₀, R/2)`, and `B(x, ρ) ⊆ B(x₀, R)`.
  refine ae_restrict_of_subset_iUnion_isOpen
    (t := fun x : ball x₀ (R / 2) => ball (x : EuclideanSpace ℝ ι) (ρ / 2))
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (by positivity)⟩)
    fun x => ?_
  have hsub : ball (x : EuclideanSpace ℝ ι) ρ ⊆ ball x₀ R :=
    ball_subset_ball' (by linarith [mem_ball.1 x.property])
  have hres := Measure.restrict_mono hsub (le_refl mu)
  filter_upwards [hsmall h ha hb hc hb_bound hc_bound (hf.mono_measure hres) (hF.mono_measure hres)
    hu hρ (hsub.trans hball) hβρ hγρ] with y hy
  exact hy.trans (mul_rpow_mul_sqrt_add_div_le_mul hR (by linarith) hlam hD.le hrn hqn hsub hball
    hf hF)

/-- The constant of the Hölder estimate for bounded solutions at the radius `R / 2`, with the bound
`M = D (R^(-n/2) Q₀ + P)` supplied by local boundedness, where `P = (R^e₁ A₁ + R^e₂ A₂) / λ`, and
`γR² ≤ σλ`, is at most `C₁ 2 (2^(n/2) + max σ 0 D + 1) R^(-α) (R^(-n/2) Q₀ + P)`. -/
private theorem mul_half_rpow_mul_add_le {C₁ D R Q₀ A₁ A₂ gamma σ n e₁ e₂ : ℝ} {α : ℝ≥0}
    (hα1 : α ≤ 1) (hC₁ : 0 ≤ C₁) (hD : 0 ≤ D) (hR : 0 < R) (hQ₀ : 0 ≤ Q₀)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hgamma : 0 ≤ gamma) (hlam : 0 < lam) (he₁ : 0 ≤ e₁)
    (he₂ : 0 ≤ e₂) (hγR : gamma * R ^ 2 ≤ σ * lam) :
    C₁ * (R / 2) ^ (-(α : ℝ)) * ((R / 2) ^ (-n / 2) * Q₀ +
      (gamma * (R / 2) ^ 2 * (D * (R ^ (-n / 2) * Q₀ + (R ^ e₁ * A₁ + R ^ e₂ * A₂) / lam)) +
        (R / 2) ^ e₁ * A₁ + (R / 2) ^ e₂ * A₂) / lam) ≤
      C₁ * 2 * (2 ^ (n / 2) + max σ 0 * D + 1) * R ^ (-(α : ℝ)) *
        (R ^ (-n / 2) * Q₀ + (R ^ e₁ * A₁ + R ^ e₂ * A₂) / lam) := by
  have hR2 : R / 2 ≤ R := half_le_self hR.le
  have hRα := Real.div_rpow_neg_le_mul_rpow_neg (α := α) (by exact_mod_cast hα1) one_le_two hR.le
  have hRn : (R / 2) ^ (-n / 2) = 2 ^ (n / 2) * R ^ (-n / 2) := by
    rw [Real.div_rpow_eq_rpow_neg_mul_rpow hR.le two_pos, neg_div, neg_neg]
  set Q := R ^ (-n / 2) * Q₀
  set P := (R ^ e₁ * A₁ + R ^ e₂ * A₂) / lam
  have hQ : 0 ≤ Q := mul_nonneg (Real.rpow_nonneg hR.le _) hQ₀
  have hP : 0 ≤ P := div_nonneg (add_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) hA₁)
    (mul_nonneg (Real.rpow_nonneg hR.le _) hA₂)) hlam.le
  have hPR : ((R / 2) ^ e₁ * A₁ + (R / 2) ^ e₂ * A₂) / lam ≤ P := by
    simp only [P]
    gcongr
  have hmass : gamma * (R / 2) ^ 2 / lam ≤ max σ 0 := by
    rw [div_le_iff₀ hlam]
    calc gamma * (R / 2) ^ 2 ≤ gamma * R ^ 2 := by gcongr
      _ ≤ max σ 0 * lam := hγR.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlam.le)
  have hinner : (R / 2) ^ (-n / 2) * Q₀ + (gamma * (R / 2) ^ 2 * (D * (Q + P)) +
      (R / 2) ^ e₁ * A₁ + (R / 2) ^ e₂ * A₂) / lam ≤ (2 ^ (n / 2) + max σ 0 * D + 1) * (Q + P) :=
    calc (R / 2) ^ (-n / 2) * Q₀ + (gamma * (R / 2) ^ 2 * (D * (Q + P)) +
          (R / 2) ^ e₁ * A₁ + (R / 2) ^ e₂ * A₂) / lam
        = 2 ^ (n / 2) * Q + gamma * (R / 2) ^ 2 / lam * (D * (Q + P)) +
            ((R / 2) ^ e₁ * A₁ + (R / 2) ^ e₂ * A₂) / lam := by
          rw [hRn]; ring
      _ ≤ 2 ^ (n / 2) * (Q + P) + max σ 0 * (D * (Q + P)) + (Q + P) := by
          gcongr
          · linarith
          · linarith
      _ = _ := by ring
  calc C₁ * (R / 2) ^ (-(α : ℝ)) * ((R / 2) ^ (-n / 2) * Q₀ +
        (gamma * (R / 2) ^ 2 * (D * (Q + P)) + (R / 2) ^ e₁ * A₁ + (R / 2) ^ e₂ * A₂) / lam)
      ≤ C₁ * (2 * R ^ (-(α : ℝ))) * ((2 ^ (n / 2) + max σ 0 * D + 1) * (Q + P)) := by
        gcongr
    _ = _ := by ring

/-- **De Giorgi's theorem with a right-hand side `f + ∂ᵢFⁱ` and a mass coefficient of either
sign** (Gilbarg–Trudinger, Theorem 8.24). Let `n ≥ 1` be the dimension, let `r > 1` with `r > n/2`,
let `q > 2` with `q > n`, and fix a bound `σ` for `βR/λ` and `γR²/λ`. There are `α ∈ (0, 1]` and
`C > 0`, depending only on `λ`, `Λ`, `n`, `r`, `q`, `σ` and the normalization of the additive Haar
measure `mu`, such that the following holds. Let `a` be measurable and uniformly elliptic on `Ω`
with constants `λ, Λ`, let `b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, `c` of
either sign, let `f ∈ Lʳ(Ω)` and `F ∈ L^q(Ω; ℝⁿ)`, and let `u ∈ H¹(Ω)` be a weak solution of

`-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ`,

that is `a(u, v) = ∫_Ω f v - ∫_Ω ⟪F, ∇v⟫` for every `v ∈ H¹₀(Ω)`. If the closed `R`-thickening of
a set `K` lies in `Ω`, `βR ≤ σλ` and `γR² ≤ σλ`, then the precise representative of `u` is Hölder
continuous on `K` with exponent `α` and constant

`C R^(-α) (R^(-n/2) ‖u‖_{L²(Ω)} + (R^(2 - n/r) ‖f‖_{Lʳ(Ω)} + R^(1 - n/q) ‖F‖_{L^q(Ω)}) / λ)`.

The precise representative agrees with `u` almost everywhere on `Ω`
(`TauCeti.W1p.ae_eq_preciseRepresentative`). For `c ≥ 0` the condition on `γ` is not needed:
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence`. -/
theorem exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_mul_sq_le
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) (σ : ℝ) :
    ∃ (α : ℝ≥0) (C : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ ι)}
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
      MemLp f r (mu.restrict Omega) → MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫ ∂mu) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      gamma * R ^ 2 ≤ σ * lam →
        HolderOnWith (C * R ^ (-(α : ℝ)) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
            (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict Omega)).toReal +
              R ^ (1 - (Fintype.card ι : ℝ) / q) *
                (eLpNorm F q (mu.restrict Omega)).toReal) / lam)).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  set n : ℝ := (Fintype.card ι : ℝ)
  obtain ⟨he₁, he₂⟩ := lt_min_iff.1 (min_sub_div_pos (Nat.cast_nonneg _) hrn hqn)
  obtain ⟨α, C₁, hα, hα1, hC₁, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_ae_abs_le
      (mu := mu) (lam := lam) (Lam := Lam) hr hrn hq hqn σ
  obtain ⟨D, hD, hloc⟩ :=
    exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence_of_mul_sq_le (mu := mu)
      (lam := lam) (Lam := Lam) hr hrn hq hqn σ
  refine ⟨α, C₁ * 2 * (2 ^ (n / 2) + max σ 0 * D + 1), hα, hα1, by positivity, ?_⟩
  intro Omega a b c beta gamma f F u K R h ha hb hc hb_bound hc_bound hf hF hu hR hRK hβR hγR
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
  · exact holderOnWith_empty _ _ _
  have hlam : 0 < lam := h.pos
  have hball : ∀ x ∈ K, ball x R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) := fun x hx =>
    (ball_subset_thickening hx R).trans ((thickening_subset_cthickening R K).trans hRK)
  have hx₁Ω : x₁ ∈ (Omega : Set (EuclideanSpace ℝ ι)) := hball x₁ hx₁ (mem_ball_self hR)
  have hbeta : 0 ≤ beta := (norm_nonneg _).trans (hb_bound x₁ hx₁Ω)
  have hgamma : 0 ≤ gamma := (norm_nonneg _).trans (hc_bound x₁ hx₁Ω)
  -- Local boundedness on the balls `B(x, R)`, `x ∈ K`, bounds `u` on the balls `B(x, R/2)`.
  have hM : ∀ x ∈ K, ∀ᵐ y ∂mu.restrict (ball x (R / 2)), |W1p.value u y| ≤
      D * (R ^ (-n / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
        (R ^ (2 - n / r) * (eLpNorm f r (mu.restrict Omega)).toReal +
          R ^ (1 - n / q) * (eLpNorm F q (mu.restrict Omega)).toReal) / lam) := fun x hx => by
    have hres := Measure.restrict_mono (hball x hx) (le_refl mu)
    filter_upwards [hloc h ha hb hc hb_bound hc_bound (hf.mono_measure hres)
      (hF.mono_measure hres) hu hR (hball x hx) hβR hγR] with y hy
    have hQ : √(∫ y in ball x R, W1p.value u y ^ 2 ∂mu) ≤
        √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) :=
      Real.sqrt_le_sqrt (setIntegral_mono_set (Lp.memLp (W1p.value u)).integrable_sq
        (ae_of_all _ fun x => sq_nonneg _) (hball x hx).eventuallySubset)
    refine hy.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hQ (Real.rpow_nonneg hR.le _))
      (div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (lpNorm_mono_measure hf hres) (Real.rpow_nonneg hR.le _))
        (mul_le_mul_of_nonneg_left (lpNorm_mono_measure hF hres) (Real.rpow_nonneg hR.le _)))
        hlam.le)) hD.le)
  exact (hhol h ha hb hc hb_bound hc_bound hf hF hu (half_pos hR)
    ((cthickening_mono (half_le_self hR.le) K).trans hRK)
    ((mul_le_mul_of_nonneg_left (half_le_self hR.le) hbeta).trans hβR) hM).mono_const
    (Real.toNNReal_le_toNNReal (mul_half_rpow_mul_add_le hα1 hC₁.le hD.le hR
      (Real.sqrt_nonneg _) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hgamma hlam he₁.le he₂.le
      hγR))

/-- **De Giorgi's theorem with lower-order terms and a mass coefficient of either sign.** Let `n`
be the dimension, and fix a bound `σ` for `βR/λ` and `γR²/λ`. There are `α ∈ (0, 1]` and `C > 0`,
depending only on `λ`, `Λ`, `σ`, the dimension and the normalization of the additive Haar measure
`mu`, such that the following holds. Let `a` be measurable and uniformly elliptic on `Ω` with
constants `λ, Λ`, let `b` and `c` be measurable with `‖b‖ ≤ β` and `|c| ≤ γ` on `Ω`, `c` of either
sign, and let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = 0`. If the closed
`R`-thickening of a set `K` lies in `Ω`, `βR ≤ σλ` and `γR² ≤ σλ`, then the precise representative
of `u` is Hölder continuous on `K` with exponent `α` and constant `C R^(-α) R^(-n/2) ‖u‖_{L²(Ω)}`.

This is the case `f = 0`, `F = 0` of
`exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_mul_sq_le`;
for `c ≥ 0` see `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_lowerOrder`. -/
theorem exists_holderOnWith_preciseRepresentative_lowerOrder_of_mul_sq_le (σ : ℝ) :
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
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      gamma * R ^ 2 ≤ σ * lam →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (R ^ (-(Fintype.card ι : ℝ) / 2) *
            √(∫ y in Omega, W1p.value u y ^ 2 ∂mu))).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, 1, zero_lt_one, le_rfl, zero_lt_one, ?_⟩
    intros
    exact Set.subsingleton_of_subsingleton.holderOnWith _ _ _
  -- The exponents `r = q = n + 3` satisfy `r > 1`, `r > n/2`, `q > 2` and `q > n`.
  obtain ⟨α, C, hα, hα1, hC, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_mul_sq_le
      (mu := mu) (lam := lam) (Lam := Lam) (r := Fintype.card ι + 3) (q := Fintype.card ι + 3)
      (by rw [← NNReal.coe_lt_coe]; push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) σ
  refine ⟨α, C, hα, hα1, hC, ?_⟩
  intro Omega a b c beta gamma u K R h ha hb hc hb_bound hc_bound hu hR hRK hβR hγR
  have hhol₀ := hhol (f := 0) (F := 0) (u := u) h ha hb hc hb_bound hc_bound MemLp.zero MemLp.zero
    (fun v => by simp [hu v]) hR hRK hβR hγR
  simp only [eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero, zero_div] at hhol₀
  exact hhol₀

end TauCeti.PDE
