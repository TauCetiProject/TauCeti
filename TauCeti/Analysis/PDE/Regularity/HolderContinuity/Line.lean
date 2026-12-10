/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.IntervalDomain
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.PDE.Regularity.Interval

/-!
# De Giorgi's theorem on the line: weak solutions are Lipschitz

De Giorgi's theorem
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_isUniformlyEllipticAE`) gives, in
every dimension `n`, an exponent `α ∈ (0, 1]` depending only on `n` and the ellipticity ratio
`Λ / λ` such that every weak solution `u ∈ H¹(B(x₀, 2r))` of `-∂ᵢ(aⁱʲ ∂ⱼu) = 0`, with `a`
measurable and uniformly elliptic, has a precise representative which is `α`-Hölder on
`B(x₀, r)` with constant `C r^{-α} r^{-n/2} ‖u‖_{L²(B(x₀, 2r))}`. In dimension one the exponent is
`α = 1`, whatever the ratio: a weak solution of `-(a u')' = 0` has constant flux `a u' = k`, so
`u' = k / a` is bounded and `u` is Lipschitz. This file proves the scale-invariant form of that
statement, with an explicit constant and on the whole ball on which the equation holds.

The main theorem is
`TauCeti.PDE.lipschitzOnWith_preciseRepresentative_of_isUniformlyEllipticAE`: on the Euclidean
line, if `u ∈ H¹(Ω)` is a weak solution of `-(a u')' = 0` on `Ω ⊇ B(x₀, R)` and `a` is
inverse-coercive with constants `λ, Λ` on `B(x₀, R)`, then the precise representative of `u` is
Lipschitz on `B(x₀, R)` with constant `(Λ / λ) √(3 ‖u‖²_{L²(B(x₀, R))} / (2 R³))`. The proof
transfers `u` to the real interval `(x₀ 0 - R, x₀ 0 + R)`, where its continuous representative
`ū`, which is the precise representative on the ball
(`TauCeti.PDE.eqOn_preciseRepresentative_value_intervalDomain`), has the slope bounds
`|k| / Λ (z - y) ≤ |ū z - ū y| ≤ |k| / λ (z - y)` for `y ≤ z`, with `k` the flux
(`TauCeti.PDE.exists_abs_intervalRepresentativeL_sub_mem_Icc`).

The constant is `C R^{-1} R^{-1/2} ‖u‖_{L²(B(x₀, R))}` with `C = √(3/2) Λ / λ`, the form of De
Giorgi's estimate with `α = 1` and `n = 1`. Applied with `R = 2r` and restricted to `B(x₀, r)`, it
is De Giorgi's estimate on `B(x₀, r)` with exponent `1` and constant
`(√3 / 4) (Λ / λ) r^{-1} r^{-1/2} ‖u‖_{L²(B(x₀, 2r))}`.

The bound on the flux comes from the lower slope bound: the increments of `ū` across the centre
`c` of the ball satisfy `|ū (c + s) - ū (c - s)| ≥ 2 |k| s / Λ`, so
`ū (c + s)² + ū (c - s)² ≥ 2 k² s² / Λ²`, and integrating over `0 ≤ s ≤ R` gives
`‖u‖²_{L²(B(x₀, R))} ≥ 2 k² R³ / (3 Λ²)`. For `a = 1` and `u(x) = x 0 - x₀ 0` the Lipschitz
constant of `u` and the bound are both `1`, so the factor `√(3/2)` cannot be lowered when `Λ = λ`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.22 (De Giorgi's theorem).
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Section 8.4
  (one-dimensional boundary value problems).
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped Distributions ENNReal NNReal

namespace TauCeti

namespace PDE

/-- If a continuous function `w` has increments `|w z - w y| ≥ κ (z - y)` for `y ≤ z` in
`[c - R, c + R]`, with `R > 0`, then `κ ≤ √(3 ∫_{c-R}^{c+R} w² / (2 R³))`. Indeed
`w (c + s)² + w (c - s)² ≥ (w (c + s) - w (c - s))² / 2 ≥ 2 κ² s²`, and integrating over
`0 ≤ s ≤ R` gives `∫_{c-R}^{c+R} w² ≥ 2 κ² R³ / 3`. -/
private theorem le_sqrt_integral_sq_of_mul_le_abs_sub {w : ℝ → ℝ} (hw : Continuous w)
    {c R κ : ℝ} (hR : 0 < R)
    (h : ∀ y ∈ Icc (c - R) (c + R), ∀ z ∈ Icc (c - R) (c + R), y ≤ z →
      κ * (z - y) ≤ |w z - w y|) :
    κ ≤ √(3 * (∫ t in (c - R)..(c + R), w t ^ 2) / (2 * R ^ 3)) := by
  rcases lt_or_ge κ 0 with hκ | hκ
  · exact hκ.le.trans (Real.sqrt_nonneg _)
  have hp : Continuous fun s => w (c + s) ^ 2 := by fun_prop
  have hm : Continuous fun s => w (c - s) ^ 2 := by fun_prop
  -- Fold the integral about the centre `c`.
  have hfold : ∫ t in (c - R)..(c + R), w t ^ 2 =
      ∫ s in (0 : ℝ)..R, (w (c + s) ^ 2 + w (c - s) ^ 2) := by
    rw [intervalIntegral.integral_add (hp.intervalIntegrable _ _) (hm.intervalIntegrable _ _),
      intervalIntegral.integral_comp_add_left (fun t => w t ^ 2),
      intervalIntegral.integral_comp_sub_left (fun t => w t ^ 2), add_zero, sub_zero]
    exact (intervalIntegral.integral_add_adjacent_intervals ((hw.pow 2).intervalIntegrable _ _)
      ((hw.pow 2).intervalIntegrable _ _)).symm.trans (add_comm _ _)
  have hint : 2 * κ ^ 2 * R ^ 3 / 3 ≤ ∫ t in (c - R)..(c + R), w t ^ 2 := by
    rw [hfold]
    calc 2 * κ ^ 2 * R ^ 3 / 3 = ∫ s in (0 : ℝ)..R, 2 * κ ^ 2 * s ^ 2 := by
          simp [integral_pow]
          ring
      _ ≤ _ := by
          refine intervalIntegral.integral_mono_on hR.le
            ((by fun_prop : Continuous fun s : ℝ => 2 * κ ^ 2 * s ^ 2).intervalIntegrable _ _)
            ((hp.add hm).intervalIntegrable _ _) fun s hs => ?_
          have hs' := h (c - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (c + s)
            ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith [hs.1])
          have h2 : (2 * κ * s) ^ 2 ≤ (w (c + s) - w (c - s)) ^ 2 := by
            rw [← sq_abs (w (c + s) - w (c - s))]
            exact pow_le_pow_left₀ (by have := hs.1; positivity) (by linarith) 2
          nlinarith [sq_nonneg (w (c + s) + w (c - s))]
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **The precise representative on an interval domain.** For `u ∈ W^{1,p}(Ω)` on an open set `Ω`
of the Euclidean line containing the interval domain `(c₀, c₁)`, the precise representative of `u`
on `(c₀, c₁)` is the continuous representative of the transfer of `u` to the real interval
`(c₀, c₁)`, read at the coordinate `x 0`. -/
theorem eqOn_preciseRepresentative_value_intervalDomain {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {c₀ c₁ : ℝ} (hc : c₀ < c₁)
    (hB : intervalDomain c₀ c₁ ≤ Omega) (u : W1p volume Omega p) :
    EqOn (preciseRepresentative volume (W1p.value u))
      (fun x => W1p.intervalRepresentativeL hc (intervalDomainEquivL c₀ c₁ p (W1p.restrictL hB u))
        (projIcc c₀ c₁ hc.le (x 0)))
      (intervalDomain c₀ c₁) := by
  set v := intervalDomainEquivL c₀ c₁ p (W1p.restrictL hB u)
  have : IsFiniteMeasure
      (volume.restrict (intervalDomain c₀ c₁ : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict.2
      ((isBounded_intervalDomain (a := c₀) (b := c₁)).measure_lt_top (μ := volume)).ne
  refine eqOn_preciseRepresentative_of_continuousOn (intervalDomain c₀ c₁).isOpen
    (IntegrableOn.locallyIntegrableOn ((Lp.memLp (W1p.value u)).mono_measure
      (Measure.restrict_mono hB le_rfl) |>.integrable Fact.out)) ?_
    ((W1p.continuous_intervalRepresentativeL_projIcc hc v).comp (by fun_prop)).continuousOn
  filter_upwards [W1p.value_restrictL_ae hB u, value_intervalDomainEquivL_symm_ae_comp
    (W1p.value_ae_eq_intervalRepresentativeL hc v)] with x h1 h2
  rw [← h1, ← (intervalDomainEquivL c₀ c₁ p).symm_apply_apply (W1p.restrictL hB u), h2]

/-- The transfer of a weak solution of `-(a u')' = 0` on the line, with `a` inverse-coercive with
constants `λ, Λ` on `B(x₀, R)`, to the real interval `(x₀ 0 - R, x₀ 0 + R)` has the slope bounds of
`TauCeti.PDE.exists_abs_intervalRepresentativeL_sub_mem_Icc`. -/
private theorem exists_abs_intervalRepresentativeL_restrictL_sub_mem_Icc
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {u : W1p volume Omega 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ} {lam Lam : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 1)} {R : ℝ}
    (h : IsUniformlyEllipticAE volume (ball x₀ R) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (ball x₀ R)))
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) = 0)
    (hx : x₀ 0 - R < x₀ 0 + R) (hB : intervalDomain (x₀ 0 - R) (x₀ 0 + R) ≤ Omega) :
    ∃ k : ℝ, ∀ y ∈ Icc (x₀ 0 - R) (x₀ 0 + R), ∀ z ∈ Icc (x₀ 0 - R) (x₀ 0 + R), y ≤ z →
      |W1p.intervalRepresentativeL hx (intervalDomainEquivL _ _ 2 (W1p.restrictL hB u))
          (projIcc _ _ hx.le z) -
        W1p.intervalRepresentativeL hx (intervalDomainEquivL _ _ 2 (W1p.restrictL hB u))
          (projIcc _ _ hx.le y)| ∈ Icc (|k| / Lam * (z - y)) (|k| / lam * (z - y)) := by
  have hmp := measurePreserving_lineEquiv_restrict (a := x₀ 0 - R) (b := x₀ 0 + R)
  rw [coe_intervalDomain_sub_add_eq_ball] at hmp
  -- The coefficient `a₀₀` read along the line is measurable and lies between `λ` and `Λ`.
  have haI : AEStronglyMeasurable (fun t => a (lineEquiv t) 0 0)
      (volume.restrict (Ioo (x₀ 0 - R) (x₀ 0 + R))) :=
    (by fun_prop : Continuous fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0).comp_aestronglyMeasurable
      (ha.comp_measurePreserving hmp)
  have haM : ∀ᵐ t ∂volume.restrict (Ioo (x₀ 0 - R) (x₀ 0 + R)),
      lam ≤ a (lineEquiv t) 0 0 ∧ a (lineEquiv t) 0 0 ≤ Lam := by
    refine hmp.quasiMeasurePreserving.ae (p := fun x => lam ≤ a x 0 0 ∧ a x 0 0 ≤ Lam) ?_
    filter_upwards [h.ae_bounds, h.ae_upper_bound] with x hx₁ hx₂
    refine ⟨?_, (le_abs_self _).trans ?_⟩
    · simpa [Matrix.mulVec_single] using hx₁.1 (EuclideanSpace.single 0 1)
    · simpa [Matrix.mulVec_single] using
        hx₂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  -- The transfer solves `-(a₀₀ v')' = 0` on the real interval.
  obtain ⟨k, hk⟩ := exists_abs_intervalRepresentativeL_sub_mem_Icc (u := intervalDomainEquivL _ _ 2
      (W1p.restrictL hB u)) hx h.pos haI haM fun φ => by
    simpa using setIntegral_mul_gradient_mul_deriv_eq_sub hB (G := 0) (f := 0)
      (fun ψ => by simp [hu ψ]) φ
  refine ⟨k, fun y hy z hz hyz => ?_⟩
  simpa only [projIcc_of_mem hx.le hy, projIcc_of_mem hx.le hz] using hk ⟨y, hy⟩ ⟨z, hz⟩ hyz

/-- The `L²` norm of `u ∈ H¹(Ω)` on a ball `B(x₀, R) ⊆ Ω` of the Euclidean line is the `L²` norm on
`[x₀ 0 - R, x₀ 0 + R]` of the continuous representative of the transfer of `u` to the real
interval. -/
private theorem setIntegral_ball_value_sq_eq_intervalIntegral
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} (u : W1p volume Omega 2)
    {x₀ : EuclideanSpace ℝ (Fin 1)} {R : ℝ} (hx : x₀ 0 - R < x₀ 0 + R)
    (hB : intervalDomain (x₀ 0 - R) (x₀ 0 + R) ≤ Omega) :
    ∫ x in ball x₀ R, W1p.value u x ^ 2 = ∫ t in (x₀ 0 - R)..(x₀ 0 + R),
      W1p.intervalRepresentativeL hx (intervalDomainEquivL _ _ 2 (W1p.restrictL hB u))
        (projIcc _ _ hx.le t) ^ 2 := by
  rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
    ← coe_intervalDomain_sub_add_eq_ball, setIntegral_intervalDomain_eq_setIntegral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hx
      (intervalDomainEquivL _ _ 2 (W1p.restrictL hB u)),
    value_intervalDomainEquivL_ae (W1p.restrictL hB u),
    measurePreserving_lineEquiv_restrict.quasiMeasurePreserving.ae
      (W1p.value_restrictL_ae hB u)] with t h1 h2 h3
  rw [← h3, ← h2, h1]

/-- **De Giorgi's theorem on the line, with exponent `1`.** Let `u ∈ H¹(Ω)` be a weak solution of
`-(a u')' = 0` on an open set `Ω` of the Euclidean line, tested against the test functions of `Ω`,
let `B(x₀, R) ⊆ Ω`, and let the `1 × 1` coefficient `a` be measurable and inverse-coercive with
constants `λ, Λ` on `B(x₀, R)`, that is `λ ≤ a ≤ Λ` almost everywhere there. Then the precise
representative of `u` is Lipschitz on `B(x₀, R)` with constant

`(Λ / λ) √(3 ‖u‖²_{L²(B(x₀, R))} / (2 R³))`,

that is `C R^{-1} R^{-1/2} ‖u‖_{L²(B(x₀, R))}` with `C = √(3/2) Λ / λ`. This is De Giorgi's
estimate (`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_isUniformlyEllipticAE`) in
dimension one with the exponent `α = 1`, on the whole ball. -/
theorem lipschitzOnWith_preciseRepresentative_of_isUniformlyEllipticAE
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {u : W1p volume Omega 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ} {lam Lam : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 1)} {R : ℝ}
    (h : IsUniformlyEllipticAE volume (ball x₀ R) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (ball x₀ R))) (hR : ball x₀ R ⊆ Omega)
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) = 0) :
    LipschitzOnWith
      (Lam / lam * √(3 * (∫ x in ball x₀ R, W1p.value u x ^ 2) / (2 * R ^ 3))).toNNReal
      (preciseRepresentative volume (W1p.value u)) (ball x₀ R) := by
  rcases le_or_gt R 0 with hR0 | hR0
  · rw [ball_eq_empty.2 hR0]
    exact lipschitzOnWith_empty _ _
  have hx : x₀ 0 - R < x₀ 0 + R := by linarith
  have hBr := coe_intervalDomain_sub_add_eq_ball x₀ R
  have hB : intervalDomain (x₀ 0 - R) (x₀ 0 + R) ≤ Omega := fun x hx' => hR (hBr ▸ hx')
  have heq := eqOn_preciseRepresentative_value_intervalDomain hx hB u
  have hBr' : ∀ z ∈ ball x₀ R, z ∈ (intervalDomain (x₀ 0 - R) (x₀ 0 + R) : Set _) :=
    fun z hz => by rwa [hBr]
  -- The slope bounds for the continuous representative `w` on `[x₀ 0 - R, x₀ 0 + R]`.
  obtain ⟨k, hw⟩ := exists_abs_intervalRepresentativeL_restrictL_sub_mem_Icc h ha hu hx hB
  -- The `L²` norm of `u` on the ball bounds the flux, hence the slope `|k| / λ` of `w`.
  have hκ := le_sqrt_integral_sq_of_mul_le_abs_sub
    (W1p.continuous_intervalRepresentativeL_projIcc hx _) hR0 fun y hy z hz hyz =>
      (hw y hy z hz hyz).1
  rw [← setIntegral_ball_value_sq_eq_intervalIntegral u hx hB] at hκ
  have hK : |k| / lam ≤
      Lam / lam * √(3 * (∫ x in ball x₀ R, W1p.value u x ^ 2) / (2 * R ^ 3)) := by
    calc |k| / lam = Lam / lam * (|k| / Lam) := by field_simp [(h.pos.trans_le h.le).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hκ (div_nonneg (h.pos.trans_le h.le).le h.pos.le)
  have hmem : ∀ z ∈ ball x₀ R, z 0 ∈ Icc (x₀ 0 - R) (x₀ 0 + R) := fun z hz =>
    Ioo_subset_Icc_self (by simpa using hBr' z hz)
  refine LipschitzOnWith.of_dist_le_mul fun x hx' y hy' => ?_
  rw [heq (hBr' x hx'), heq (hBr' y hy'),
    Real.coe_toNNReal _ ((div_nonneg (abs_nonneg k) h.pos.le).trans hK),
    ← lineEquiv.symm.dist_map x y, lineEquiv_symm_apply, lineEquiv_symm_apply, Real.dist_eq,
    Real.dist_eq]
  rcases le_total (y 0) (x 0) with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.2 hxy)]
    exact (hw _ (hmem y hy') _ (hmem x hx') hxy).2.trans
      (mul_le_mul_of_nonneg_right hK (sub_nonneg.2 hxy))
  · rw [abs_sub_comm, abs_sub_comm (x 0), abs_of_nonneg (sub_nonneg.2 hxy)]
    exact (hw _ (hmem x hx') _ (hmem y hy') hxy).2.trans
      (mul_le_mul_of_nonneg_right hK (sub_nonneg.2 hxy))

end PDE

end TauCeti
