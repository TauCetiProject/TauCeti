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
import TauCeti.Analysis.PDE.Regularity.Interval
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

/-!
# De Giorgi's theorem on the line

De Giorgi's theorem
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_isUniformlyEllipticAE`) gives, in
every dimension `n`, an exponent `α ∈ (0, 1]` depending only on `n` and the ellipticity ratio
`Λ / λ` such that every weak solution `u ∈ H¹(B(x₀, 2r))` of `-∂ᵢ(aⁱʲ ∂ⱼu) = 0`, with `a`
measurable and uniformly elliptic, has a precise representative which is `α`-Hölder on
`B(x₀, r)` with constant `C r^{-α} r^{-n/2} ‖u‖_{L²(B(x₀, 2r))}`. In dimension one the exponent is
`α = 1`, whatever the ratio: a weak solution of `-(a u')' = 0` has constant flux `a u' = k`, so
`u' = k / a` is bounded and `u` is Lipschitz. This file proves the scale-invariant form of that
statement, with an explicit constant and on the whole ball on which the equation holds, and a
Hölder estimate for the equation with a right-hand side (see the section below).

For the homogeneous equation, the main theorem is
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

## The equation with lower-order terms and a right-hand side

De Giorgi's estimate for `-∂ᵢ(aⁱʲ ∂ⱼu) + bⁱ ∂ᵢu + c u = f + ∂ᵢFⁱ` in dimension `n` asks for
`f ∈ Lʳ`, `r > n/2`, and `F ∈ L^q`, `q > n`, with the Hölder exponent limited by the Morrey gains
`2 - n/r` and `1 - n/q`, and with bounded `b` and `c` entering through `β R / λ` and `γ R² / λ`.
On the line the admissible data are `f ∈ L¹` and `F ∈ Lˢ`, `s ≥ 1`. The theorem
`holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_isUniformlyEllipticAE`
covers every `1 ≤ s ≤ ∞`: if `u ∈ H¹(Ω)` solves `-(a u')' + b u' + c u = f + F'` on
`Ω ⊇ B(x₀, R)`, tested against the test functions of `Ω`, with `a` inverse-coercive with constants
`λ, Λ`, `‖b‖ ≤ β` and `|c| ≤ γ` on the ball, and `f ∈ L¹` and `F ∈ Lˢ` there, then the precise
representative of `u` is `α`-Hölder on `B(x₀, R/2)`, `α = 1 - 1/s`, with constant

`(3 Λ / λ + 2 β R / λ + 2 γ R² / λ + 2) exp (2 β R / λ)`
`  R^{-α} (‖u‖_{L²(B(x₀, R))} / √R + (R ‖f‖_{L¹} + R^α ‖F‖_{Lˢ}) / λ)`,

the norms of `f` and `F` being taken on `B(x₀, R)`. Neither smallness of `β R / λ` nor a sign of
`c` is needed. For `b = 0` and `c = 0` the constant is `(3 Λ / λ + 2) R^{-α} (…)`
(`TauCeti.PDE.holderOnWith_preciseRepresentative_of_memLp_add_divergence_of_isUniformlyEllipticAE`).
The exponent is the Morrey gain `1 - 1/s` of `F` itself, the best possible: for `a = 1`, `b = 0`,
`c = 0` and `f = 0` a solution is a primitive of `-F` plus an affine function. The gain
`2 - 1/r ≥ 1` of `f` imposes no restriction.

The proof works on a subinterval `(y, z)` of the ball containing `B(x₀, R/2)`, whose endpoints are
chosen where `u²` is at most its mean square over an end interval of length `R/2`, hence at most
`2 ‖u‖²_{L²(B(x₀, R))} / R`, so that
`|u(z) - u(y)| ≤ 3 ‖u‖_{L²(B(x₀, R))} / √R`, and `R ≤ z - y ≤ 2R`. On `(y, z)` the mass term is
moved to the datum: `u` solves `-(a u')' + b u' = (f - c u) + F'`, and
`‖c u‖_{L¹(y, z)} ≤ 2 γ R ‖u‖_{L²(B(x₀, R))} / √R` by the Cauchy–Schwarz inequality. Grönwall's
inequality for the first integral `a u' + F` then bounds the increments of `u` by its endpoint
values and the data
(`TauCeti.PDE.abs_intervalRepresentativeL_sub_le_of_forall_integral_eq_drift`), the drift costing
only the factor `exp (β (z - y) / λ)`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.22 (De Giorgi's theorem).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.24 (De Giorgi's theorem with a right-hand side).
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Section 8.4
  (one-dimensional boundary value problems).
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped Distributions ENNReal NNReal Gradient InnerProductSpace

namespace TauCeti

namespace PDE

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

/-- On an interval domain `(y, z)` inside a ball `B(x₀, R)` of the line on which `a` is
inverse-coercive with constants `λ, Λ`, the entry `a₀₀` read along `(y, z)` lies between `λ` and
`Λ` almost everywhere. -/
private theorem ae_le_apply_lineEquiv_zero_zero_and_le
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ} {lam Lam : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 1)} {R y z : ℝ}
    (h : IsUniformlyEllipticAE volume (ball x₀ R) a lam Lam)
    (hJ : (intervalDomain y z : Set (EuclideanSpace ℝ (Fin 1))) ⊆ ball x₀ R) :
    ∀ᵐ t ∂volume.restrict (Ioo y z), lam ≤ a (lineEquiv t) 0 0 ∧ a (lineEquiv t) 0 0 ≤ Lam := by
  refine measurePreserving_lineEquiv_restrict.quasiMeasurePreserving.ae
    (p := fun x => lam ≤ a x 0 0 ∧ a x 0 0 ≤ Lam) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hJ h.ae_bounds,
    ae_restrict_of_ae_restrict_of_subset hJ h.ae_upper_bound] with x hx₁ hx₂
  refine ⟨?_, (le_abs_self _).trans ?_⟩
  · simpa [Matrix.mulVec_single] using hx₁.1 (EuclideanSpace.single 0 1)
  · simpa [Matrix.mulVec_single] using
      hx₂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)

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
  have hBr := coe_intervalDomain_sub_add_eq_ball x₀ R
  have hmp := measurePreserving_lineEquiv_restrict (a := x₀ 0 - R) (b := x₀ 0 + R)
  rw [hBr] at hmp
  -- The coefficient `a₀₀` read along the line is measurable and lies between `λ` and `Λ`.
  have haI : AEStronglyMeasurable (fun t => a (lineEquiv t) 0 0)
      (volume.restrict (Ioo (x₀ 0 - R) (x₀ 0 + R))) :=
    (by fun_prop : Continuous fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0).comp_aestronglyMeasurable
      (ha.comp_measurePreserving hmp)
  have haM := ae_le_apply_lineEquiv_zero_zero_and_le h hBr.le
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
  have hκ := intervalIntegral.le_sqrt_integral_sq_of_mul_le_abs_sub
    (((W1p.continuous_intervalRepresentativeL_projIcc hx _).pow 2).intervalIntegrable _ _)
    hR0 fun y hy z hz hyz => (hw y hy z hz hyz).1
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

/-! ### The equation with lower-order terms and a right-hand side -/

/-- For `c₀ ≤ y < z ≤ c₁`, the continuous representatives of the transfers of `u` to the real
intervals `(c₀, c₁)` and `(y, z)` agree on `[y, z]`. -/
theorem intervalRepresentativeL_eq_intervalRepresentativeL_projIcc {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} (u : W1p volume Omega p) {c₀ c₁ y z : ℝ}
    (hc : c₀ < c₁) (hyz : y < z) (hB : intervalDomain c₀ c₁ ≤ Omega)
    (hJ : intervalDomain y z ≤ Omega) (hy : c₀ ≤ y) (hz : z ≤ c₁) (t : Icc y z) :
    W1p.intervalRepresentativeL hyz (intervalDomainEquivL y z p (W1p.restrictL hJ u)) t =
      W1p.intervalRepresentativeL hc (intervalDomainEquivL c₀ c₁ p (W1p.restrictL hB u))
        (projIcc c₀ c₁ hc.le t) := by
  -- Both are the precise representative of `u` on `(y, z)`, and continuous on `[y, z]`.
  have heq : EqOn
      (fun t => W1p.intervalRepresentativeL hyz (intervalDomainEquivL y z p (W1p.restrictL hJ u))
        (projIcc y z hyz.le t))
      (fun t => W1p.intervalRepresentativeL hc (intervalDomainEquivL c₀ c₁ p (W1p.restrictL hB u))
        (projIcc c₀ c₁ hc.le t)) (Ioo y z) := fun t ht => by
    have h₁ := eqOn_preciseRepresentative_value_intervalDomain hyz hJ u
      (show lineEquiv t ∈ intervalDomain y z by simpa using ht)
    have h₂ := eqOn_preciseRepresentative_value_intervalDomain hc hB u
      (show lineEquiv t ∈ intervalDomain c₀ c₁ by
        simpa using (⟨hy.trans_lt ht.1, ht.2.trans_le hz⟩ : t ∈ Ioo c₀ c₁))
    simp only [lineEquiv_apply_zero] at h₁ h₂
    exact h₁.symm.trans h₂
  have := heq.of_subset_closure
    (W1p.continuous_intervalRepresentativeL_projIcc hyz _).continuousOn
    (W1p.continuous_intervalRepresentativeL_projIcc hc _).continuousOn Ioo_subset_Icc_self
    (closure_Ioo hyz.ne).ge t.property
  simpa [projIcc_of_mem hyz.le t.property] using this

/-- Inside `(c - R, c + R)`, the continuous representative `ū` of the transfer of `u` to that
interval takes, on each of the two end intervals of length `R / 2`, a value `ū y` with
`ū y² ≤ 2 ‖u‖²_{L²(B(x₀, R))} / R`. So `|ū z - ū y| ≤ 3 √(‖u‖²_{L²(B(x₀, R))} / R)` for such
`y < c - R / 2` and `z > c + R / 2`. -/
private theorem exists_mem_Ioo_mem_Ioo_abs_sub_le
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} (u : W1p volume Omega 2)
    {x₀ : EuclideanSpace ℝ (Fin 1)} {R : ℝ} (hR : 0 < R) (hx : x₀ 0 - R < x₀ 0 + R)
    (hB : intervalDomain (x₀ 0 - R) (x₀ 0 + R) ≤ Omega) :
    ∃ y ∈ Ioo (x₀ 0 - R) (x₀ 0 - R / 2), ∃ z ∈ Ioo (x₀ 0 + R / 2) (x₀ 0 + R),
      |W1p.intervalRepresentativeL hx (intervalDomainEquivL _ _ 2 (W1p.restrictL hB u))
          (projIcc _ _ hx.le z) -
        W1p.intervalRepresentativeL hx (intervalDomainEquivL _ _ 2 (W1p.restrictL hB u))
          (projIcc _ _ hx.le y)| ≤ 3 * √((∫ x in ball x₀ R, W1p.value u x ^ 2) / R) := by
  set g : ℝ → ℝ := fun t => W1p.intervalRepresentativeL hx
    (intervalDomainEquivL _ _ 2 (W1p.restrictL hB u)) (projIcc _ _ hx.le t)
  have hg : Continuous g := W1p.continuous_intervalRepresentativeL_projIcc hx _
  set N := ∫ x in ball x₀ R, W1p.value u x ^ 2 with hN
  -- On an interval `(p, q) ⊆ (c - R, c + R)` of length `R / 2`, `g²` is somewhere at most its
  -- mean, hence at most `2 N / R`.
  have hsmall : ∀ {p q : ℝ}, x₀ 0 - R ≤ p → q ≤ x₀ 0 + R → q - p = R / 2 →
      ∃ y ∈ Ioo p q, |g y| ≤ √2 * √(N / R) := by
    intro p q hp hq hpq
    have hint : IntegrableOn (fun t => g t ^ 2) (Ioo p q) :=
      (hg.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hpq' : p < q := by linarith
    obtain ⟨y, hy, hle⟩ := exists_le_setAverage (by simp [hpq']) measure_Ioo_lt_top.ne hint
    refine ⟨y, hy, ?_⟩
    rw [setAverage_eq, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith), hpq,
      le_inv_mul_iff₀ (by positivity)] at hle
    have hNI : ∫ t in Ioo p q, g t ^ 2 ≤ N := by
      rw [hN, setIntegral_ball_value_sq_eq_intervalIntegral u hx hB,
        intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set ((hg.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_of_all _ fun t => sq_nonneg (g t)) (Ioo_subset_Ioo hp hq).eventuallySubset
    rw [← Real.sqrt_mul zero_le_two, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_div_assoc', le_div_iff₀ hR]
    nlinarith
  obtain ⟨y, hy, hgy⟩ := hsmall (p := x₀ 0 - R) (q := x₀ 0 - R / 2) le_rfl (by linarith)
    (by ring)
  obtain ⟨z, hz, hgz⟩ := hsmall (p := x₀ 0 + R / 2) (q := x₀ 0 + R) (by linarith) le_rfl
    (by ring)
  refine ⟨y, hy, z, hz, ?_⟩
  have h2 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hn := Real.sqrt_nonneg (N / R)
  calc |g z - g y| ≤ |g z| + |g y| := abs_sub _ _
    _ ≤ √2 * √(N / R) + √2 * √(N / R) := add_le_add hgz hgy
    _ ≤ 3 * √(N / R) := by nlinarith

/-- The weak equation `-(a u')' + b u' + c u = f + F'` on the line, tested against the test
function `x ↦ φ (x 0)` on `Ω` of a test function `φ` on a real interval `(y, z)` whose interval
domain lies in `Ω`, read on `(y, z)` in terms of the transfer `v` of `u`:
`∫ φ' a₀₀ v' + (b₀ v' + c v) φ = ∫ f φ - ∫ F₀ φ'`. -/
private theorem setIntegral_add_eq_sub_lowerOrder
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {u : W1p volume Omega 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {b F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {c f : EuclideanSpace ℝ (Fin 1) → ℝ} {y z : ℝ} (hJ : intervalDomain y z ≤ Omega)
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, f x * φ x) -
        ∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ)
    (φ : 𝓓(⟨Ioo y z, isOpen_Ioo⟩, ℝ)) :
    ∫ t in Ioo y z, (deriv φ t * (a (lineEquiv t) 0 0 *
        W1p.gradient (intervalDomainEquivL y z 2 (W1p.restrictL hJ u)) t) +
        (b (lineEquiv t) 0 * W1p.gradient (intervalDomainEquivL y z 2 (W1p.restrictL hJ u)) t +
          c (lineEquiv t) * W1p.value (intervalDomainEquivL y z 2 (W1p.restrictL hJ u)) t) *
            φ t) =
      (∫ t in Ioo y z, f (lineEquiv t) * φ t) - ∫ t in Ioo y z, F (lineEquiv t) 0 * deriv φ t := by
  -- The test function `x ↦ φ (x 0)` on `Ω`, supported in the interval domain.
  obtain ⟨ψ, hψ⟩ := exists_testFunction_eq_comp_apply_zero hJ φ
  have hgψ : ∀ x, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x 0 = deriv φ (x 0) := fun x => by
    rw [hψ, gradient_comp_apply_zero, lineEquiv_apply_zero]
  have hφ0 : ∀ t ∉ Ioo y z, φ t = 0 ∧ deriv φ t = 0 := fun t ht => by
    have ht' : t ∉ tsupport (φ : ℝ → ℝ) := fun h => ht (φ.tsupport_subset h)
    exact ⟨image_eq_zero_of_notMem_tsupport ht',
      Function.notMem_support.1 fun h => ht' (support_deriv_subset h)⟩
  -- Both sides only see the interval domain, where `ψ = φ (· 0)`.
  have hG : ∫ x in Omega, ⟪F x, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
      ∫ t in Ioo y z, F (lineEquiv t) 0 * deriv φ t := by
    have hin : ∀ x, ⟪F x, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ = F x 0 * deriv φ (x 0) :=
      fun x => by simp only [PiLp.inner_apply, Fin.sum_univ_one, hgψ, Real.inner_apply]
    simp_rw [hin]
    rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem
      Omega.isOpen.measurableSet hJ fun x hx => by simp [(hφ0 _ hx).2]]
    simp
  have hf : ∫ x in Omega, f x * ψ x = ∫ t in Ioo y z, f (lineEquiv t) * φ t := by
    rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem
      Omega.isOpen.measurableSet hJ fun x hx => by simp [hψ, (hφ0 _ hx).1]]
    simp [hψ]
  have h := hu ψ
  rw [energyFormH1_def, hG, hf] at h
  rw [← h]
  symm
  calc _ = ∫ x in Omega, (deriv φ (x 0) * (a x 0 0 * W1p.gradient u x 0) +
        (b x 0 * W1p.gradient u x 0 + c x * W1p.value u x) * φ (x 0)) := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ,
          W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ] with x hx hx'
        simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
          W1p.gradient_ofTestFunctionₗ, hx, hx', matrixBilinearForm_fin_one_apply, hgψ,
          PiLp.inner_apply, Fin.sum_univ_one, Real.inner_apply]
        simp only [hψ]
        ring
    _ = ∫ t in Ioo y z, (deriv φ t * (a (lineEquiv t) 0 0 * W1p.gradient u (lineEquiv t) 0) +
        (b (lineEquiv t) 0 * W1p.gradient u (lineEquiv t) 0 +
          c (lineEquiv t) * W1p.value u (lineEquiv t)) * φ t) := by
        rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem Omega.isOpen.measurableSet hJ
          fun x hx => by simp [(hφ0 _ hx).1, (hφ0 _ hx).2]]
        simp
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [gradient_intervalDomainEquivL_restrictL_ae hJ u,
          value_intervalDomainEquivL_ae_comp (W1p.value_restrictL_ae hJ u)] with t h1 h2
        rw [h1, h2]

/-- The transfer of a weak solution of `-(a u')' + b u' + c u = f + F'` on the line to a real
interval `(y, z)` whose interval domain lies in `Ω`, with `a₀₀`, `b₀` and `c` bounded along
`(y, z)`, solves `-(a₀₀ v')' + b₀ v' = (f - c v) + F₀'` there. -/
private theorem setIntegral_mul_gradient_mul_deriv_eq_sub_lowerOrder
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {u : W1p volume Omega 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {b F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {c f : EuclideanSpace ℝ (Fin 1) → ℝ} {Lam beta gamma y z : ℝ}
    (hJ : intervalDomain y z ≤ Omega)
    (haI : AEStronglyMeasurable (fun t => a (lineEquiv t) 0 0) (volume.restrict (Ioo y z)))
    (haB : ∀ᵐ t ∂volume.restrict (Ioo y z), |a (lineEquiv t) 0 0| ≤ Lam)
    (hbI : AEStronglyMeasurable (fun t => b (lineEquiv t) 0) (volume.restrict (Ioo y z)))
    (hbB : ∀ᵐ t ∂volume.restrict (Ioo y z), |b (lineEquiv t) 0| ≤ beta)
    (hcI : AEStronglyMeasurable (fun t => c (lineEquiv t)) (volume.restrict (Ioo y z)))
    (hcB : ∀ᵐ t ∂volume.restrict (Ioo y z), |c (lineEquiv t)| ≤ gamma)
    (hfI : IntegrableOn (fun t => f (lineEquiv t)) (Ioo y z))
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, f x * φ x) -
        ∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ)
    (φ : 𝓓(⟨Ioo y z, isOpen_Ioo⟩, ℝ)) :
    ∫ t in Ioo y z, a (lineEquiv t) 0 0 *
        W1p.gradient (intervalDomainEquivL y z 2 (W1p.restrictL hJ u)) t * deriv φ t =
      (∫ t in Ioo y z, (f (lineEquiv t) - c (lineEquiv t) *
          W1p.value (intervalDomainEquivL y z 2 (W1p.restrictL hJ u)) t -
          b (lineEquiv t) 0 * W1p.gradient (intervalDomainEquivL y z 2 (W1p.restrictL hJ u)) t) *
            φ t) - ∫ t in Ioo y z, F (lineEquiv t) 0 * deriv φ t := by
  set v := intervalDomainEquivL y z 2 (W1p.restrictL hJ u)
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo y z, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo y z
  have : IsFiniteMeasure (volume.restrict (Ioo y z)) := Real.isFiniteMeasure_restrict_Ioo y z
  have h := setIntegral_add_eq_sub_lowerOrder hJ hu φ
  -- Integrability of the three terms on `(y, z)`, the test function and its derivative being
  -- bounded.
  obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨Cφ', hCφ'⟩ := (φ.contDiff.continuous_deriv (by simp)).bounded_above_of_compact_support
    φ.hasCompactSupport.deriv
  have hw : IntegrableOn (W1p.gradient v) (Ioo y z) :=
    (Lp.memLp (W1p.gradient v)).integrable one_le_two
  have hv : IntegrableOn (W1p.value v) (Ioo y z) := (Lp.memLp (W1p.value v)).integrable one_le_two
  have hφm : AEStronglyMeasurable (fun t => φ t) (volume.restrict (Ioo y z)) :=
    φ.continuous.aestronglyMeasurable
  have hφ'm : AEStronglyMeasurable (fun t => deriv φ t) (volume.restrict (Ioo y z)) :=
    (φ.contDiff.continuous_deriv (by simp)).aestronglyMeasurable
  have h1 : IntegrableOn (fun t => deriv φ t * (a (lineEquiv t) 0 0 * W1p.gradient v t))
      (Ioo y z) :=
    (hw.bdd_mul haI (haB.mono fun t ht => by rwa [Real.norm_eq_abs])).bdd_mul hφ'm
      (ae_of_all _ fun t => hCφ' t)
  have hbw : IntegrableOn (fun t => b (lineEquiv t) 0 * W1p.gradient v t) (Ioo y z) :=
    hw.bdd_mul hbI (hbB.mono fun t ht => by rwa [Real.norm_eq_abs])
  have hcv : IntegrableOn (fun t => c (lineEquiv t) * W1p.value v t) (Ioo y z) :=
    hv.bdd_mul hcI (hcB.mono fun t ht => by rwa [Real.norm_eq_abs])
  have h2 : IntegrableOn (fun t => (b (lineEquiv t) 0 * W1p.gradient v t +
      c (lineEquiv t) * W1p.value v t) * φ t) (Ioo y z) :=
    (hbw.add hcv).mul_bdd hφm (ae_of_all _ fun t => hCφ t)
  have h3 : IntegrableOn (fun t => f (lineEquiv t) * φ t) (Ioo y z) :=
    hfI.mul_bdd hφm (ae_of_all _ fun t => hCφ t)
  rw [integral_add h1 h2] at h
  have e1 : ∫ t in Ioo y z, a (lineEquiv t) 0 0 * W1p.gradient v t * deriv φ t =
      ∫ t in Ioo y z, deriv φ t * (a (lineEquiv t) 0 0 * W1p.gradient v t) :=
    integral_congr_ae (ae_of_all _ fun t => by ring)
  have e2 : ∫ t in Ioo y z, (f (lineEquiv t) - c (lineEquiv t) * W1p.value v t -
        b (lineEquiv t) 0 * W1p.gradient v t) * φ t =
      (∫ t in Ioo y z, f (lineEquiv t) * φ t) - ∫ t in Ioo y z, (b (lineEquiv t) 0 *
        W1p.gradient v t + c (lineEquiv t) * W1p.value v t) * φ t := by
    rw [← integral_sub h3 h2]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  rw [e1, e2]
  linarith

/-- The bracket of the increment bound with lower-order terms, scaled by `R / λ`: for
`R ≤ d ≤ 2R`, `0 ≤ δ ≤ 3 n₀`, `Φ ≤ d^β S` and `G ≤ A + 2 γ R n₀`,
`R (Λ / d (δ + Φ / λ) + G + β Φ / λ) / λ ≤ (Λ / λ) (3 n₀ + P) + Q + 2 κ n₀ + 2 σ P`, with
`P = R^β S / λ`, `Q = R A / λ`, `κ = γ R² / λ` and `σ = β R / λ`. -/
private theorem mul_div_mul_add_add_div_le {lam Lam beta gamma R d δ n₀ A S Φ G β : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hbeta : 0 ≤ beta) (hR : 0 < R) (hRd : R ≤ d)
    (hd : d ≤ 2 * R) (hβ1 : β ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 3 * n₀) (hΦ : Φ ≤ d ^ β * S)
    (hS : 0 ≤ S) (hG : G ≤ A + gamma * (2 * R * n₀)) :
    R * (Lam / d * (δ + Φ / lam) + G + beta * Φ / lam) / lam ≤
      Lam / lam * (3 * n₀ + R ^ β * S / lam) + R * A / lam +
        2 * (gamma * R ^ 2 / lam) * n₀ + 2 * (beta * R / lam) * (R ^ β * S / lam) := by
  have hd0 : 0 < d := hR.trans_le hRd
  -- `Φ ≤ d T` with `T = R^(β - 1) S`, since `d^β = d d^(β - 1)` and `d^(β - 1) ≤ R^(β - 1)`;
  -- and `R T = R^β S`.
  have hpow : ∀ {r : ℝ}, 0 < r → r ^ β = r * r ^ (β - 1) := fun hr => by
    have := Real.rpow_add hr 1 (β - 1)
    rwa [Real.rpow_one, add_sub_cancel] at this
  have hΦd : Φ ≤ d * (R ^ (β - 1) * S) := by
    refine hΦ.trans ?_
    rw [hpow hd0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hR hRd (by linarith)) hS) hd0.le
  have hRT : R ^ β * S = R * (R ^ (β - 1) * S) := by rw [hpow hR, mul_assoc]
  have h1 : R * (Lam / d * δ) / lam ≤ Lam / lam * (3 * n₀) := by
    rw [show R * (Lam / d * δ) / lam = Lam / lam * (R / d * δ) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hLam hlam.le)
    calc R / d * δ ≤ 1 * δ :=
          mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hRd hd0.le) hδ0
      _ ≤ 3 * n₀ := by linarith
  have h2 : R * (Lam / d * (Φ / lam)) / lam ≤ Lam / lam * (R ^ β * S / lam) := by
    rw [show R * (Lam / d * (Φ / lam)) / lam = Lam / lam * (R * (Φ / d) / lam) by
      field_simp, hRT]
    gcongr
    rwa [div_le_iff₀ hd0, mul_comm]
  have h3 : R * G / lam ≤ R * A / lam + 2 * (gamma * R ^ 2 / lam) * n₀ := by
    rw [show R * A / lam + 2 * (gamma * R ^ 2 / lam) * n₀ = R * (A + gamma * (2 * R * n₀)) / lam
      by ring]
    gcongr
  have h4 : R * (beta * Φ / lam) / lam ≤ 2 * (beta * R / lam) * (R ^ β * S / lam) := by
    rw [hRT, show 2 * (beta * R / lam) * (R * (R ^ (β - 1) * S) / lam) =
      R * (beta * (2 * R * (R ^ (β - 1) * S)) / lam) / lam by ring]
    gcongr
    exact hΦd.trans (by gcongr)
  have e : R * (Lam / d * (δ + Φ / lam) + G + beta * Φ / lam) / lam =
      R * (Lam / d * δ) / lam + R * (Lam / d * (Φ / lam)) / lam + R * G / lam +
        R * (beta * Φ / lam) / lam := by ring
  rw [e]
  linarith

/-- For `0 ≤ ρ ≤ R` and `β ≤ 1`, `ρ = ρ^{1-β} ρ^β ≤ R R^{-β} ρ^β`. -/
private theorem le_mul_rpow_neg_mul_rpow {R β ρ : ℝ} (hR : 0 < R) (hβ1 : β ≤ 1) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ R) : ρ ≤ R * R ^ (-β) * ρ ^ β :=
  calc ρ = ρ ^ (1 - β) * ρ ^ β := by
        rw [← Real.rpow_add' hρ0 (by norm_num), sub_add_cancel, Real.rpow_one]
    _ ≤ R ^ (1 - β) * ρ ^ β := by gcongr
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one]

/-- The polynomial inequality behind the Hölder constant with lower-order terms: for nonnegative
`ρ, σ, κ, n₀, Q, P`,
`ρ (3 n₀ + P) + Q + 2 κ n₀ + 2 σ P + P ≤ (3 ρ + 2 σ + 2 κ + 2) (n₀ + (Q + P))`. -/
private theorem add_le_mul_add_add {ρ σ κ n₀ Q P : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hκ : 0 ≤ κ)
    (hn₀ : 0 ≤ n₀) (hQ : 0 ≤ Q) (hP : 0 ≤ P) :
    (ρ * (3 * n₀ + P) + Q + 2 * κ * n₀ + 2 * σ * P) + P ≤
      (3 * ρ + 2 * σ + 2 * κ + 2) * (n₀ + (Q + P)) := by
  nlinarith [mul_nonneg hρ hQ, mul_nonneg hρ hP, mul_nonneg hσ hn₀, mul_nonneg hσ hQ,
    mul_nonneg hκ hQ, mul_nonneg hκ hP]

/-- The arithmetic of the Hölder constant with lower-order terms: the increment bound on `[y, z]`
from `TauCeti.PDE.abs_intervalRepresentativeL_sub_le_of_forall_integral_eq_drift`, with
`R ≤ d = z - y ≤ 2R`, the bounds of `TauCeti.PDE.mul_div_mul_add_add_div_le`, `S' ≤ S` and
`|t - t'| = ρ ≤ R`, is at most
`(3 Λ / λ + 2 β R / λ + 2 γ R² / λ + 2) exp (2 β R / λ) R^{-β} (n₀ + (R A + R^β S) / λ) ρ^β`. -/
private theorem exp_mul_div_mul_add_div_mul_rpow_le
    {lam Lam beta gamma R d δ n₀ A S S' Φ G β ρ : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hR : 0 < R) (hRd : R ≤ d) (hd : d ≤ 2 * R)
    (hβ1 : β ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 3 * n₀) (hΦ0 : 0 ≤ Φ)
    (hΦ : Φ ≤ d ^ β * S) (hA : 0 ≤ A) (hS : 0 ≤ S) (hS' : S' ≤ S) (hG0 : 0 ≤ G)
    (hG : G ≤ A + gamma * (2 * R * n₀)) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ R) :
    Real.exp (beta * d / lam) * (Lam / d * (δ + Φ / lam) + G + beta * Φ / lam) / lam * ρ +
        S' / lam * ρ ^ β ≤
      (3 * (Lam / lam) + 2 * (beta * R / lam) + 2 * (gamma * R ^ 2 / lam) + 2) *
        Real.exp (2 * (beta * R / lam)) * R ^ (-β) * (n₀ + (R * A + R ^ β * S) / lam) *
          ρ ^ β := by
  have hd0 : 0 < d := hR.trans_le hRd
  have hn₀ : 0 ≤ n₀ := by linarith
  rw [add_div]
  set E := Real.exp (2 * (beta * R / lam))
  set P := R ^ β * S / lam
  set Q := R * A / lam
  set X := Lam / d * (δ + Φ / lam) + G + beta * Φ / lam
  set Cc := 3 * (Lam / lam) + 2 * (beta * R / lam) + 2 * (gamma * R ^ 2 / lam) + 2
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  have hX : 0 ≤ X := by positivity
  have hRp : 0 < R ^ (-β) := Real.rpow_pos_of_pos hR _
  have hρβ : 0 ≤ ρ ^ β := Real.rpow_nonneg hρ0 _
  have hexp : Real.exp (beta * d / lam) ≤ E := Real.exp_le_exp.2 (by
    rw [show 2 * (beta * R / lam) = beta * (2 * R) / lam by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hbeta) hlam.le)
  have hB := mul_div_mul_add_add_div_le hlam hLam hbeta hR hRd hd hβ1 hδ0 hδ hΦ hS hG
  have hρs := le_mul_rpow_neg_mul_rpow hR hβ1 hρ0 hρ
  have hA1 : X / lam * ρ ≤ R * X / lam * R ^ (-β) * ρ ^ β :=
    calc X / lam * ρ ≤ X / lam * (R * R ^ (-β) * ρ ^ β) :=
          mul_le_mul_of_nonneg_left hρs (div_nonneg hX hlam.le)
      _ = _ := by ring
  have hS'P : S' / lam ≤ R ^ (-β) * P := by
    rw [show R ^ (-β) * P = S / lam by
      rw [← mul_div_assoc, ← mul_assoc, ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero,
        one_mul]]
    exact div_le_div_of_nonneg_right hS' hlam.le
  have hpoly := add_le_mul_add_add (by positivity : 0 ≤ Lam / lam)
    (by positivity : 0 ≤ beta * R / lam) (by positivity : 0 ≤ gamma * R ^ 2 / lam) hn₀ hQ hP
  set B := Lam / lam * (3 * n₀ + P) + Q + 2 * (gamma * R ^ 2 / lam) * n₀ +
    2 * (beta * R / lam) * P
  have hfin : E * B + P ≤ Cc * E * (n₀ + (Q + P)) :=
    calc E * B + P ≤ E * B + E * P := by nlinarith
      _ = E * (B + P) := by ring
      _ ≤ E * (Cc * (n₀ + (Q + P))) := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = _ := by ring
  calc Real.exp (beta * d / lam) * X / lam * ρ + S' / lam * ρ ^ β
      = Real.exp (beta * d / lam) * (X / lam * ρ) + S' / lam * ρ ^ β := by ring
    _ ≤ E * (R * X / lam * R ^ (-β) * ρ ^ β) + R ^ (-β) * P * ρ ^ β :=
        add_le_add (mul_le_mul hexp hA1 (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_right hS'P hρβ)
    _ ≤ E * (B * R ^ (-β) * ρ ^ β) + R ^ (-β) * P * ρ ^ β :=
        add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB hRp.le) hρβ) (by positivity)) _
    _ = R ^ (-β) * ρ ^ β * (E * B + P) := by ring
    _ ≤ R ^ (-β) * ρ ^ β * (Cc * E * (n₀ + (Q + P))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = _ := by ring

/-- The increment estimate on a subinterval `(y, z)` of a ball `B(x₀, R)` of the line, for a weak
solution of `-(a u')' + b u' + c u = f + F'` with `a`, `b`, `c` bounded on the ball, `f ∈ L¹` and
`F ∈ Lˢ` there: the drift estimate
`TauCeti.PDE.abs_intervalRepresentativeL_sub_le_of_forall_integral_eq_drift` for the transfer
`v` of `u` to `(y, z)`, with the datum `f - c v`. -/
private theorem abs_intervalRepresentativeL_sub_le_of_lowerOrder
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {u : W1p volume Omega 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {b F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {c f : EuclideanSpace ℝ (Fin 1) → ℝ} {lam Lam beta gamma : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 1)} {R : ℝ} {s : ℝ≥0∞} (hs : 1 ≤ s)
    (h : IsUniformlyEllipticAE volume (ball x₀ R) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (ball x₀ R)))
    (hb : AEStronglyMeasurable b (volume.restrict (ball x₀ R)))
    (hc : AEStronglyMeasurable c (volume.restrict (ball x₀ R)))
    (hbβ : ∀ x ∈ ball x₀ R, ‖b x‖ ≤ beta) (hcγ : ∀ x ∈ ball x₀ R, ‖c x‖ ≤ gamma)
    (hf : IntegrableOn f (ball x₀ R)) (hF : MemLp F s (volume.restrict (ball x₀ R)))
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, f x * φ x) -
        ∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ)
    {y z : ℝ} (hyz : y < z)
    (hJB : (intervalDomain y z : Set (EuclideanSpace ℝ (Fin 1))) ⊆ ball x₀ R)
    (hJ : intervalDomain y z ≤ Omega) (t t' : Icc y z) :
    |W1p.intervalRepresentativeL hyz (intervalDomainEquivL y z 2 (W1p.restrictL hJ u)) t -
        W1p.intervalRepresentativeL hyz (intervalDomainEquivL y z 2 (W1p.restrictL hJ u)) t'| ≤
      Real.exp (beta * (z - y) / lam) * (Lam / (z - y) * (|(W1p.intervalTraceL hyz
            (intervalDomainEquivL y z 2 (W1p.restrictL hJ u))).2 -
          (W1p.intervalTraceL hyz (intervalDomainEquivL y z 2 (W1p.restrictL hJ u))).1| +
          (∫ t in Ioo y z, |F (lineEquiv t) 0|) / lam) +
        (∫ t in Ioo y z, |f (lineEquiv t) - c (lineEquiv t) *
          W1p.value (intervalDomainEquivL y z 2 (W1p.restrictL hJ u)) t|) +
        beta * (∫ t in Ioo y z, |F (lineEquiv t) 0|) / lam) / lam * |(t : ℝ) - t'| +
        (eLpNorm (fun t => F (lineEquiv t) 0) s (volume.restrict (Ioo y z))).toReal / lam *
          |(t : ℝ) - t'| ^ (1 - 1 / s.toReal) := by
  set v := intervalDomainEquivL y z 2 (W1p.restrictL hJ u)
  have : IsFiniteMeasure (volume.restrict (Ioo y z)) := Real.isFiniteMeasure_restrict_Ioo y z
  have hmp := measurePreserving_lineEquiv_restrict (a := y) (b := z)
  have hres : volume.restrict (intervalDomain y z : Set (EuclideanSpace ℝ (Fin 1))) ≤
      volume.restrict (ball x₀ R) := Measure.restrict_mono hJB le_rfl
  have hmem : ∀ᵐ t ∂volume.restrict (Ioo y z), lineEquiv t ∈ ball x₀ R :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => hJB (by simpa using ht)
  -- The coefficients and the data read along `(y, z)`.
  have haJ : AEStronglyMeasurable (fun t => a (lineEquiv t) 0 0) (volume.restrict (Ioo y z)) :=
    (by fun_prop : Continuous fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0).comp_aestronglyMeasurable
      ((ha.mono_measure hres).comp_measurePreserving hmp)
  have hbJ : AEStronglyMeasurable (fun t => b (lineEquiv t) 0) (volume.restrict (Ioo y z)) :=
    (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin 1) => w 0).comp_aestronglyMeasurable
      ((hb.mono_measure hres).comp_measurePreserving hmp)
  have hcJ : AEStronglyMeasurable (fun t => c (lineEquiv t)) (volume.restrict (Ioo y z)) :=
    (hc.mono_measure hres).comp_measurePreserving hmp
  have haM := ae_le_apply_lineEquiv_zero_zero_and_le h hJB
  have hbB : ∀ᵐ t ∂volume.restrict (Ioo y z), |b (lineEquiv t) 0| ≤ beta :=
    hmem.mono fun t ht => by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ 0).trans (hbβ _ ht)
  have hcB : ∀ᵐ t ∂volume.restrict (Ioo y z), |c (lineEquiv t)| ≤ gamma :=
    hmem.mono fun t ht => by rw [← Real.norm_eq_abs]; exact hcγ _ ht
  have hfJ : IntegrableOn (fun t => f (lineEquiv t)) (Ioo y z) :=
    (hmp.integrable_comp (hf.mono_set hJB).aestronglyMeasurable).2 (hf.mono_set hJB)
  have hFJ : MemLp (fun t => F (lineEquiv t) 0) s (volume.restrict (Ioo y z)) :=
    ((hF.mono_measure hres).comp_measurePreserving hmp).of_le
      ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 1) => v 0).comp_aestronglyMeasurable
        ((hF.mono_measure hres).aestronglyMeasurable.comp_measurePreserving hmp))
      (ae_of_all _ fun t => PiLp.norm_apply_le _ 0)
  have hcv : IntegrableOn (fun t => c (lineEquiv t) * W1p.value v t) (Ioo y z) :=
    ((Lp.memLp (W1p.value v)).integrable one_le_two).bdd_mul hcJ
      (hcB.mono fun t ht => by rwa [Real.norm_eq_abs])
  have hu' := setIntegral_mul_gradient_mul_deriv_eq_sub_lowerOrder hJ haJ
    (haM.mono fun t ht => abs_le.2 ⟨by linarith [h.pos, ht.1], ht.2⟩) hbJ hbB hcJ hcB hfJ hu
  exact abs_intervalRepresentativeL_sub_le_of_forall_integral_eq_drift hyz h.pos haJ haM hbJ hbB
    (hfJ.sub hcv) hs hFJ hu' t' t

/-- On a subinterval `(y, z)` of a ball `B(x₀, R)` of the line, the first component `F₀` of
`F ∈ Lˢ(B(x₀, R))` read along `(y, z)` has `‖F₀‖_{L¹(y, z)} ≤ (z - y)^{1 - 1/s} ‖F‖_{Lˢ(B(x₀, R))}`,
by Hölder's inequality, and `‖F₀‖_{Lˢ(y, z)} ≤ ‖F‖_{Lˢ(B(x₀, R))}`. -/
private theorem setIntegral_abs_comp_lineEquiv_le_and_le
    {F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {x₀ : EuclideanSpace ℝ (Fin 1)}
    {R : ℝ} {s : ℝ≥0∞} (hs : 1 ≤ s) (hF : MemLp F s (volume.restrict (ball x₀ R))) {y z : ℝ}
    (hyz : y < z) (hJB : (intervalDomain y z : Set (EuclideanSpace ℝ (Fin 1))) ⊆ ball x₀ R) :
    (∫ t in Ioo y z, |F (lineEquiv t) 0|) ≤ (z - y) ^ (1 - 1 / s.toReal) *
        (eLpNorm F s (volume.restrict (ball x₀ R))).toReal ∧
      (eLpNorm (fun t => F (lineEquiv t) 0) s (volume.restrict (Ioo y z))).toReal ≤
        (eLpNorm F s (volume.restrict (ball x₀ R))).toReal := by
  have hmp := measurePreserving_lineEquiv_restrict (a := y) (b := z)
  have hres : volume.restrict (intervalDomain y z : Set (EuclideanSpace ℝ (Fin 1))) ≤
      volume.restrict (ball x₀ R) := Measure.restrict_mono hJB le_rfl
  have hFJ : MemLp (fun t => F (lineEquiv t) 0) s (volume.restrict (Ioo y z)) :=
    ((hF.mono_measure hres).comp_measurePreserving hmp).of_le
      ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 1) => v 0).comp_aestronglyMeasurable
        ((hF.mono_measure hres).aestronglyMeasurable.comp_measurePreserving hmp))
      (ae_of_all _ fun t => PiLp.norm_apply_le _ 0)
  have hSJ : (eLpNorm (fun t => F (lineEquiv t) 0) s (volume.restrict (Ioo y z))).toReal ≤
      (eLpNorm F s (volume.restrict (ball x₀ R))).toReal :=
    (ENNReal.toReal_mono ((hF.mono_measure hres).comp_measurePreserving hmp).eLpNorm_ne_top
      (eLpNorm_mono hFJ.aestronglyMeasurable fun t => PiLp.norm_apply_le (F (lineEquiv t)) 0)).trans
      (toReal_eLpNorm_comp_lineEquiv_le hJB hF)
  refine ⟨?_, hSJ⟩
  have : IsFiniteMeasure (volume.restrict (Ioo y z)) := Real.isFiniteMeasure_restrict_Ioo y z
  have h' := hFJ.integral_norm_le_mul_eLpNorm hs
  simp only [Real.norm_eq_abs] at h'
  rw [Measure.restrict_apply_univ, Real.volume_Ioo, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (sub_pos.2 hyz).le] at h'
  exact h'.trans (by gcongr)

/-- On a subinterval `(y, z)` of a ball `B(x₀, R) ⊆ Ω` of the line with `z - y ≤ 2R`, the transfer
`v` of `u` satisfies `‖v‖_{L¹(y, z)} ≤ 2 R √(‖u‖²_{L²(B(x₀, R))} / R)`: it is the `L¹` norm of `u`
on the interval domain, at most `√(z - y) ‖u‖_{L²(B(x₀, R))}` by the Cauchy–Schwarz inequality. -/
private theorem setIntegral_abs_value_intervalDomainEquivL_le
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} (u : W1p volume Omega 2)
    {x₀ : EuclideanSpace ℝ (Fin 1)} {R : ℝ} (hR : 0 < R) (hBΩ : ball x₀ R ⊆ Omega) {y z : ℝ}
    (hyz : y < z) (hd : z - y ≤ 2 * R)
    (hJB : (intervalDomain y z : Set (EuclideanSpace ℝ (Fin 1))) ⊆ ball x₀ R)
    (hJ : intervalDomain y z ≤ Omega) :
    ∫ t in Ioo y z, |W1p.value (intervalDomainEquivL y z 2 (W1p.restrictL hJ u)) t| ≤
      2 * R * √((∫ x in ball x₀ R, W1p.value u x ^ 2) / R) := by
  have heq : ∫ t in Ioo y z, |W1p.value (intervalDomainEquivL y z 2 (W1p.restrictL hJ u)) t| =
      ∫ x in (intervalDomain y z : Set (EuclideanSpace ℝ (Fin 1))), ‖W1p.value u x‖ := by
    rw [setIntegral_intervalDomain_eq_setIntegral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [value_intervalDomainEquivL_ae_comp (W1p.value_restrictL_ae hJ u)] with t ht
    rw [ht, Real.norm_eq_abs]
  have hsq : IntegrableOn (fun x => ‖W1p.value u x‖ ^ 2) (ball x₀ R) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (show IntegrableOn (fun x => W1p.value u x ^ 2) Omega volume from
        (Lp.memLp (W1p.value u)).integrable_sq).mono_set hBΩ
  have hCS := setIntegral_norm_le_sqrt_mul_sqrt (μ := volume) (F := W1p.value u)
    (volume_intervalDomain ▸ ENNReal.ofReal_ne_top) hJB hsq
  simp only [Real.norm_eq_abs, sq_abs] at hCS
  rw [heq]
  simp only [Real.norm_eq_abs]
  refine hCS.trans ?_
  rw [volume_real_intervalDomain_of_le hyz.le, ← Real.sqrt_mul (sub_pos.2 hyz).le,
    show 2 * R * √((∫ x in ball x₀ R, W1p.value u x ^ 2) / R) =
      √(4 * R * ∫ x in ball x₀ R, W1p.value u x ^ 2) by
    rw [show 4 * R * ∫ x in ball x₀ R, W1p.value u x ^ 2 =
        (2 * R) ^ 2 * ((∫ x in ball x₀ R, W1p.value u x ^ 2) / R) by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith)
    (integral_nonneg fun _ => sq_nonneg _))

/-- On a subinterval `(y, z)` of a ball `B(x₀, R) ⊆ Ω` of the line with `z - y ≤ 2R`, on which
`|c| ≤ γ`, the datum `f - c v` of the transferred equation satisfies
`‖f - c v‖_{L¹(y, z)} ≤ ‖f‖_{L¹(B(x₀, R))} + γ 2 R √(‖u‖²_{L²(B(x₀, R))} / R)`, by the
Cauchy–Schwarz inequality for `v`. -/
private theorem setIntegral_abs_sub_mul_value_le {Omega : Opens (EuclideanSpace ℝ (Fin 1))}
    (u : W1p volume Omega 2) {c f : EuclideanSpace ℝ (Fin 1) → ℝ} {gamma : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 1)} {R : ℝ} (hR : 0 < R) (hBΩ : ball x₀ R ⊆ Omega)
    (hcγ : ∀ x ∈ ball x₀ R, ‖c x‖ ≤ gamma) (hf : IntegrableOn f (ball x₀ R)) {y z : ℝ}
    (hyz : y < z) (hd : z - y ≤ 2 * R)
    (hJB : (intervalDomain y z : Set (EuclideanSpace ℝ (Fin 1))) ⊆ ball x₀ R)
    (hJ : intervalDomain y z ≤ Omega) :
    ∫ t in Ioo y z, |f (lineEquiv t) - c (lineEquiv t) *
        W1p.value (intervalDomainEquivL y z 2 (W1p.restrictL hJ u)) t| ≤
      (∫ x in ball x₀ R, |f x|) +
        gamma * (2 * R * √((∫ x in ball x₀ R, W1p.value u x ^ 2) / R)) := by
  set v := intervalDomainEquivL y z 2 (W1p.restrictL hJ u)
  have : IsFiniteMeasure (volume.restrict (Ioo y z)) := Real.isFiniteMeasure_restrict_Ioo y z
  have hmp := measurePreserving_lineEquiv_restrict (a := y) (b := z)
  have hgamma : 0 ≤ gamma := (norm_nonneg _).trans (hcγ x₀ (mem_ball_self hR))
  have hfJ : IntegrableOn (fun t => f (lineEquiv t)) (Ioo y z) :=
    (hmp.integrable_comp (hf.mono_set hJB).aestronglyMeasurable).2 (hf.mono_set hJB)
  have hv : IntegrableOn (W1p.value v) (Ioo y z) := (Lp.memLp (W1p.value v)).integrable one_le_two
  -- `|f - c v| ≤ |f| + γ |v|` along `(y, z)`.
  have hle : ∫ t in Ioo y z, |f (lineEquiv t) - c (lineEquiv t) * W1p.value v t| ≤
      (∫ t in Ioo y z, |f (lineEquiv t)|) + gamma * ∫ t in Ioo y z, |W1p.value v t| := by
    rw [← integral_const_mul, ← integral_add hfJ.abs (hv.abs.const_mul gamma)]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (hfJ.abs.add (hv.abs.const_mul gamma)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hc := hcγ (lineEquiv t) (hJB (show lineEquiv t ∈ intervalDomain y z by simpa using ht))
    rw [Real.norm_eq_abs] at hc
    calc |f (lineEquiv t) - c (lineEquiv t) * W1p.value v t|
        ≤ |f (lineEquiv t)| + |c (lineEquiv t)| * |W1p.value v t| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ _ := by gcongr
  have hAJ : ∫ t in Ioo y z, |f (lineEquiv t)| ≤ ∫ x in ball x₀ R, |f x| := by
    rw [← setIntegral_intervalDomain_eq_setIntegral_Ioo (fun x => |f x|)]
    exact setIntegral_mono_set hf.abs (ae_of_all _ fun x => abs_nonneg _) hJB.eventuallySubset
  have hU := setIntegral_abs_value_intervalDomainEquivL_le u hR hBΩ hyz hd hJB hJ
  calc _ ≤ _ := hle
    _ ≤ _ := add_le_add hAJ (mul_le_mul_of_nonneg_left hU hgamma)

/-- **De Giorgi's theorem on the line with lower-order terms and a right-hand side `f + F'`.** Let
`u ∈ H¹(Ω)` be a weak solution of `-(a u')' + b u' + c u = f + F'` on an open set `Ω` of the
Euclidean line, tested against the test functions of `Ω`:
`a(u, φ) = ∫_Ω f φ - ∫_Ω ⟪F, ∇φ⟫`, `a(·, ·)` the energy form with drift `b` and mass `c`. Let
`B(x₀, R) ⊆ Ω`, let the `1 × 1` coefficient `a` be measurable and inverse-coercive with constants
`λ, Λ` on `B(x₀, R)`, that is `λ ≤ a ≤ Λ` almost everywhere there, let `b` and `c` be measurable
with `‖b‖ ≤ β` and `|c| ≤ γ` on `B(x₀, R)`, and let `f ∈ L¹(B(x₀, R))` and `F ∈ Lˢ(B(x₀, R))` with
`1 ≤ s ≤ ∞`. Then, with `α = 1 - 1/s`, the precise representative of `u` is `α`-Hölder on
`B(x₀, R/2)` with constant

`(3 Λ / λ + 2 β R / λ + 2 γ R² / λ + 2) exp (2 β R / λ) R^{-α}`
`  (√(‖u‖²_{L²(B(x₀, R))} / R) + (R ‖f‖_{L¹} + R^α ‖F‖_{Lˢ}) / λ)`,

the norms of `f` and `F` being taken on `B(x₀, R)`. This is De Giorgi's estimate with lower-order
terms and a right-hand side (Gilbarg–Trudinger, Theorem 8.24) in dimension one, for every datum
`f ∈ Lʳ`, `r ≥ 1`, and `F ∈ Lˢ`, `s ≥ 1`, with the exponent `1 - 1/s`, the Morrey gain of `F`.
The coefficients enter only through `Λ / λ` and the dimensionless `β R / λ` and `γ R² / λ`; no
smallness of `β R / λ` and no sign of `c` is assumed. For `b = 0` and `c = 0` the constant is that
of
`TauCeti.PDE.holderOnWith_preciseRepresentative_of_memLp_add_divergence_of_isUniformlyEllipticAE`.
-/
theorem
    holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_isUniformlyEllipticAE
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {u : W1p volume Omega 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {b F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {c f : EuclideanSpace ℝ (Fin 1) → ℝ} {lam Lam beta gamma : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 1)} {R : ℝ} {s : ℝ≥0∞} (hs : 1 ≤ s)
    (h : IsUniformlyEllipticAE volume (ball x₀ R) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (ball x₀ R)))
    (hb : AEStronglyMeasurable b (volume.restrict (ball x₀ R)))
    (hc : AEStronglyMeasurable c (volume.restrict (ball x₀ R)))
    (hbβ : ∀ x ∈ ball x₀ R, ‖b x‖ ≤ beta) (hcγ : ∀ x ∈ ball x₀ R, ‖c x‖ ≤ gamma)
    (hR : ball x₀ R ⊆ Omega) (hf : IntegrableOn f (ball x₀ R))
    (hF : MemLp F s (volume.restrict (ball x₀ R)))
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, f x * φ x) -
        ∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) :
    HolderOnWith ((3 * (Lam / lam) + 2 * (beta * R / lam) + 2 * (gamma * R ^ 2 / lam) + 2) *
        Real.exp (2 * (beta * R / lam)) * R ^ (-(1 - 1 / s.toReal)) *
        (√((∫ x in ball x₀ R, W1p.value u x ^ 2) / R) +
          (R * (∫ x in ball x₀ R, |f x|) +
            R ^ (1 - 1 / s.toReal) * (eLpNorm F s (volume.restrict (ball x₀ R))).toReal) /
              lam)).toNNReal
      (1 - 1 / s).toNNReal (preciseRepresentative volume (W1p.value u)) (ball x₀ (R / 2)) := by
  rcases le_or_gt R 0 with hR0 | hR0
  · rw [ball_eq_empty.2 (by linarith : R / 2 ≤ 0)]
    exact holderOnWith_empty (X := EuclideanSpace ℝ (Fin 1)) _ _ _
  have hBr := coe_intervalDomain_sub_add_eq_ball x₀
  have hx : x₀ 0 - R < x₀ 0 + R := by linarith
  have hB : intervalDomain (x₀ 0 - R) (x₀ 0 + R) ≤ Omega := fun x hx' => hR ((hBr R) ▸ hx')
  -- The subinterval `(y, z) ⊇ B(x₀, R / 2)`, with `|ū z - ū y| ≤ 3 √(‖u‖²_{L²} / R)`.
  obtain ⟨y, hy, z, hz, hδ⟩ := exists_mem_Ioo_mem_Ioo_abs_sub_le u hR0 hx hB
  have hyz : y < z := by linarith [hy.2, hz.1]
  have hJB : (intervalDomain y z : Set (EuclideanSpace ℝ (Fin 1))) ⊆ ball x₀ R := fun x hx' => by
    rw [SetLike.mem_coe, mem_intervalDomain] at hx'
    rw [← hBr R]
    exact mem_intervalDomain.2 ⟨by linarith [hy.1, hx'.1], by linarith [hz.2, hx'.2]⟩
  have hJ : intervalDomain y z ≤ Omega := fun x hx' => hR (hJB hx')
  have hδ' : |(W1p.intervalTraceL hyz (intervalDomainEquivL y z 2 (W1p.restrictL hJ u))).2 -
      (W1p.intervalTraceL hyz (intervalDomainEquivL y z 2 (W1p.restrictL hJ u))).1| ≤
        3 * √((∫ x in ball x₀ R, W1p.value u x ^ 2) / R) := by
    rwa [W1p.intervalTraceL_apply, intervalRepresentativeL_eq_intervalRepresentativeL_projIcc u hx
      hyz hB hJ hy.1.le hz.2.le, intervalRepresentativeL_eq_intervalRepresentativeL_projIcc u hx
      hyz hB hJ hy.1.le hz.2.le]
  have hbeta : 0 ≤ beta := (norm_nonneg _).trans (hbβ x₀ (mem_ball_self hR0))
  have hgamma : 0 ≤ gamma := (norm_nonneg _).trans (hcγ x₀ (mem_ball_self hR0))
  have hd : z - y ≤ 2 * R := by linarith [hy.1, hz.2]
  obtain ⟨hF1, hSJ⟩ := setIntegral_abs_comp_lineEquiv_le_and_le hs hF hyz hJB
  have hG := setIntegral_abs_sub_mul_value_le u hR0 hR hcγ hf hyz hd hJB hJ
  -- Points of `B(x₀, R / 2)` lie in `(y, z)` at distance at most `R` from each other.
  have hxJ : ∀ {x : EuclideanSpace ℝ (Fin 1)}, x ∈ ball x₀ (R / 2) →
      x 0 ∈ Ioo (x₀ 0 - R / 2) (x₀ 0 + R / 2) := fun hx' => by
    rwa [← hBr, SetLike.mem_coe, mem_intervalDomain] at hx'
  have hxI : ∀ {x : EuclideanSpace ℝ (Fin 1)}, x ∈ ball x₀ (R / 2) → x 0 ∈ Ioo y z :=
    fun hx' => ⟨by linarith [hy.2, (hxJ hx').1], by linarith [hz.1, (hxJ hx').2]⟩
  have hxyz : ∀ {x : EuclideanSpace ℝ (Fin 1)}, x ∈ ball x₀ (R / 2) → x 0 ∈ Icc y z :=
    fun hx' => Ioo_subset_Icc_self (hxI hx')
  obtain ⟨_, _⟩ := And.intro h.pos (h.pos.le.trans h.le)
  refine HolderOnWith.of_dist_le fun x hx x' hx' => ?_
  rw [Real.coe_toNNReal _ (by positivity), ENNReal.coe_toNNReal_one_sub_div (by simpa using hs),
    ENNReal.toReal_one,
    eqOn_preciseRepresentative_value_intervalDomain hyz hJ u (mem_intervalDomain.2 (hxI hx)),
    eqOn_preciseRepresentative_value_intervalDomain hyz hJ u (mem_intervalDomain.2 (hxI hx'))]
  dsimp only
  rw [projIcc_of_mem hyz.le (hxyz hx), projIcc_of_mem hyz.le (hxyz hx'), Real.dist_eq,
    ← lineEquiv.symm.dist_map x x', lineEquiv_symm_apply, lineEquiv_symm_apply, Real.dist_eq]
  refine (abs_intervalRepresentativeL_sub_le_of_lowerOrder hs h ha hb hc hbβ hcγ hf hF hu hyz hJB
    hJ ⟨x 0, hxyz hx⟩ ⟨x' 0, hxyz hx'⟩).trans ?_
  exact exp_mul_div_mul_add_div_mul_rpow_le h.pos (h.pos.le.trans h.le) hbeta hgamma hR0
    (by linarith [hy.2, hz.1]) hd (sub_le_self _ (one_div_nonneg.2 ENNReal.toReal_nonneg))
    (abs_nonneg _) hδ'
    (integral_nonneg fun _ => abs_nonneg _) hF1 (integral_nonneg fun _ => abs_nonneg _)
    ENNReal.toReal_nonneg hSJ (integral_nonneg fun _ => abs_nonneg _) hG (abs_nonneg _)
    (abs_le.2 ⟨by linarith [(hxJ hx).1, (hxJ hx').2], by linarith [(hxJ hx).2, (hxJ hx').1]⟩)

/-- **De Giorgi's theorem on the line with a right-hand side `f + F'`, `f ∈ L¹`, `F ∈ Lˢ`.** Let
`u ∈ H¹(Ω)` be a weak solution of `-(a u')' = f + F'` on an open set `Ω` of the Euclidean line,
tested against the test functions of `Ω`: `a(u, φ) = ∫_Ω f φ - ∫_Ω ⟪F, ∇φ⟫`. Let
`B(x₀, R) ⊆ Ω`, let the `1 × 1` coefficient `a` be measurable and inverse-coercive with constants
`λ, Λ` on `B(x₀, R)`, that is `λ ≤ a ≤ Λ` almost everywhere there, and let `f ∈ L¹(B(x₀, R))` and
`F ∈ Lˢ(B(x₀, R))` with `1 ≤ s ≤ ∞`. Then, with `β = 1 - 1/s`, the precise representative of `u`
is `β`-Hölder on `B(x₀, R/2)` with constant

`(3 Λ / λ + 2) R^{-β} (√(‖u‖²_{L²(B(x₀, R))} / R) + (R ‖f‖_{L¹} + R^β ‖F‖_{Lˢ}) / λ)`,

the norms of `f` and `F` being taken on `B(x₀, R)`. This is De Giorgi's estimate with a right-hand
side (Gilbarg–Trudinger, Theorem 8.24) in dimension one, for every datum `f ∈ Lʳ`, `r ≥ 1`, which
lies in `L¹` on the ball, and `F ∈ Lˢ`, `s > 1`, with the exponent `1 - 1/s`, the Morrey gain of
`F`. At `s = ∞` the representative is Lipschitz, and at `s = 1` the estimate bounds its
oscillation. It is the case `b = 0`, `c = 0` of
`holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_isUniformlyEllipticAE`.
-/
theorem holderOnWith_preciseRepresentative_of_memLp_add_divergence_of_isUniformlyEllipticAE
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {u : W1p volume Omega 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ} {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {lam Lam : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 1)} {R : ℝ} {s : ℝ≥0∞} (hs : 1 ≤ s)
    (h : IsUniformlyEllipticAE volume (ball x₀ R) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict (ball x₀ R))) (hR : ball x₀ R ⊆ Omega)
    (hf : IntegrableOn f (ball x₀ R)) (hF : MemLp F s (volume.restrict (ball x₀ R)))
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, f x * φ x) -
        ∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) :
    HolderOnWith ((3 * (Lam / lam) + 2) * R ^ (-(1 - 1 / s.toReal)) *
        (√((∫ x in ball x₀ R, W1p.value u x ^ 2) / R) +
          (R * (∫ x in ball x₀ R, |f x|) +
            R ^ (1 - 1 / s.toReal) * (eLpNorm F s (volume.restrict (ball x₀ R))).toReal) /
              lam)).toNNReal
      (1 - 1 / s).toNNReal (preciseRepresentative volume (W1p.value u)) (ball x₀ (R / 2)) := by
  simpa using
    holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_isUniformlyEllipticAE
      (b := 0) (c := 0) (beta := 0) (gamma := 0) hs h ha aestronglyMeasurable_const
      aestronglyMeasurable_const (fun _ _ => by simp) (fun _ _ => by simp) hR hf hF hu

end PDE

end TauCeti
