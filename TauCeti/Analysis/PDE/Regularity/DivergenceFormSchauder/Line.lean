/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.IntervalDomain
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Interval
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Holder

/-!
# The scaled divergence-form Schauder estimate on the line

Let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in an open set `Ω` of the
Euclidean line `EuclideanSpace ℝ (Fin 1)`, and let `B(x₀, 2r) ⊆ Ω`. Suppose that `a` is uniformly
elliptic with constants `λ`, `Λ` on `B(x₀, 2r)`, that `a` and `G` are `α`-Hölder there with
constants `K_a` and `K_G`, where `α > 0` and `r^α K_a ≤ M`, that `f ∈ L^q(B(x₀, 2r))` with
`1 ≤ q ≤ ∞`, and that `|u| ≤ M_u` almost everywhere on `B(x₀, 2r)`. For every `β ≤ α` with
`β ≤ 1 - 1/q`, this file proves the interior `C^{1,β}` estimate in scaled form,

`r^{1+β} [∇u]_{β; B(x₀, r)} + r ‖∇u‖_{∞; B(x₀, r)}`
`  ≤ C (M_u + r^{2-1/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} K_G)`,

for the precise representative of `∇u`
(`exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_fin_one`),
with `C` depending only on `α`, `λ`, `Λ` and `M`. This is the one-dimensional case of
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le`
for every `q ≥ 1` rather than `q ≥ 2`: in dimension one the datum may lie in `L^q` for every
`q > n = 1`, and the largest admissible exponent is `β = min α (1 - 1/q)`.

## The argument

The weak equation, tested against the test functions of the interval
`I = (x₀ - 3r/2, x₀ + 3r/2)` transported to the line, is the one-dimensional equation
`-(a₀₀ v')' = f + (-G₀)'` on the real interval for the transfer `v` of `u` to `I`
(`TauCeti.PDE.setIntegral_mul_gradient_intervalDomainEquivL_restrictL_mul_deriv_eq`). The
coefficient `a₀₀` lies between `λ` and `Λ` and the coefficient and the field `-G₀` are
`α`-Hölder on the closed interval, which lies in `B(x₀, 2r)`. The divergence-form Schauder estimate
on an interval (`TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv`)
then gives a `C¹` function `w` agreeing with the continuous representative of `v` on the closed
interval, whose derivative carries the estimate with the endpoint values of `v` in place of `M_u`;
these are at most `M_u`, since the representative is continuous. The weak gradient of `u` is
`w'` along the line almost everywhere on `I`, so its precise representative is `w'` there.

## Main declarations

* `TauCeti.PDE.setIntegral_mul_gradient_intervalDomainEquivL_restrictL_mul_deriv_eq`: a weak
  solution on the line is a distributional solution on each real interval it contains.
* `exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_fin_one`:
  the scaled interior `C^{1,β}` estimate on the line with the supremum of `|u|`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.32 (the interior `C^{1,α}` estimate with `sup |u|` on the right-hand side).
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Chapter 5 (data in `L^q` and the exponent
  `1 - n / q`).
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

/-- **A weak solution on the line solves the one-dimensional equation on each interval.** Let
`u ∈ H¹(Ω)` solve `-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in an open set `Ω` of the Euclidean line, tested
against the test functions of `Ω`, and let the interval domain `(t₀, t₁)` lie in `Ω`. Then the
transfer `v` of `u` to the real interval `(t₀, t₁)` solves `-(a₀₀ v')' = f + (-G₀)'` there in the
sense of distributions, with the coefficient, datum and field read along
`TauCeti.PDE.lineEquiv`: `∫ a₀₀ v' φ' = ∫ f φ - ∫ (-G₀) φ'` for every test function `φ` of the
interval. This is the form of the equation taken by the estimates on an interval, such as
`TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv`. -/
theorem setIntegral_mul_gradient_intervalDomainEquivL_restrictL_mul_deriv_eq {t₀ t₁ : ℝ}
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} (hI : intervalDomain t₀ t₁ ≤ Omega)
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {u : W1p volume Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
        ∫ x in Omega, f x * φ x)
    (φ : 𝓓(⟨Ioo t₀ t₁, isOpen_Ioo⟩, ℝ)) :
    ∫ t in Ioo t₀ t₁, a (lineEquiv t) 0 0 *
        W1p.gradient (intervalDomainEquivL t₀ t₁ 2 (W1p.restrictL hI u)) t * deriv φ t =
      (∫ t in Ioo t₀ t₁, f (lineEquiv t) * φ t) -
        ∫ t in Ioo t₀ t₁, -G (lineEquiv t) 0 * deriv φ t := by
  have hmaps : MapsTo lineEquiv.toContinuousLinearEquiv (Ioo t₀ t₁) Omega := fun t ht =>
    hI (by simpa using ht)
  -- The test function `ψ = φ ∘ lineEquiv⁻¹` of `Ω`, with gradient `φ'` along the line.
  set ψ : 𝓓(Omega, ℝ) := lineEquiv.toContinuousLinearEquiv.transportTestFunction ℝ hmaps φ
  have hψ : ∀ y, ψ y = φ (y 0) := fun y => by
    simp [ψ, ContinuousLinearEquiv.transportTestFunction_apply]
  have hdψ : ∀ y, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) y = lineEquiv (deriv φ (y 0)) := by
    intro y
    rw [← lineEquiv_ofLp_zero (∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) y)]
    congr 1
    have h := ContinuousLinearEquiv.inner_gradient_transportTestFunction
      lineEquiv.toContinuousLinearEquiv hmaps φ y (lineEquiv 1)
    have h1 : ⟪lineEquiv 1, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) y⟫_ℝ =
        (∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) y) 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one, lineEquiv_apply_zero]
      simp
    rw [← h1, h]
    simp [gradient_eq_deriv']
  -- Off the interval domain, `ψ` and its gradient vanish.
  have hzero : ∀ x, x ∉ intervalDomain t₀ t₁ → φ (x 0) = 0 ∧ deriv φ (x 0) = 0 := by
    intro x hx
    have hx' : x 0 ∉ tsupport (φ : ℝ → ℝ) := fun h =>
      hx (mem_intervalDomain.2 (φ.tsupport_subset h))
    exact ⟨image_eq_zero_of_notMem_tsupport hx',
      Function.notMem_support.1 fun h => hx' (support_deriv_subset h)⟩
  have h := setIntegral_matrixBilinearForm_eq_of_energyFormH1_eq (hu ψ)
  rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem hI fun x hx => by
      simp [hdψ, (hzero x hx).2],
    setIntegral_eq_setIntegral_Ioo_of_forall_notMem hI fun x hx => by simp [hψ, (hzero x hx).1],
    setIntegral_eq_setIntegral_Ioo_of_forall_notMem hI fun x hx => by
      simp [hdψ, (hzero x hx).2]] at h
  simp_rw [neg_mul, integral_neg, sub_neg_eq_add]
  convert h using 1
  · refine integral_congr_ae ?_
    filter_upwards [gradient_intervalDomainEquivL_restrictL_ae hI u] with t ht
    simp [hdψ, ht, matrixBilinearForm_apply, dotProduct, Matrix.mulVec]
    ring
  · congr 1
    · simp [hψ]
    · refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp [hdψ, PiLp.inner_apply, mul_comm]

/-- Along `TauCeti.PDE.lineEquiv`, the entry `a₀₀` of a coefficient field on the line that is
uniformly elliptic with constants `λ`, `Λ` on `S` and `α`-Hölder there, measured in the operator
norm of the attached bilinear forms, lies between `λ` and `Λ` and is `α`-Hölder with the same
constant on every set of `ℝ` carried into `S`. -/
private theorem uniformlyEllipticOn_holderOnWith_lineEquiv_apply_zero_zero
    {S : Set (EuclideanSpace ℝ (Fin 1))} {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {lam Lam : ℝ} (h : UniformlyEllipticOn S a lam Lam) {Ka α : ℝ≥0}
    (haK : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) S) {I : Set ℝ}
    (hI : MapsTo lineEquiv I S) :
    (∀ t ∈ I, lam ≤ a (lineEquiv t) 0 0 ∧ a (lineEquiv t) 0 0 ≤ Lam) ∧
      HolderOnWith Ka α (fun t => a (lineEquiv t) 0 0) I := by
  -- The entry `A₀₀` is the bilinear form of `A` on the unit vector `lineEquiv 1`.
  have he : ∀ A : Matrix (Fin 1) (Fin 1) ℝ,
      A 0 0 = matrixBilinearForm A (lineEquiv 1) (lineEquiv 1) := fun A => by
    simp [matrixBilinearForm_apply, dotProduct, Matrix.mulVec]
  refine ⟨fun t ht => ⟨?_, (abs_le.1 (h.abs_apply_le (hI ht) 0 0)).2⟩,
    HolderOnWith.of_dist_le fun t ht s hs => ?_⟩
  · simpa [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec] using
      h.lower_bound (hI ht) (lineEquiv 1)
  calc dist (a (lineEquiv t) 0 0) (a (lineEquiv s) 0 0)
      = ‖(matrixBilinearForm (a (lineEquiv t)) - matrixBilinearForm (a (lineEquiv s)))
          (lineEquiv 1) (lineEquiv 1)‖ := by
        rw [Real.dist_eq, he (a (lineEquiv t)), he (a (lineEquiv s)), Real.norm_eq_abs,
          sub_apply, sub_apply]
    _ ≤ ‖matrixBilinearForm (a (lineEquiv t)) - matrixBilinearForm (a (lineEquiv s))‖ *
          ‖lineEquiv 1‖ * ‖lineEquiv 1‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
    _ = dist (matrixBilinearForm (a (lineEquiv t))) (matrixBilinearForm (a (lineEquiv s))) := by
        rw [LinearIsometryEquiv.norm_map, norm_one, mul_one, mul_one]
        exact (dist_eq_norm (matrixBilinearForm (a (lineEquiv t)))
          (matrixBilinearForm (a (lineEquiv s)))).symm
    _ ≤ Ka * dist (lineEquiv t) (lineEquiv s) ^ (α : ℝ) := haK.dist_le (hI ht) (hI hs)
    _ = Ka * dist t s ^ (α : ℝ) := by rw [LinearIsometryEquiv.dist_map]

/-- Along `TauCeti.PDE.lineEquiv`, the coordinate `-G₀` of an `α`-Hölder field `G` on `S` is
`α`-Hölder with the same constant on every set of `ℝ` carried into `S`. -/
private theorem holderOnWith_neg_lineEquiv_apply_zero {S : Set (EuclideanSpace ℝ (Fin 1))}
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {KG α : ℝ≥0}
    (hGK : HolderOnWith KG α G S) {I : Set ℝ} (hI : MapsTo lineEquiv I S) :
    HolderOnWith KG α (fun t => -G (lineEquiv t) 0) I :=
  HolderOnWith.of_dist_le fun t ht s hs => by
    calc dist (-G (lineEquiv t) 0) (-G (lineEquiv s) 0)
        = ‖(G (lineEquiv t) - G (lineEquiv s)) 0‖ := by
          rw [dist_neg_neg, dist_eq_norm, PiLp.sub_apply]
      _ ≤ ‖G (lineEquiv t) - G (lineEquiv s)‖ := PiLp.norm_apply_le _ _
      _ ≤ KG * dist (lineEquiv t) (lineEquiv s) ^ (α : ℝ) := by
          rw [← dist_eq_norm]
          exact hGK.dist_le (hI ht) (hI hs)
      _ = KG * dist t s ^ (α : ℝ) := by rw [LinearIsometryEquiv.dist_map]

/-- A datum `f ∈ L^q(S)`, for `S` containing the interval domain `(t₀, t₁)`, lies in `L^q` of the
real interval along `TauCeti.PDE.lineEquiv`, with at most its norm on `S`. -/
private theorem memLp_comp_lineEquiv_and_toReal_eLpNorm_le {t₀ t₁ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin 1))}
    (hS : (intervalDomain t₀ t₁ : Set (EuclideanSpace ℝ (Fin 1))) ⊆ S) {q : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : MemLp f q (volume.restrict S)) :
    MemLp (fun t => f (lineEquiv t)) q (volume.restrict (Ioo t₀ t₁)) ∧
      (eLpNorm (fun t => f (lineEquiv t)) q (volume.restrict (Ioo t₀ t₁))).toReal ≤
        (eLpNorm f q (volume.restrict S)).toReal := by
  have hfI := hf.mono_measure (Measure.restrict_mono hS le_rfl)
  refine ⟨hfI.comp_measurePreserving measurePreserving_lineEquiv_restrict, ?_⟩
  rw [show (fun t => f (lineEquiv t)) = f ∘ lineEquiv from rfl,
    eLpNorm_comp_measurePreserving hfI.aestronglyMeasurable measurePreserving_lineEquiv_restrict]
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
    (eLpNorm_mono_measure _ (Measure.restrict_mono hS le_rfl))

/-- A `C¹` function `w` agreeing on `[t₀, t₁]` with the continuous representative of the transfer
of `u` to the real interval is bounded by `M_u` there when `|u| ≤ M_u` almost everywhere on the
interval domain. -/
private theorem abs_le_of_eq_intervalRepresentativeL {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} (hI : intervalDomain t₀ t₁ ≤ Omega)
    {u : W1p volume Omega 2} {w : ℝ → ℝ} (hw : Continuous w)
    (hwu : ∀ t : Icc t₀ t₁,
      W1p.intervalRepresentativeL ht (intervalDomainEquivL t₀ t₁ 2 (W1p.restrictL hI u)) t = w t)
    {Mu : ℝ} (hMu : ∀ᵐ x ∂volume.restrict (intervalDomain t₀ t₁ : Set (EuclideanSpace ℝ (Fin 1))),
      |W1p.value u x| ≤ Mu) :
    ∀ t ∈ Icc t₀ t₁, |w t| ≤ Mu := by
  refine ContinuousOn.le_of_ae_restrict_Ioo (μ := volume) ht hw.abs.continuousOn ?_
  filter_upwards [value_intervalDomainEquivL_restrictL_ae hI u,
    W1p.value_ae_eq_intervalRepresentativeL ht
      (intervalDomainEquivL t₀ t₁ 2 (W1p.restrictL hI u)),
    measurePreserving_lineEquiv_restrict.quasiMeasurePreserving.ae hMu,
    ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 h4
  rw [projIcc_of_mem ht.le (Ioo_subset_Icc_self h4), hwu, h1] at h2
  rw [← h2]
  exact h3

/-- If a `C¹` function `w` agrees on `[t₀, t₁]` with the continuous representative of the transfer
of `u` to the real interval, then on the interval domain the precise representative of `∇u` is
`w'` along the line. -/
private theorem eqOn_preciseRepresentative_gradient_of_eq_intervalRepresentativeL {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) {Omega : Opens (EuclideanSpace ℝ (Fin 1))} (hI : intervalDomain t₀ t₁ ≤ Omega)
    {u : W1p volume Omega 2} {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (hwu : ∀ t : Icc t₀ t₁,
      W1p.intervalRepresentativeL ht (intervalDomainEquivL t₀ t₁ 2 (W1p.restrictL hI u)) t =
        w t) :
    EqOn (preciseRepresentative volume
        (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)))
      (fun x => lineEquiv (deriv w (x 0))) (intervalDomain t₀ t₁) := by
  -- Almost everywhere on the interval, the coordinate of `∇u` along the line is `w'`.
  have hderiv : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), W1p.gradient u (lineEquiv t) 0 = deriv w t := by
    filter_upwards [gradient_intervalDomainEquivL_restrictL_ae hI u,
      W1p.deriv_intervalRepresentativeL_ae_eq_gradient ht
        (intervalDomainEquivL t₀ t₁ 2 (W1p.restrictL hI u)),
      ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3
    rw [← h1, ← h2]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds h3.1 h3.2] with s hs
    rw [projIcc_of_mem ht.le (Ioo_subset_Icc_self hs), hwu]
  have hae : (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      =ᵐ[volume.restrict (intervalDomain t₀ t₁ : Set (EuclideanSpace ℝ (Fin 1)))]
        fun x => lineEquiv (deriv w (x 0)) := by
    filter_upwards [measurePreserving_lineEquiv_symm_restrict.quasiMeasurePreserving.ae hderiv]
      with x hx
    rw [lineEquiv_symm_apply, lineEquiv_ofLp_zero] at hx
    rw [← hx, lineEquiv_ofLp_zero]
  exact eqOn_preciseRepresentative_of_continuousOn (intervalDomain t₀ t₁).isOpen
    (IntegrableOn.locallyIntegrableOn
      (((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono hI le_rfl)).integrable
        one_le_two)) hae
    (lineEquiv.continuous.comp ((hw.continuous_deriv le_rfl).comp
      (PiLp.continuous_apply 2 _ 0))).continuousOn

/-- The arithmetic of the constants of
`exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_fin_one`:
on the interval of length `3r`, endpoint values at most `M_u` and a datum norm `N' ≤ N` give a
right-hand side at most `9 + 3^{1+α}` times `M_u + r^γ N + r^{1+α} K_G`, for `γ ≤ 2`. -/
private theorem add_add_add_le_mul {r Mu e₀ e₁ N N' KG γ α : ℝ} (hr : 0 < r) (he₀ : |e₀| ≤ Mu)
    (he₁ : |e₁| ≤ Mu) (hN' : 0 ≤ N') (hN : N' ≤ N) (hKG : 0 ≤ KG) (hγ : γ ≤ 2) :
    |e₀| + |e₁| + (3 * r) ^ γ * N' + (3 * r) ^ (1 + α) * KG ≤
      (9 + 3 ^ (1 + α)) * (Mu + r ^ γ * N + r ^ (1 + α) * KG) := by
  have hMu : 0 ≤ Mu := (abs_nonneg _).trans he₀
  have h3 : (3 : ℝ) ^ γ ≤ 9 := by
    calc (3 : ℝ) ^ γ ≤ 3 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ
      _ = 9 := by norm_num
  have hA : 0 ≤ r ^ γ := by positivity
  have hB : 0 ≤ r ^ (1 + α) := by positivity
  have hP : 0 ≤ (3 : ℝ) ^ (1 + α) := by positivity
  rw [Real.mul_rpow (by norm_num) hr.le, Real.mul_rpow (by norm_num) hr.le]
  have h1 : 3 ^ γ * r ^ γ * N' ≤ 9 * (r ^ γ * N) := by
    calc 3 ^ γ * r ^ γ * N' ≤ 9 * r ^ γ * N := by gcongr
      _ = 9 * (r ^ γ * N) := by ring
  have hN0 : 0 ≤ r ^ γ * N := mul_nonneg hA (hN'.trans hN)
  nlinarith [mul_nonneg hP hMu, mul_nonneg hP hN0, mul_nonneg hB hKG]

/-- The last step of
`exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_fin_one`:
a function `g` on `B(x₀, r)` that is `w'` along the line, where `w'` satisfies the estimates of
the interval of length `3r` with right-hand side `Q_I ≤ K Q`, satisfies the scaled estimates on
`B(x₀, r)` with constant `C₁ K` and right-hand side `Q`. -/
private theorem holderOnWith_and_mul_norm_le_of_eqOn {x₀ : EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (hr : 0 < r) {g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {w' : ℝ → ℝ}
    (hg : EqOn g (fun x => lineEquiv (w' (x 0))) (ball x₀ r)) {I : Set ℝ}
    (hx0 : ∀ x ∈ ball x₀ r, x 0 ∈ I) {C₁ K QI Q : ℝ} (hC₁ : 0 ≤ C₁) (hQI : 0 ≤ QI)
    (hQ : QI ≤ K * Q) {β : ℝ≥0}
    (hH : HolderOnWith (C₁ * (3 * r) ^ (-(1 + (β : ℝ))) * QI).toNNReal β w' I)
    (hS : ∀ t ∈ I, 3 * r * |w' t| ≤ C₁ * QI) :
    HolderOnWith (C₁ * K * r ^ (-(1 + (β : ℝ))) * Q).toNNReal β g (ball x₀ r) ∧
      ∀ x ∈ ball x₀ r, r * ‖g x‖ ≤ C₁ * K * Q := by
  refine ⟨HolderOnWith.of_dist_le fun x hx y hy => ?_, fun x hx => ?_⟩
  · rw [hg hx, hg hy, LinearIsometryEquiv.dist_map]
    have hxy : dist (x 0) (y 0) = dist x y := by
      rw [← lineEquiv_symm_apply, ← lineEquiv_symm_apply, LinearIsometryEquiv.dist_map]
    have hpow : (3 * r) ^ (-(1 + (β : ℝ))) ≤ r ^ (-(1 + (β : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hr (by linarith) (by linarith [β.coe_nonneg])
    refine (hH.dist_le (hx0 x hx) (hx0 y hy)).trans ?_
    rw [hxy]
    refine mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal ?_))
      (by positivity)
    calc _ ≤ C₁ * r ^ (-(1 + (β : ℝ))) * (K * Q) := by gcongr
      _ = _ := by ring
  · rw [hg hx, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    calc r * |w' (x 0)| ≤ 3 * r * |w' (x 0)| := by nlinarith [abs_nonneg (w' (x 0))]
      _ ≤ C₁ * QI := hS (x 0) (hx0 x hx)
      _ ≤ C₁ * (K * Q) := mul_le_mul_of_nonneg_left hQ hC₁
      _ = _ := by ring

/-- **The interior Schauder estimate for divergence-form equations on the line, in scaled form.**
Let `0 < α`, `1 ≤ q ≤ ∞` and `β ≤ α` with `β ≤ 1 - 1/q`, where `1/∞ = 0`. There is a constant `C`,
depending only on `α`, `λ`, `Λ` and `M`, such that the following holds. Let `Ω` be an open set of
the Euclidean line `EuclideanSpace ℝ (Fin 1)` and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`, that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every
test function `φ`. Let `B(x₀, 2r) ⊆ Ω`, let `a` be uniformly elliptic with constants `λ`, `Λ` on
`B(x₀, 2r)`, let `a` and `G` be `α`-Hölder on `B(x₀, 2r)` with constants `K_a` and `K_G`, the
oscillation of `a` measured in the operator norm of the attached bilinear forms, where
`r^α K_a ≤ M`, let `f ∈ L^q(B(x₀, 2r))`, and let `|u| ≤ M_u` almost everywhere on `B(x₀, 2r)`.
Write

`Q = M_u + r^{2-1/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} K_G`.

Then the precise representative of `∇u` is `β`-Hölder on `B(x₀, r)` with constant
`C r^{-(1+β)} Q`, and `r ‖∇u(x)‖ ≤ C Q` for every `x ∈ B(x₀, r)`. In other words
`r^{1+β} [∇u]_{β; B(x₀, r)} + r ‖∇u‖_{∞; B(x₀, r)} ≤ 2 C Q`, and every term scales like `u` under
`u ↦ u(x₀ + r ·)`. This is the one-dimensional case of
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le`
for every `q ≥ 1`; the largest admissible exponent is `β = min α (1 - 1/q)`, which is positive for
every `q > 1`. -/
theorem
    exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_fin_one
    {α β : ℝ≥0} (hα : 0 < α) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - 1 / q.toReal) {lam Lam M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {u : W1p volume Omega 2}
      {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
      {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
      {f : EuclideanSpace ℝ (Fin 1) → ℝ} {Ka KG : ℝ≥0}
      {x₀ : EuclideanSpace ℝ (Fin 1)} {r Mu : ℝ},
      UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ (2 * r)) →
      HolderOnWith KG α G (ball x₀ (2 * r)) → (Ka : ℝ) * r ^ (α : ℝ) ≤ M →
      MemLp f q (volume.restrict (ball x₀ (2 * r))) →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
          ∫ x in Omega, f x * φ x) →
      (∀ᵐ x ∂volume.restrict (ball x₀ (2 * r)), |W1p.value u x| ≤ Mu) →
      0 < r → ball x₀ (2 * r) ⊆ Omega →
      HolderOnWith (C * r ^ (-(1 + (β : ℝ))) * (Mu +
          r ^ (2 - 1 / q.toReal) * (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * KG)).toNNReal β
        (preciseRepresentative volume
          (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)))
        (ball x₀ r) ∧
      ∀ x ∈ ball x₀ r, r * ‖preciseRepresentative volume
          (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x‖ ≤
        C * (Mu + r ^ (2 - 1 / q.toReal) *
            (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * KG) := by
  by_cases hlam : 0 < lam
  swap
  · exact ⟨0, le_rfl, fun h => absurd h.pos hlam⟩
  obtain ⟨C₁, hC₁, hint⟩ :=
    exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv (Lam := Lam)
      (M := 3 ^ (α : ℝ) * M) hlam
  refine ⟨C₁ * (9 + 3 ^ (1 + (α : ℝ))), by positivity, ?_⟩
  intro Omega u a G f Ka KG x₀ r Mu h haK hGK hM hf hu hMu hr hball
  -- Work on the interval `(t₀, t₁) = (x₀ - 3r/2, x₀ + 3r/2)`, whose closure lies in `B(x₀, 2r)`.
  have ht : x₀ 0 - 3 * r / 2 < x₀ 0 + 3 * r / 2 := by linarith
  have hL : x₀ 0 + 3 * r / 2 - (x₀ 0 - 3 * r / 2) = 3 * r := by ring
  have hIcc := mapsTo_lineEquiv_Icc_ball (x₀ := x₀) (show 3 * r / 2 < 2 * r by linarith)
  have hdom := coe_intervalDomain_sub_add_eq_ball x₀ (3 * r / 2)
  have hdomball : (intervalDomain (x₀ 0 - 3 * r / 2) (x₀ 0 + 3 * r / 2) :
      Set (EuclideanSpace ℝ (Fin 1))) ⊆ ball x₀ (2 * r) := hdom ▸ ball_subset_ball (by linarith)
  have hI : intervalDomain (x₀ 0 - 3 * r / 2) (x₀ 0 + 3 * r / 2) ≤ Omega := hdomball.trans hball
  obtain ⟨ha, haH⟩ := uniformlyEllipticOn_holderOnWith_lineEquiv_apply_zero_zero h haK hIcc
  obtain ⟨hf', hN⟩ := memLp_comp_lineEquiv_and_toReal_eLpNorm_le hdomball hf
  have hKa : (Ka : ℝ) * (x₀ 0 + 3 * r / 2 - (x₀ 0 - 3 * r / 2)) ^ (α : ℝ) ≤ 3 ^ (α : ℝ) * M := by
    rw [hL, Real.mul_rpow (by norm_num) hr.le]
    nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (α : ℝ)]
  -- The divergence-form Schauder estimate on the interval gives `w`, with endpoint values at most
  -- `M_u` and with `w'` the precise representative of `∇u` along the line.
  obtain ⟨w, hw, hwu, hH, hS⟩ := hint (a := fun t => a (lineEquiv t) 0 0)
    (f := fun t => f (lineEquiv t)) (F := fun t => -G (lineEquiv t) 0) ht hα hβα hq hβq ha haH
    hKa (holderOnWith_neg_lineEquiv_apply_zero hGK hIcc) hf'
    (setIntegral_mul_gradient_intervalDomainEquivL_restrictL_mul_deriv_eq hI hu)
  rw [hL] at hH hS
  have hwMu := abs_le_of_eq_intervalRepresentativeL ht hI hw.continuous hwu
    (ae_restrict_of_ae_restrict_of_subset hdomball hMu)
  have hend : |(W1p.intervalTraceL ht (intervalDomainEquivL _ _ 2 (W1p.restrictL hI u))).1| ≤ Mu ∧
      |(W1p.intervalTraceL ht (intervalDomainEquivL _ _ 2 (W1p.restrictL hI u))).2| ≤ Mu := by
    rw [W1p.intervalTraceL_apply, hwu, hwu]
    exact ⟨hwMu _ (left_mem_Icc.2 ht.le), hwMu _ (right_mem_Icc.2 ht.le)⟩
  have hrdom : ball x₀ r ⊆ (intervalDomain (x₀ 0 - 3 * r / 2) (x₀ 0 + 3 * r / 2) :
      Set (EuclideanSpace ℝ (Fin 1))) := hdom ▸ ball_subset_ball (by linarith)
  have hγ : 2 - 1 / q.toReal ≤ 2 := by
    have : 0 ≤ 1 / q.toReal := by positivity
    linarith
  exact holderOnWith_and_mul_norm_le_of_eqOn hr
    ((eqOn_preciseRepresentative_gradient_of_eq_intervalRepresentativeL ht hI hw hwu).mono hrdom)
    (fun x hx => Ioo_subset_Icc_self (mem_intervalDomain.1 (hrdom hx))) hC₁ (by positivity)
    (add_add_add_le_mul hr hend.1 hend.2 ENNReal.toReal_nonneg hN KG.coe_nonneg hγ) hH hS

end PDE

end TauCeti
