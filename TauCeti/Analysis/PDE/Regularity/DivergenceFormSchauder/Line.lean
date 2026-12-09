/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.IntervalDomain
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Interval
import TauCeti.Analysis.PDE.Regularity.FrozenCoefficient
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.HolderOnWith
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Holder

/-!
# The scaled divergence-form Schauder estimate on the Euclidean line

Let `u ∈ H¹(Ω)` be a weak solution of `-(a u')' = f - G'` in an open set `Ω` of the Euclidean line
`EuclideanSpace ℝ (Fin 1)`, with a `1 × 1` coefficient matrix `a`, and let `B(x₀, 2r) ⊆ Ω`.
Suppose that `a` is uniformly elliptic with constants `λ`, `Λ` on `B(x₀, 2r)`, that `a` and `G` are
`α`-Hölder there with constants `K_a` and `K_G`, where `r^α K_a ≤ M` and `α > 0`, that
`f ∈ L^q(B(x₀, 2r))` with `1 ≤ q ≤ ∞`, and that `|u| ≤ M_u` almost everywhere on `B(x₀, 2r)`. For
every `β ≤ α` with `β ≤ 1 - 1/q`, this file proves the interior `C^{1,β}` estimate on
`B(x₀, r)` in its scaled form,

`r^{1+β} [∇u]_{β; B(x₀, r)} + r ‖∇u‖_{∞; B(x₀, r)}`
`  ≤ C (M_u + r^{2-1/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} K_G)`,

for the precise representative of `∇u`
(`exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_of_one_le`
in the `TauCeti.PDE` namespace),
with `C` depending only on `α`, `β`, `q`, `λ`, `Λ` and `M`. For `0 < β < 1` it also proves the
same estimate with the scaled `L²` norm `r^{-1/2} ‖u‖_{L²(B(x₀, 2r))}` in place of `M_u`
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_one_le`),
the form of `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le`.

The estimates of `TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled` hold in every
dimension `d` for `q ≥ 2`, where `L^q` data are locally in `H⁻¹`. In dimension one the
divergence-form estimate needs only `q > 1 = d`, and this file covers the remaining range
`1 < q < 2` (and `q = 1`, with the exponent `β = 0`), with the exponent `min α (1 - 1/q)`.

## The argument

For the form with `M_u`: the ball `B(x₀, r)` is the interval domain `(c - r, c + r)` with
`c = x₀ 0` (`TauCeti.PDE.coe_intervalDomain_eq_ball`). Testing the equation with `x ↦ φ (x 0)` for
test functions `φ` on the real interval `(c - r, c + r)` shows that the transfer of `u` to that
interval (`TauCeti.PDE.intervalDomainEquivL`) solves `-(a₀₀ v')' = f + F'` with `F = -G₀` there.
The estimate on an interval
(`TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv`), applied on
`[c - r, c + r] ⊆ B(x₀, 2r)`, bounds a `C¹` representative of `v` by its endpoint values, which are
at most `M_u`, and by the data. The precise representative of `∇u` is that representative's
derivative, carried back to the line.

For the form with the `L²` norm, a datum `f ∈ L^q` is the derivative of its primitive. Write
`B(x₀, 2r) = (s₀, s₁)` and `Φ(x) = ∫_{s₀}^{x} f`, regarded as a vector field on the line.
Integration by parts (`TauCeti.PDE.setIntegral_mul_eq_neg_setIntegral_inner_primitive`) gives
`∫ f φ = -∫ ⟨Φ, ∇φ⟩` for every test function `φ` on `B(x₀, 2r)`, so the restriction of `u` to
`B(x₀, 2r)` solves `-(a u')' = -(G - Φ)'` with no zeroth-order datum. By Hölder's inequality
`Φ` is `(1 - 1/q)`-Hölder with constant `‖f‖_q`
(`TauCeti.PDE.holderOnWith_lineEquiv_primitive`). On the ball of diameter `4r` the
Hölder exponents of `a`, `G` and `Φ` can all be lowered to `β` (`HolderOnWith.of_le`), at the cost
of the factors `(4r)^{α-β}` and `(4r)^{1-1/q-β}`, and the estimate of
`TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled` with a bounded datum, `q = ∞`,
applies. The lowered constants scale back exactly: `r^{1+β} (4r)^{α-β} K_G = 4^{α-β} r^{1+α} K_G`
and `r^{1+β} (4r)^{1-1/q-β} ‖f‖_q = 4^{1-1/q-β} r^{2-1/q} ‖f‖_q`.

## Main declarations

All in the `TauCeti.PDE` namespace.

* `exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_of_one_le`:
  the scaled interior `C^{1,β}` estimate on the line, for data in `L^q`, `q ≥ 1`.
* `exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_one_le`: the same
  with the scaled `L²` norm of `u`, for `0 < β < 1`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.32 (the interior `C^{1,α}` estimate for divergence-form equations).
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Chapter 5 (data in `L^q` and the exponent
  `1 - n / q`).
-/
public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

namespace PDE

/-- Read along `TauCeti.PDE.lineEquiv` on a set `t` that it maps into `s`, the entry `a₀₀` of a
`1 × 1` coefficient matrix that is uniformly elliptic with constants `λ`, `Λ` on `s`, and whose
bilinear forms are `α`-Hölder on `s` with constant `K_a`, lies between `λ` and `Λ` and is `α`-Hölder
with constant `K_a`. -/
private theorem forall_le_apply_zero_zero_and_holderOnWith
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ} {s : Set (EuclideanSpace ℝ (Fin 1))}
    {lam Lam : ℝ} (h : UniformlyEllipticOn s a lam Lam) {Ka α : ℝ≥0}
    (haK : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) s) {t : Set ℝ}
    (hts : MapsTo lineEquiv t s) :
    (∀ τ ∈ t, lam ≤ a (lineEquiv τ) 0 0 ∧ a (lineEquiv τ) 0 0 ≤ Lam) ∧
      HolderOnWith Ka α (fun τ => a (lineEquiv τ) 0 0) t := by
  refine ⟨fun τ hτ => ⟨?_, (le_abs_self _).trans (h.abs_apply_le (hts hτ) 0 0)⟩,
    holderOnWith_of_dist_le_comp_lineEquiv haK hts fun τ _ σ _ => ?_⟩
  · simpa [Matrix.toQuadraticForm'_apply, Matrix.mulVec_single] using
      h.lower_bound (hts hτ) (EuclideanSpace.single 0 1)
  · -- The entry is the bilinear form at the unit vector.
    have hb := (matrixBilinearForm (a (lineEquiv τ)) -
      matrixBilinearForm (a (lineEquiv σ))).le_opNorm₂ (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1)
    rw [Real.dist_eq, dist_eq_norm (matrixBilinearForm (a (lineEquiv τ)))]
    simpa [Matrix.mulVec_single] using hb

/-- Read along `TauCeti.PDE.lineEquiv` on a set `t` that it maps into `s`, the negated coordinate
`-G₀` of a field `G` that is `α`-Hölder on `s` with constant `K_G` is `α`-Hölder with constant
`K_G`. -/
private theorem holderOnWith_neg_apply_zero_comp_lineEquiv
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {s : Set (EuclideanSpace ℝ (Fin 1))}
    {KG α : ℝ≥0} (hGK : HolderOnWith KG α G s) {t : Set ℝ} (hts : MapsTo lineEquiv t s) :
    HolderOnWith KG α (fun τ => -G (lineEquiv τ) 0) t :=
  holderOnWith_of_dist_le_comp_lineEquiv hGK hts fun τ _ σ _ => by
    rw [dist_neg_neg, Real.dist_eq, dist_eq_norm, ← PiLp.sub_apply]
    exact PiLp.norm_apply_le (G (lineEquiv τ) - G (lineEquiv σ)) (0 : Fin 1)

/-- **The weak equation on the line, restricted to an interval.** Let `u ∈ H¹(Ω)` solve
`-(a u')' = f - G'` weakly on an open set `Ω` of the Euclidean line, tested against test functions
on `Ω`, and let the interval domain `(c₀, c₁)` lie in `Ω`. Then the transfer `v` of `u` to the real
interval `(c₀, c₁)` solves `-(a₀₀ v')' = f + F'` there in the sense of distributions, with the
coefficient, the field and the datum read along `TauCeti.PDE.lineEquiv` and `F = -G₀`. -/
private theorem setIntegral_mul_gradient_mul_deriv_eq_sub
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {c₀ c₁ : ℝ} (hB : intervalDomain c₀ c₁ ≤ Omega)
    {u : W1p volume Omega 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
        ∫ x in Omega, f x * φ x)
    (φ : 𝓓(⟨Ioo c₀ c₁, isOpen_Ioo⟩, ℝ)) :
    ∫ t in Ioo c₀ c₁, a (lineEquiv t) 0 0 *
        W1p.gradient (intervalDomainEquivL c₀ c₁ 2 (W1p.restrictL hB u)) t * deriv φ t =
      (∫ t in Ioo c₀ c₁, f (lineEquiv t) * φ t) -
        ∫ t in Ioo c₀ c₁, -G (lineEquiv t) 0 * deriv φ t := by
  -- The test function `x ↦ φ (x 0)` on `Ω`, supported in the interval domain.
  have hsub : lineEquiv.symm ⁻¹' ((⟨Ioo c₀ c₁, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ) ⊆ Omega :=
    fun x hx => hB (by simpa using hx)
  set ψ : 𝓓(Omega, ℝ) := φ.compOfIsProperMap lineEquiv.symm.contDiff.contDiffOn
    lineEquiv.symm.toHomeomorph.isProperMap hsub
  have hψ : (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) = fun y => φ (y 0) :=
    (TestFunction.compOfIsProperMap_apply _ _ _ _).trans (funext fun y => by simp)
  have hgψ : ∀ x, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x 0 = deriv φ (x 0) := fun x => by
    rw [hψ, gradient_comp_apply_zero, lineEquiv_apply_zero]
  have hφ0 : ∀ t ∉ Ioo c₀ c₁, φ t = 0 ∧ deriv φ t = 0 := fun t ht => by
    have ht' : t ∉ tsupport (φ : ℝ → ℝ) := fun h => ht (φ.tsupport_subset h)
    exact ⟨image_eq_zero_of_notMem_tsupport ht',
      Function.notMem_support.1 fun h => ht' (support_deriv_subset h)⟩
  have h := hu ψ
  rw [energyFormH1_zero_zero_eq_setIntegral] at h
  have hL : ∫ x in Omega, matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ) x) (W1p.gradient u x) =
      ∫ t in Ioo c₀ c₁, a (lineEquiv t) 0 0 *
        W1p.gradient (intervalDomainEquivL c₀ c₁ 2 (W1p.restrictL hB u)) t * deriv φ t := by
    calc _ = ∫ x in Omega, deriv φ (x 0) * (a x 0 0 * W1p.gradient u x 0) := by
          refine integral_congr_ae ?_
          filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ] with x hx
          simp [W1p.gradient_ofTestFunctionₗ, hx, dotProduct, Matrix.mulVec, hgψ]
      _ = ∫ t in Ioo c₀ c₁, deriv φ t * (a (lineEquiv t) 0 0 * W1p.gradient u (lineEquiv t) 0) := by
          rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem
            Omega.isOpen.measurableSet hB fun x hx => by simp [(hφ0 _ hx).2]]
          simp
      _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [gradient_intervalDomainEquivL_ae (W1p.restrictL hB u),
            measurePreserving_lineEquiv_restrict.quasiMeasurePreserving.ae
              (W1p.gradient_restrictL_ae hB u)] with t h1 h2
          rw [h1, h2]
          ring
  have hG : ∫ x in Omega, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
      ∫ t in Ioo c₀ c₁, G (lineEquiv t) 0 * deriv φ t := by
    have hin : ∀ x, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ = G x 0 * deriv φ (x 0) :=
      fun x => by simp only [PiLp.inner_apply, Fin.sum_univ_one, hgψ, Real.inner_apply]
    simp_rw [hin]
    rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem
      Omega.isOpen.measurableSet hB fun x hx => by simp [(hφ0 _ hx).2]]
    simp
  have hf : ∫ x in Omega, f x * ψ x = ∫ t in Ioo c₀ c₁, f (lineEquiv t) * φ t := by
    rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem
      Omega.isOpen.measurableSet hB fun x hx => by simp [hψ, (hφ0 _ hx).1]]
    simp [hψ]
  rw [hL, hG, hf] at h
  simp only [neg_mul, integral_neg, sub_neg_eq_add, h, add_comm]

/-- An almost-everywhere bound `|u| ≤ M_u` on the interval domain `(c₀, c₁)` bounds the endpoint
values of the transfer of `u ∈ H¹(Ω)` to the real interval `(c₀, c₁)`, read off a continuous
function `w` agreeing with its continuous representative on `[c₀, c₁]`: their absolute values sum
to at most `2 M_u`, and `M_u ≥ 0`. -/
private theorem abs_intervalTraceL_add_abs_le_and_nonneg
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {c₀ c₁ : ℝ} (hc : c₀ < c₁)
    (hB : intervalDomain c₀ c₁ ≤ Omega) {u : W1p volume Omega 2} {w : ℝ → ℝ} (hw : Continuous w)
    (hwv : ∀ t : Icc c₀ c₁, W1p.intervalRepresentativeL hc
      (intervalDomainEquivL c₀ c₁ 2 (W1p.restrictL hB u)) t = w t) {Mu : ℝ}
    (hMu : ∀ᵐ x ∂volume.restrict (intervalDomain c₀ c₁ : Set (EuclideanSpace ℝ (Fin 1))),
      |W1p.value u x| ≤ Mu) :
    |(W1p.intervalTraceL hc (intervalDomainEquivL c₀ c₁ 2 (W1p.restrictL hB u))).1| +
        |(W1p.intervalTraceL hc (intervalDomainEquivL c₀ c₁ 2 (W1p.restrictL hB u))).2| ≤
      2 * Mu ∧ 0 ≤ Mu := by
  have hqmp := measurePreserving_lineEquiv_restrict (a := c₀) (b := c₁) |>.quasiMeasurePreserving
  have hend : ∀ t ∈ Icc c₀ c₁, |w t| ≤ Mu := by
    refine ContinuousOn.le_of_ae_restrict_Ioo (μ := volume) hc hw.abs.continuousOn ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hc
        (intervalDomainEquivL c₀ c₁ 2 (W1p.restrictL hB u)),
      value_intervalDomainEquivL_ae (W1p.restrictL hB u), hqmp.ae (W1p.value_restrictL_ae hB u),
      hqmp.ae hMu, ae_restrict_mem measurableSet_Ioo] with t h1 h2 h3 h4 ht
    rw [← hwv ⟨t, Ioo_subset_Icc_self ht⟩, ← projIcc_of_mem hc.le (Ioo_subset_Icc_self ht), ← h1,
      h2, h3]
    exact h4
  rw [W1p.intervalTraceL_apply, hwv, hwv]
  have h₀ := hend _ (left_mem_Icc.2 hc.le)
  exact ⟨by linarith [hend _ (right_mem_Icc.2 hc.le)], (abs_nonneg _).trans h₀⟩

/-- The precise representative of the gradient of `u ∈ H¹(Ω)` on an interval domain inside `Ω` is
the derivative, carried to the line by `TauCeti.PDE.lineEquiv`, of a `C¹` function `w` agreeing on
`[c₀, c₁]` with the continuous representative of the transfer of `u` to `(c₀, c₁)`. -/
private theorem eqOn_preciseRepresentative_gradient_intervalDomain
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {c₀ c₁ : ℝ} (hc : c₀ < c₁)
    (hB : intervalDomain c₀ c₁ ≤ Omega) {u : W1p volume Omega 2} {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (hwv : ∀ t : Icc c₀ c₁, W1p.intervalRepresentativeL hc
      (intervalDomainEquivL c₀ c₁ 2 (W1p.restrictL hB u)) t = w t) :
    EqOn (preciseRepresentative volume
        (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)))
      (fun x => lineEquiv (deriv w (x 0))) (intervalDomain c₀ c₁) := by
  set v := intervalDomainEquivL c₀ c₁ 2 (W1p.restrictL hB u)
  -- On the open interval the weak derivative of `v` is `w'`.
  have hgw : W1p.gradient v =ᵐ[volume.restrict (Ioo c₀ c₁)] deriv w := by
    filter_upwards [W1p.deriv_intervalRepresentativeL_ae_eq_gradient hc v,
      ae_restrict_mem measurableSet_Ioo] with t h ht
    rw [← h]
    refine Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
      fun s hs => ?_)
    beta_reduce
    rw [projIcc_of_mem hc.le (Ioo_subset_Icc_self hs)]
    exact hwv _
  have hv : W1p.restrictL hB u = (intervalDomainEquivL c₀ c₁ 2).symm v := by simp [v]
  refine eqOn_preciseRepresentative_of_continuousOn (intervalDomain c₀ c₁).isOpen ?_ ?_
    (lineEquiv.continuous.comp ((hw.continuous_deriv le_rfl).comp (by fun_prop))).continuousOn
  · exact IntegrableOn.locallyIntegrableOn (((Lp.memLp (W1p.gradient u)).mono_measure
      (Measure.restrict_mono hB le_rfl)).integrable one_le_two)
  · filter_upwards [W1p.gradient_restrictL_ae hB u, gradient_intervalDomainEquivL_symm_ae v,
      measurePreserving_lineEquiv_symm_restrict.quasiMeasurePreserving.ae hgw] with x h1 h2 h3
    rw [← h1, hv, h2]
    simpa using congrArg lineEquiv h3

/-- The arithmetic of the constants: the data term `X + (2r)^e N' + (2r)^{1+α} K` of the estimate
on the interval `[x₀ 0 - r, x₀ 0 + r]` of length `2r`, with `X ≤ 2 M_u`, `N' ≤ N` and `e ≤ 2`, is
at most `(4 + 2^{1+α})` times the data term `M_u + r^e N + r^{1+α} K` on the ball. -/
private theorem add_add_le_mul_add_add {X Mu N N' K r e α : ℝ} (hX : X ≤ 2 * Mu) (hMu : 0 ≤ Mu)
    (hN' : 0 ≤ N') (hN : N' ≤ N) (hK : 0 ≤ K) (hr : 0 < r) (he : e ≤ 2) :
    X + (2 * r) ^ e * N' + (2 * r) ^ (1 + α) * K ≤
      (4 + 2 ^ (1 + α)) * (Mu + r ^ e * N + r ^ (1 + α) * K) := by
  rw [Real.mul_rpow zero_le_two hr.le, Real.mul_rpow zero_le_two hr.le]
  have h2e : (2 : ℝ) ^ e ≤ 4 := by
    calc (2 : ℝ) ^ e ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two he
      _ = 4 := by norm_num
  have hre : 0 ≤ r ^ e := by positivity
  have hrα : 0 ≤ r ^ (1 + α) := by positivity
  have h2α : 0 ≤ (2 : ℝ) ^ (1 + α) := by positivity
  have h1 : 2 ^ e * r ^ e * N' ≤ 4 * (r ^ e * N) := by
    calc 2 ^ e * r ^ e * N' ≤ 4 * r ^ e * N := by gcongr
      _ = _ := by ring
  nlinarith [mul_nonneg h2α hMu, mul_nonneg h2α (mul_nonneg hre (hN'.trans hN)),
    mul_nonneg (mul_nonneg hrα hK) (show (0 : ℝ) ≤ 4 by norm_num)]

/-- The interval estimate on `[x₀ 0 - r, x₀ 0 + r]`, of length `2r`, for a `C¹` function `w` gives
the scaled estimate on `B(x₀, r)` for a function `P` equal there to `x ↦ lineEquiv (w' (x 0))`,
once the data term `Q'` on the interval is at most `K Q`. -/
private theorem holderOnWith_and_mul_norm_le_of_eqOn {P : EuclideanSpace ℝ (Fin 1) →
    EuclideanSpace ℝ (Fin 1)} {w : ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin 1)} {r C₀ K Q Q' : ℝ}
    {β : ℝ≥0} (hr : 0 < r) (hC₀ : 0 ≤ C₀) (hQ' : 0 ≤ Q') (hQ : Q' ≤ K * Q)
    (hP : EqOn P (fun x => lineEquiv (deriv w (x 0))) (ball x₀ r))
    (hH : HolderOnWith (C₀ * (2 * r) ^ (-(1 + (β : ℝ))) * Q').toNNReal β (deriv w)
      (Icc (x₀ 0 - r) (x₀ 0 + r)))
    (hS : ∀ t ∈ Icc (x₀ 0 - r) (x₀ 0 + r), 2 * r * |deriv w t| ≤ C₀ * Q') :
    HolderOnWith (C₀ * K * r ^ (-(1 + (β : ℝ))) * Q).toNNReal β P (ball x₀ r) ∧
      ∀ x ∈ ball x₀ r, r * ‖P x‖ ≤ C₀ * K * Q := by
  have hx0 : ∀ x ∈ ball x₀ r, x 0 ∈ Icc (x₀ 0 - r) (x₀ 0 + r) := fun x hx => by
    rw [← coe_intervalDomain_sub_add_eq_ball] at hx
    exact Ioo_subset_Icc_self (by simpa using hx)
  refine ⟨?_, fun x hx => ?_⟩
  · have h2r : (2 * r) ^ (-(1 + (β : ℝ))) ≤ r ^ (-(1 + (β : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hr (by linarith) (by linarith [β.coe_nonneg])
    refine (HolderOnWith.congr (HolderOnWith.of_dist_le fun x hx y hy => ?_) hP.symm).mono_const
      (Real.toNNReal_le_toNNReal ((mul_le_mul (mul_le_mul_of_nonneg_left h2r hC₀) hQ hQ'
        (by positivity)).trans_eq (by ring)))
    rw [lineEquiv.dist_map, ← lineEquiv.symm.dist_map x y, lineEquiv_symm_apply,
      lineEquiv_symm_apply]
    exact hH.dist_le (hx0 x hx) (hx0 y hy)
  · rw [hP hx, lineEquiv.norm_map, Real.norm_eq_abs]
    have h2 := hS _ (hx0 x hx)
    calc r * |deriv w (x 0)| ≤ 2 * r * |deriv w (x 0)| := by
          nlinarith [abs_nonneg (deriv w (x 0))]
      _ ≤ C₀ * Q' := h2
      _ ≤ C₀ * (K * Q) := mul_le_mul_of_nonneg_left hQ hC₀
      _ = _ := by ring

/-- **The interior Schauder estimate for divergence-form equations on the line, in scaled form.**
Let `0 < α`, `1 ≤ q ≤ ∞` and `β ≤ α` with `β ≤ 1 - 1/q`, where `1/∞ = 0`. There is a constant
`C`, depending only on `α`, `β`, `q`, `λ`, `Λ` and `M`, such that the following holds. Let `Ω` be
an open subset of the Euclidean line and let `u ∈ H¹(Ω)` be a weak solution of
`-(a u')' = f - G'` in `Ω`, that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test
function `φ`. Let `B(x₀, 2r) ⊆ Ω`, let `a` be uniformly elliptic with constants `λ`, `Λ` on
`B(x₀, 2r)`, let `a` and `G` be `α`-Hölder on `B(x₀, 2r)` with constants `K_a` and `K_G`, the
oscillation of `a` measured in the operator norm of the attached bilinear forms, where
`r^α K_a ≤ M`, let `f ∈ L^q(B(x₀, 2r))`, and let `|u| ≤ M_u` almost everywhere on `B(x₀, 2r)`.
Write

`Q = M_u + r^{2-1/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} K_G`.

Then the precise representative of `∇u` is `β`-Hölder on `B(x₀, r)` with constant
`C r^{-(1+β)} Q`, and `r ‖∇u(x)‖ ≤ C Q` for every `x ∈ B(x₀, r)`. In other words
`r^{1+β} [∇u]_{β; B(x₀, r)} + r ‖∇u‖_{∞; B(x₀, r)} ≤ 2 C Q`. This is the one-dimensional case of
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le`
for every `q ≥ 1` instead of `q ≥ 2`; the largest admissible exponent is `β = min α (1 - 1/q)`,
which is positive for every `q > 1`. -/
theorem
    exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_of_one_le
    {α β : ℝ≥0} (hα : 0 < α) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - 1 / q.toReal) {lam Lam M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ (Fin 1))}
      {u : W1p volume Omega 2}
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
  · exact ⟨0, le_rfl, fun h _ _ _ _ _ _ _ _ => absurd h.pos hlam⟩
  obtain ⟨C₀, hC₀, hint⟩ := exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv
    (Lam := Lam) (M := 2 ^ (α : ℝ) * M) hlam
  refine ⟨C₀ * (4 + 2 ^ (1 + (α : ℝ))), by positivity, ?_⟩
  intro Omega u a G f Ka KG x₀ r Mu h haK hGK hM hf hu hMu hr hball
  -- Work on the interval `[x₀ 0 - r, x₀ 0 + r]`, whose interior is `B(x₀, r)`.
  have hx : x₀ 0 - r < x₀ 0 + r := by linarith
  have hBr := coe_intervalDomain_sub_add_eq_ball x₀ r
  have hBr2 : (intervalDomain (x₀ 0 - r) (x₀ 0 + r) : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      ball x₀ (2 * r) := hBr ▸ ball_subset_ball (by linarith)
  have hB : intervalDomain (x₀ 0 - r) (x₀ 0 + r) ≤ Omega := hBr2.trans hball
  have hmaps := mapsTo_lineEquiv_Icc_ball x₀ (show r < 2 * r by linarith)
  have hL : x₀ 0 + r - (x₀ 0 - r) = 2 * r := by ring
  have hKa : (Ka : ℝ) * (x₀ 0 + r - (x₀ 0 - r)) ^ (α : ℝ) ≤ 2 ^ (α : ℝ) * M := by
    rw [hL, Real.mul_rpow zero_le_two hr.le]
    calc _ = 2 ^ (α : ℝ) * (Ka * r ^ (α : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)
  have hfB := hf.mono_measure (Measure.restrict_mono hBr2 le_rfl)
  obtain ⟨hab, haH⟩ := forall_le_apply_zero_zero_and_holderOnWith h haK hmaps
  obtain ⟨w, hw, hwv, hH, hS⟩ := hint hx hα hβα hq hβq hab haH hKa
    (holderOnWith_neg_apply_zero_comp_lineEquiv hGK hmaps)
    (hfB.comp_measurePreserving measurePreserving_lineEquiv_restrict)
    (setIntegral_mul_gradient_mul_deriv_eq_sub hB hu)
  rw [hL] at hH hS
  -- The data of the interval estimate are bounded by those on the ball.
  obtain ⟨htr, hMu0⟩ := abs_intervalTraceL_add_abs_le_and_nonneg hx hB hw.continuous hwv
    (ae_restrict_of_ae_restrict_of_subset hBr2 hMu)
  have hQ := add_add_le_mul_add_add (α := α) (K := KG) htr hMu0 ENNReal.toReal_nonneg
    (toReal_eLpNorm_comp_lineEquiv_le hBr2 hf) KG.coe_nonneg hr (show 2 - 1 / q.toReal ≤ 2 by
      linarith [one_div_nonneg.2 (ENNReal.toReal_nonneg (a := q))])
  have hgrad := eqOn_preciseRepresentative_gradient_intervalDomain hx hB hw hwv
  rw [hBr] at hgrad
  exact holderOnWith_and_mul_norm_le_of_eqOn hr hC₀ (by positivity) hQ hgrad hH hS

/-- For `f ∈ L^q(S)`, `q ≥ 1`, where `S` is the interval domain `(s₀, s₁)`, `f` is integrable
along `(s₀, s₁)` and its primitive `Φ(x) = ∫_{s₀}^{x} f` along the unit vector of the line is
`(1 - 1/q)`-Hölder on `S` with constant `‖f‖_{L^q(S)}`. -/
private theorem intervalIntegrable_and_holderOnWith_primitive {s₀ s₁ : ℝ} (hs : s₀ < s₁)
    {S : Set (EuclideanSpace ℝ (Fin 1))} (hS : (intervalDomain s₀ s₁ : Set _) = S)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hf : MemLp f q (volume.restrict S)) :
    IntervalIntegrable (fun t => f (lineEquiv t)) volume s₀ s₁ ∧
    HolderOnWith (eLpNorm f q (volume.restrict S)).toNNReal (1 - 1 / q.toReal).toNNReal
      (fun x => lineEquiv (∫ t in s₀..x 0, f (lineEquiv t))) S := by
  subst hS
  have hg : MemLp (fun t => f (lineEquiv t)) q (volume.restrict (Ioo s₀ s₁)) :=
    hf.comp_measurePreserving measurePreserving_lineEquiv_restrict
  have : IsFiniteMeasure (volume.restrict (Ioo s₀ s₁)) := Real.isFiniteMeasure_restrict_Ioo s₀ s₁
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le).2 (hg.integrable hq), ?_⟩
  rw [← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
    measurePreserving_lineEquiv_restrict]
  exact holderOnWith_lineEquiv_primitive hs hq hg

/-- The weak equation `-(a u')' = f - G'` on `Ω`, tested against test functions, holds for the
restriction of `u` to an interval domain `(s₀, s₁) ⊆ Ω`, tested against test functions there, in
the form `-(a u')' = -(G - Φ)'` with `Φ(x) = ∫_{s₀}^{x} f`, provided `f` is integrable along
`(s₀, s₁)`, the coefficient is essentially bounded and `G` and `Φ` are square integrable up to
constants on `(s₀, s₁)`. -/
private theorem energyFormH1_restrictL_eq_setIntegral_inner_sub_primitive
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (hB : intervalDomain s₀ s₁ ≤ Omega)
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    (ha : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤
      (volume.restrict (intervalDomain s₀ s₁ : Set (EuclideanSpace ℝ (Fin 1)))))
    {u : W1p volume Omega 2} {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
        ∫ x in Omega, f x * φ x)
    (hf : IntervalIntegrable (fun t => f (lineEquiv t)) volume s₀ s₁)
    {c c' : EuclideanSpace ℝ (Fin 1)}
    (hGc : MemLp (fun x => G x - c) 2
      (volume.restrict (intervalDomain s₀ s₁ : Set (EuclideanSpace ℝ (Fin 1)))))
    (hΦc : MemLp (fun x => lineEquiv (∫ t in s₀..x 0, f (lineEquiv t)) - c') 2
      (volume.restrict (intervalDomain s₀ s₁ : Set (EuclideanSpace ℝ (Fin 1)))))
    (φ : 𝓓(intervalDomain s₀ s₁, ℝ)) :
    energyFormH1 a 0 0 (W1p.restrictL hB u)
        (W1p.ofTestFunctionₗ volume (intervalDomain s₀ s₁) 2 φ) =
      (∫ x in intervalDomain s₀ s₁, ⟪G x - lineEquiv (∫ t in s₀..x 0, f (lineEquiv t)),
        ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
        ∫ x in intervalDomain s₀ s₁, (0 : EuclideanSpace ℝ (Fin 1) → ℝ) x * φ x := by
  set Φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x => lineEquiv (∫ t in s₀..x 0, f (lineEquiv t))
  have hfun : ((fun x => G x - c) - fun x => Φ x - c') = fun x => G x - Φ x - (c - c') := by
    funext x
    simp only [Pi.sub_apply]
    abel
  have hGΦ : MemLp (fun x => G x - Φ x - (c - c')) 2
      (volume.restrict (intervalDomain s₀ s₁ : Set (EuclideanSpace ℝ (Fin 1)))) :=
    hfun ▸ hGc.sub hΦc
  have htoLp : hGΦ.toLp = hGc.toLp - hΦc.toLp := by
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (by rw [hfun])
  -- A test function on an open set `U` vanishes off `U`, so `∫_U f χ = ∫ f χ`.
  have hfint {U : Opens (EuclideanSpace ℝ (Fin 1))} (χ : 𝓓(U, ℝ)) :
      ∫ x in U, f x * χ x = ∫ x, f x * χ x := by
    simpa only [smul_eq_mul, mul_comm] using
      setIntegral_smul_eq_integral_smul (μ := volume) (w := f) χ
  -- The functional `v ↦ ∫ ⟨G - Φ, ∇v⟩` agrees with `a(u, ·)` on test functions on `(s₀, s₁)`.
  let ℓ : W1p volume (intervalDomain s₀ s₁) 2 →L[ℝ] ℝ := (innerSL ℝ hGΦ.toLp).comp W1p.gradient
  have hℓ : ∀ (φ : 𝓓(intervalDomain s₀ s₁, ℝ)) (ψ : 𝓓(Omega, ℝ)),
      (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) = φ →
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 ψ) =
        ℓ (W1p.ofTestFunctionₗ volume (intervalDomain s₀ s₁) 2 φ) := by
    intro φ ψ hψ
    simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    calc energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 ψ)
        -- The equation, with both integrals moved to the whole line.
        _ = (∫ x, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) + ∫ x, f x * ψ x := by
          rw [hu ψ, hfint ψ,
            ψ.setIntegral_inner_gradient_eq_integral_inner_gradient G ψ.tsupport_subset]
        -- Since `ψ = φ`, both integrals live on `(s₀, s₁)`.
        _ = (∫ x in intervalDomain s₀ s₁, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
            ∫ x in intervalDomain s₀ s₁, f x * φ x := by
          rw [hψ, ← hfint φ,
            φ.setIntegral_inner_gradient_eq_integral_inner_gradient G φ.tsupport_subset]
        -- Integration by parts against the primitive `Φ`.
        _ = (∫ x in intervalDomain s₀ s₁, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) -
            ∫ x in intervalDomain s₀ s₁, ⟪Φ x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ := by
          rw [setIntegral_mul_eq_neg_setIntegral_inner_primitive hs hf φ, ← sub_eq_add_neg]
        -- The pairing of `G - Φ` with `∇φ`, up to the constants `c` and `c'`.
        _ = ⟪hGΦ.toLp, W1p.gradient (W1p.ofTestFunctionₗ volume (intervalDomain s₀ s₁) 2 φ)⟫_ℝ := by
          rw [htoLp, inner_sub_left, inner_toLp_gradient_ofTestFunctionₗ hGc φ,
            inner_toLp_gradient_ofTestFunctionₗ hΦc φ]
  refine (energyFormH1_restrictL_eq_of_forall_testFunction hB ha ℓ hℓ
    ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩).trans ?_
  simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [inner_toLp_gradient_ofTestFunctionₗ hGΦ φ]
  simp [Φ]

/-- The scaling of the lowered Hölder constants: with `γ = 1 - 1/q`,
`r^{1+β} (K (4r)^{α-β} + N (4r)^{γ-β}) = 4^{α-β} r^{1+α} K + 4^{γ-β} r^{1+γ} N`. -/
private theorem rpow_mul_mul_rpow_add_mul_rpow {r : ℝ} (hr : 0 < r) (α β γ K N : ℝ) :
    r ^ (1 + β) * (K * (4 * r) ^ (α - β) + N * (4 * r) ^ (γ - β)) =
      4 ^ (α - β) * (r ^ (1 + α) * K) + 4 ^ (γ - β) * (r ^ (1 + γ) * N) := by
  rw [Real.mul_rpow (by norm_num) hr.le, Real.mul_rpow (by norm_num) hr.le]
  have h₁ : r ^ (1 + β) * r ^ (α - β) = r ^ (1 + α) := by
    rw [← Real.rpow_add hr]
    ring_nf
  have h₂ : r ^ (1 + β) * r ^ (γ - β) = r ^ (1 + γ) := by
    rw [← Real.rpow_add hr]
    ring_nf
  linear_combination (4 ^ (α - β) * K) * h₁ + (4 ^ (γ - β) * N) * h₂

/-- The scaling of the lowered Hölder constant of the coefficient: if `K r^α ≤ M`, then
`K (4r)^{α-β} r^β = 4^{α-β} K r^α ≤ 4^{α-β} M`. -/
private theorem mul_mul_rpow_sub_mul_rpow_le {r K M α β : ℝ} (hr : 0 < r)
    (hM : K * r ^ α ≤ M) : K * (4 * r) ^ (α - β) * r ^ β ≤ 4 ^ (α - β) * M := by
  have h₁ : r ^ (α - β) * r ^ β = r ^ α := by rw [← Real.rpow_add hr, sub_add_cancel]
  calc K * (4 * r) ^ (α - β) * r ^ β = 4 ^ (α - β) * (K * r ^ α) := by
        rw [Real.mul_rpow (by norm_num) hr.le, ← h₁]
        ring
    _ ≤ 4 ^ (α - β) * M := mul_le_mul_of_nonneg_left hM (by positivity)

/-- **The reduction to a bounded datum.** Under the hypotheses of the scaled estimate on the
line, with `(s₀, s₁) = B(x₀, 2r)`, the restriction of `u` to `(s₀, s₁)` solves an equation
`-(a u')' = -G₁'` with no zeroth-order datum, where `a` and `G₁` are `β`-Hölder on `B(x₀, 2r)`
with constants `K₁`, `K₂` satisfying `r^β K₁ ≤ 4^{α-β} M` and
`r^{1+β} K₂ = 4^{α-β} r^{1+α} K_G + 4^{1-1/q-β} r^{2-1/q} ‖f‖_q`. -/
private theorem exists_forall_energyFormH1_restrictL_eq_and_holderOnWith
    {α β : ℝ≥0} (hβ : 0 < β) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - 1 / q.toReal) {lam Lam M : ℝ}
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {u : W1p volume Omega 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {Ka KG : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (h : UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam)
    (haK : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ (2 * r)))
    (hGK : HolderOnWith KG α G (ball x₀ (2 * r))) (hM : (Ka : ℝ) * r ^ (α : ℝ) ≤ M)
    (hf : MemLp f q (volume.restrict (ball x₀ (2 * r))))
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
        ∫ x in Omega, f x * φ x)
    (hr : 0 < r) (hball : ball x₀ (2 * r) ⊆ Omega) :
    (intervalDomain (x₀ 0 - 2 * r) (x₀ 0 + 2 * r) : Set (EuclideanSpace ℝ (Fin 1))) =
      ball x₀ (2 * r) ∧
    ∃ (hB : intervalDomain (x₀ 0 - 2 * r) (x₀ 0 + 2 * r) ≤ Omega)
      (G' : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (Ka' KG' : ℝ≥0),
      HolderOnWith Ka' β (fun x => matrixBilinearForm (a x)) (ball x₀ (2 * r)) ∧
      (Ka' : ℝ) * r ^ (β : ℝ) ≤ 4 ^ ((α : ℝ) - β) * M ∧
      HolderOnWith KG' β G' (ball x₀ (2 * r)) ∧
      r ^ (1 + (β : ℝ)) * KG' = 4 ^ ((α : ℝ) - β) * (r ^ (1 + (α : ℝ)) * KG) +
        4 ^ (1 - 1 / q.toReal - β) * (r ^ (2 - 1 / q.toReal) *
          (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal) ∧
      ∀ φ : 𝓓(intervalDomain (x₀ 0 - 2 * r) (x₀ 0 + 2 * r), ℝ),
        energyFormH1 a 0 0 (W1p.restrictL hB u)
            (W1p.ofTestFunctionₗ volume (intervalDomain (x₀ 0 - 2 * r) (x₀ 0 + 2 * r)) 2 φ) =
          (∫ x in intervalDomain (x₀ 0 - 2 * r) (x₀ 0 + 2 * r),
            ⟪G' x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
            ∫ x in intervalDomain (x₀ 0 - 2 * r) (x₀ 0 + 2 * r),
              (0 : EuclideanSpace ℝ (Fin 1) → ℝ) x * φ x := by
  set s₀ := x₀ 0 - 2 * r
  set s₁ := x₀ 0 + 2 * r
  have hs : s₀ < s₁ := by simp only [s₀, s₁]; linarith
  have hα : 0 < α := hβ.trans_le hβα
  have hγ : 0 ≤ 1 - 1 / q.toReal := ENNReal.one_sub_one_div_toReal_nonneg hq
  have hID : (intervalDomain s₀ s₁ : Set (EuclideanSpace ℝ (Fin 1))) = ball x₀ (2 * r) := by
    rw [coe_intervalDomain_eq_ball, show (s₀ + s₁) / 2 = x₀ 0 by simp only [s₀, s₁]; ring,
      show (s₁ - s₀) / 2 = 2 * r by simp only [s₀, s₁]; ring, lineEquiv_ofLp_zero]
  have hB : intervalDomain s₀ s₁ ≤ Omega := by
    rw [← SetLike.coe_subset_coe, hID]
    exact hball
  refine ⟨hID, hB, ?_⟩
  -- The ball `B(x₀, 2r)` has diameter at most `4r`, so Hölder exponents can be lowered to `β`.
  have hdiam : ∀ x ∈ ball x₀ (2 * r), ∀ y ∈ ball x₀ (2 * r), edist x y ≤ (4 * r).toNNReal :=
    fun x hx y hy => by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by
        linarith [dist_triangle_right x y x₀, mem_ball.1 hx, mem_ball.1 hy])
  have h4r : ((4 * r).toNNReal : ℝ) = 4 * r := Real.coe_toNNReal _ (by positivity)
  -- The primitive `Φ` of `f` along the line.
  obtain ⟨hgi, hΦ⟩ := intervalIntegrable_and_holderOnWith_primitive hs hID hq hf
  have hΦβ := hΦ.of_le hdiam ((Real.le_toNNReal_iff_coe_le hγ).2 hβq)
  have hGβ := (hGK.of_le hdiam hβα).sub hΦβ
  refine ⟨fun x => G x - lineEquiv (∫ t in s₀..x 0, f (lineEquiv t)),
    Ka * (4 * r).toNNReal ^ ((α : ℝ) - β), _, haK.of_le hdiam hβα, ?_, hGβ, ?_, fun φ => ?_⟩
  · push_cast [NNReal.coe_rpow, h4r]
    exact mul_mul_rpow_sub_mul_rpow_le hr hM
  · push_cast [NNReal.coe_rpow, h4r, Real.coe_toNNReal _ hγ, ENNReal.coe_toNNReal_eq_toReal]
    rw [rpow_mul_mul_rpow_add_mul_rpow hr, show 1 + (1 - 1 / q.toReal) = 2 - 1 / q.toReal by ring]
  · -- The equation with the datum moved into the field.
    have hGc := memLp_sub_of_holderOnWith (μ := volume) (p := 2)
      (intervalDomain s₀ s₁).isOpen.measurableSet hID.le hα hGK
    have hΦc := memLp_sub_of_holderOnWith (μ := volume) (p := 2)
      (intervalDomain s₀ s₁).isOpen.measurableSet hID.le hβ hΦβ
    exact energyFormH1_restrictL_eq_setIntegral_inner_sub_primitive hs.le hB
      (memLp_energyIntegrand_of_holderOnWith (mu := volume) hID.le (h.mono_set hID.le) hα haK)
      hu hgi hGc hΦc φ

/-- The data term of the reduced estimate is at most `1 + 4^{α-β} + 4^{γ-β}` times the original
one: `U + (A Y + B X) ≤ (1 + A + B) (U + X + Y)` for nonnegative `U, X, Y, A, B`. -/
private theorem add_mul_add_mul_le {U X Y A B : ℝ} (hU : 0 ≤ U) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : U + (A * Y + B * X) ≤ (1 + A + B) * (U + X + Y) := by
  nlinarith [mul_nonneg hA hU, mul_nonneg hA hX, mul_nonneg hB hU, mul_nonneg hB hY]

/-- **The interior Schauder estimate for divergence-form equations on the line, in scaled
form, for every `q ≥ 1`.** Let `0 < β < 1`, `β ≤ α`, `1 ≤ q ≤ ∞` and `β ≤ 1 - 1/q`. There is a
constant `C`, depending only on `α`, `β`, `q`, `λ`, `Λ` and `M`, with the following property. Let
`u ∈ H¹(Ω)` solve `-(a u')' = f - G'` weakly in an open set `Ω` of the line, tested against test
functions, let `r > 0` with `B(x₀, 2r) ⊆ Ω`, let `a` be uniformly elliptic with constants `λ`,
`Λ` on `B(x₀, 2r)`, let `a` and `G` be `α`-Hölder there with constants `K_a` and `K_G`, where
`r^α K_a ≤ M`, and let `f ∈ L^q(B(x₀, 2r))`. Write

`Q = r^{-1/2} ‖u‖_{L²(B(x₀, 2r))} + r^{2-1/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} K_G`.

Then the precise representative of `u'` is `β`-Hölder on `B(x₀, r)` with constant
`C r^{-(1+β)} Q`, and `r ‖u'(x)‖ ≤ C Q` for every `x ∈ B(x₀, r)`. This is
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le` in dimension
one without the restriction `q ≥ 2`; the largest admissible exponent is `β = min α (1 - 1/q)`
when this is less than `1`, which is positive for every `q > 1`. -/
theorem exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_one_le
    {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - 1 / q.toReal) {lam Lam M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ (Fin 1))}
      {u : W1p volume Omega 2}
      {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
      {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
      {f : EuclideanSpace ℝ (Fin 1) → ℝ} {Ka KG : ℝ≥0}
      {x₀ : EuclideanSpace ℝ (Fin 1)} {r : ℝ},
      UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ (2 * r)) →
      HolderOnWith KG α G (ball x₀ (2 * r)) → (Ka : ℝ) * r ^ (α : ℝ) ≤ M →
      MemLp f q (volume.restrict (ball x₀ (2 * r))) →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
          ∫ x in Omega, f x * φ x) →
      0 < r → ball x₀ (2 * r) ⊆ Omega →
      HolderOnWith (C * r ^ (-(1 + (β : ℝ))) * (r ^ (-(1 / 2 : ℝ)) *
            √(∫ x in ball x₀ (2 * r), W1p.value u x ^ 2) +
          r ^ (2 - 1 / q.toReal) * (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * KG)).toNNReal β
        (preciseRepresentative volume
          (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)))
        (ball x₀ r) ∧
      ∀ x ∈ ball x₀ r, r * ‖preciseRepresentative volume
          (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x‖ ≤
        C * (r ^ (-(1 / 2 : ℝ)) * √(∫ x in ball x₀ (2 * r), W1p.value u x ^ 2) +
          r ^ (2 - 1 / q.toReal) * (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * KG) := by
  obtain ⟨C₀, hC₀, hS⟩ := exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le
    (n := 0) hβ hβ1 le_rfl (q := ⊤) le_top (by simpa using hβ1.le) (lam := lam) (Lam := Lam)
    (M := 4 ^ ((α : ℝ) - β) * M)
  refine ⟨C₀ * (1 + 4 ^ ((α : ℝ) - β) + 4 ^ (1 - 1 / q.toReal - β)), by positivity, ?_⟩
  intro Omega u a G f Ka KG x₀ r h haK hGK hM hf hu hr hball
  obtain ⟨hID, hB, G', Ka', KG', haK', hM', hGK', hKG', hu'⟩ :=
    exists_forall_energyFormH1_restrictL_eq_and_holderOnWith hβ hβα hq hβq h haK hGK hM hf hu hr
      hball
  obtain ⟨hH, hsup⟩ := hS (u := W1p.restrictL hB u) (f := 0) h haK' hGK' hM' MemLp.zero hu' hr
    hID.ge
  -- The restriction has the same gradient near `B(x₀, r)` and the same values on `B(x₀, 2r)`.
  have hpr := W1p.eqOn_preciseRepresentative_gradient_restrictL hB u (s := ball x₀ r)
    ((ball_subset_ball (by linarith)).trans hID.ge)
  have hval := W1p.value_restrictL_ae_of_subset hB hID.ge u
  have hint : ∫ x in ball x₀ (2 * r), W1p.value (W1p.restrictL hB u) x ^ 2 =
      ∫ x in ball x₀ (2 * r), W1p.value u x ^ 2 :=
    integral_congr_ae (hval.mono fun x hx => by simp only [hx])
  -- At `d = 1` and `f = 0` the data term of the reduced estimate is
  -- `r^{-1/2} ‖u‖_{L²(B(x₀, 2r))} + r^{1+β} K_G'`.
  simp only [Nat.cast_zero, zero_add, eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero,
    hint] at hH hsup
  -- The data term of the reduced estimate is controlled by that of the original one.
  have hQ : r ^ (-(1 / 2 : ℝ)) * √(∫ x in ball x₀ (2 * r), W1p.value u x ^ 2) +
      r ^ (1 + (β : ℝ)) * KG' ≤
      (1 + 4 ^ ((α : ℝ) - β) + 4 ^ (1 - 1 / q.toReal - β)) *
        (r ^ (-(1 / 2 : ℝ)) * √(∫ x in ball x₀ (2 * r), W1p.value u x ^ 2) +
          r ^ (2 - 1 / q.toReal) * (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * KG) := by
    rw [hKG']
    exact add_mul_add_mul_le (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity)
  refine ⟨(hH.congr hpr).mono_const (Real.toNNReal_le_toNNReal ?_), fun x hx => ?_⟩
  · calc _ ≤ C₀ * r ^ (-(1 + (β : ℝ))) * _ :=
          mul_le_mul_of_nonneg_left hQ (mul_nonneg hC₀ (by positivity))
      _ = _ := by ring
  · rw [← hpr hx]
    calc _ ≤ _ := hsup x hx
      _ ≤ C₀ * _ := mul_le_mul_of_nonneg_left hQ hC₀
      _ = _ := by ring

end PDE

end TauCeti
