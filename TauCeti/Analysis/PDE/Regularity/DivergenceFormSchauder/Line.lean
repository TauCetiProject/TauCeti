/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.IntervalDomain
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Interval
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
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
with `C` depending only on `α`, `β`, `q`, `λ`, `Λ` and `M`.

The estimates of `TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled` hold in every
dimension `d` for `q ≥ 2`, where `L^q` data are locally in `H⁻¹`. In dimension one the
divergence-form estimate needs only `q > 1 = d`, and this file covers the remaining range
`1 < q < 2` (and `q = 1`, with the exponent `β = 0`), with the exponent `min α (1 - 1/q)`.

## The argument

The ball `B(x₀, r)` is the interval domain `(c - r, c + r)` with `c = x₀ 0`
(`TauCeti.PDE.coe_intervalDomain_eq_ball`). Testing the equation with `x ↦ φ (x 0)` for test
functions `φ` on the real interval `(c - r, c + r)` shows that the transfer of `u` to that interval
(`TauCeti.PDE.intervalDomainEquivL`) solves `-(a₀₀ v')' = f + F'` with `F = -G₀` there. The
estimate on an interval
(`TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv`), applied on
`[c - r, c + r] ⊆ B(x₀, 2r)`, bounds a `C¹` representative of `v` by its endpoint values, which are
at most `M_u`, and by the data. The precise representative of `∇u` is that representative's
derivative, carried back to the line.

## Main declarations

All in the `TauCeti.PDE` namespace.

* `exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_of_one_le`:
  the scaled interior `C^{1,β}` estimate on the line, for data in `L^q`, `q ≥ 1`.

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

/-- A Hölder bound for `g` on `s` gives one with the same constant and exponent for any `h` on a
set `t` that `TauCeti.PDE.lineEquiv` maps into `s`, provided `h` varies on `t` at most as much as
`g ∘ lineEquiv`. -/
private theorem holderOnWith_of_dist_le_comp_lineEquiv {Y : Type*} [PseudoMetricSpace Y]
    {C α : ℝ≥0} {g : EuclideanSpace ℝ (Fin 1) → Y} {s : Set (EuclideanSpace ℝ (Fin 1))}
    (hg : HolderOnWith C α g s) {t : Set ℝ} (hts : MapsTo lineEquiv t s) {h : ℝ → ℝ}
    (hh : ∀ τ ∈ t, ∀ σ ∈ t, dist (h τ) (h σ) ≤ dist (g (lineEquiv τ)) (g (lineEquiv σ))) :
    HolderOnWith C α h t :=
  HolderOnWith.of_dist_le fun τ hτ σ hσ => (hh τ hτ σ hσ).trans
    (by simpa only [lineEquiv.dist_map] using hg.dist_le (hts hτ) (hts hσ))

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
  · simpa [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply'] using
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

/-- An integral over `Ω` of a function `g` vanishing off an interval domain `(c₀, c₁) ⊆ Ω` is the
integral of `g ∘ lineEquiv` over the real interval `(c₀, c₁)`. -/
private theorem setIntegral_eq_setIntegral_Ioo_of_forall_notMem
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {c₀ c₁ : ℝ} (hB : intervalDomain c₀ c₁ ≤ Omega)
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hg : ∀ x, x 0 ∉ Ioo c₀ c₁ → g x = 0) :
    ∫ x in Omega, g x = ∫ t in Ioo c₀ c₁, g (lineEquiv t) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Omega.isOpen.measurableSet hB
    fun x hx => hg x (by simpa using hx.2), setIntegral_intervalDomain_eq_setIntegral_Ioo]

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
  have hψ : (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) = φ ∘ lineEquiv.symm :=
    TestFunction.compOfIsProperMap_apply _ _ _ _
  have hgψ : ∀ x, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x 0 = deriv φ (x 0) := fun x => by
    rw [hψ, gradient_comp_linearIsometryEquiv_right, LinearIsometryEquiv.symm_symm,
      gradient_eq_deriv', lineEquiv_symm_apply, lineEquiv_apply_zero]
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
          rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem hB fun x hx => by simp [(hφ0 _ hx).2]]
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
      fun x => by
        rw [PiLp.inner_apply, Fin.sum_univ_one, hgψ, real_inner_eq_re_inner, RCLike.inner_apply]
        simp [mul_comm]
    simp_rw [hin]
    rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem hB fun x hx => by simp [(hφ0 _ hx).2]]
    simp
  have hf : ∫ x in Omega, f x * ψ x = ∫ t in Ioo c₀ c₁, f (lineEquiv t) * φ t := by
    rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem hB fun x hx => by simp [hψ, (hφ0 _ hx).1]]
    simp [hψ]
  rw [hL, hG, hf] at h
  simp only [neg_mul, integral_neg, sub_neg_eq_add, h, add_comm]

/-- The ball `B(x₀, r)` of the line is the interval domain `(x₀ 0 - r, x₀ 0 + r)`. -/
private theorem coe_intervalDomain_sub_add_eq_ball (x₀ : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    (intervalDomain (x₀ 0 - r) (x₀ 0 + r) : Set (EuclideanSpace ℝ (Fin 1))) = ball x₀ r := by
  rw [coe_intervalDomain_eq_ball, show (x₀ 0 - r + (x₀ 0 + r)) / 2 = x₀ 0 by ring,
    show (x₀ 0 + r - (x₀ 0 - r)) / 2 = r by ring, lineEquiv_ofLp_zero]

/-- `TauCeti.PDE.lineEquiv` maps `[x₀ 0 - r, x₀ 0 + r]` into `B(x₀, ρ)` when `r < ρ`. -/
private theorem mapsTo_lineEquiv_Icc_ball (x₀ : EuclideanSpace ℝ (Fin 1)) {r ρ : ℝ} (hrρ : r < ρ) :
    MapsTo lineEquiv (Icc (x₀ 0 - r) (x₀ 0 + r)) (ball x₀ ρ) := fun t ht => by
  rw [mem_ball, ← lineEquiv_ofLp_zero x₀, lineEquiv.dist_map, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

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

/-- The `Lᵠ` norm of `f ∘ lineEquiv` on `(c₀, c₁)` is at most that of `f` on any set containing
the interval domain `(c₀, c₁)`, on which `f` is in `Lᵠ`. -/
private theorem toReal_eLpNorm_comp_lineEquiv_le {c₀ c₁ : ℝ} {s : Set (EuclideanSpace ℝ (Fin 1))}
    (hs : (intervalDomain c₀ c₁ : Set (EuclideanSpace ℝ (Fin 1))) ⊆ s)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {q : ℝ≥0∞} (hf : MemLp f q (volume.restrict s)) :
    (eLpNorm (fun t => f (lineEquiv t)) q (volume.restrict (Ioo c₀ c₁))).toReal ≤
      (eLpNorm f q (volume.restrict s)).toReal := by
  rw [← Function.comp_def, eLpNorm_comp_measurePreserving
    (hf.mono_measure (Measure.restrict_mono hs le_rfl)).aestronglyMeasurable
    measurePreserving_lineEquiv_restrict]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl))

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

end PDE

end TauCeti
