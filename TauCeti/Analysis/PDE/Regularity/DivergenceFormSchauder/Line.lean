/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Analysis.PDE.IntervalDomain
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Interval
import TauCeti.Analysis.Sobolev.W1p.Lipschitz
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The scaled divergence-form Schauder estimate on the line

Let `u ∈ H¹(Ω)` be a weak solution of `-(a u')' = f - G'` in an open subset `Ω` of the Euclidean
line `ℝ¹ = EuclideanSpace ℝ (Fin 1)`, in the form `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` used in
every dimension, and let `B(x₀, 2r) ⊆ Ω`. Suppose that `a` is uniformly elliptic with constants
`λ`, `Λ` on `B(x₀, 2r)`, that `a` and `G` are `α`-Hölder there with constants `K_a` and `K_G`,
where `r^α K_a ≤ M`, that `f ∈ L^q(B(x₀, 2r))` with `1 ≤ q ≤ ∞`, and that `|u| ≤ M_u` almost
everywhere on `B(x₀, 2r)`. For every `β ≤ α` with `β ≤ 1 - 1 / q`, this file proves the interior
`C^{1,β}` estimate on `B(x₀, r)` in its scaled form,

`r^{1+β} [∇u]_{β; B(x₀, r)} + r ‖∇u‖_{∞; B(x₀, r)}`
`  ≤ C (M_u + r^{2-1/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} K_G)`,

for the precise representative of `∇u`
(`exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_fin_one`),
with `C` depending only on `α`, `λ`, `Λ` and `M`.

This is the one-dimensional case of
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le`,
which is proved in every dimension `d` for data in `L^q` with `q ≥ 2`. Since `q > d` is needed for a
positive exponent `1 - d / q`, that restriction matters only in dimension one, where it leaves out
`1 < q < 2`. Here every `q ≥ 1` is allowed, so in dimension one the estimate holds whenever the
exponent `min α (1 - 1 / q)` is positive.

## The argument

The estimate is the divergence-form Schauder estimate on a real interval
(`TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv`), applied on
`[x₀ - r, x₀ + r]`, a closed interval inside `B(x₀, 2r)`. The interval domain `(x₀ - r, x₀ + r)` is
the ball `B(x₀, r)` (`TauCeti.PDE.coe_intervalDomain_sub_add_eq_ball`), and the isometry
`TauCeti.PDE.lineEquiv : ℝ ≃ ℝ¹` carries everything across:

* the restriction of `u` to the interval domain becomes a Sobolev function `v` on the real
  interval (`TauCeti.PDE.intervalDomainEquivL`);
* a test function `ψ` on the real interval, transported to `ψ ∘ lineEquiv⁻¹`
  (`ContinuousLinearEquiv.transportTestFunction`), is a test function on `Ω`, so `v` solves
  `-(a₀₀ v')' = f + F'` with `F = -G₀`;
* the ellipticity, Hölder and `L^q` hypotheses on `B(x₀, 2r)` restrict to the interval, and the
  bound `|u| ≤ M_u` bounds the endpoint values of the continuous representative of `v`.

The interval estimate makes the representative of `v` a `C¹` function `w`. Then `∇u` agrees almost
everywhere on `B(x₀, r)` with the continuous function `x ↦ w'(x₀) e₀`, which is therefore its
precise representative there (`TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn`).
The interval has length `2r`, so the powers of the length are powers of `r` up to factors `2^s`.

## Main declarations

* `exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_fin_one`:
  the scaled interior `C^{1,β}` estimate on the line, with the supremum of `|u|`, for every
  `q ≥ 1`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 8.32 (the interior `C^{1,α}` estimate with `sup |u|` on the right-hand side).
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

/-- An integral over `Ω` of a function vanishing at the points whose coordinate lies outside
`(c₀, c₁)` is an integral over the real interval `(c₀, c₁)`, when the interval domain lies in `Ω`.
-/
private theorem setIntegral_eq_setIntegral_Ioo_of_eq_zero
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {c₀ c₁ : ℝ} (hB : intervalDomain c₀ c₁ ≤ Omega)
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hg : ∀ x, x 0 ∉ Ioo c₀ c₁ → g x = 0) :
    ∫ x in Omega, g x = ∫ t in Ioo c₀ c₁, g (lineEquiv t) := by
  rw [← setIntegral_intervalDomain_eq_setIntegral_Ioo,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Omega.isOpen.measurableSet
      (SetLike.coe_subset_coe.2 hB) fun x hx => hg x (by simpa using hx.2)]

/-- **The weak equation on the line, read on an interval.** If `u ∈ H¹(Ω)` solves
`-(a u')' = f - G'` weakly on an open set `Ω` of the line, then its restriction to an interval
domain `(c₀, c₁) ⊆ Ω`, transferred to the real interval, solves `-(a₀₀ v')' = f + F'` with
`F = -G₀`, in the form of `TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_deriv_eq`.
-/
private theorem setIntegral_mul_gradient_mul_deriv_eq {Omega : Opens (EuclideanSpace ℝ (Fin 1))}
    {c₀ c₁ : ℝ} (hB : intervalDomain c₀ c₁ ≤ Omega) {u : W1p volume Omega 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) +
        ∫ x in Omega, f x * φ x)
    (ψ : 𝓓(⟨Ioo c₀ c₁, isOpen_Ioo⟩, ℝ)) :
    ∫ t in Ioo c₀ c₁, a (lineEquiv t) 0 0 *
        W1p.gradient (intervalDomainEquivL c₀ c₁ 2 (W1p.restrictL hB u)) t * deriv ψ t =
      (∫ t in Ioo c₀ c₁, f (lineEquiv t) * ψ t) -
        ∫ t in Ioo c₀ c₁, -G (lineEquiv t) 0 * deriv ψ t := by
  have hmaps : MapsTo lineEquiv.toContinuousLinearEquiv (Ioo c₀ c₁) Omega := fun t ht =>
    hB (by simpa using ht)
  set φ := lineEquiv.toContinuousLinearEquiv.transportTestFunction ℝ hmaps ψ
  have hφ : (φ : EuclideanSpace ℝ (Fin 1) → ℝ) = (ψ : ℝ → ℝ) ∘ lineEquiv.symm := by
    funext x
    simp [φ]
  have hgradφ (x : EuclideanSpace ℝ (Fin 1)) :
      ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x = lineEquiv (deriv ψ (x 0)) := by
    rw [hφ, gradient_comp_linearIsometryEquiv_right, LinearIsometryEquiv.symm_symm,
      gradient_eq_deriv', lineEquiv_symm_apply]
  -- `ψ'` vanishes off `(c₀, c₁)`.
  have hψ' {t : ℝ} (ht : t ∉ Ioo c₀ c₁) : deriv ψ t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht (ψ.tsupport_subset (tsupport_deriv_subset h))
  have hψ {t : ℝ} (ht : t ∉ Ioo c₀ c₁) : ψ t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht (ψ.tsupport_subset h)
  have hv := gradient_intervalDomainEquivL_ae (p := 2) (W1p.restrictL hB u)
  have hr := measurePreserving_lineEquiv_restrict.quasiMeasurePreserving.ae
    (W1p.gradient_restrictL_ae hB u)
  have hu' := hu φ
  rw [energyFormH1_zero_zero_eq_setIntegral] at hu'
  have h1 : ∫ x in Omega, matrixBilinearForm (a x)
      (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) x) (W1p.gradient u x) =
      ∫ x in Omega, deriv ψ (x 0) * (a x 0 0 * W1p.gradient u x 0) := by
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
    simp [W1p.gradient_ofTestFunctionₗ, hx, hgradφ, dotProduct, Matrix.mulVec]
  have h2 : ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
      ∫ x in Omega, deriv ψ (x 0) * G x 0 := by
    simp [hgradφ, PiLp.inner_apply]
  have h3 : ∫ x in Omega, f x * φ x = ∫ x in Omega, f x * ψ (x 0) := by
    simp [hφ]
  rw [h1, h2, h3, setIntegral_eq_setIntegral_Ioo_of_eq_zero hB (fun x hx => by simp [hψ' hx]),
    setIntegral_eq_setIntegral_Ioo_of_eq_zero hB (fun x hx => by simp [hψ' hx]),
    setIntegral_eq_setIntegral_Ioo_of_eq_zero hB (fun x hx => by simp [hψ hx])] at hu'
  have h4 : ∫ t in Ioo c₀ c₁, a (lineEquiv t) 0 0 *
      W1p.gradient (intervalDomainEquivL c₀ c₁ 2 (W1p.restrictL hB u)) t * deriv ψ t =
      ∫ t in Ioo c₀ c₁, deriv ψ t * (a (lineEquiv t) 0 0 * W1p.gradient u (lineEquiv t) 0) := by
    refine integral_congr_ae ?_
    filter_upwards [hv, hr] with t hvt hrt
    rw [hvt, hrt]
    ring
  simp only [lineEquiv_apply_zero] at hu'
  rw [h4, hu']
  simp only [neg_mul, integral_neg, sub_neg_eq_add, add_comm, mul_comm]

/-- The closed interval `[x₀ - r, x₀ + r]` of coordinates lies in the ball `B(x₀, 2r)` of the
line. -/
private theorem lineEquiv_mem_ball_two_mul {x₀ : EuclideanSpace ℝ (Fin 1)} {r t : ℝ} (hr : 0 < r)
    (ht : t ∈ Icc (x₀ 0 - r) (x₀ 0 + r)) : lineEquiv t ∈ ball x₀ (2 * r) := by
  rw [mem_ball, ← lineEquiv_ofLp_zero x₀, LinearIsometryEquiv.dist_map, Real.dist_eq]
  exact (abs_sub_le_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans_lt (by linarith)

/-- **The hypotheses of the estimate on the ball, read on an interval.** The hypotheses of the
scaled estimate on `B(x₀, 2r)` give those of the interval estimate on `[x₀ - r, x₀ + r]` for the
coefficient `a₀₀`, the field `-G₀` and the datum `f`, all along `TauCeti.PDE.lineEquiv`, and the
`L^q` norm of the datum on `(x₀ - r, x₀ + r)` is at most its norm on `B(x₀, 2r)`. -/
private theorem interval_hypotheses_of_ball {x₀ : EuclideanSpace ℝ (Fin 1)} {r : ℝ} (hr : 0 < r)
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    {lam Lam : ℝ} {α Ka KG : ℝ≥0} {q : ℝ≥0∞}
    (h : UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam)
    (haK : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (ball x₀ (2 * r)))
    (hGK : HolderOnWith KG α G (ball x₀ (2 * r)))
    (hf : MemLp f q (volume.restrict (ball x₀ (2 * r))))
    (hB : (intervalDomain (x₀ 0 - r) (x₀ 0 + r) : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      ball x₀ (2 * r)) :
    (∀ t ∈ Icc (x₀ 0 - r) (x₀ 0 + r), lam ≤ a (lineEquiv t) 0 0 ∧ a (lineEquiv t) 0 0 ≤ Lam) ∧
      HolderOnWith Ka α (fun t => a (lineEquiv t) 0 0) (Icc (x₀ 0 - r) (x₀ 0 + r)) ∧
      HolderOnWith KG α (fun t => -G (lineEquiv t) 0) (Icc (x₀ 0 - r) (x₀ 0 + r)) ∧
      MemLp (fun t => f (lineEquiv t)) q (volume.restrict (Ioo (x₀ 0 - r) (x₀ 0 + r))) ∧
      eLpNorm (fun t => f (lineEquiv t)) q (volume.restrict (Ioo (x₀ 0 - r) (x₀ 0 + r))) ≤
        eLpNorm f q (volume.restrict (ball x₀ (2 * r))) := by
  have hm := measurePreserving_lineEquiv_restrict (a := x₀ 0 - r) (b := x₀ 0 + r)
  have hfB := hf.mono_measure (Measure.restrict_mono hB le_rfl)
  refine ⟨fun t ht => ⟨?_, (le_abs_self _).trans
      (h.abs_apply_le (lineEquiv_mem_ball_two_mul hr ht) 0 0)⟩, ?_, ?_,
    hfB.comp_measurePreserving hm, ?_⟩
  · have hl := h.lower_bound (lineEquiv_mem_ball_two_mul hr ht) (lineEquiv 1)
    simpa [Matrix.toQuadraticForm'_eq_mul_norm_sq] using hl
  · refine HolderOnWith.of_dist_le fun s hs t ht => ?_
    have hd := haK.dist_le (lineEquiv_mem_ball_two_mul hr hs) (lineEquiv_mem_ball_two_mul hr ht)
    rw [LinearIsometryEquiv.dist_map] at hd
    refine le_trans ?_ hd
    have := ContinuousLinearMap.le_opNorm₂ (matrixBilinearForm (a (lineEquiv s)) -
      matrixBilinearForm (a (lineEquiv t))) (lineEquiv 1) (lineEquiv 1)
    simpa [dist_eq_norm, dotProduct, Matrix.mulVec] using this
  · refine HolderOnWith.of_dist_le fun s hs t ht => ?_
    have hd := hGK.dist_le (lineEquiv_mem_ball_two_mul hr hs) (lineEquiv_mem_ball_two_mul hr ht)
    rw [LinearIsometryEquiv.dist_map, dist_eq_norm, EuclideanSpace.norm_fin_one] at hd
    simpa [Real.dist_eq, abs_sub_comm] using hd
  · exact (eLpNorm_comp_measurePreserving hfB.aestronglyMeasurable hm).trans_le
      (eLpNorm_mono_measure _ (Measure.restrict_mono hB le_rfl))

/-- **The solution on the ball, read through its interval representative.** Let
`B(x₀, 2r) ⊆ Ω` and let the continuous representative of the transfer of `u ∈ H¹(Ω)` to the real
interval `[x₀ - r, x₀ + r]` agree there with a `C¹` function `w`. Then the precise representative
of `∇u` is `x ↦ w'(x₀) e₀` on `B(x₀, r)`, and an almost-everywhere bound `|u| ≤ M_u` on `B(x₀, 2r)`
gives `|w| ≤ M_u` on `[x₀ - r, x₀ + r]`. -/
private theorem eqOn_preciseRepresentative_gradient_and_abs_le
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {u : W1p volume Omega 2}
    {x₀ : EuclideanSpace ℝ (Fin 1)} {r Mu : ℝ} (hx : x₀ 0 - r < x₀ 0 + r)
    (hball : ball x₀ (2 * r) ⊆ Omega) (hB : intervalDomain (x₀ 0 - r) (x₀ 0 + r) ≤ Omega)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (hwu : ∀ t : Icc (x₀ 0 - r) (x₀ 0 + r), W1p.intervalRepresentativeL hx
      (intervalDomainEquivL (x₀ 0 - r) (x₀ 0 + r) 2 (W1p.restrictL hB u)) t = w t)
    (hMu : ∀ᵐ x ∂volume.restrict (ball x₀ (2 * r)), |W1p.value u x| ≤ Mu) :
    EqOn (preciseRepresentative volume
        (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)))
      (fun x => lineEquiv (deriv w (x 0))) (ball x₀ r) ∧
      ∀ t ∈ Icc (x₀ 0 - r) (x₀ 0 + r), |w t| ≤ Mu := by
  have hr : 0 < r := by linarith
  have hrB := coe_intervalDomain_sub_add_eq_ball x₀ r
  set v := intervalDomainEquivL (x₀ 0 - r) (x₀ 0 + r) 2 (W1p.restrictL hB u) with hv
  have hvw : W1p.value v =ᵐ[volume.restrict (Ioo (x₀ 0 - r) (x₀ 0 + r))] w := by
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hx v,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hx.le (Ioo_subset_Icc_self htI), hwu]
  have hgrad : W1p.gradient u =ᵐ[volume.restrict (ball x₀ r)]
      fun x => lineEquiv (deriv w (x 0)) := by
    rw [← hrB]
    have hvd : W1p.gradient v =ᵐ[volume.restrict (Ioo (x₀ 0 - r) (x₀ 0 + r))] deriv w := by
      filter_upwards [W1p.gradient_ae_eq_of_locallyLipschitzOn v hvw
        hw.locallyLipschitz.locallyLipschitzOn] with t ht
      rw [ht, gradient_eq_deriv']
    have hsymm : W1p.restrictL hB u =
        (intervalDomainEquivL (x₀ 0 - r) (x₀ 0 + r) 2).symm v := by
      simp [hv]
    filter_upwards [W1p.gradient_restrictL_ae hB u, gradient_intervalDomainEquivL_symm_ae v,
      measurePreserving_lineEquiv_symm_restrict.quasiMeasurePreserving.ae hvd] with x h1 h2 h3
    rw [← h1, hsymm, h2]
    simp only [lineEquiv_symm_apply] at h3
    rw [h3]
  have hloc : LocallyIntegrableOn
      (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (ball x₀ r) := by
    have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact IntegrableOn.locallyIntegrableOn (((Lp.memLp (W1p.gradient u)).mono_measure
      (Measure.restrict_mono ((ball_subset_ball (by linarith : r ≤ 2 * r)).trans hball)
        le_rfl)).integrable one_le_two)
  refine ⟨eqOn_preciseRepresentative_of_continuousOn isOpen_ball hloc hgrad
    (lineEquiv.continuous.comp ((hw.continuous_deriv le_rfl).comp
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) => x 0))).continuousOn, ?_⟩
  refine hw.continuous.abs.continuousOn.le_of_ae_restrict_Ioo (μ := volume) hx ?_
  have hm := (measurePreserving_lineEquiv_restrict (a := x₀ 0 - r)
    (b := x₀ 0 + r)).quasiMeasurePreserving
  have hB2 : (intervalDomain (x₀ 0 - r) (x₀ 0 + r) : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      ball x₀ (2 * r) := hrB ▸ ball_subset_ball (by linarith)
  filter_upwards [hvw, value_intervalDomainEquivL_ae (W1p.restrictL hB u),
    hm.ae (W1p.value_restrictL_ae hB u), hm.ae (ae_restrict_of_ae_restrict_of_subset hB2 hMu)]
    with t h1 h2 h3 h4
  rw [← h1, hv, h2, h3]
  exact h4

/-- A function `β`-Hölder on `[x₀ - r, x₀ + r]` gives, read at the coordinate and embedded in the
line by `TauCeti.PDE.lineEquiv`, a function `β`-Hölder on `B(x₀, r)` with the same constant. -/
private theorem holderOnWith_lineEquiv_comp_ofLp_zero {x₀ : EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    {g : ℝ → ℝ} {K β : ℝ≥0} (hg : HolderOnWith K β g (Icc (x₀ 0 - r) (x₀ 0 + r)))
    (hcoord : ∀ x ∈ ball x₀ r, x 0 ∈ Icc (x₀ 0 - r) (x₀ 0 + r)) :
    HolderOnWith K β (fun x => lineEquiv (g (x 0))) (ball x₀ r) := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [LinearIsometryEquiv.dist_map]
  have hxy : dist (x 0) (y 0) = dist x y := by
    rw [← lineEquiv_symm_apply, ← lineEquiv_symm_apply, LinearIsometryEquiv.dist_map]
  simpa only [hxy] using hg.dist_le (hcoord x hx) (hcoord y hy)

/-- The data term of the interval estimate on `[x₀ - r, x₀ + r]`, of length `2r`, is at most
`4 + 2^{1+α}` times the data term `M_u + r^γ N + r^{1+α} K_G` of the estimate on the ball, once the
endpoint values are bounded by `M_u`, the `L^q` norm on the interval by the one on the ball, and
`γ ≤ 2`. -/
private theorem add_add_le_mul_add_add {r Mu N N' KG T₁ T₂ γ α : ℝ} (hr : 0 < r) (hγ : γ ≤ 2)
    (hT₁ : |T₁| ≤ Mu) (hT₂ : |T₂| ≤ Mu) (hN' : 0 ≤ N') (hN : N' ≤ N)
    (hKG : 0 ≤ KG) :
    |T₁| + |T₂| + (2 * r) ^ γ * N' + (2 * r) ^ (1 + α) * KG ≤
      (4 + 2 ^ (1 + α)) * (Mu + r ^ γ * N + r ^ (1 + α) * KG) := by
  have hMu : 0 ≤ Mu := (abs_nonneg _).trans hT₁
  have h2γ : (2 : ℝ) ^ γ ≤ 4 := by
    calc (2 : ℝ) ^ γ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hγ
      _ = 4 := by norm_num
  rw [Real.mul_rpow zero_le_two hr.le, Real.mul_rpow zero_le_two hr.le]
  have hN0 : 0 ≤ N := hN'.trans hN
  have hγN : 2 ^ γ * r ^ γ * N' ≤ 4 * (r ^ γ * N) := by
    calc 2 ^ γ * r ^ γ * N' ≤ 4 * r ^ γ * N := by gcongr
      _ = 4 * (r ^ γ * N) := by ring
  have h2α : 0 ≤ (2 : ℝ) ^ (1 + α) := by positivity
  have hQ : 0 ≤ r ^ γ * N := by positivity
  have hK : 0 ≤ r ^ (1 + α) * KG := by positivity
  nlinarith [mul_nonneg h2α hMu, mul_nonneg h2α hQ]

/-- **The scaled divergence-form Schauder estimate on the line, for every `q ≥ 1`.** Let
`0 < α`, `β ≤ α`, `1 ≤ q ≤ ∞` and `β ≤ 1 - 1 / q`, where `1 / ∞ = 0`. There is a constant `C`,
depending only on `α`, `λ`, `Λ` and `M`, such that the following holds. Let `Ω` be an open subset of
the line `ℝ¹` and let `u ∈ H¹(Ω)` be a weak solution of `-(a u')' = f - G'` in `Ω`, that is
`∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test function `φ`. Let `B(x₀, 2r) ⊆ Ω`, let `a`
be uniformly elliptic with constants `λ`, `Λ` on `B(x₀, 2r)`, let `a` and `G` be `α`-Hölder there
with constants `K_a` and `K_G`, where `r^α K_a ≤ M`, let `f ∈ L^q(B(x₀, 2r))`, and let `|u| ≤ M_u`
almost everywhere on `B(x₀, 2r)`. Write

`Q = M_u + r^{2-1/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} K_G`.

Then the precise representative of `∇u` is `β`-Hölder on `B(x₀, r)` with constant
`C r^{-(1+β)} Q`, and `r ‖∇u(x)‖ ≤ C Q` for every `x ∈ B(x₀, r)`.

This is
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le`
in dimension one, where it holds for every `q ≥ 1` rather than only for `q ≥ 2`. The largest
admissible exponent is `β = min α (1 - 1 / q)`, which is positive for every `q > 1`. -/
theorem exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_fin_one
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
  rcases le_or_gt lam 0 with hlam | hlam
  · exact ⟨0, le_rfl, fun h => absurd h.pos hlam.not_gt⟩
  obtain ⟨C, hC, hint⟩ := exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv
    (Lam := Lam) (M := 2 ^ (α : ℝ) * M) hlam
  refine ⟨C * (4 + 2 ^ (1 + (α : ℝ))), by positivity, ?_⟩
  intro Omega u a G f Ka KG x₀ r Mu h haK hGK hM hf hu hMu hr hball
  have hx : x₀ 0 - r < x₀ 0 + r := by linarith
  have hL : x₀ 0 + r - (x₀ 0 - r) = 2 * r := by ring
  have hB2 : (intervalDomain (x₀ 0 - r) (x₀ 0 + r) : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      ball x₀ (2 * r) := (coe_intervalDomain_sub_add_eq_ball x₀ r).trans_subset
    (ball_subset_ball (by linarith))
  have hB : intervalDomain (x₀ 0 - r) (x₀ 0 + r) ≤ Omega :=
    SetLike.coe_subset_coe.1 (hB2.trans hball)
  obtain ⟨hcoeff, haH, hFH, hf', hfN⟩ := interval_hypotheses_of_ball hr h haK hGK hf hB2
  have hKa : (Ka : ℝ) * (x₀ 0 + r - (x₀ 0 - r)) ^ (α : ℝ) ≤ 2 ^ (α : ℝ) * M := by
    rw [hL, Real.mul_rpow zero_le_two hr.le]
    nlinarith [(by positivity : (0 : ℝ) ≤ 2 ^ (α : ℝ))]
  obtain ⟨w, hw, hwu, hH, hsup⟩ := hint hx hα hβα hq hβq hcoeff haH hKa hFH hf'
    (setIntegral_mul_gradient_mul_deriv_eq hB hu)
  obtain ⟨hpr, hwMu⟩ := eqOn_preciseRepresentative_gradient_and_abs_le hx hball hB hw hwu hMu
  set v := intervalDomainEquivL (x₀ 0 - r) (x₀ 0 + r) 2 (W1p.restrictL hB u)
  have hT₁ : |(W1p.intervalTraceL hx v).1| ≤ Mu := by
    rw [W1p.intervalTraceL_apply, hwu]
    exact hwMu _ (left_mem_Icc.2 hx.le)
  have hT₂ : |(W1p.intervalTraceL hx v).2| ≤ Mu := by
    rw [W1p.intervalTraceL_apply, hwu, hwu]
    exact hwMu _ (right_mem_Icc.2 hx.le)
  have hcoord : ∀ x ∈ ball x₀ r, x 0 ∈ Icc (x₀ 0 - r) (x₀ 0 + r) := fun x hx =>
    Ioo_subset_Icc_self (mem_intervalDomain.1
      (by rwa [← SetLike.mem_coe, coe_intervalDomain_sub_add_eq_ball]))
  -- The data term of the interval estimate is controlled by that of the estimate on the ball.
  have hQ := add_add_le_mul_add_add (γ := 2 - 1 / q.toReal) (α := α) hr
    (by linarith [one_div_nonneg.2 (ENNReal.toReal_nonneg (a := q))]) hT₁ hT₂
    ENNReal.toReal_nonneg (ENNReal.toReal_mono hf.eLpNorm_ne_top hfN) KG.coe_nonneg
  rw [hL] at hH hsup
  have hpow : (2 * r) ^ (-(1 + (β : ℝ))) ≤ r ^ (-(1 + (β : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos hr (by linarith) (by linarith [β.coe_nonneg])
  refine ⟨((holderOnWith_lineEquiv_comp_ofLp_zero hH hcoord).mono_const
    (Real.toNNReal_le_toNNReal ?_)).congr fun x hx => (hpr hx).symm, fun x hx => ?_⟩
  · calc _ ≤ C * r ^ (-(1 + (β : ℝ))) * ((4 + 2 ^ (1 + (α : ℝ))) * (Mu +
          r ^ (2 - 1 / q.toReal) * (eLpNorm f q (volume.restrict (ball x₀ (2 * r)))).toReal +
          r ^ (1 + (α : ℝ)) * KG)) := by gcongr
      _ = _ := by ring
  · rw [hpr hx, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    calc r * |deriv w (x 0)| ≤ 2 * r * |deriv w (x 0)| := by
          nlinarith [abs_nonneg (deriv w (x 0))]
      _ ≤ _ := hsup (x 0) (hcoord x hx)
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hQ hC

end PDE

end TauCeti
