/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.IntervalDomain
public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Basic
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Interval
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Holder

/-!
# The scaled interior Schauder estimate for divergence-form equations on the line

Let `u ∈ H¹(Ω)` be a weak solution of `-(a u')' = f - G'` in an open set `Ω` of the Euclidean line
`EuclideanSpace ℝ (Fin 1)`, written as in every dimension with a `1 × 1` coefficient matrix `a` and
a field `G`, and let `B(x₀, 2r) ⊆ Ω`. Suppose that `a` is uniformly elliptic with constants `λ`, `Λ`
on `B(x₀, 2r)`, that `a` and `G` are `α`-Hölder there with constants `K_a` and `K_G`, where
`r^α K_a ≤ M`, that `f ∈ L^q(B(x₀, 2r))` with `1 ≤ q ≤ ∞`, and that `|u| ≤ M_u` almost everywhere
on `B(x₀, 2r)`. For every `β ≤ α` with `β ≤ 1 - 1/q` this file proves the interior `C^{1,β}`
estimate on `B(x₀, r)` in its scaled form,

`r^{1+β} [u']_{β; B(x₀, r)} + r ‖u'‖_{∞; B(x₀, r)}`
`  ≤ C (M_u + r^{2-1/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} K_G)`,

for the precise representative of the weak gradient, with `C` depending only on `α`, `λ`, `Λ` and
`M`. This is
`exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_fin_one`,
in the `TauCeti.PDE` namespace.

This is the one-dimensional counterpart of
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le`,
which assumes `q ≥ 2`: on the line the datum may lie in `L^q` for every `q > 1`, which gives a
positive exponent `min α (1 - 1/q)`.

## The argument

The ball `B(x₀, r)` of the line is the interval domain `(c - r, c + r)`, `c = x₀ 0`
(`TauCeti.PDE.coe_intervalDomain_eq_ball`). Testing the equation against `φ (x 0)` for test
functions `φ` on the real interval turns it into the one-dimensional equation
`-(A w')' = g + F'` for the transfer `w` of `u` to `(c - r, c + r)`
(`TauCeti.PDE.intervalDomainEquivL`), with the scalar coefficient `A t = a (t e₀) 0 0`, the
datum `g t = f (t e₀)` and the field `F t = -G (t e₀) 0`, where `e₀` is the unit vector of the
line. The divergence-form Schauder estimate on an interval
(`TauCeti.PDE.exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv`) applies on
`[c - r, c + r]`: the continuous representative of `w` is `C¹` with a `β`-Hölder derivative, and
its endpoint values are at most `M_u`. Its derivative, carried back along the coordinate, is a
continuous representative of the weak gradient of `u` on `B(x₀, r)`, so it is the precise
representative there.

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

namespace TauCeti.PDE

/-- On the line, the bilinear form of a `1 × 1` matrix is the product of the two coordinates with
its single entry. -/
private theorem matrixBilinearForm_fin_one_apply (A : Matrix (Fin 1) (Fin 1) ℝ)
    (η ξ : EuclideanSpace ℝ (Fin 1)) : matrixBilinearForm A η ξ = η 0 * A 0 0 * ξ 0 := by
  simp [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, mul_assoc]

/-- The single entry of a `1 × 1` coefficient field is Hölder wherever its bilinear forms are, with
the same constant. -/
private theorem holderOnWith_apply_zero_zero {s : Set (EuclideanSpace ℝ (Fin 1))}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ} {K α : ℝ≥0}
    (ha : HolderOnWith K α (fun x => matrixBilinearForm (a x)) s) :
    HolderOnWith K α (fun x => a x 0 0) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  -- The entry is the form evaluated at the unit vector `e₀ = lineEquiv 1`, a `1`-Lipschitz map.
  have e : ∀ z, a z 0 0 = matrixBilinearForm (a z) (lineEquiv 1) (lineEquiv 1) := fun z => by
    rw [matrixBilinearForm_fin_one_apply, lineEquiv_apply_zero, one_mul, mul_one]
  calc dist (a x 0 0) (a y 0 0)
      = ‖(matrixBilinearForm (a x) - matrixBilinearForm (a y)) (lineEquiv 1) (lineEquiv 1)‖ := by
        rw [e x, e y, Real.dist_eq, Real.norm_eq_abs, sub_apply, sub_apply]
    _ ≤ ‖matrixBilinearForm (a x) - matrixBilinearForm (a y)‖ * ‖lineEquiv 1‖ *
        ‖lineEquiv (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
    _ ≤ K * dist x y ^ (α : ℝ) := by
        rw [LinearIsometryEquiv.norm_map, norm_one, mul_one, mul_one]
        have hxy := ha.dist_le hx hy
        rwa [dist_eq_norm] at hxy

/-- The weak derivative of the transfer to `(x₁, x₂)` of the restriction of `u` is the coordinate
of the weak gradient of `u` along `TauCeti.PDE.lineEquiv`. -/
private theorem gradient_intervalDomainEquivL_restrictL_ae
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))} {x₁ x₂ : ℝ} (hU : intervalDomain x₁ x₂ ≤ Omega)
    (u : W1p volume Omega 2) :
    W1p.gradient (intervalDomainEquivL x₁ x₂ 2 (W1p.restrictL hU u))
      =ᵐ[volume.restrict (Ioo x₁ x₂)] fun t => W1p.gradient u (lineEquiv t) 0 := by
  filter_upwards [gradient_intervalDomainEquivL_ae (W1p.restrictL hU u),
    measurePreserving_lineEquiv_restrict.quasiMeasurePreserving.ae
      (W1p.gradient_restrictL_ae hU u)] with t h1 h2
  rw [h1, h2]

/-- **The equation on the line as an equation on an interval.** If `u ∈ H¹(Ω)` solves
`-(a u')' = f - G'` weakly in an open set `Ω` of the line containing the interval domain
`(x₁, x₂)`, then the transfer of `u` to the real interval `(x₁, x₂)` solves
`-(A w')' = f(· e₀) + F'` there, with `A t = a (t e₀) 0 0` and `F t = -G (t e₀) 0`. -/
private theorem setIntegral_mul_gradient_mul_deriv_eq {Omega : Opens (EuclideanSpace ℝ (Fin 1))}
    {x₁ x₂ : ℝ} (hU : intervalDomain x₁ x₂ ≤ Omega) {u : W1p volume Omega 2}
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
      (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) + ∫ x in Omega, f x * φ x)
    (φ : 𝓓(⟨Ioo x₁ x₂, isOpen_Ioo⟩, ℝ)) :
    ∫ t in Ioo x₁ x₂, a (lineEquiv t) 0 0 *
        W1p.gradient (intervalDomainEquivL x₁ x₂ 2 (W1p.restrictL hU u)) t * deriv φ t =
      (∫ t in Ioo x₁ x₂, f (lineEquiv t) * φ t) -
        ∫ t in Ioo x₁ x₂, -G (lineEquiv t) 0 * deriv φ t := by
  -- The test function `x ↦ φ (x 0)` on `Ω`, its gradient, and the vanishing of both off `(x₁, x₂)`.
  obtain ⟨ψ, hψ⟩ := exists_testFunction_eq_comp_apply_zero hU φ
  have hφ0 : ∀ t, t ∉ Ioo x₁ x₂ → φ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (φ.tsupport_subset h)
  have hdφ0 : ∀ t, t ∉ Ioo x₁ x₂ → deriv φ t = 0 := fun t ht =>
    Function.notMem_support.1 fun h => ht (φ.tsupport_subset (support_deriv_subset h))
  have hgradψ : ∀ y, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) y = lineEquiv (deriv φ (y 0)) :=
    fun y => by rw [hψ, gradient_comp_apply_zero]
  -- The energy, the flux pairing and the datum pairing as integrals over `(x₁, x₂)`.
  have hE : energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 ψ) =
      ∫ t in Ioo x₁ x₂, a (lineEquiv t) 0 0 * W1p.gradient u (lineEquiv t) 0 * deriv φ t := by
    rw [energyFormH1_zero_zero_eq_setIntegral]
    calc _ = ∫ x in Omega, matrixBilinearForm (a x) (lineEquiv (deriv φ (x 0)))
          (W1p.gradient u x) := by
          refine integral_congr_ae ?_
          filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ] with x hx
          rw [W1p.gradient_ofTestFunctionₗ, hx, hgradψ]
      _ = _ := by
          rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem hU fun x hx => by
            rw [hdφ0 _ hx, map_zero, map_zero, zero_apply]]
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
          simp only [matrixBilinearForm_fin_one_apply, lineEquiv_apply_zero]
          ring
  have hG : ∫ x in Omega, ⟪G x, ∇ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
      ∫ t in Ioo x₁ x₂, G (lineEquiv t) 0 * deriv φ t := by
    simp_rw [hgradψ]
    rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem hU fun x hx => by
      rw [hdφ0 _ hx, map_zero, inner_zero_right]]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    simp [PiLp.inner_apply, lineEquiv_apply_zero, mul_comm]
  have hf : ∫ x in Omega, f x * ψ x = ∫ t in Ioo x₁ x₂, f (lineEquiv t) * φ t := by
    simp only [hψ]
    rw [setIntegral_eq_setIntegral_Ioo_of_forall_notMem hU fun x hx => by
      rw [hφ0 _ hx, mul_zero]]
    simp only [lineEquiv_apply_zero]
  have hlhs := hu ψ
  rw [hE, hG, hf] at hlhs
  rw [integral_congr_ae ((gradient_intervalDomainEquivL_restrictL_ae hU u).mono fun t ht => by
    rw [ht]), hlhs]
  simp only [neg_mul, integral_neg]
  ring

/-- If the continuous representative of the transfer of `u` to `(x₁, x₂)` agrees on `[x₁, x₂]`
with a `C¹` function `w`, then the weak gradient of `u` is `w' (x 0) e₀` almost everywhere on the
interval domain `(x₁, x₂)`. -/
private theorem gradient_ae_eq_lineEquiv_deriv {Omega : Opens (EuclideanSpace ℝ (Fin 1))}
    {x₁ x₂ : ℝ} (hx : x₁ < x₂) (hU : intervalDomain x₁ x₂ ≤ Omega) {u : W1p volume Omega 2}
    {w : ℝ → ℝ} (hw : ∀ t : Icc x₁ x₂, W1p.intervalRepresentativeL hx
      (intervalDomainEquivL x₁ x₂ 2 (W1p.restrictL hU u)) t = w t) :
    W1p.gradient u =ᵐ[volume.restrict (intervalDomain x₁ x₂ : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x => lineEquiv (deriv w (x 0)) := by
  set v := intervalDomainEquivL x₁ x₂ 2 (W1p.restrictL hU u) with hv_def
  -- On `(x₁, x₂)` the weak derivative of the transfer is `w'`, since `w` agrees with the
  -- continuous representative on a neighbourhood of each point.
  have hv : W1p.gradient v =ᵐ[volume.restrict (Ioo x₁ x₂)] deriv w := by
    filter_upwards [W1p.deriv_intervalRepresentativeL_ae_eq_gradient hx v,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [← ht]
    refine Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hmem) fun s hs => ?_)
    simp only [projIcc_of_mem hx.le (Ioo_subset_Icc_self hs)]
    exact hw ⟨s, Ioo_subset_Icc_self hs⟩
  have hsymm : W1p.restrictL hU u = (intervalDomainEquivL x₁ x₂ 2).symm v := by
    rw [hv_def, ContinuousLinearEquiv.symm_apply_apply]
  filter_upwards [W1p.gradient_restrictL_ae hU u, gradient_intervalDomainEquivL_symm_ae v,
    measurePreserving_lineEquiv_symm_restrict.quasiMeasurePreserving.ae hv] with x h1 h2 h3
  rw [lineEquiv_symm_apply] at h3
  rw [← h1, hsymm, h2, h3]

/-- In the setting of `TauCeti.PDE.gradient_ae_eq_lineEquiv_deriv`, the precise representative of
the weak gradient of `u` is `w' (x 0) e₀` at every point of the interval domain `(x₁, x₂)`. -/
private theorem eqOn_preciseRepresentative_gradient {Omega : Opens (EuclideanSpace ℝ (Fin 1))}
    {x₁ x₂ : ℝ} (hx : x₁ < x₂) (hU : intervalDomain x₁ x₂ ≤ Omega) {u : W1p volume Omega 2}
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (hwv : ∀ t : Icc x₁ x₂, W1p.intervalRepresentativeL hx
      (intervalDomainEquivL x₁ x₂ 2 (W1p.restrictL hU u)) t = w t) :
    EqOn (preciseRepresentative volume
        (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)))
      (fun x => lineEquiv (deriv w (x 0))) (intervalDomain x₁ x₂) := by
  have : IsFiniteMeasure (volume.restrict
      (intervalDomain x₁ x₂ : Set (EuclideanSpace ℝ (Fin 1)))) := inferInstance
  have hloc : LocallyIntegrableOn
      (W1p.gradient u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (intervalDomain x₁ x₂) volume :=
    IntegrableOn.locallyIntegrableOn (((Lp.memLp (W1p.gradient u)).mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.2 hU) le_rfl)).integrable one_le_two)
  exact eqOn_preciseRepresentative_of_continuousOn (intervalDomain x₁ x₂).isOpen hloc
    (gradient_ae_eq_lineEquiv_deriv hx hU hwv) (lineEquiv.continuous.comp
      ((hw.continuous_deriv le_rfl).comp (by fun_prop))).continuousOn

/-- An essential bound `|u| ≤ M_u` on the interval domain `(x₁, x₂)` bounds the endpoint values of
the continuous representative of the transfer of `u` to `(x₁, x₂)`. -/
private theorem abs_intervalTraceL_add_abs_le {Omega : Opens (EuclideanSpace ℝ (Fin 1))}
    {x₁ x₂ : ℝ} (hx : x₁ < x₂) (hU : intervalDomain x₁ x₂ ≤ Omega) {u : W1p volume Omega 2}
    {Mu : ℝ} (hMu : ∀ᵐ x ∂volume.restrict (intervalDomain x₁ x₂ : Set (EuclideanSpace ℝ (Fin 1))),
      |W1p.value u x| ≤ Mu) :
    |(W1p.intervalTraceL hx (intervalDomainEquivL x₁ x₂ 2 (W1p.restrictL hU u))).1| +
      |(W1p.intervalTraceL hx (intervalDomainEquivL x₁ x₂ 2 (W1p.restrictL hU u))).2| ≤ 2 * Mu := by
  set v := intervalDomainEquivL x₁ x₂ 2 (W1p.restrictL hU u)
  have hv : ∀ᵐ t ∂volume.restrict (Ioo x₁ x₂), |W1p.value v t| ≤ Mu := by
    filter_upwards [value_intervalDomainEquivL_ae (W1p.restrictL hU u),
      measurePreserving_lineEquiv_restrict.quasiMeasurePreserving.ae (W1p.value_restrictL_ae hU u),
      measurePreserving_lineEquiv_restrict.quasiMeasurePreserving.ae hMu] with t h1 h2 h3
    rw [h1, h2]
    exact h3
  -- The bound holds for the continuous representative on `(x₁, x₂)`, hence on its closure.
  have hg := (W1p.continuous_intervalRepresentativeL_projIcc hx v).abs
  have hIoo := ContinuousOn.le_of_ae_le (μ := volume) isOpen_Ioo hg.continuousOn
    continuousOn_const (g := fun _ => Mu) (by
      filter_upwards [hv, W1p.value_ae_eq_intervalRepresentativeL hx v] with t h1 h2
      rwa [← h2])
  have hrep : ∀ t ∈ Icc x₁ x₂, |W1p.intervalRepresentativeL hx v (projIcc x₁ x₂ hx.le t)| ≤ Mu :=
    fun t ht => le_on_closure hIoo hg.continuousOn continuousOn_const (by rwa [closure_Ioo hx.ne])
  have h1 := hrep _ (left_mem_Icc.2 hx.le)
  have h2 := hrep _ (right_mem_Icc.2 hx.le)
  rw [projIcc_left] at h1
  rw [projIcc_right] at h2
  rw [W1p.intervalTraceL_apply]
  linarith

/-- The coefficient and the field of the equation on the line, restricted along
`TauCeti.PDE.lineEquiv` to a set `I` of reals mapped into `s`, inherit the ellipticity bounds and
the Hölder bounds that the matrix field `a` and the field `G` satisfy on `s`. -/
private theorem le_apply_zero_zero_and_holderOnWith_comp_lineEquiv {I : Set ℝ}
    {s : Set (EuclideanSpace ℝ (Fin 1))} (hI : MapsTo lineEquiv I s)
    {a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ}
    {G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {lam Lam : ℝ} {Ka KG α : ℝ≥0}
    (h : UniformlyEllipticOn s a lam Lam)
    (haK : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) s) (hGK : HolderOnWith KG α G s) :
    (∀ t ∈ I, lam ≤ a (lineEquiv t) 0 0 ∧ a (lineEquiv t) 0 0 ≤ Lam) ∧
      HolderOnWith Ka α (fun t => a (lineEquiv t) 0 0) I ∧
      HolderOnWith KG α (fun t => -G (lineEquiv t) 0) I := by
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have hlow := h.lower_bound (hI ht) (lineEquiv 1)
    rw [LinearIsometryEquiv.norm_map, norm_one, one_pow, mul_one] at hlow
    refine ⟨hlow.trans_eq ?_, (le_abs_self _).trans (h.abs_apply_le (hI ht) 0 0)⟩
    simp [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec]
  · simpa [Function.comp_def] using (holderOnWith_apply_zero_zero haK).comp_lipschitzOnWith
      lineEquiv.lipschitzWith.lipschitzOnWith hI
  · have h1 := lineEquiv.symm.isometry.comp_holderOnWith
      (hGK.comp_lipschitzOnWith lineEquiv.lipschitzWith.lipschitzOnWith hI)
    rw [NNReal.one_rpow, mul_one] at h1
    exact h1.neg.congr fun t _ => by simp

/-- The ball `B(x₀, r)` of the line is the interval domain `(x₀ 0 - r, x₀ 0 + r)`, whose closure
is mapped into `B(x₀, 2r)` by `TauCeti.PDE.lineEquiv`. -/
private theorem coe_intervalDomain_eq_ball_and_mapsTo {x₀ : EuclideanSpace ℝ (Fin 1)} {r : ℝ}
    (hr : 0 < r) :
    (intervalDomain (x₀ 0 - r) (x₀ 0 + r) : Set (EuclideanSpace ℝ (Fin 1))) = ball x₀ r ∧
      MapsTo lineEquiv (Icc (x₀ 0 - r) (x₀ 0 + r)) (ball x₀ (2 * r)) := by
  have hx₀ : lineEquiv (x₀ 0) = x₀ := lineEquiv_ofLp_zero x₀
  refine ⟨?_, fun t ht => ?_⟩
  · rw [coe_intervalDomain_eq_ball, show (x₀ 0 - r + (x₀ 0 + r)) / 2 = x₀ 0 by ring,
      show (x₀ 0 + r - (x₀ 0 - r)) / 2 = r by ring, hx₀]
  · rw [mem_ball, ← hx₀, LinearIsometryEquiv.dist_map, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]

/-- The `L^q` norm on `(x₁, x₂)` of the pullback of `f` along `TauCeti.PDE.lineEquiv` is at most
that of `f` on any set containing the interval domain `(x₁, x₂)`. -/
private theorem toReal_eLpNorm_comp_lineEquiv_le {x₁ x₂ : ℝ} {s : Set (EuclideanSpace ℝ (Fin 1))}
    (hs : (intervalDomain x₁ x₂ : Set (EuclideanSpace ℝ (Fin 1))) ⊆ s)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {q : ℝ≥0∞} (hf : MemLp f q (volume.restrict s)) :
    (eLpNorm (fun t => f (lineEquiv t)) q (volume.restrict (Ioo x₁ x₂))).toReal ≤
      (eLpNorm f q (volume.restrict s)).toReal := by
  have hle : volume.restrict (intervalDomain x₁ x₂ : Set (EuclideanSpace ℝ (Fin 1))) ≤
      volume.restrict s := Measure.restrict_mono hs le_rfl
  rw [show (fun t => f (lineEquiv t)) = f ∘ lineEquiv from rfl,
    eLpNorm_comp_measurePreserving (hf.mono_measure hle).aestronglyMeasurable
      measurePreserving_lineEquiv_restrict]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ hle)

/-- The data term of the estimate on the interval `(c - r, c + r)` of length `2 r`, with endpoint
values `T`, a datum norm `N' ≤ N` and an exponent `e ≤ 2`, is at most `4 · 2^α` times the data term
`M_u + r^e N + r^{1+α} K_G` on the ball, when `T ≤ 2 M_u`. -/
private theorem add_add_le_four_mul_rpow_mul {r T Mu N N' KG e α : ℝ} (hr : 0 < r) (he : e ≤ 2)
    (hα : 0 ≤ α) (hT0 : 0 ≤ T) (hT : T ≤ 2 * Mu) (hN0 : 0 ≤ N') (hN : N' ≤ N) (hKG : 0 ≤ KG) :
    T + (2 * r) ^ e * N' + (2 * r) ^ (1 + α) * KG ≤
      4 * 2 ^ α * (Mu + r ^ e * N + r ^ (1 + α) * KG) := by
  have h2α : (1 : ℝ) ≤ 2 ^ α := Real.one_le_rpow one_le_two hα
  have h2e : (2 : ℝ) ^ e ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two he).trans_eq (by norm_num)
  have hre : 0 ≤ r ^ e := by positivity
  have hrα : 0 ≤ r ^ (1 + α) * KG := mul_nonneg (by positivity) hKG
  rw [Real.mul_rpow zero_le_two hr.le, Real.mul_rpow zero_le_two hr.le, Real.rpow_add two_pos,
    Real.rpow_one]
  have h1 : 2 ^ e * r ^ e * N' ≤ 4 * (r ^ e * N) := by
    calc _ ≤ 4 * r ^ e * N := by gcongr
      _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_right h2α (by linarith : (0 : ℝ) ≤ Mu),
    mul_le_mul_of_nonneg_right h2α (mul_nonneg hre (hN0.trans hN)),
    mul_le_mul_of_nonneg_right h2α hrα]

/-- **The interior Schauder estimate for divergence-form equations on the line, in scaled form.**
Let `0 < α`, `β ≤ α`, `1 ≤ q ≤ ∞` and `β ≤ 1 - 1/q`, where `1/∞ = 0`. There is a constant `C`,
depending only on `α`, `λ`, `Λ` and `M`, such that the following holds. Let `Ω` be an open set of
the Euclidean line `EuclideanSpace ℝ (Fin 1)` and let `u ∈ H¹(Ω)` be a weak solution of
`-∂ᵢ(aⁱʲ ∂ⱼu) = f - div G` in `Ω`, that is `∫_Ω ⟨a ∇u, ∇φ⟩ = ∫_Ω ⟨G, ∇φ⟩ + ∫_Ω f φ` for every test
function `φ`. Let `B(x₀, 2r) ⊆ Ω`, let `a` be uniformly elliptic with constants `λ`, `Λ` on
`B(x₀, 2r)`, let `a` and `G` be `α`-Hölder on `B(x₀, 2r)` with constants `K_a` and `K_G`, the
oscillation of `a` measured in the operator norm of the attached bilinear forms, where
`r^α K_a ≤ M`, let `f ∈ L^q(B(x₀, 2r))`, and let `|u| ≤ M_u` almost everywhere on `B(x₀, 2r)`.
Write

`Q = M_u + r^{2-1/q} ‖f‖_{L^q(B(x₀, 2r))} + r^{1+α} K_G`.

Then the precise representative of `∇u` is `β`-Hölder on `B(x₀, r)` with constant
`C r^{-(1+β)} Q`, and `r ‖∇u(x)‖ ≤ C Q` for every `x ∈ B(x₀, r)`. Every term scales like `u` under
`u ↦ u(x₀ + r ·)`. The largest admissible exponent is `β = min α (1 - 1/q)`, which is positive for
every `q > 1`; in higher dimensions
`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le`
needs `q ≥ 2`. -/
theorem exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_ae_abs_le_fin_one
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
  · exact ⟨0, le_rfl, fun h _ _ _ _ _ _ _ _ => absurd h.pos hlam⟩
  obtain ⟨C₀, hC₀, hint⟩ := exists_contDiff_eq_intervalRepresentativeL_and_holderOnWith_deriv
    (Lam := Lam) (M := 2 ^ (α : ℝ) * M) hlam
  refine ⟨4 * 2 ^ (α : ℝ) * C₀, by positivity, ?_⟩
  intro Omega u a G f Ka KG x₀ r Mu h haK hGK hM hf hu hMu hr hball
  -- The ball `B(x₀, r)` is the interval domain `(x₀ 0 - r, x₀ 0 + r)`; apply the estimate on the
  -- interval `[x₀ 0 - r, x₀ 0 + r]`, of length `2 r`, to the transfer of `u`.
  obtain ⟨hUball, hIcc⟩ := coe_intervalDomain_eq_ball_and_mapsTo (x₀ := x₀) hr
  have hx : x₀ 0 - r < x₀ 0 + r := by linarith
  have hL : x₀ 0 + r - (x₀ 0 - r) = 2 * r := by ring
  have hsub : (intervalDomain (x₀ 0 - r) (x₀ 0 + r) : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      ball x₀ (2 * r) := hUball.subset.trans (ball_subset_ball (by linarith))
  have hU : intervalDomain (x₀ 0 - r) (x₀ 0 + r) ≤ Omega := fun y hy => hball (hsub hy)
  obtain ⟨hA, hAH, hFH⟩ := le_apply_zero_zero_and_holderOnWith_comp_lineEquiv hIcc h haK hGK
  obtain ⟨w, hw, hwv, hH, hS⟩ := hint hx (p := 2) (a := fun t => a (lineEquiv t) 0 0)
    (f := fun t => f (lineEquiv t)) (F := fun t => -G (lineEquiv t) 0) hα hβα hq hβq hA hAH
    (by rw [hL, Real.mul_rpow zero_le_two hr.le]; nlinarith [Real.rpow_nonneg zero_le_two (α : ℝ)])
    hFH ((hf.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving
      measurePreserving_lineEquiv_restrict)
    (setIntegral_mul_gradient_mul_deriv_eq hU hu)
  rw [hL] at hH hS
  -- The data term on the interval is at most `4 · 2^α` times the one on the ball.
  have hQ := add_add_le_four_mul_rpow_mul (Mu := Mu) (e := 2 - 1 / q.toReal) (α := α) hr
    (by linarith [one_div_nonneg.2 q.toReal_nonneg]) α.coe_nonneg (by positivity)
    (abs_intervalTraceL_add_abs_le hx hU (ae_restrict_of_ae_restrict_of_subset hsub hMu))
    ENNReal.toReal_nonneg (toReal_eLpNorm_comp_lineEquiv_le hsub hf) KG.coe_nonneg
  -- On `B(x₀, r)` the precise representative of `∇u` is `w' (x 0) e₀`.
  have hpr := eqOn_preciseRepresentative_gradient hx hU hw hwv
  rw [hUball] at hpr
  have hball0 : ∀ y ∈ ball x₀ r, y 0 ∈ Icc (x₀ 0 - r) (x₀ 0 + r) := fun y hy =>
    Ioo_subset_Icc_self (mem_intervalDomain.1 (SetLike.mem_coe.1 (hUball ▸ hy)))
  have hHb := lineEquiv.isometry.comp_holderOnWith (hH.comp_lipschitzOnWith
    lineEquiv.symm.lipschitzWith.lipschitzOnWith fun y hy => by simpa using hball0 y hy)
  rw [NNReal.one_rpow, mul_one] at hHb
  refine ⟨(hHb.congr fun x hx => by simpa using (hpr hx).symm).mono_const
    (Real.toNNReal_le_toNNReal ?_), fun x hx => ?_⟩
  · have hpow : (2 * r) ^ (-(1 + (β : ℝ))) ≤ r ^ (-(1 + (β : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hr (by linarith) (by linarith [NNReal.coe_nonneg β])
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₀) hQ (by positivity)
      (mul_nonneg hC₀ (by positivity))).trans_eq (by ring)
  · rw [hpr hx]
    dsimp only
    rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    refine le_trans ?_ ((hS (x 0) (hball0 x hx)).trans
      ((mul_le_mul_of_nonneg_left hQ hC₀).trans_eq (by ring)))
    nlinarith [mul_nonneg hr.le (abs_nonneg (deriv w (x 0)))]

end TauCeti.PDE
