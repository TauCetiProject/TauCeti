/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Energy
public import TauCeti.Analysis.PDE.Vortex.Divisor.JointSmooth
import TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Metric
import TauCeti.Analysis.PDE.Vortex.Divisor.Normalized
import TauCeti.Analysis.PDE.Vortex.FramedGauge.WindowBound
import TauCeti.Analysis.PDE.Vortex.SpectralGap
import TauCeti.MeasureTheory.Function.Lp.Slice

/-!
# Coercivity of the normal model modulo the moving kernel along a moving divisor

Near a pseudoholomorphic curve, Taubes's rescaled large-parameter Seiberg–Witten solutions are
modelled on `ℂ_base × ℂ_normal` by plane vortices in the normal factor whose zero divisors move
with the base point. For `σ : ℂ → ℂᵐ` describing a moving divisor in symmetric coordinates,
collisions of zeros included, the model family is `X (w, z) = y_{σ w}(z)`, with `y_c` the
normalized plane vortex of divisor coordinates `c` (`TauCeti.Vortex.normalizedVortex`). The
linearized equations at this family act on a normal family `Ξ` and a paired family `Η` of plane
fields over the base, through the rows

`N = L_X Ξ + normalBaseCoupling (D_w Η)`,  `P = L_X* Η + pairedBaseCoupling (D_w Ξ)`

of the normal model (`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Energy`). At a degree-`m`
vortex the operator `L_x` has a kernel of real dimension `2m`, which moves with the divisor: with
`Π_c` the orthogonal projection onto the weak `L²` kernel of `L_{y_c}`, the slow component of the
normal slice `u w` over `w` is `Π_{σ w} (u w)`.

This file proves that the normal model along the moving vortices is coercive modulo the moving
kernel, with constants uniform over a bounded window `S` of divisors
(`exists_pos_forall_mul_add_integral_le_integral_familyNormalModel_add_normalizedVortex`).
There is `c > 0`, depending only on `m`, and for every bounded `S` a constant `K ≥ 0`, such that,
whenever `σ` is `C¹` and on the support of `Η` takes values in `S` with `‖Dσ‖ ≤ δ`,

`c (∫ ‖u w - Π_{σ w} u w‖² dw + ∫ |Η|²) + ∫ (|∂_s Ξ|² + |∂_t Ξ|² + |∂_s Η|² + |∂_t Η|²)
  ≤ ∫ (|N|² + |P|²) + K δ ∫ (|Ξ|² + |Η|²)`.

In Taubes's coordinates, rescaled by `h = (2r)^(-1/2)`, a divisor varying smoothly along the curve
has `δ = O(h)`, so the motion of the vortices costs only `O(h)` in this estimate. The inputs are:

* the coercivity modulo the moving kernel along any moving family of fields
  (`TauCeti.SeibergWitten.mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add`),
  whose correction is controlled by the base derivative of the family;
* the spectral gap of `L_x L_x*`, uniform over all smooth framed vortices of degree `m`
  (`TauCeti.Vortex.exists_pos_forall_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint`),
  which applies to every `y_c`, since `y_c` is a smooth framed vortex with zero divisor the point
  of `Sym ℂ m` with coordinates `c`;
* the bound on the joint derivative of `(c, z) ↦ y_c(z)` over the window
  (`TauCeti.Vortex.exists_norm_iteratedFDeriv_uncurry_normalizedVortex_le_of_isBounded`), so that
  the base derivative of `X` is at most a constant times `‖Dσ‖`.

The left side is a genuine integral: the projection `Π_c` is smooth in `c`
(`TauCeti.Vortex.contDiff_starProjection_weakGaugeFixedKernel_normalizedVortex`), so along a
continuous `σ` the squared distance `w ↦ ‖u w - Π_{σ w} u w‖²` is continuous and compactly supported
(`integrable_norm_sub_starProjection_weakGaugeFixedKernel_normalizedVortex_sq`).

The slow component `Π_{σ w} (u w)` is not controlled by this estimate. Its base derivatives differ
from the projections of the base derivatives of `u` by at most a window constant times
`|Dσ| ‖u w‖`
(`Vortex.exists_forall_norm_fderiv_starProjection_weakGaugeFixedKernel_normalizedVortex_sub_le`).

## Main results

* `exists_pos_forall_mul_add_integral_le_integral_familyNormalModel_add_normalizedVortex`:
  coercivity of the normal model modulo the moving kernel along a moving divisor, uniformly over a
  bounded window of divisors.
* `integrable_norm_sub_starProjection_weakGaugeFixedKernel_normalizedVortex_sq`: the squared
  distance of the normal slices to the moving kernel is integrable.

## References

* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ContDiff

namespace TauCeti.SeibergWitten

variable {m : ℕ}

/-- **The squared distance to the moving kernel is integrable.** Along a continuous moving divisor
`σ`, the `L²` classes `u w` of the normal slices `Ξ (w, ·)` of a compactly supported continuous
family have squared distance `‖u w - Π_{σ w} u w‖²` to the weak kernel at `y_{σ w}` integrable in
`w`: it is continuous, since `Π_c` is smooth in `c`, and compactly supported. -/
theorem integrable_norm_sub_starProjection_weakGaugeFixedKernel_normalizedVortex_sq
    {μ : Measure ℂ} [IsFiniteMeasureOnCompacts μ] {σ : ℂ → Fin m → ℂ} (hσ : Continuous σ)
    {Ξ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}
    (hΞ : Continuous Ξ) (hΞc : HasCompactSupport Ξ)
    {u : ℂ → Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)}
    (hu : ∀ w, u w =ᵐ[volume] fun z ↦ Ξ (w, z)) :
    Integrable (fun w ↦
      ‖u w - (Vortex.weakGaugeFixedKernel (Vortex.normalizedVortex (σ w))).starProjection (u w)‖ ^
        2) μ := by
  have hu' : Continuous u :=
    Lp.continuous_of_ae_eq_of_continuous_uncurry ENNReal.ofNat_ne_top (Φ := fun w z ↦ Ξ (w, z))
      hΞ (hΞc.image continuous_snd) (fun w z hz ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hz ⟨(w, z), h, rfl⟩) hu
  have huc : HasCompactSupport u :=
    Lp.hasCompactSupport_of_ae_eq_of_hasCompactSupport_uncurry (Φ := fun w z ↦ Ξ (w, z)) hΞc hu
  have hP := (Vortex.contDiff_starProjection_weakGaugeFixedKernel_normalizedVortex.continuous.comp
    hσ).clm_apply hu'
  refine ((hu'.sub hP).norm.pow 2).integrable_of_hasCompactSupport (huc.mono fun w hw ↦ ?_)
  contrapose hw
  simp [Function.notMem_support.1 hw]

/-- The normalized vortices obey the spectral gap of `L_x L_x*` with one constant: there is
`c > 0`, depending only on `m`, with `c ∫ |η|² ≤ ∫ |L_{y_a}* η|²` for every divisor coordinate
`a` and every compactly supported `C²` field `η`. -/
private theorem exists_pos_forall_mul_integral_norm_sq_le_normalizedVortex (hm : 0 < m) :
    ∃ c > 0, ∀ (a : Fin m → ℂ) (η : ℂ → EuclideanSpace ℝ (Fin 4)), ContDiff ℝ 2 η →
      HasCompactSupport η →
      c * ∫ z, ‖η z‖ ^ 2 ≤ ∫ z, ‖Vortex.gaugeFixedAdjoint (Vortex.normalizedVortex a) η z‖ ^ 2 := by
  obtain ⟨c, hc, hgap⟩ :=
    Vortex.exists_pos_forall_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint
      (μ := volume) m
  exact ⟨c, hc, fun a ↦ hgap _ _ (Vortex.contDiff_normalizedVortex a)
    (Vortex.equation_normalizedVortex hm a)
    (Vortex.tendsto_sectionValue_mul_inv_pow (f := default) one_lt_two
      (Vortex.normalizedVortex_mem_framedFieldSpace hm default a 2)
      (Vortex.contDiff_normalizedVortex a).continuous)
    (Vortex.isZeroMultiplicity_sectionValue_normalizedVortex a)⟩

/-- **Coercivity of the normal model modulo the moving kernel along a moving divisor.** There is
`c > 0`, depending only on `m ≥ 1`, and for every bounded window `S` of divisor coordinates a
constant `K ≥ 0`, with the following property. Let `σ : ℂ → ℂᵐ` be a `C¹` moving divisor in
symmetric coordinates, collisions of zeros included, and let `X (w, z) = y_{σ w}(z)` be the moving
normalized vortices. Let `Ξ`, `Η` be compactly supported `C²` families of plane fields over the
base, with rows `N`, `P` of the normal model at `X`, and suppose that on the support of `Η` the
divisor lies in `S` and moves at speed `‖Dσ‖ ≤ δ`. With `u w ∈ L²(ℂ; ℝ⁴)` the class of the normal
slice `Ξ (w, ·)` and `Π_{σ w}` the orthogonal projection onto the weak kernel of `L_{y_{σ w}}`,

`c (∫ ‖u w - Π_{σ w} u w‖² dw + ∫ |Η|²) + ∫ (|∂_s Ξ|² + |∂_t Ξ|² + |∂_s Η|² + |∂_t Η|²)
  ≤ ∫ (|N|² + |P|²) + K δ ∫ (|Ξ|² + |Η|²)`,

where `w = s + i t`. -/
theorem exists_pos_forall_mul_add_integral_le_integral_familyNormalModel_add_normalizedVortex
    {μ : Measure ℂ} [μ.IsAddHaarMeasure] (hm : 0 < m) :
    ∃ c > 0, ∀ S : Set (Fin m → ℂ), Bornology.IsBounded S → ∃ K, 0 ≤ K ∧
      ∀ σ : ℂ → Fin m → ℂ, ContDiff ℝ 1 σ →
      ∀ Ξ Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 Ξ → ContDiff ℝ 2 Η →
      HasCompactSupport Ξ → HasCompactSupport Η →
      ∀ δ, 0 ≤ δ → (∀ p ∈ tsupport Η, σ p.1 ∈ S ∧ ‖fderiv ℝ σ p.1‖ ≤ δ) →
      ∀ u : ℂ → Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
        (∀ w, u w =ᵐ[volume] fun z ↦ Ξ (w, z)) →
        c * (∫ w, ‖u w - (Vortex.weakGaugeFixedKernel
                (Vortex.normalizedVortex (σ w))).starProjection (u w)‖ ^ 2 ∂μ +
            ∫ p, ‖Η p‖ ^ 2 ∂μ.prod volume) +
          ∫ p, (‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 +
              ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 +
              ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 +
              ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2) ∂μ.prod volume ≤
          ∫ p, (‖Vortex.gaugeFixedOperator (Vortex.normalizedVortex (σ p.1))
                (fun z ↦ Ξ (p.1, z)) p.2 +
              normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, p.2)) p.1)‖ ^ 2 +
            ‖Vortex.gaugeFixedAdjoint (Vortex.normalizedVortex (σ p.1)) (fun z ↦ Η (p.1, z)) p.2 +
              pairedBaseCoupling (fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1)‖ ^ 2) ∂μ.prod volume +
            K * δ * ∫ p, (‖Ξ p‖ ^ 2 + ‖Η p‖ ^ 2) ∂μ.prod volume := by
  obtain ⟨c, hc, hgap⟩ := exists_pos_forall_mul_integral_norm_sq_le_normalizedVortex hm
  refine ⟨c, hc, fun S hS ↦ ?_⟩
  obtain ⟨B, hB⟩ :=
    Vortex.exists_norm_iteratedFDeriv_uncurry_normalizedVortex_le_of_isBounded hm hS 1
  set Y : (Fin m → ℂ) × ℂ → EuclideanSpace ℝ (Fin 4) := fun q ↦ Vortex.normalizedVortex q.1 q.2
  have hY : ContDiff ℝ ∞ Y := Vortex.contDiff_normalizedVortex_uncurry
  set B₀ := max B 0
  refine ⟨2 * ‖Vortex.gaugeFixedZerothOrder‖ * B₀, by positivity,
    fun σ hσ Ξ Η hΞ hΗ hΞc hΗc δ hδ hσS u hu ↦ ?_⟩
  -- The base derivative of the moving vortices `(w, z) ↦ y_{σ w}(z)`.
  set X' : ℂ × ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun p ↦
    (fderiv ℝ Y (σ p.1, p.2)).comp
      ((ContinuousLinearMap.inl ℝ (Fin m → ℂ) ℂ).comp (fderiv ℝ σ p.1))
  have hXd (p : ℂ × ℂ) : HasFDerivAt (fun w ↦ Y (σ w, p.2)) (X' p) p.1 := by
    have hσd := (hσ.differentiable one_ne_zero p.1).hasFDerivAt
    have hpair : HasFDerivAt (fun w ↦ (σ w, p.2))
        ((ContinuousLinearMap.inl ℝ (Fin m → ℂ) ℂ).comp (fderiv ℝ σ p.1)) p.1 :=
      (hσd.prodMk (hasFDerivAt_const p.2 p.1)).congr_fderiv (by ext <;> simp)
    exact ((hY.differentiable (by simp)) _).hasFDerivAt.comp p.1 hpair
  have hX' : Continuous X' :=
    ((hY.continuous_fderiv (by simp)).comp
      ((hσ.continuous.comp continuous_fst).prodMk continuous_snd)).clm_comp
      (continuous_const.clm_comp ((hσ.continuous_fderiv one_ne_zero).comp continuous_fst))
  -- On the support of `Η` that derivative is at most `B₀ δ`.
  have hM (p : ℂ × ℂ) (hp : p ∈ tsupport Η) : ‖X' p‖ ≤ B₀ * δ := by
    obtain ⟨hpS, hpδ⟩ := hσS p hp
    have hYB : ‖fderiv ℝ Y (σ p.1, p.2)‖ ≤ B₀ :=
      (norm_iteratedFDeriv_one (𝕜 := ℝ) Y).symm.le.trans ((hB _ hpS p.2).trans (le_max_left _ _))
    calc ‖X' p‖
        ≤ ‖fderiv ℝ Y (σ p.1, p.2)‖ *
            (‖ContinuousLinearMap.inl ℝ (Fin m → ℂ) ℂ‖ * ‖fderiv ℝ σ p.1‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ B₀ * (1 * δ) :=
          mul_le_mul hYB (mul_le_mul (ContinuousLinearMap.norm_inl_le_one ℝ _ _) hpδ
            (norm_nonneg _) zero_le_one) (by positivity) (le_max_right _ _)
      _ = B₀ * δ := by rw [one_mul]
  refine (mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add (μ := μ)
    (X := fun p ↦ Y (σ p.1, p.2)) (hY.continuous.comp
      ((hσ.continuous.comp continuous_fst).prodMk continuous_snd)) hXd hX'
    (mul_nonneg (le_max_right _ _) hδ) hM hc (fun w ↦ hgap (σ w)) hΞ hΗ hΞc hΗc hu).trans_eq ?_
  ring

end TauCeti.SeibergWitten
