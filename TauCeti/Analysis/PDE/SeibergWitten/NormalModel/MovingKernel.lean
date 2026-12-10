/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Energy
public import TauCeti.Analysis.PDE.Vortex.Divisor.JointSmooth
import TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Metric
import TauCeti.Analysis.PDE.Vortex.Divisor.SpectralGap
import TauCeti.Analysis.PDE.Vortex.FramedGauge.WindowBound
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.MeasureTheory.Function.LocallyIntegrable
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
(`exists_pos_forall_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add`).
There is `c > 0`, depending only on `m`, and for every bounded `S` a constant `K ≥ 0`, such that,
whenever `σ` is `C¹` and on the support of `Η` takes values in `S` with `‖Dσ‖ ≤ δ`,

`c (∫ ‖u w - Π_{σ w} u w‖² dw + ∫ |Η|²) + ∫ (|∂_s Ξ|² + |∂_t Ξ|² + |∂_s Η|² + |∂_t Η|²)
  ≤ ∫ (|N|² + |P|²) + K δ ∫ (|Ξ|² + |Η|²)`.

In Taubes's coordinates, rescaled by `h = (2r)^(-1/2)`, a divisor varying smoothly along the curve
has `δ = O(h)`, so the motion of the vortices costs only `O(h)` in this estimate. The inputs are:

* the coercivity modulo the moving kernel along any moving family of fields
  (`TauCeti.SeibergWitten.mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add`),
  whose correction is controlled by the base derivative of the family;
* the spectral gap of `L_x L_x*`, uniform over the normalized vortices `y_c`
  (`TauCeti.Analysis.PDE.Vortex.Divisor.SpectralGap`);
* the bound on the joint derivative of `(c, z) ↦ y_c(z)` over the window
  (`TauCeti.Vortex.exists_norm_iteratedFDeriv_uncurry_normalizedVortex_le_of_isBounded`), so that
  the base derivative of `X` is at most a constant times `‖Dσ‖`.

The left side is a genuine integral: the projection `Π_c` is smooth in `c`
(`TauCeti.Vortex.contDiff_starProjection_weakGaugeFixedKernel_normalizedVortex`), so along a
continuous `σ` the squared distance `w ↦ ‖u w - Π_{σ w} u w‖²` is continuous and compactly supported
(`integrable_norm_sub_starProjection_weakGaugeFixedKernel_normalizedVortex_sq`).

**The slow component.** The slow component `v w = Π_{σ w} (u w)` is not controlled in `L²` by
this estimate: at base frequency zero the kernel directions are not seen by `N` and `P`. It is
controlled through its base derivatives. Along a `C¹` divisor the slices `u` of a compactly
supported `C¹` family are `C¹` in `L²` (`MeasureTheory.Lp.contDiff_of_ae_eq_of_contDiff`), so `v`
is `C¹` (`contDiff_starProjection_weakGaugeFixedKernel_normalizedVortex_apply`), and its base
derivatives differ from the projections of the base derivatives of `u` by at most a window constant
times `|Dσ| ‖u w‖`
(`Vortex.exists_forall_norm_fderiv_starProjection_weakGaugeFixedKernel_normalizedVortex_sub_le`).
Since `Π_c` has norm at most one and `‖∂_d u w‖² = ∫ |∂_d Ξ (w, ·)|²`, integrating over the base
gives, for a constant `C` depending only on the window, whenever `σ` takes values in `S` with
`‖Dσ‖ ≤ δ` on the support of `Ξ`,

`∫ (‖∂_s v‖² + ‖∂_t v‖²) dw ≤ 2 ∫ (|∂_s Ξ|² + |∂_t Ξ|²) + C δ² ∫ |Ξ|²`

(`exists_forall_integral_norm_fderiv_starProjection_sq_le`). With the coercivity above, the base
energy of the slow component is bounded by the normal model,

`∫ (‖∂_s v‖² + ‖∂_t v‖²) dw ≤ 2 ∫ (|N|² + |P|²) + K (δ + δ²) ∫ (|Ξ|² + |Η|²)`

(`exists_forall_integral_norm_fderiv_starProjection_sq_le_familyNormalModel_add`),
when the divisor condition holds on the supports of both `Ξ` and `Η`. So the normal model controls
the fast part of the normal family in `L²` and its slow part through its base derivatives, at cost
`O(δ)` for a slowly moving divisor.

## Main results

* `exists_pos_forall_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add`:
  coercivity of the normal model modulo the moving kernel along a moving divisor, uniformly over a
  bounded window of divisors.
* `integrable_norm_sub_starProjection_weakGaugeFixedKernel_normalizedVortex_sq`: the squared
  distance of the normal slices to the moving kernel is integrable.
* `exists_forall_integral_norm_fderiv_starProjection_sq_le`: the base energy of the slow component
  is at most twice that of the normal family, up to the motion of the kernel.
* `exists_forall_integral_norm_fderiv_starProjection_sq_le_familyNormalModel_add`: the base
  energy of the slow component is controlled by the normal model.
* `contDiff_starProjection_weakGaugeFixedKernel_normalizedVortex_apply`,
  `hasCompactSupport_starProjection_weakGaugeFixedKernel_normalizedVortex_apply`: the slow
  component is `C¹` along the base, with compact support.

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
theorem exists_pos_forall_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add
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
  obtain ⟨c, hc, hgap⟩ := open Vortex in
    exists_pos_forall_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint_normalizedVortex
      (μ := volume) hm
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

/-! ### The slow component -/

local notation "L²ℝ⁴" => Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)

/-- **The slow component is `C¹` along the base.** Along a `C¹` moving divisor `σ`, the projections
`Π_{σ w} (u w)` of the `L²` classes `u w` of the normal slices `Ξ (w, ·)` of a compactly supported
`C¹` family onto the weak kernels at `y_{σ w}` form a `C¹` map of `w`. -/
theorem contDiff_starProjection_weakGaugeFixedKernel_normalizedVortex_apply
    {σ : ℂ → Fin m → ℂ} (hσ : ContDiff ℝ 1 σ) {Ξ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}
    (hΞ : ContDiff ℝ 1 Ξ) (hΞc : HasCompactSupport Ξ) {u : ℂ → L²ℝ⁴}
    (hu : ∀ w, u w =ᵐ[volume] fun z ↦ Ξ (w, z)) :
    ContDiff ℝ 1 fun w ↦
      (Vortex.weakGaugeFixedKernel (Vortex.normalizedVortex (σ w))).starProjection (u w) :=
  ((Vortex.contDiff_starProjection_weakGaugeFixedKernel_normalizedVortex.of_le (by simp)).comp
    hσ).clm_apply (Lp.contDiff_of_ae_eq_of_contDiff ENNReal.ofNat_ne_top hΞ hΞc hu)

/-- **The slow component has compact support.** The projections `Π_{σ w} (u w)` of the `L²` classes
`u w` of the normal slices `Ξ (w, ·)` of a compactly supported family vanish for `w` off the
projection of the support of `Ξ`. With
`contDiff_starProjection_weakGaugeFixedKernel_normalizedVortex_apply` the base energy of the slow
component is therefore integrable (`TauCeti.integrable_norm_fderiv_sq_add`). -/
theorem hasCompactSupport_starProjection_weakGaugeFixedKernel_normalizedVortex_apply
    {σ : ℂ → Fin m → ℂ} {Ξ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} (hΞc : HasCompactSupport Ξ)
    {u : ℂ → L²ℝ⁴} (hu : ∀ w, u w =ᵐ[volume] fun z ↦ Ξ (w, z)) :
    HasCompactSupport fun w ↦
      (Vortex.weakGaugeFixedKernel (Vortex.normalizedVortex (σ w))).starProjection (u w) :=
  (Lp.hasCompactSupport_of_ae_eq_of_hasCompactSupport_uncurry (Φ := fun w z ↦ Ξ (w, z)) hΞc
    hu).mono fun w hw ↦ by
      contrapose hw
      simp [Function.notMem_support.1 hw]

/-- Off the projection of the support of `Ξ` to the base, the slow component vanishes near the
base point. -/
private theorem eventuallyEq_starProjection_zero_of_forall_notMem_tsupport
    {σ : ℂ → Fin m → ℂ} {Ξ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} (hΞc : HasCompactSupport Ξ)
    {u : ℂ → L²ℝ⁴} (hu : ∀ w, u w =ᵐ[volume] fun z ↦ Ξ (w, z)) {w : ℂ}
    (hw : ∀ z, (w, z) ∉ tsupport Ξ) :
    (fun y ↦ (Vortex.weakGaugeFixedKernel (Vortex.normalizedVortex (σ y))).starProjection (u y))
      =ᶠ[𝓝 w] fun _ ↦ 0 := by
  have hK : IsClosed (Prod.fst '' tsupport Ξ) := (hΞc.image continuous_fst).isClosed
  filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨q, hq, hqw⟩ ↦ hw q.2 (hqw ▸ hq)] with y hy
  have : u y = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact (hu y).trans (.of_forall fun z ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨(y, z), h, rfl⟩)
  simp [this]

/-- The slow component at a base point where the divisor lies in the window: if the commutator of
the moving projection with derivatives is at most `C |∂_d σ| ‖u‖` on the window and the divisor
moves at speed at most `δ` at `w`, then
`|∂_s Π u|² + |∂_t Π u|² ≤ 2 (|∂_s u|² + |∂_t u|²) + 4 C² δ² ‖u w‖²` at `w`. -/
private theorem norm_fderiv_starProjection_sq_add_le {S : Set (Fin m → ℂ)} {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ (σ : ℂ → Fin m → ℂ) (u : ℂ → L²ℝ⁴) (x d : ℂ), σ x ∈ S →
      DifferentiableAt ℝ σ x → DifferentiableAt ℝ u x →
      ‖fderiv ℝ (fun y ↦
          (Vortex.weakGaugeFixedKernel (Vortex.normalizedVortex (σ y))).starProjection (u y)) x d -
        (Vortex.weakGaugeFixedKernel (Vortex.normalizedVortex (σ x))).starProjection
          (fderiv ℝ u x d)‖ ≤ C * ‖fderiv ℝ σ x d‖ * ‖u x‖)
    {σ : ℂ → Fin m → ℂ} {u : ℂ → L²ℝ⁴} {w : ℂ} (hσ : DifferentiableAt ℝ σ w)
    (hu : DifferentiableAt ℝ u w) (hw : σ w ∈ S) {δ : ℝ} (hδ : ‖fderiv ℝ σ w‖ ≤ δ) :
    ‖fderiv ℝ (fun y ↦ (Vortex.weakGaugeFixedKernel
        (Vortex.normalizedVortex (σ y))).starProjection (u y)) w 1‖ ^ 2 +
      ‖fderiv ℝ (fun y ↦ (Vortex.weakGaugeFixedKernel
        (Vortex.normalizedVortex (σ y))).starProjection (u y)) w I‖ ^ 2 ≤
      2 * (‖fderiv ℝ u w 1‖ ^ 2 + ‖fderiv ℝ u w I‖ ^ 2) + 4 * C ^ 2 * δ ^ 2 * ‖u w‖ ^ 2 := by
  have key (d : ℂ) (hd : ‖d‖ = 1) :
      ‖fderiv ℝ (fun y ↦ (Vortex.weakGaugeFixedKernel
        (Vortex.normalizedVortex (σ y))).starProjection (u y)) w d‖ ^ 2 ≤
        2 * ‖fderiv ℝ u w d‖ ^ 2 + 2 * C ^ 2 * δ ^ 2 * ‖u w‖ ^ 2 := by
    have hσd : ‖fderiv ℝ σ w d‖ ≤ δ :=
      ((fderiv ℝ σ w).le_opNorm d).trans (by rw [hd, mul_one]; exact hδ)
    -- The derivative of the slow component is the projected derivative plus the commutator.
    have h : ‖fderiv ℝ (fun y ↦
        (Vortex.weakGaugeFixedKernel (Vortex.normalizedVortex (σ y))).starProjection (u y)) w d‖ ≤
        ‖fderiv ℝ u w d‖ + C * δ * ‖u w‖ :=
      (norm_le_norm_add_norm_sub' _ _).trans (add_le_add
        (Submodule.norm_starProjection_apply_le _ _)
        ((hC σ u w d hw hσ hu).trans (by gcongr)))
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖fderiv ℝ u w d‖ - C * δ * ‖u w‖)]
  linarith [key 1 norm_one, key I Complex.norm_I]

/-- The base derivative of a slice of a `C¹` family is a continuous compactly supported function
of the base and normal points, so its squared norm is integrable. -/
private theorem integrable_norm_fderiv_slice_fst_sq {μ : Measure ℂ} [IsFiniteMeasureOnCompacts μ]
    {Ξ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} (hΞ : ContDiff ℝ 1 Ξ) (hΞc : HasCompactSupport Ξ)
    (d : ℂ) :
    Integrable (fun p : ℂ × ℂ ↦ ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 d‖ ^ 2) (μ.prod volume) := by
  have h (p : ℂ × ℂ) : fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 d = fderiv ℝ Ξ p (d, 0) := by
    rw [fderiv_slice_left ((hΞ.differentiable one_ne_zero) (p.1, p.2))]
    simp
  simp_rw [h]
  exact ((hΞ.continuous_fderiv one_ne_zero).clm_apply
    continuous_const).integrable_norm_sq_of_hasCompactSupport (hΞc.fderiv_apply ℝ (d, 0))

/-- **The base energy of the slow component along a moving divisor.** For every bounded window `S`
of divisor coordinates there is a constant `C ≥ 0` with the following property. Let `σ : ℂ → ℂᵐ`
be a `C¹` moving divisor, `Ξ` a compactly supported `C¹` family of plane fields over the base with
`L²` slices `u w`, and suppose that on the support of `Ξ` the divisor lies in `S` and moves at
speed `‖Dσ‖ ≤ δ`. Then the slow component `v w = Π_{σ w} (u w)`, the projection onto the weak
kernel at `y_{σ w}`, satisfies, with `w = s + i t`,

`∫ (‖∂_s v‖² + ‖∂_t v‖²) dw ≤ 2 ∫ (|∂_s Ξ|² + |∂_t Ξ|²) + C δ² ∫ |Ξ|²`.

So the base energy of the normal family controls that of its slow component, up to the motion of
the kernel. The left side is a genuine integral: `v` is `C¹` with compact support
(`contDiff_starProjection_weakGaugeFixedKernel_normalizedVortex_apply`,
`hasCompactSupport_starProjection_weakGaugeFixedKernel_normalizedVortex_apply`). -/
theorem exists_forall_integral_norm_fderiv_starProjection_sq_le {μ : Measure ℂ} [SFinite μ]
    [IsFiniteMeasureOnCompacts μ] {S : Set (Fin m → ℂ)} (hS : Bornology.IsBounded S) :
    ∃ C, 0 ≤ C ∧ ∀ σ : ℂ → Fin m → ℂ, ContDiff ℝ 1 σ →
      ∀ Ξ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 1 Ξ → HasCompactSupport Ξ →
      ∀ δ, (∀ p ∈ tsupport Ξ, σ p.1 ∈ S ∧ ‖fderiv ℝ σ p.1‖ ≤ δ) →
      ∀ u : ℂ → L²ℝ⁴, (∀ w, u w =ᵐ[volume] fun z ↦ Ξ (w, z)) →
        ∫ w, (‖fderiv ℝ (fun w ↦ (Vortex.weakGaugeFixedKernel
                (Vortex.normalizedVortex (σ w))).starProjection (u w)) w 1‖ ^ 2 +
            ‖fderiv ℝ (fun w ↦ (Vortex.weakGaugeFixedKernel
                (Vortex.normalizedVortex (σ w))).starProjection (u w)) w I‖ ^ 2) ∂μ ≤
          2 * ∫ p, (‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 +
              ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2) ∂μ.prod volume +
            C * δ ^ 2 * ∫ p, ‖Ξ p‖ ^ 2 ∂μ.prod volume := by
  obtain ⟨C, hC⟩ :=
    Vortex.exists_forall_norm_fderiv_starProjection_weakGaugeFixedKernel_normalizedVortex_sub_le
      (E := ℂ) hS.isCompact_closure
  refine ⟨4 * max C 0 ^ 2, by positivity, fun σ hσ Ξ hΞ hΞc δ hσS u hu ↦ ?_⟩
  choose L hL hLv using Lp.exists_hasFDerivAt_of_ae_eq_of_contDiff (p := 2) hΞ hΞc hu
  have hi (d : ℂ) := integrable_norm_fderiv_slice_fst_sq (μ := μ) hΞ hΞc d
  have hi₀ := hΞ.continuous.integrable_norm_sq_of_hasCompactSupport (μ := μ.prod volume) hΞc
  -- The `L²` norms of the derivatives of the slices integrate to the energy of `Ξ`.
  have hL₂ (d : ℂ) : Integrable (fun w ↦ ‖fderiv ℝ u w d‖ ^ 2) μ ∧
      ∫ w, ‖fderiv ℝ u w d‖ ^ 2 ∂μ =
        ∫ p, ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 d‖ ^ 2 ∂μ.prod volume := by
    simp_rw [fun w ↦ (hL w).fderiv]
    exact ⟨Lp.integrable_norm_sq_of_ae_eq (hi d) fun w ↦ hLv w d,
      Lp.integral_norm_sq_eq_integral_prod_of_ae_eq (hi d) fun w ↦ hLv w d⟩
  -- Pointwise bound, by the commutator estimate on the support and trivially off it.
  have hpt (w : ℂ) :
      ‖fderiv ℝ (fun y ↦ (Vortex.weakGaugeFixedKernel
          (Vortex.normalizedVortex (σ y))).starProjection (u y)) w 1‖ ^ 2 +
        ‖fderiv ℝ (fun y ↦ (Vortex.weakGaugeFixedKernel
          (Vortex.normalizedVortex (σ y))).starProjection (u y)) w I‖ ^ 2 ≤
        2 * (‖fderiv ℝ u w 1‖ ^ 2 + ‖fderiv ℝ u w I‖ ^ 2) +
          4 * max C 0 ^ 2 * δ ^ 2 * ‖u w‖ ^ 2 := by
    by_cases hw : ∃ z, (w, z) ∈ tsupport Ξ
    · obtain ⟨z, hz⟩ := hw
      exact norm_fderiv_starProjection_sq_add_le (le_max_right C 0)
        (fun σ u x d hx hσx hux ↦ (hC σ u x d hx hσx hux).trans (by gcongr; exact le_max_left _ _))
        ((hσ.differentiable one_ne_zero) w) (hL w).differentiableAt
        (subset_closure (hσS _ hz).1) (hσS _ hz).2
    · rw [(eventuallyEq_starProjection_zero_of_forall_notMem_tsupport hΞc hu
        (not_exists.1 hw)).fderiv_eq, fderiv_const_apply]
      exact (le_of_eq (by simp)).trans (by positivity : (0 : ℝ) ≤ _)
  have hi₁ : Integrable (fun w ↦ 2 * (‖fderiv ℝ u w 1‖ ^ 2 + ‖fderiv ℝ u w I‖ ^ 2)) μ :=
    ((hL₂ 1).1.add (hL₂ I).1).const_mul 2
  have hi₂ : Integrable (fun w ↦ 4 * max C 0 ^ 2 * δ ^ 2 * ‖u w‖ ^ 2) μ :=
    (Lp.integrable_norm_sq_of_ae_eq hi₀ hu).const_mul _
  calc _ ≤ ∫ w, (2 * (‖fderiv ℝ u w 1‖ ^ 2 + ‖fderiv ℝ u w I‖ ^ 2) +
          4 * max C 0 ^ 2 * δ ^ 2 * ‖u w‖ ^ 2) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun w ↦ by positivity) (hi₁.add hi₂) (.of_forall hpt)
    _ = _ := by
        rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul,
          integral_add (hL₂ 1).1 (hL₂ I).1, (hL₂ 1).2, (hL₂ I).2,
          Lp.integral_norm_sq_eq_integral_prod_of_ae_eq hi₀ hu, integral_add (hi 1) (hi I)]

/-- **The slow component is controlled by the normal model along a moving divisor.** For every
bounded window `S` of divisor coordinates, `m ≥ 1`, there is a constant `K ≥ 0` with the following
property. Let `σ` be a `C¹` moving divisor and `Ξ`, `Η` compactly supported `C²` families with rows
`N`, `P` of the normal model at the moving vortices `y_{σ w}`, and suppose that on the supports of
`Ξ` and `Η` the divisor lies in `S` and moves at speed `‖Dσ‖ ≤ δ`. Then the slow component
`v w = Π_{σ w} (u w)` of the `L²` slices `u w` of `Ξ` satisfies

`∫ (‖∂_s v‖² + ‖∂_t v‖²) dw ≤ 2 ∫ (|N|² + |P|²) + K (δ + δ²) ∫ (|Ξ|² + |Η|²)`.

Together with the coercivity modulo the moving kernel
(`exists_pos_forall_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add`), this
controls both components of the normal family: the fast part in `L²` and the slow part through its
base derivatives. -/
theorem exists_forall_integral_norm_fderiv_starProjection_sq_le_familyNormalModel_add
    {μ : Measure ℂ} [μ.IsAddHaarMeasure] (hm : 0 < m) {S : Set (Fin m → ℂ)}
    (hS : Bornology.IsBounded S) :
    ∃ K, 0 ≤ K ∧ ∀ σ : ℂ → Fin m → ℂ, ContDiff ℝ 1 σ →
      ∀ Ξ Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 Ξ → ContDiff ℝ 2 Η →
      HasCompactSupport Ξ → HasCompactSupport Η →
      ∀ δ, 0 ≤ δ → (∀ p ∈ tsupport Ξ ∪ tsupport Η, σ p.1 ∈ S ∧ ‖fderiv ℝ σ p.1‖ ≤ δ) →
      ∀ u : ℂ → L²ℝ⁴, (∀ w, u w =ᵐ[volume] fun z ↦ Ξ (w, z)) →
        ∫ w, (‖fderiv ℝ (fun w ↦ (Vortex.weakGaugeFixedKernel
                (Vortex.normalizedVortex (σ w))).starProjection (u w)) w 1‖ ^ 2 +
            ‖fderiv ℝ (fun w ↦ (Vortex.weakGaugeFixedKernel
                (Vortex.normalizedVortex (σ w))).starProjection (u w)) w I‖ ^ 2) ∂μ ≤
          2 * ∫ p, (‖Vortex.gaugeFixedOperator (Vortex.normalizedVortex (σ p.1))
                (fun z ↦ Ξ (p.1, z)) p.2 +
              normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, p.2)) p.1)‖ ^ 2 +
            ‖Vortex.gaugeFixedAdjoint (Vortex.normalizedVortex (σ p.1)) (fun z ↦ Η (p.1, z)) p.2 +
              pairedBaseCoupling (fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1)‖ ^ 2) ∂μ.prod volume +
            K * (δ + δ ^ 2) * ∫ p, (‖Ξ p‖ ^ 2 + ‖Η p‖ ^ 2) ∂μ.prod volume := by
  obtain ⟨c, hc, hcoer⟩ :=
    exists_pos_forall_mul_add_integral_le_integral_norm_sq_add_norm_sq_familyNormalModel_add
      (μ := μ) hm
  obtain ⟨K₁, hK₁, hK₁'⟩ := hcoer S hS
  obtain ⟨C, hC, hslow⟩ := exists_forall_integral_norm_fderiv_starProjection_sq_le (μ := μ) hS
  refine ⟨2 * K₁ + C, by positivity, fun σ hσ Ξ Η hΞ hΗ hΞc hΗc δ hδ hσS u hu ↦ ?_⟩
  have h₁ := hK₁' σ hσ Ξ Η hΞ hΗ hΞc hΗc δ hδ (fun p hp ↦ hσS p (.inr hp)) u hu
  have h₂ := hslow σ hσ Ξ (hΞ.of_le (by norm_num)) hΞc δ (fun p hp ↦ hσS p (.inl hp)) u hu
  have hiΞ := hΞ.continuous.integrable_norm_sq_of_hasCompactSupport (μ := μ.prod volume) hΞc
  have hiΗ := hΗ.continuous.integrable_norm_sq_of_hasCompactSupport (μ := μ.prod volume) hΗc
  have hiΞ' (d : ℂ) := integrable_norm_fderiv_slice_fst_sq (μ := μ) (hΞ.of_le (by norm_num)) hΞc d
  have hiΗ' (d : ℂ) := integrable_norm_fderiv_slice_fst_sq (μ := μ) (hΗ.of_le (by norm_num)) hΗc d
  -- The energy of `Ξ` along the base and its mass are parts of the full energy and mass.
  have hE : ∫ p, (‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 +
        ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2) ∂μ.prod volume ≤
      ∫ p, (‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 1‖ ^ 2 +
        ‖fderiv ℝ (fun w ↦ Ξ (w, p.2)) p.1 I‖ ^ 2 + ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 1‖ ^ 2 +
        ‖fderiv ℝ (fun w ↦ Η (w, p.2)) p.1 I‖ ^ 2) ∂μ.prod volume :=
    integral_mono_of_nonneg (.of_forall fun p ↦ by positivity)
      ((((hiΞ' 1).add (hiΞ' I)).add (hiΗ' 1)).add (hiΗ' I))
      (.of_forall fun p ↦ le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
        (by positivity))
  have hM : ∫ p, ‖Ξ p‖ ^ 2 ∂μ.prod volume ≤ ∫ p, (‖Ξ p‖ ^ 2 + ‖Η p‖ ^ 2) ∂μ.prod volume :=
    integral_mono_of_nonneg (.of_forall fun p ↦ by positivity) (hiΞ.add hiΗ)
      (.of_forall fun p ↦ le_add_of_nonneg_right (by positivity))
  have hM₀ : 0 ≤ ∫ p, (‖Ξ p‖ ^ 2 + ‖Η p‖ ^ 2) ∂μ.prod volume :=
    integral_nonneg fun p ↦ by positivity
  have hc₀ : 0 ≤ c * (∫ w, ‖u w - (Vortex.weakGaugeFixedKernel
      (Vortex.normalizedVortex (σ w))).starProjection (u w)‖ ^ 2 ∂μ +
        ∫ p, ‖Η p‖ ^ 2 ∂μ.prod volume) :=
    mul_nonneg hc.le (add_nonneg (integral_nonneg fun w ↦ by positivity)
      (integral_nonneg fun p ↦ by positivity))
  have hδ₂ : 0 ≤ δ ^ 2 := sq_nonneg δ
  nlinarith [mul_nonneg (mul_nonneg hK₁ hδ₂) hM₀, mul_nonneg (mul_nonneg hC hδ) hM₀,
    mul_le_mul_of_nonneg_left hM (mul_nonneg hC hδ₂)]

end TauCeti.SeibergWitten
