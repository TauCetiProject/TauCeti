/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Asymptotics.Volterra
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Interval
import TauCeti.Order.Monotone.Basic
import TauCeti.Topology.Order.OpenInterval

/-!
# Weighted Volterra equations on an interval

Let `I` be an open interval with left end `a` (possibly `-∞`). For `ξ ∈ I` write
`(a, ξ) = Iio ξ ∩ I`. This file solves the weighted Volterra equation

  `h ξ = ∫ v in (a, ξ), K ξ v • (φ v • J v + ψ₀ v • h v)`

whose kernel vanishes on the diagonal and is bounded, together with its derivative
`K₁ ξ v = ∂K/∂ξ`, by separable weights: `‖K ξ v‖ ≤ P₀ ξ * Q v` and `‖K₁ ξ v‖ ≤ P₁ ξ * Q v` for
`v < ξ`. Such equations arise when a solution of a second-order linear differential equation is
compared with an approximate solution by variation of parameters; the weights then come from the
approximating functions, and may be unbounded near the ends of `I`.

## Main results

* `TauCeti.exists_weightedVolterra_solution`: if `Q * ‖J‖ ≤ κ` and `P₀ * Q ≤ κ₀` on `I`, the
  equation has a solution `h`, continuously differentiable on `I`, with
  `‖h ξ‖ ≤ P₀ ξ * κ * Φ ξ * exp (κ₀ * Ψ₀ ξ)` and `‖h' ξ‖ ≤ P₁ ξ * κ * Φ ξ * exp (κ₀ * Ψ₀ ξ)`,
  where `Φ ξ = ∫ v in (a, ξ), ‖φ v‖` and `Ψ₀ ξ = ∫ v in (a, ξ), ‖ψ₀ v‖`.
* `TauCeti.exists_weightedVolterra_solution_of_eq`: when `φ = ψ₀` and `P₀ > 0`, the
  solution satisfies the sharper bounds `‖h ξ‖ ≤ P₀ ξ * (κ / κ₀) * (exp (κ₀ * Ψ₀ ξ) - 1)` and
  `‖h' ξ‖ ≤ P₁ ξ * (κ / κ₀) * (exp (κ₀ * Ψ₀ ξ) - 1)`.

## Implementation notes

Both theorems reduce to the half-line theory of `TauCeti.Analysis.Asymptotics.Volterra`, which
integrates over rays `(s, ∞)`. A decreasing `C¹` bijection `τ` from `(0, ∞)` onto `I` carries the
ray `(s, ∞)` onto `(a, τ s)`; it is the increasing reparametrization of `I` by `(-1, 1)` from
`TauCeti.OpenInterval.exists_partialDiffeomorph_Ioo`, composed with `s ↦ (1 - s) / (1 + s)`.
The change of variables `v = τ t` turns the equation on `I` into one on `(0, ∞)` with coefficients
`|τ'| • φ ∘ τ` and `|τ'| • ψ₀ ∘ τ`. The pulled-back solution `g` gives `h = g ∘ τ⁻¹`.
The half-line bounds carry the factors `∫ Q * ‖φ • J‖` and `∫ P₀ * Q * ‖ψ₀‖`, which the
hypotheses on `κ` and `κ₀` reduce to Olver's form. The sharper bounds are the half-line theorems
`TauCeti.norm_volterra_solution_le_mul_exp_sub_one_of_isBigO_ae` and
`TauCeti.norm_deriv_volterra_solution_le_mul_exp_sub_one_of_isBigO_ae` with the variable weight
`P₀ ∘ τ`, the dominating function `G = κ₀ * ‖|τ'| • ψ₀ ∘ τ‖` and `c = κ / κ₀`.

The scalars `K`, `φ` and `ψ₀` lie in a normed real algebra `𝕜` acting on the real Banach space
`E` of `J` and `h`, as in the half-line theory; Olver's setting is `𝕜 = E = ℂ`.

Only the positive part of `Q` enters the half-line theory; where `P₀ ξ > 0` the kernel bound
itself forces `Q ≥ 0` on `(a, ξ)`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974; reprinted
  A K Peters, 1997. Chapter 6, §10, Theorems 10.1 and 10.2.
-/

public section

open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace TauCeti

/-! ### Reparametrizing an open interval by a half-line -/

/-- A decreasing `C¹` bijection `τ` from `(0, ∞)` onto `I`, with inverse `σ`. -/
private structure VolterraReparam (I : Set ℝ) where
  τ : ℝ → ℝ
  σ : ℝ → ℝ
  τ' : ℝ → ℝ
  mapsTo_τ : MapsTo τ (Ioi 0) I
  mapsTo_σ : MapsTo σ I (Ioi 0)
  τ_σ : ∀ x ∈ I, τ (σ x) = x
  σ_τ : ∀ s ∈ Ioi (0 : ℝ), σ (τ s) = s
  hasDerivAt : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt τ (τ' s) s
  continuousOn_deriv : ContinuousOn τ' (Ioi 0)
  deriv_neg : ∀ s ∈ Ioi (0 : ℝ), τ' s < 0
  contDiffOn_σ : ContDiffOn ℝ 1 σ I

/-- The decreasing involution `s ↦ (1 - s) / (1 + s)` maps `(0, ∞)` into `(-1, 1)`. -/
private theorem one_sub_div_one_add_mem_Ioo (s : ℝ) (hs : 0 < s) :
    (1 - s) / (1 + s) ∈ Ioo (-1 : ℝ) 1 := by
  have : 0 < 1 + s := by linarith
  constructor
  · rw [lt_div_iff₀ this]
    linarith
  · rw [div_lt_one this]
    linarith

/-- The map `s ↦ (1 - s) / (1 + s)` is an involution of `(-1, ∞)`. -/
private theorem one_sub_div_one_add_one_sub_div_one_add (s : ℝ) (hs : 0 < 1 + s) :
    (1 - (1 - s) / (1 + s)) / (1 + (1 - s) / (1 + s)) = s := by
  field_simp
  ring

private theorem hasDerivAt_one_sub_div_one_add (s : ℝ) (hs : 0 < 1 + s) :
    HasDerivAt (fun s ↦ (1 - s) / (1 + s)) (-(2 / (1 + s) ^ 2)) s := by
  convert ((hasDerivAt_id' s).const_sub 1).div ((hasDerivAt_id' s).const_add 1) hs.ne' using 1
  field_simp
  ring

/-- Every nonempty open order-connected `I ⊆ ℝ` has a decreasing `C¹` reparametrization by
`(0, ∞)`. Compose the increasing reparametrization `Φ` of `I` by `(-1, 1)`
(`TauCeti.OpenInterval.exists_partialDiffeomorph_Ioo`) with the decreasing involution
`s ↦ (1 - s) / (1 + s)`, which maps `(0, ∞)` onto `(-1, 1)` and back. -/
private theorem nonempty_volterraReparam {I : Set ℝ} (hI : IsOpen I) (hI' : I.OrdConnected)
    (hne : I.Nonempty) : Nonempty (VolterraReparam I) := by
  obtain ⟨a, b, hab, hIab⟩ := hI'.exists_ereal_eq_of_isOpen hI hne
  obtain ⟨Φ, hsrc, htgt, hmono⟩ := OpenInterval.exists_partialDiffeomorph_Ioo 1 hab
  rw [← hIab] at htgt
  have hΦ : ContDiffOn ℝ 1 Φ (Ioo (-1) 1) := by
    rw [← hsrc]
    exact contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn
  have hΦs : ContDiffOn ℝ 1 Φ.symm I := by
    rw [← htgt]
    exact contMDiffOn_iff_contDiffOn.1 Φ.symm.contMDiffOn
  have hΦI : MapsTo Φ (Ioo (-1) 1) I := fun y hy ↦ htgt ▸ Φ.map_source (hsrc ▸ hy)
  have hΦd (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : HasDerivAt Φ (deriv Φ y) y :=
    ((hΦ.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt
  -- `Φ' > 0`: it is nonnegative as `Φ` increases, and nonzero as `Φ⁻¹ ∘ Φ = id` near `y`
  have hΦpos (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : 0 < deriv Φ y := by
    have hd := ((hΦs.differentiableOn one_ne_zero).differentiableAt
      (hI.mem_nhds (hΦI hy))).hasDerivAt.comp y (hΦd y hy)
    have hid : Φ.symm ∘ Φ =ᶠ[𝓝 y] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using Φ.symm_apply_apply (hsrc ▸ hz)
    have h1 := hd.unique ((hasDerivAt_id y).congr_of_eventuallyEq hid)
    refine lt_of_le_of_ne ?_ fun h ↦ by simp [← h] at h1
    rw [← derivWithin_of_isOpen isOpen_Ioo hy]
    exact hmono.monotoneOn.derivWithin_nonneg
  refine ⟨⟨fun s ↦ Φ ((1 - s) / (1 + s)), fun x ↦ (1 - Φ.symm x) / (1 + Φ.symm x),
    fun s ↦ deriv Φ ((1 - s) / (1 + s)) * -(2 / (1 + s) ^ 2),
    fun s hs ↦ hΦI (one_sub_div_one_add_mem_Ioo s hs), fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun s (hs : 0 < s) ↦ ?_, fun s (hs : 0 < s) ↦ ?_, ?_, fun s (hs : 0 < s) ↦ ?_, ?_⟩⟩
  · have hy : Φ.symm x ∈ Ioo (-1 : ℝ) 1 := hsrc ▸ Φ.map_target (htgt ▸ hx)
    exact div_pos (by linarith [hy.2]) (by linarith [hy.1])
  · have hy : Φ.symm x ∈ Ioo (-1 : ℝ) 1 := hsrc ▸ Φ.map_target (htgt ▸ hx)
    rw [one_sub_div_one_add_one_sub_div_one_add _ (by linarith [hy.1]),
      Φ.apply_symm_apply (htgt ▸ hx)]
  · rw [Φ.symm_apply_apply (hsrc ▸ one_sub_div_one_add_mem_Ioo s hs),
      one_sub_div_one_add_one_sub_div_one_add s (by linarith)]
  · exact (hΦd _ (one_sub_div_one_add_mem_Ioo s hs)).comp s
      (hasDerivAt_one_sub_div_one_add s (by linarith))
  · have hc : ContinuousOn (fun s : ℝ ↦ (1 - s) / (1 + s)) (Ioi 0) := fun s (hs : 0 < s) ↦
      (hasDerivAt_one_sub_div_one_add s (by linarith)).continuousAt.continuousWithinAt
    refine ((hΦ.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).comp hc
      one_sub_div_one_add_mem_Ioo).mul ?_
    refine (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) ?_).neg
    intro s (hs : 0 < s)
    exact pow_ne_zero 2 (show (1 : ℝ) + s ≠ 0 by linarith)
  · exact mul_neg_of_pos_of_neg (hΦpos _ (one_sub_div_one_add_mem_Ioo s hs))
      (neg_neg_of_pos (by positivity))
  · refine ((contDiffOn_const.sub contDiffOn_id).div (contDiffOn_const.add contDiffOn_id)
      fun y (hy : y ∈ Ioo (-1 : ℝ) 1) ↦ ?_).comp hΦs fun x hx ↦ hsrc ▸ Φ.map_target (htgt ▸ hx)
    simp only [id]
    linarith [hy.1]

namespace VolterraReparam

variable {I : Set ℝ}

private theorem continuousOn_τ (T : VolterraReparam I) : ContinuousOn T.τ (Ioi 0) :=
  fun s hs ↦ (T.hasDerivAt s hs).continuousAt.continuousWithinAt

private theorem strictAntiOn_τ (T : VolterraReparam I) : StrictAntiOn T.τ (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) T.continuousOn_τ fun x hx ↦ by
    rw [interior_Ioi] at hx
    rw [(T.hasDerivAt x hx).deriv]
    exact T.deriv_neg x hx

/-- `τ` maps the ray `(s, ∞)` onto the region `(a, τ s) = Iio (τ s) ∩ I`. -/
private theorem image_Ioi (T : VolterraReparam I) {s : ℝ} (hs : 0 < s) :
    T.τ '' Ioi s = Iio (T.τ s) ∩ I := by
  have hI : T.τ '' Ioi 0 = I :=
    T.mapsTo_τ.image_subset.antisymm fun x hx ↦ ⟨T.σ x, T.mapsTo_σ hx, T.τ_σ x hx⟩
  have h := T.strictAntiOn_τ.dual_right.image_Ioi_inter (show s ∈ Ioi (0 : ℝ) from hs)
  rw [inter_eq_left.2 (Ioi_subset_Ioi hs.le), image_comp, image_comp, hI] at h
  apply OrderDual.toDual.injective.image_injective
  rw [h, image_inter OrderDual.toDual.injective]
  congr 1
  ext x
  simp

private theorem mapsTo_Ioi (T : VolterraReparam I) {s : ℝ} (hs : 0 < s) :
    MapsTo T.τ (Ioi s) (Iio (T.τ s) ∩ I) :=
  fun _ ht ↦ T.image_Ioi hs ▸ mem_image_of_mem _ ht

/-- The change of variables `v = τ t` from the region `(a, τ s)` to the ray `(s, ∞)`. -/
private theorem setIntegral_comp (T : VolterraReparam I) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : ℝ} (hs : 0 < s) (g : ℝ → F) :
    ∫ t in Ioi s, |T.τ' t| • g (T.τ t) = ∫ v in Iio (T.τ s) ∩ I, g v := by
  rw [← T.image_Ioi hs, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t (ht : s < t) ↦ (T.hasDerivAt t (hs.trans ht)).hasDerivWithinAt)
    (T.strictAntiOn_τ.injOn.mono (Ioi_subset_Ioi hs.le))]

/-- A coefficient integrable on every region `(a, ξ)` pulls back to a coefficient integrable on
every ray `(s, ∞)`, `s > 0`. -/
private theorem integrableOn_coeff (T : VolterraReparam I) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ψ : ℝ → F} (hψ : ∀ ξ ∈ I, IntegrableOn ψ (Iio ξ ∩ I)) {s : ℝ}
    (hs : 0 < s) : IntegrableOn (fun t ↦ |T.τ' t| • ψ (T.τ t)) (Ioi s) := by
  have h := hψ _ (T.mapsTo_τ hs)
  rw [← T.image_Ioi hs] at h
  exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t (ht : s < t) ↦ (T.hasDerivAt t (hs.trans ht)).hasDerivWithinAt)
    (T.strictAntiOn_τ.injOn.mono (Ioi_subset_Ioi hs.le)) ψ).1 h

private theorem aestronglyMeasurable_coeff (T : VolterraReparam I) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : ℝ → F}
    (hψ : ∀ ξ ∈ I, IntegrableOn ψ (Iio ξ ∩ I)) :
    AEStronglyMeasurable (fun t ↦ |T.τ' t| • ψ (T.τ t)) (volume.restrict (Ioi 0)) :=
  LocallyIntegrableOn.aestronglyMeasurable fun x (hx : 0 < x) ↦
    ⟨Ioi (x / 2), mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self hx)),
      T.integrableOn_coeff hψ (half_pos hx)⟩

/-! #### The pulled-back kernel -/

section Kernel

variable {𝕜 : Type*} [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜] {K K₁ : ℝ → ℝ → 𝕜}

omit [NormedAlgebra ℝ 𝕜] in
private theorem aestronglyMeasurable_kernel (T : VolterraReparam I)
    (hK : ∀ ξ ∈ I, ContinuousOn (K ξ) (Iio ξ ∩ I))
    {s : ℝ} (hs : 0 < s) :
    AEStronglyMeasurable (fun t ↦ K (T.τ s) (T.τ t)) (volume.restrict (Ioi s)) :=
  ((hK _ (T.mapsTo_τ hs)).comp (T.continuousOn_τ.mono (Ioi_subset_Ioi hs.le))
    (T.mapsTo_Ioi hs)).aestronglyMeasurable measurableSet_Ioi

private theorem continuousAt_kernel (T : VolterraReparam I)
    (hKderiv : ∀ ξ ∈ I, ∀ v ∈ Iic ξ ∩ I, HasDerivAt (fun ξ ↦ K ξ v) (K₁ ξ v) ξ)
    {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) : ContinuousAt (fun y ↦ K (T.τ y) (T.τ t)) s :=
  (hKderiv _ (T.mapsTo_τ hs) _ ⟨T.strictAntiOn_τ.antitoneOn hs (hs.trans_le ht) ht,
    T.mapsTo_τ (hs.trans_le ht)⟩).continuousAt.comp (T.hasDerivAt s hs).continuousAt

private theorem tendsto_kernel_diag (T : VolterraReparam I)
    (hKderiv : ∀ ξ ∈ I, ∀ v ∈ Iic ξ ∩ I, HasDerivAt (fun ξ ↦ K ξ v) (K₁ ξ v) ξ)
    (hdiag : ∀ ξ ∈ I, K ξ ξ = 0) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s ↦ K (T.τ s) (T.τ t)) (𝓝[<] t) (𝓝 0) := by
  have h := (T.continuousAt_kernel hKderiv ht le_rfl).tendsto
  rw [hdiag _ (T.mapsTo_τ ht)] at h
  exact h.mono_left nhdsWithin_le_nhds

private theorem continuousOn_kernel_deriv (T : VolterraReparam I)
    (hK₁ : ∀ v ∈ I, ContinuousOn (fun ξ ↦ K₁ ξ v) (Ioi v ∩ I)) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun y ↦ T.τ' y • K₁ (T.τ y) (T.τ t)) (Ioo 0 t) :=
  (T.continuousOn_deriv.mono Ioo_subset_Ioi_self).smul ((hK₁ _ (T.mapsTo_τ ht)).comp
    (T.continuousOn_τ.mono Ioo_subset_Ioi_self)
    fun _ hy ↦ ⟨(T.mapsTo_Ioi hy.1 hy.2).1, T.mapsTo_τ hy.1⟩)

private theorem hasDerivAt_kernel (T : VolterraReparam I)
    (hKderiv : ∀ ξ ∈ I, ∀ v ∈ Iic ξ ∩ I, HasDerivAt (fun ξ ↦ K ξ v) (K₁ ξ v) ξ)
    {t x : ℝ} (hx : x ∈ Ioo 0 t) :
    HasDerivAt (fun y ↦ K (T.τ y) (T.τ t)) (T.τ' x • K₁ (T.τ x) (T.τ t)) x :=
  (hKderiv _ (T.mapsTo_τ hx.1) _ ⟨(T.mapsTo_Ioi hx.1 hx.2).1.le,
    T.mapsTo_τ (hx.1.trans hx.2)⟩).scomp x (T.hasDerivAt x hx.1)

omit [NormedAlgebra ℝ 𝕜] in
/-- The pulled-back kernel bound, with `Q` replaced by its positive part. -/
private theorem norm_kernel_le (T : VolterraReparam I) {P Q : ℝ → ℝ} (hP0 : ∀ ξ ∈ I, 0 ≤ P ξ)
    (hKle : ∀ ξ ∈ I, ∀ v ∈ Iio ξ ∩ I, ‖K ξ v‖ ≤ P ξ * Q v) {s t : ℝ} (hs : 0 < s)
    (ht : t ∈ Ioi s) : ‖K (T.τ s) (T.τ t)‖ ≤ P (T.τ s) * max (Q (T.τ t)) 0 :=
  (hKle _ (T.mapsTo_τ hs) _ (T.mapsTo_Ioi hs ht)).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (hP0 _ (T.mapsTo_τ hs)))

/-- The bound on the derivative `τ' s • K₁ (τ s) (τ t)` of the pulled-back kernel. -/
private theorem norm_kernel_deriv_le (T : VolterraReparam I) {P Q : ℝ → ℝ}
    (hP0 : ∀ ξ ∈ I, 0 ≤ P ξ) (hK₁le : ∀ ξ ∈ I, ∀ v ∈ Iio ξ ∩ I, ‖K₁ ξ v‖ ≤ P ξ * Q v)
    {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioi s) :
    ‖T.τ' s • K₁ (T.τ s) (T.τ t)‖ ≤ |T.τ' s| * P (T.τ s) * max (Q (T.τ t)) 0 := by
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (T.norm_kernel_le hP0 hK₁le hs ht) (abs_nonneg _)

end Kernel

end VolterraReparam

variable {𝕜 E : Type*} [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [IsScalarTower ℝ 𝕜 E]

/-- The positive part of a weight `Q` satisfying `Q * ‖J‖ ≤ κ` satisfies the same bound with
`max κ 0`. -/
private theorem max_mul_le_max {q j κ : ℝ} (h : q * j ≤ κ) :
    max q 0 * j ≤ max κ 0 := by
  rcases le_total q 0 with hq | hq
  · rw [max_eq_right hq, zero_mul]
    exact le_max_right _ _
  · rw [max_eq_left hq]
    exact h.trans (le_max_left _ _)

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- The pulled-back forcing term `max (Q ∘ τ) 0 * ‖(|τ'| • φ ∘ τ) • J ∘ τ‖` is integrable on every
ray. -/
private theorem integrableOn_pullback_forcing {I : Set ℝ} (T : VolterraReparam I) {J : ℝ → E}
    {φ : ℝ → 𝕜} {Q : ℝ → ℝ} {κ : ℝ} (hJ : ContinuousOn J I) (hQ : ContinuousOn Q I)
    (hφ : ∀ ξ ∈ I, IntegrableOn φ (Iio ξ ∩ I)) (hκ : ∀ v ∈ I, Q v * ‖J v‖ ≤ κ) {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn (fun t ↦ max (Q (T.τ t)) 0 * ‖(|T.τ' t| • φ (T.τ t)) • J (T.τ t)‖) (Ioi s) := by
  have hsub : Ioi s ⊆ Ioi 0 := Ioi_subset_Ioi hs.le
  refine Integrable.mono' ((T.integrableOn_coeff hφ hs).norm.const_mul (max κ 0))
    (((((hQ.comp T.continuousOn_τ T.mapsTo_τ).sup continuousOn_const).aestronglyMeasurable
      measurableSet_Ioi).mul ((T.aestronglyMeasurable_coeff hφ).smul
        ((hJ.comp T.continuousOn_τ T.mapsTo_τ).aestronglyMeasurable
          measurableSet_Ioi)).norm).mono_set hsub) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _))]
  calc max (Q (T.τ t)) 0 * ‖(|T.τ' t| • φ (T.τ t)) • J (T.τ t)‖
      ≤ ‖|T.τ' t| • φ (T.τ t)‖ * (max (Q (T.τ t)) 0 * ‖J (T.τ t)‖) := by
        grw [norm_smul_le]
        exact (mul_left_comm _ _ _).le
    _ ≤ max κ 0 * ‖|T.τ' t| • φ (T.τ t)‖ := by
        rw [mul_comm (max κ 0)]
        exact mul_le_mul_of_nonneg_left (max_mul_le_max (hκ _ (T.mapsTo_τ (hsub ht))))
          (norm_nonneg _)

/-- The pulled-back coefficient term `P₀ ∘ τ * max (Q ∘ τ) 0 * ‖|τ'| • ψ ∘ τ‖` is integrable on
every ray. -/
private theorem integrableOn_pullback_coeff {I : Set ℝ} (T : VolterraReparam I) {ψ : ℝ → 𝕜}
    {P₀ Q : ℝ → ℝ} {κ₀ : ℝ} (hP₀ : ContinuousOn P₀ I) (hQ : ContinuousOn Q I)
    (hP₀0 : ∀ ξ ∈ I, 0 ≤ P₀ ξ) (hψ : ∀ ξ ∈ I, IntegrableOn ψ (Iio ξ ∩ I))
    (hκ₀ : ∀ v ∈ I, P₀ v * Q v ≤ κ₀) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ P₀ (T.τ t) * max (Q (T.τ t)) 0 * ‖|T.τ' t| • ψ (T.τ t)‖) (Ioi s) := by
  have hsub : Ioi s ⊆ Ioi 0 := Ioi_subset_Ioi hs.le
  refine Integrable.mono' ((T.integrableOn_coeff hψ hs).norm.const_mul (max κ₀ 0))
    (((hP₀.comp T.continuousOn_τ T.mapsTo_τ).mul ((hQ.comp T.continuousOn_τ
      T.mapsTo_τ).sup continuousOn_const)).aestronglyMeasurable measurableSet_Ioi
      |>.mul (T.aestronglyMeasurable_coeff hψ).norm |>.mono_set hsub) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hP := hP₀0 _ (T.mapsTo_τ (hsub ht))
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hP (le_max_right _ _)) (norm_nonneg _))]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [mul_comm]
  exact max_mul_le_max (by rw [mul_comm]; exact hκ₀ _ (T.mapsTo_τ (hsub ht)))

/-- The pulled-back coefficient `max (Q ∘ τ) 0 * ‖|τ'| • ψ ∘ τ‖` is locally integrable on
`(0, ∞)`. -/
private theorem locallyIntegrableOn_pullback_coeff {I : Set ℝ} (T : VolterraReparam I)
    {ψ : ℝ → 𝕜} {Q : ℝ → ℝ} (hQ : ContinuousOn Q I) (hψ : ∀ ξ ∈ I, IntegrableOn ψ (Iio ξ ∩ I)) :
    LocallyIntegrableOn (fun t ↦ max (Q (T.τ t)) 0 * ‖|T.τ' t| • ψ (T.τ t)‖) (Ioi 0) :=
  LocallyIntegrableOn.continuousOn_mul (fun x (hx : 0 < x) ↦
    ⟨Ioi (x / 2), mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self hx)),
      (T.integrableOn_coeff hψ (half_pos hx)).norm⟩)
    ((hQ.comp T.continuousOn_τ T.mapsTo_τ).sup continuousOn_const) isOpen_Ioi.isLocallyClosed

omit [IsBoundedSMul 𝕜 E] in
/-- The integral of the pulled-back forcing term over the ray `(s, ∞)` is the integral of
`max Q 0 * ‖φ • J‖` over `(a, τ s)`. -/
private theorem setIntegral_pullback_forcing {I : Set ℝ} (T : VolterraReparam I) {J : ℝ → E}
    {φ : ℝ → 𝕜} {Q : ℝ → ℝ} {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi s, max (Q (T.τ t)) 0 * ‖(|T.τ' t| • φ (T.τ t)) • J (T.τ t)‖ =
      ∫ v in Iio (T.τ s) ∩ I, max (Q v) 0 * ‖φ v • J v‖ := by
  rw [← T.setIntegral_comp hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [smul_assoc, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_abs]
  ring

/-- The integral of the pulled-back coefficient term over the ray `(s, ∞)` is the integral of
`P₀ * max Q 0 * ‖ψ‖` over `(a, τ s)`. -/
private theorem setIntegral_pullback_coeff {I : Set ℝ} (T : VolterraReparam I) {ψ : ℝ → 𝕜}
    {P₀ Q : ℝ → ℝ} {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi s, P₀ (T.τ t) * max (Q (T.τ t)) 0 * ‖|T.τ' t| • ψ (T.τ t)‖ =
      ∫ v in Iio (T.τ s) ∩ I, P₀ v * max (Q v) 0 * ‖ψ v‖ := by
  rw [← T.setIntegral_comp hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_abs]
  ring

/-- Pulled back along a reparametrization `τ`, the weighted Volterra equation on `I` becomes a
Volterra equation on the half-line `(0, ∞)`, which `exists_volterra_solution` solves. -/
private theorem exists_pullback_solution {I : Set ℝ} (T : VolterraReparam I)
    {K K₁ : ℝ → ℝ → 𝕜} {J : ℝ → E} {φ ψ : ℝ → 𝕜} {P₀ P₁ Q : ℝ → ℝ} {κ κ₀ : ℝ}
    (hK : ∀ ξ ∈ I, ContinuousOn (K ξ) (Iio ξ ∩ I))
    (hK₁ : ∀ v ∈ I, ContinuousOn (fun ξ ↦ K₁ ξ v) (Ioi v ∩ I))
    (hKderiv : ∀ ξ ∈ I, ∀ v ∈ Iic ξ ∩ I, HasDerivAt (fun ξ ↦ K ξ v) (K₁ ξ v) ξ)
    (hdiag : ∀ ξ ∈ I, K ξ ξ = 0) (hJ : ContinuousOn J I)
    (hP₀ : ContinuousOn P₀ I) (hP₁ : ContinuousOn P₁ I) (hQ : ContinuousOn Q I)
    (hP₀0 : ∀ ξ ∈ I, 0 ≤ P₀ ξ) (hP₁0 : ∀ ξ ∈ I, 0 ≤ P₁ ξ)
    (hKle : ∀ ξ ∈ I, ∀ v ∈ Iio ξ ∩ I, ‖K ξ v‖ ≤ P₀ ξ * Q v)
    (hK₁le : ∀ ξ ∈ I, ∀ v ∈ Iio ξ ∩ I, ‖K₁ ξ v‖ ≤ P₁ ξ * Q v)
    (hφ : ∀ ξ ∈ I, IntegrableOn φ (Iio ξ ∩ I)) (hψ : ∀ ξ ∈ I, IntegrableOn ψ (Iio ξ ∩ I))
    (hκ : ∀ v ∈ I, Q v * ‖J v‖ ≤ κ) (hκ₀ : ∀ v ∈ I, P₀ v * Q v ≤ κ₀) :
    ∃ g : ℝ → E, ContDiffOn ℝ 1 g (Ioi 0) ∧
      (∀ s ∈ Ioi (0 : ℝ), g s = ∫ t in Ioi s, K (T.τ s) (T.τ t) •
        ((|T.τ' t| • φ (T.τ t)) • J (T.τ t) + (|T.τ' t| • ψ (T.τ t)) • g t)) ∧
      (∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (∫ t in Ioi s, (T.τ' s • K₁ (T.τ s) (T.τ t)) •
        ((|T.τ' t| • φ (T.τ t)) • J (T.τ t) + (|T.τ' t| • ψ (T.τ t)) • g t)) s) ∧
      ∀ s ∈ Ioi (0 : ℝ),
        ‖g s‖ ≤ P₀ (T.τ s) * (∫ v in Iio (T.τ s) ∩ I, max (Q v) 0 * ‖φ v • J v‖) *
            Real.exp (∫ v in Iio (T.τ s) ∩ I, P₀ v * max (Q v) 0 * ‖ψ v‖) ∧
          ‖deriv g s‖ ≤ |T.τ' s| * P₁ (T.τ s) *
            (∫ v in Iio (T.τ s) ∩ I, max (Q v) 0 * ‖φ v • J v‖) *
            Real.exp (∫ v in Iio (T.τ s) ∩ I, P₀ v * max (Q v) 0 * ‖ψ v‖) := by
  have hQm : AEStronglyMeasurable (fun t ↦ max (Q (T.τ t)) 0) (volume.restrict (Ioi 0)) :=
    ((hQ.comp T.continuousOn_τ T.mapsTo_τ).sup continuousOn_const).aestronglyMeasurable
      measurableSet_Ioi
  have hψm := T.aestronglyMeasurable_coeff hψ
  have hJm : AEStronglyMeasurable (fun t ↦ (|T.τ' t| • φ (T.τ t)) • J (T.τ t))
      (volume.restrict (Ioi 0)) := (T.aestronglyMeasurable_coeff hφ).smul
    ((hJ.comp T.continuousOn_τ T.mapsTo_τ).aestronglyMeasurable measurableSet_Ioi)
  have hcoeff := locallyIntegrableOn_pullback_coeff T hQ hψ
  have hbdd : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ioi 0) →
      ∀ c y, 0 < c → ∃ M, ∀ z ∈ Icc c y, ‖g z‖ ≤ M := fun hg c y hc ↦
    isCompact_Icc.exists_bound_of_continuousOn (hg.mono fun _ hz ↦ hc.trans_le hz.1)
  have hP₀b := hbdd (hP₀.comp T.continuousOn_τ T.mapsTo_τ)
  have hP₁b := hbdd (T.continuousOn_deriv.abs.mul (hP₁.comp T.continuousOn_τ T.mapsTo_τ))
  have hKle' := fun s (hs : 0 < s) ↦ ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioi
    fun _ ↦ T.norm_kernel_le hP₀0 hKle hs
  have hK₁le' := fun s (hs : 0 < s) ↦ ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioi
    fun _ ↦ T.norm_kernel_deriv_le hP₁0 hK₁le hs
  have hKm := fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ T.aestronglyMeasurable_kernel hK hs
  have hKc := fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ ae_restrict_of_forall_mem (μ := volume)
    measurableSet_Ioi fun t (ht : t ∈ Ioi s) ↦ T.continuousAt_kernel hKderiv hs ht.le
  have hdiag' : ∀ᵐ t ∂volume.restrict (Ioi 0),
      Tendsto (fun s ↦ K (T.τ s) (T.τ t)) (𝓝[<] t) (𝓝 0) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ T.tendsto_kernel_diag hKderiv hdiag ht
  have hK₁c : ∀ᵐ t ∂volume.restrict (Ioi 0),
      ContinuousOn (fun y ↦ T.τ' y • K₁ (T.τ y) (T.τ t)) (Ioo 0 t) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ T.continuousOn_kernel_deriv hK₁ ht
  have hKd : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ x ∈ Ioo 0 t,
      HasDerivAt (fun y ↦ K (T.τ y) (T.τ t)) (T.τ' x • K₁ (T.τ x) (T.τ t)) x :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t _ x hx ↦ T.hasDerivAt_kernel hKderiv hx
  have hΦ := fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ integrableOn_pullback_forcing T hJ hQ hφ hκ hs
  have hΨ := fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ integrableOn_pullback_coeff T hP₀ hQ hP₀0 hψ hκ₀ hs
  -- the half-line theory
  obtain ⟨g, hgc, hg_eq, hg_le⟩ := exists_volterra_solution (E := E) hKm hKc hJm hψm hP₀b hQm
    hKle' hΦ hΨ
  have hgO : g =O[atTop] fun s ↦ P₀ (T.τ s) :=
    isBigO_of_norm_le_volterra_bound ((eventually_gt_atTop 0).mono hg_le)
  refine ⟨g, contDiffOn_volterra_solution hKm hJm hψm hQm hcoeff
    (fun x hx ↦ ⟨_, hKle' x hx⟩) hΦ hΨ hdiag' hK₁c hKd hP₁b hK₁le' hgc hg_eq hgO, hg_eq,
    fun s hs ↦ hasDerivAt_volterra_solution hKm hJm hψm hQm hcoeff
      (fun x hx ↦ ⟨_, hKle' x hx⟩) hΦ hΨ hdiag' hK₁c hKd hP₁b hK₁le' hgc hg_eq hgO hs,
    fun s hs ↦ ⟨?_, ?_⟩⟩
  · rw [← setIntegral_pullback_forcing T hs, ← setIntegral_pullback_coeff T hs]
    exact hg_le s hs
  · rw [← setIntegral_pullback_forcing T hs, ← setIntegral_pullback_coeff T hs]
    exact norm_deriv_volterra_solution_le hKm hJm hψm hQm hcoeff hKle' hΦ hΨ hdiag' hK₁c hKd
      hP₁b hK₁le' hgc hg_eq hgO hs

omit [IsBoundedSMul 𝕜 E] in
/-- A solution `g` of the pulled-back equation on `(0, ∞)` gives the solution `g ∘ σ` of the
weighted equation on `I`. Since `g' (s) = τ' (s) • (g ∘ σ)' (τ s)`, a bound
`‖g' (σ ξ)‖ ≤ |τ' (σ ξ)| * B` gives `‖(g ∘ σ)' ξ‖ ≤ B`. -/
private theorem transfer_solution {I : Set ℝ} (T : VolterraReparam I)
    (hI : IsOpen I) {K : ℝ → ℝ → 𝕜} {J : ℝ → E} {φ ψ : ℝ → 𝕜} {g : ℝ → E}
    (hg : ContDiffOn ℝ 1 g (Ioi 0))
    (hg_eq : ∀ s ∈ Ioi (0 : ℝ), g s = ∫ t in Ioi s, K (T.τ s) (T.τ t) •
        ((|T.τ' t| • φ (T.τ t)) • J (T.τ t) + (|T.τ' t| • ψ (T.τ t)) • g t)) :
    ContDiffOn ℝ 1 (g ∘ T.σ) I ∧
      (∀ ξ ∈ I, (g ∘ T.σ) ξ = ∫ v in Iio ξ ∩ I, K ξ v • (φ v • J v + ψ v • (g ∘ T.σ) v)) ∧
      ∀ ξ ∈ I, ∀ B : ℝ, ‖deriv g (T.σ ξ)‖ ≤ |T.τ' (T.σ ξ)| * B → ‖deriv (g ∘ T.σ) ξ‖ ≤ B := by
  have hc : ContDiffOn ℝ 1 (g ∘ T.σ) I := hg.comp T.contDiffOn_σ T.mapsTo_σ
  refine ⟨hc, fun ξ hξ ↦ ?_, fun ξ hξ B hB ↦ ?_⟩
  · have hs : 0 < T.σ ξ := T.mapsTo_σ hξ
    have hτ := T.τ_σ ξ hξ
    rw [Function.comp_apply, hg_eq _ hs, hτ, ← hτ, ← T.setIntegral_comp hs, hτ]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : T.σ ξ < t) ↦ ?_
    simp only [Function.comp_apply, T.σ_τ t (hs.trans ht), smul_assoc, ← smul_add,
      smul_comm (K ξ (T.τ t)) |T.τ' t|]
  · have hs : 0 < T.σ ξ := T.mapsTo_σ hξ
    have hd : HasDerivAt (g ∘ T.σ) (deriv (g ∘ T.σ) ξ) (T.τ (T.σ ξ)) := by
      rw [T.τ_σ ξ hξ]
      exact ((hc.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hξ)).hasDerivAt
    have heq : (g ∘ T.σ) ∘ T.τ =ᶠ[𝓝 (T.σ ξ)] g := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      simp [T.σ_τ t ht]
    -- `g' (σ ξ) = τ' (σ ξ) • (g ∘ σ)' ξ`
    rw [((hd.scomp _ (T.hasDerivAt _ hs)).congr_of_eventuallyEq heq.symm).deriv, norm_smul,
      Real.norm_eq_abs] at hB
    exact le_of_mul_le_mul_left hB (abs_pos.2 (T.deriv_neg _ hs).ne)

omit [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- The final estimate: a bound by `X * Φ * exp Ψ` with the pulled-back tails becomes Olver's bound
`X * κ * ∫ ‖φ‖ * exp (κ₀ * ∫ ‖ψ‖)`. The hypothesis `Q ≥ 0` on `R` is only needed when `X > 0`
(hypothesis `hQ0`, supplied by the kernel bound in the applications). -/
private theorem norm_le_weightedVolterra_bound {R : Set ℝ} {I : Set ℝ} (hRm : MeasurableSet R)
    (hRI : R ⊆ I) {J : ℝ → E} {φ ψ : ℝ → 𝕜} {P₀ Q : ℝ → ℝ} {κ κ₀ X y : ℝ}
    (hP₀0 : ∀ ξ ∈ I, 0 ≤ P₀ ξ) (hX : 0 ≤ X) (hQ0 : 0 < X → ∀ v ∈ R, 0 ≤ Q v)
    (hφ : IntegrableOn φ R) (hψ : IntegrableOn ψ R)
    (hκ : ∀ v ∈ I, Q v * ‖J v‖ ≤ κ) (hκ₀ : ∀ v ∈ I, P₀ v * Q v ≤ κ₀)
    (hy : y ≤ X * (∫ v in R, max (Q v) 0 * ‖φ v • J v‖) *
      Real.exp (∫ v in R, P₀ v * max (Q v) 0 * ‖ψ v‖)) :
    y ≤ X * κ * (∫ v in R, ‖φ v‖) * Real.exp (κ₀ * ∫ v in R, ‖ψ v‖) := by
  rcases hX.eq_or_lt with rfl | hX
  · simpa using hy
  have hQ := hQ0 hX
  have hΦ : ∫ v in R, max (Q v) 0 * ‖φ v • J v‖ ≤ κ * ∫ v in R, ‖φ v‖ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun v ↦ by positivity) (hφ.norm.const_mul κ) ?_
    filter_upwards [ae_restrict_mem hRm] with v hv
    rw [max_eq_left (hQ v hv)]
    calc Q v * ‖φ v • J v‖ ≤ ‖φ v‖ * (Q v * ‖J v‖) := by
          grw [norm_smul_le]
          · exact (mul_left_comm _ _ _).le
          · exact hQ v hv
      _ ≤ κ * ‖φ v‖ := by
          rw [mul_comm κ]
          exact mul_le_mul_of_nonneg_left (hκ v (hRI hv)) (norm_nonneg _)
  have hΨ : ∫ v in R, P₀ v * max (Q v) 0 * ‖ψ v‖ ≤ κ₀ * ∫ v in R, ‖ψ v‖ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hψ.norm.const_mul κ₀) ?_
    · filter_upwards [ae_restrict_mem hRm] with v hv
      have := hP₀0 v (hRI hv)
      positivity
    · filter_upwards [ae_restrict_mem hRm] with v hv
      rw [max_eq_left (hQ v hv)]
      exact mul_le_mul_of_nonneg_right (hκ₀ v (hRI hv)) (norm_nonneg _)
  have hΦ0 : 0 ≤ ∫ v in R, max (Q v) 0 * ‖φ v • J v‖ :=
    integral_nonneg fun v ↦ by positivity
  calc y ≤ _ := hy
    _ ≤ X * (κ * ∫ v in R, ‖φ v‖) * Real.exp (κ₀ * ∫ v in R, ‖ψ v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hΦ hX.le) (Real.exp_le_exp.2 hΨ) (Real.exp_pos _).le
        (mul_nonneg hX.le (hΦ0.trans hΦ))
    _ = _ := by ring

omit [NormedAlgebra ℝ 𝕜] in
/-- A kernel bound `‖k v‖ ≤ X * Q v` with `X > 0` forces `Q v ≥ 0`. -/
private theorem nonneg_of_norm_le_mul {k : ℝ → 𝕜} {Q : ℝ → ℝ} {X : ℝ} {R : Set ℝ}
    (hk : ∀ v ∈ R, ‖k v‖ ≤ X * Q v) (hX : 0 < X) : ∀ v ∈ R, 0 ≤ Q v :=
  fun v hv ↦ (mul_nonneg_iff_of_pos_left hX).1 ((norm_nonneg _).trans (hk v hv))

/-! ### Olver's theorems -/

/-- **Olver's weighted Volterra theorem** (Olver, Chapter 6, Theorem 10.1, with `ψ₁ = 0`). Let
`I` be an open interval. Suppose that the kernel `K` vanishes on the diagonal, that
`ξ ↦ K ξ v` has the derivative `K₁ ξ v`, and that for `v < ξ` in `I`
`‖K ξ v‖ ≤ P₀ ξ * Q v` and `‖K₁ ξ v‖ ≤ P₁ ξ * Q v`, with continuous weights `P₀, P₁ ≥ 0` and `Q`.
Let `J` be continuous with `Q * ‖J‖ ≤ κ` and `P₀ * Q ≤ κ₀` on `I`, and let `φ` and `ψ₀` be
integrable on every `(a, ξ) = Iio ξ ∩ I`; they may be unbounded near the ends of these intervals.
Then the equation `h ξ = ∫ v in (a, ξ), K ξ v • (φ v • J v + ψ₀ v • h v)` has a solution `h`,
continuously differentiable on `I`, with
`‖h ξ‖ ≤ P₀ ξ * κ * Φ ξ * exp (κ₀ * Ψ₀ ξ)` and `‖h' ξ‖ ≤ P₁ ξ * κ * Φ ξ * exp (κ₀ * Ψ₀ ξ)`, where
`Φ ξ = ∫ v in (a, ξ), ‖φ v‖` and `Ψ₀ ξ = ∫ v in (a, ξ), ‖ψ₀ v‖`. The scalars `K`, `φ`, `ψ₀` lie in a
normed real algebra `𝕜` acting on the real Banach space `E` of `J` and `h`; Olver's setting is
`𝕜 = E = ℂ`. -/
theorem exists_weightedVolterra_solution {I : Set ℝ} (hI : IsOpen I) (hI' : I.OrdConnected)
    {K K₁ : ℝ → ℝ → 𝕜} {J : ℝ → E} {φ ψ₀ : ℝ → 𝕜} {P₀ P₁ Q : ℝ → ℝ} {κ κ₀ : ℝ}
    (hK : ∀ ξ ∈ I, ContinuousOn (K ξ) (Iio ξ ∩ I))
    (hK₁ : ∀ v ∈ I, ContinuousOn (fun ξ ↦ K₁ ξ v) (Ioi v ∩ I))
    (hKderiv : ∀ ξ ∈ I, ∀ v ∈ Iic ξ ∩ I, HasDerivAt (fun ξ ↦ K ξ v) (K₁ ξ v) ξ)
    (hdiag : ∀ ξ ∈ I, K ξ ξ = 0) (hJ : ContinuousOn J I)
    (hP₀ : ContinuousOn P₀ I) (hP₁ : ContinuousOn P₁ I) (hQ : ContinuousOn Q I)
    (hP₀0 : ∀ ξ ∈ I, 0 ≤ P₀ ξ) (hP₁0 : ∀ ξ ∈ I, 0 ≤ P₁ ξ)
    (hKle : ∀ ξ ∈ I, ∀ v ∈ Iio ξ ∩ I, ‖K ξ v‖ ≤ P₀ ξ * Q v)
    (hK₁le : ∀ ξ ∈ I, ∀ v ∈ Iio ξ ∩ I, ‖K₁ ξ v‖ ≤ P₁ ξ * Q v)
    (hφ : ∀ ξ ∈ I, IntegrableOn φ (Iio ξ ∩ I)) (hψ₀ : ∀ ξ ∈ I, IntegrableOn ψ₀ (Iio ξ ∩ I))
    (hκ : ∀ v ∈ I, Q v * ‖J v‖ ≤ κ) (hκ₀ : ∀ v ∈ I, P₀ v * Q v ≤ κ₀) :
    ∃ h : ℝ → E, ContDiffOn ℝ 1 h I ∧
      (∀ ξ ∈ I, h ξ = ∫ v in Iio ξ ∩ I, K ξ v • (φ v • J v + ψ₀ v • h v)) ∧
      ∀ ξ ∈ I,
        ‖h ξ‖ ≤ P₀ ξ * κ * (∫ v in Iio ξ ∩ I, ‖φ v‖) *
            Real.exp (κ₀ * ∫ v in Iio ξ ∩ I, ‖ψ₀ v‖) ∧
          ‖deriv h ξ‖ ≤ P₁ ξ * κ * (∫ v in Iio ξ ∩ I, ‖φ v‖) *
            Real.exp (κ₀ * ∫ v in Iio ξ ∩ I, ‖ψ₀ v‖) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, contDiffOn_empty, by simp, by simp⟩
  obtain ⟨T⟩ := nonempty_volterraReparam hI hI' hne
  obtain ⟨g, hg, hg_eq, -, hg_le⟩ := exists_pullback_solution T hK hK₁ hKderiv hdiag hJ hP₀ hP₁
    hQ hP₀0 hP₁0 hKle hK₁le hφ hψ₀ hκ hκ₀
  obtain ⟨hc, heq, hderiv⟩ := transfer_solution T hI hg hg_eq
  refine ⟨g ∘ T.σ, hc, heq, fun ξ hξ ↦ ?_⟩
  have hs : 0 < T.σ ξ := T.mapsTo_σ hξ
  have hτ := T.τ_σ ξ hξ
  obtain ⟨h1, h2⟩ := hg_le _ hs
  rw [hτ] at h1 h2
  have hRm : MeasurableSet (Iio ξ ∩ I) := measurableSet_Iio.inter hI.measurableSet
  refine ⟨norm_le_weightedVolterra_bound hRm inter_subset_right hP₀0 (hP₀0 ξ hξ)
    (nonneg_of_norm_le_mul (hKle ξ hξ)) (hφ ξ hξ) (hψ₀ ξ hξ) hκ hκ₀ h1,
    norm_le_weightedVolterra_bound hRm inter_subset_right hP₀0 (hP₁0 ξ hξ)
    (nonneg_of_norm_le_mul (hK₁le ξ hξ)) (hφ ξ hξ) (hψ₀ ξ hξ) hκ hκ₀
    (hderiv ξ hξ _ (h2.trans_eq (by ring)))⟩

/-- The weight `κ₀ * ‖|τ'| • ψ ∘ τ‖` of the pulled-back equation integrates over the ray `(s, ∞)`
to `κ₀` times the integral of `‖ψ‖` over `(a, τ s)`. -/
private theorem setIntegral_pullback_norm {I : Set ℝ} (T : VolterraReparam I) {ψ : ℝ → 𝕜} {s : ℝ}
    (hs : 0 < s) (κ₀ : ℝ) :
    ∫ t in Ioi s, κ₀ * ‖|T.τ' t| • ψ (T.τ t)‖ = κ₀ * ∫ v in Iio (T.τ s) ∩ I, ‖ψ v‖ := by
  rw [integral_const_mul, ← T.setIntegral_comp hs]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_abs, smul_eq_mul]

omit [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- If `q ≥ 0` and `q * ‖j‖ ≤ κ`, the forcing weight `q * ‖w • j‖` is at most
`(κ / κ₀) * (κ₀ * ‖w‖)`. -/
private theorem mul_norm_smul_le_div_mul {q κ κ₀ : ℝ} {w : 𝕜} {j : E} (hq : 0 ≤ q)
    (hκ₀ : κ₀ ≠ 0) (hj : q * ‖j‖ ≤ κ) : q * ‖w • j‖ ≤ κ / κ₀ * (κ₀ * ‖w‖) := by
  rw [← mul_assoc, div_mul_cancel₀ _ hκ₀]
  calc q * ‖w • j‖ ≤ ‖w‖ * (q * ‖j‖) := by
        grw [norm_smul_le]
        exact (mul_left_comm _ _ _).le
    _ ≤ κ * ‖w‖ := by
        rw [mul_comm κ]
        exact mul_le_mul_of_nonneg_left hj (norm_nonneg _)

/-- A solution of the pulled-back equation satisfying the bound of `exists_pullback_solution` is
`O(P₀ ∘ τ)` almost everywhere on every ray `(s, ∞)`, `s > 0`. -/
private theorem isBigO_pullback_solution {I : Set ℝ} (T : VolterraReparam I) {J : ℝ → E}
    {φ ψ : ℝ → 𝕜} {P₀ Q : ℝ → ℝ} {κ κ₀ : ℝ} (hJ : ContinuousOn J I) (hP₀ : ContinuousOn P₀ I)
    (hQ : ContinuousOn Q I) (hP₀0 : ∀ ξ ∈ I, 0 ≤ P₀ ξ) (hφ : ∀ ξ ∈ I, IntegrableOn φ (Iio ξ ∩ I))
    (hψ : ∀ ξ ∈ I, IntegrableOn ψ (Iio ξ ∩ I)) (hκ : ∀ v ∈ I, Q v * ‖J v‖ ≤ κ)
    (hκ₀ : ∀ v ∈ I, P₀ v * Q v ≤ κ₀) {g : ℝ → E}
    (hg_le : ∀ s ∈ Ioi (0 : ℝ),
      ‖g s‖ ≤ P₀ (T.τ s) * (∫ v in Iio (T.τ s) ∩ I, max (Q v) 0 * ‖φ v • J v‖) *
        Real.exp (∫ v in Iio (T.τ s) ∩ I, P₀ v * max (Q v) 0 * ‖ψ v‖))
    {s : ℝ} (hs : 0 < s) : g =O[ae (volume.restrict (Ioi s))] fun t ↦ P₀ (T.τ t) :=
  (isBigO_principal_Ici_of_norm_le_volterra_bound (P := fun t ↦ P₀ (T.τ t))
    (Q := fun t ↦ max (Q (T.τ t)) 0) (J := fun t ↦ (|T.τ' t| • φ (T.τ t)) • J (T.τ t))
    (ψ := fun t ↦ |T.τ' t| • ψ (T.τ t)) (integrableOn_pullback_forcing T hJ hQ hφ hκ hs)
    (integrableOn_pullback_coeff T hP₀ hQ hP₀0 hψ hκ₀ hs) fun y (hy : s ≤ y) ↦ by
      have hy0 : 0 < y := hs.trans_le hy
      rw [setIntegral_pullback_forcing T hy0, setIntegral_pullback_coeff T hy0]
      exact hg_le y hy0).mono
    (le_principal_iff.2 ((ae_restrict_mem measurableSet_Ioi).mono fun _ hv ↦ le_of_lt hv))

/-- `exists_weightedVolterra_solution_of_eq` for `κ₀ > 0`. The pulled-back solution `g` is
`O(P₀ ∘ τ)` on every ray by the bound of `exists_pullback_solution`, so Olver's sharpened
half-line bounds `norm_volterra_solution_le_mul_exp_sub_one_of_isBigO_ae` and
`norm_deriv_volterra_solution_le_mul_exp_sub_one_of_isBigO_ae` apply with weight
`G = κ₀ * ‖|τ'| • ψ₀ ∘ τ‖` and `c = κ / κ₀`. -/
private theorem exists_weightedVolterra_solution_of_eq_of_pos {I : Set ℝ} (hI : IsOpen I)
    (hI' : I.OrdConnected) {K K₁ : ℝ → ℝ → 𝕜} {J : ℝ → E} {ψ₀ : ℝ → 𝕜} {P₀ P₁ Q : ℝ → ℝ}
    {κ κ₀ : ℝ} (hK : ∀ ξ ∈ I, ContinuousOn (K ξ) (Iio ξ ∩ I))
    (hK₁ : ∀ v ∈ I, ContinuousOn (fun ξ ↦ K₁ ξ v) (Ioi v ∩ I))
    (hKderiv : ∀ ξ ∈ I, ∀ v ∈ Iic ξ ∩ I, HasDerivAt (fun ξ ↦ K ξ v) (K₁ ξ v) ξ)
    (hdiag : ∀ ξ ∈ I, K ξ ξ = 0) (hJ : ContinuousOn J I)
    (hP₀ : ContinuousOn P₀ I) (hP₁ : ContinuousOn P₁ I) (hQ : ContinuousOn Q I)
    (hP₀pos : ∀ ξ ∈ I, 0 < P₀ ξ) (hP₁0 : ∀ ξ ∈ I, 0 ≤ P₁ ξ)
    (hKle : ∀ ξ ∈ I, ∀ v ∈ Iio ξ ∩ I, ‖K ξ v‖ ≤ P₀ ξ * Q v)
    (hK₁le : ∀ ξ ∈ I, ∀ v ∈ Iio ξ ∩ I, ‖K₁ ξ v‖ ≤ P₁ ξ * Q v)
    (hψ₀ : ∀ ξ ∈ I, IntegrableOn ψ₀ (Iio ξ ∩ I))
    (hκ : ∀ v ∈ I, Q v * ‖J v‖ ≤ κ) (hκ₀pos : 0 < κ₀) (hκ₀ : ∀ v ∈ I, P₀ v * Q v ≤ κ₀) :
    ∃ h : ℝ → E, ContDiffOn ℝ 1 h I ∧
      (∀ ξ ∈ I, h ξ = ∫ v in Iio ξ ∩ I, K ξ v • ψ₀ v • (J v + h v)) ∧
      ∀ ξ ∈ I,
        ‖h ξ‖ ≤ P₀ ξ * (κ / κ₀) * (Real.exp (κ₀ * ∫ v in Iio ξ ∩ I, ‖ψ₀ v‖) - 1) ∧
          ‖deriv h ξ‖ ≤ P₁ ξ * (κ / κ₀) * (Real.exp (κ₀ * ∫ v in Iio ξ ∩ I, ‖ψ₀ v‖) - 1) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, contDiffOn_empty, by simp, by simp⟩
  have hP₀0 : ∀ ξ ∈ I, 0 ≤ P₀ ξ := fun ξ hξ ↦ (hP₀pos ξ hξ).le
  obtain ⟨T⟩ := nonempty_volterraReparam hI hI' hne
  have hτI : ∀ t ∈ Ioi (0 : ℝ), T.τ t ∈ I := fun t ht ↦ T.mapsTo_τ ht
  -- `Q ≥ 0` on `I`, since every `τ t` lies below `τ (t / 2)`
  have hQ0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ Q (T.τ t) := fun t (ht : 0 < t) ↦
    nonneg_of_norm_le_mul (hKle _ (hτI _ (half_pos ht))) (hP₀pos _ (hτI _ (half_pos ht))) _
      (T.mapsTo_Ioi (half_pos ht) (half_lt_self ht))
  obtain ⟨g, hg, hg_eq, hg_d, hg_le⟩ := exists_pullback_solution T hK hK₁ hKderiv hdiag hJ hP₀ hP₁
    hQ hP₀0 hP₁0 hKle hK₁le hψ₀ hψ₀ hκ hκ₀
  obtain ⟨hc, heq, hderiv⟩ := transfer_solution T hI hg hg_eq
  refine ⟨g ∘ T.σ, hc, fun ξ hξ ↦ by simp_rw [heq ξ hξ, smul_add], fun ξ hξ ↦ ?_⟩
  have hs : 0 < T.σ ξ := T.mapsTo_σ hξ
  set s := T.σ ξ
  have hτ : T.τ s = ξ := T.τ_σ ξ hξ
  set w : ℝ → 𝕜 := fun t ↦ |T.τ' t| • ψ₀ (T.τ t)
  have hgO := isBigO_pullback_solution T hJ hP₀ hQ hP₀0 hψ₀ hψ₀ hκ hκ₀
    (fun y hy ↦ (hg_le y hy).1) hs
  have hP : ∀ y ∈ Ici s, 0 < P₀ (T.τ y) := fun y hy ↦ hP₀pos _ (hτI y (hs.trans_le hy))
  have hKle' : ∀ y, s ≤ y → ∀ᵐ t ∂volume.restrict (Ioi y),
      ‖K (T.τ y) (T.τ t)‖ ≤ P₀ (T.τ y) * Q (T.τ t) := fun y hy ↦
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      hKle _ (hτI y (hs.trans_le hy)) _ (T.mapsTo_Ioi (hs.trans_le hy) ht)
  have hψG : ∀ᵐ t ∂volume.restrict (Ioi s), P₀ (T.τ t) * Q (T.τ t) * ‖w t‖ ≤ κ₀ * ‖w t‖ :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : s < t) ↦
      mul_le_mul_of_nonneg_right (hκ₀ _ (hτI t (hs.trans ht))) (norm_nonneg _)
  have hJG : ∀ᵐ t ∂volume.restrict (Ioi s),
      Q (T.τ t) * ‖w t • J (T.τ t)‖ ≤ κ / κ₀ * (κ₀ * ‖w t‖) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : s < t) ↦ mul_norm_smul_le_div_mul
      (hQ0 t (hs.trans ht)) hκ₀pos.ne' (hκ _ (hτI t (hs.trans ht)))
  have hG : IntegrableOn (fun t ↦ κ₀ * ‖w t‖) (Ioi s) :=
    (T.integrableOn_coeff hψ₀ hs).norm.const_mul κ₀
  have h_eq : ∀ y ∈ Ici s, g y = ∫ t in Ioi y, K (T.τ y) (T.τ t) •
      (w t • J (T.τ t) + w t • g t) := fun y hy ↦ hg_eq y (hs.trans_le hy)
  have hwint : ∫ t in Ioi s, κ₀ * ‖w t‖ = κ₀ * ∫ v in Iio ξ ∩ I, ‖ψ₀ v‖ :=
    hτ ▸ setIntegral_pullback_norm T hs κ₀
  have h1 := norm_volterra_solution_le_mul_exp_sub_one_of_isBigO_ae hP hKle' hψG hJG hG h_eq hgO
  have h2 := norm_deriv_volterra_solution_le_mul_exp_sub_one_of_isBigO_ae hP hKle' hψG hJG hG
    h_eq hgO (P₁ := |T.τ' s| * P₁ ξ) (by have := hP₁0 ξ hξ; positivity)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc, ← hτ]
      exact mul_le_mul_of_nonneg_left (hK₁le _ (hτI _ hs) _ (T.mapsTo_Ioi hs ht))
        (abs_nonneg _)) (hg_d _ hs)
  rw [hwint, hτ] at h1
  rw [hwint] at h2
  exact ⟨h1, hderiv ξ hξ _ (h2.trans_eq (by ring))⟩

/-- **Olver's sharpened weighted Volterra theorem** (Olver, Chapter 6, Theorem 10.2). Under the
hypotheses of `exists_weightedVolterra_solution` with `φ = ψ₀` and `P₀ > 0`, the equation
`h ξ = ∫ v in (a, ξ), K ξ v • ψ₀ v • (J v + h v)` has a solution `h`, continuously differentiable
on `I`, with `‖h ξ‖ ≤ P₀ ξ * (κ / κ₀) * (exp (κ₀ * Ψ₀ ξ) - 1)` and
`‖h' ξ‖ ≤ P₁ ξ * (κ / κ₀) * (exp (κ₀ * Ψ₀ ξ) - 1)`, where `Ψ₀ ξ = ∫ v in (a, ξ), ‖ψ₀ v‖`.
If `κ₀ ≤ 0`, the hypotheses force `Q = 0` on `I` and `κ₀ = 0`, and both bounds read `0`. -/
theorem exists_weightedVolterra_solution_of_eq {I : Set ℝ} (hI : IsOpen I)
    (hI' : I.OrdConnected) {K K₁ : ℝ → ℝ → 𝕜} {J : ℝ → E} {ψ₀ : ℝ → 𝕜} {P₀ P₁ Q : ℝ → ℝ}
    {κ κ₀ : ℝ} (hK : ∀ ξ ∈ I, ContinuousOn (K ξ) (Iio ξ ∩ I))
    (hK₁ : ∀ v ∈ I, ContinuousOn (fun ξ ↦ K₁ ξ v) (Ioi v ∩ I))
    (hKderiv : ∀ ξ ∈ I, ∀ v ∈ Iic ξ ∩ I, HasDerivAt (fun ξ ↦ K ξ v) (K₁ ξ v) ξ)
    (hdiag : ∀ ξ ∈ I, K ξ ξ = 0) (hJ : ContinuousOn J I)
    (hP₀ : ContinuousOn P₀ I) (hP₁ : ContinuousOn P₁ I) (hQ : ContinuousOn Q I)
    (hP₀pos : ∀ ξ ∈ I, 0 < P₀ ξ) (hP₁0 : ∀ ξ ∈ I, 0 ≤ P₁ ξ)
    (hKle : ∀ ξ ∈ I, ∀ v ∈ Iio ξ ∩ I, ‖K ξ v‖ ≤ P₀ ξ * Q v)
    (hK₁le : ∀ ξ ∈ I, ∀ v ∈ Iio ξ ∩ I, ‖K₁ ξ v‖ ≤ P₁ ξ * Q v)
    (hψ₀ : ∀ ξ ∈ I, IntegrableOn ψ₀ (Iio ξ ∩ I))
    (hκ : ∀ v ∈ I, Q v * ‖J v‖ ≤ κ) (hκ₀ : ∀ v ∈ I, P₀ v * Q v ≤ κ₀) :
    ∃ h : ℝ → E, ContDiffOn ℝ 1 h I ∧
      (∀ ξ ∈ I, h ξ = ∫ v in Iio ξ ∩ I, K ξ v • ψ₀ v • (J v + h v)) ∧
      ∀ ξ ∈ I,
        ‖h ξ‖ ≤ P₀ ξ * (κ / κ₀) * (Real.exp (κ₀ * ∫ v in Iio ξ ∩ I, ‖ψ₀ v‖) - 1) ∧
          ‖deriv h ξ‖ ≤ P₁ ξ * (κ / κ₀) * (Real.exp (κ₀ * ∫ v in Iio ξ ∩ I, ‖ψ₀ v‖) - 1) := by
  rcases lt_or_ge 0 κ₀ with hκ₀pos | hκ₀0
  · exact exists_weightedVolterra_solution_of_eq_of_pos hI hI' hK hK₁ hKderiv hdiag hJ hP₀ hP₁
      hQ hP₀pos hP₁0 hKle hK₁le hψ₀ hκ hκ₀pos hκ₀
  -- if `κ₀ ≤ 0` then `Q = 0` on `I`, as the kernel bound forces `Q ≥ 0`, and both bounds are `0`
  have hQ0 : ∀ v ∈ I, Q v = 0 := fun v hv ↦ by
    have hr : ∀ᶠ y in 𝓝[>] v, y ∈ I := nhdsWithin_le_nhds (hI.mem_nhds hv)
    obtain ⟨ξ, hξ, hvξ⟩ := (hr.and self_mem_nhdsWithin).exists
    refine le_antisymm ?_ (nonneg_of_norm_le_mul (hKle ξ hξ) (hP₀pos ξ hξ) v ⟨hvξ, hv⟩)
    exact le_of_mul_le_mul_left (by linarith [hκ₀ v hv] : P₀ v * Q v ≤ P₀ v * 0) (hP₀pos v hv)
  obtain ⟨h, hc, heq, hle⟩ := exists_weightedVolterra_solution_of_eq_of_pos (κ := 0) (κ₀ := 1)
    hI hI' hK hK₁ hKderiv hdiag hJ hP₀ hP₁ hQ hP₀pos hP₁0 hKle hK₁le hψ₀
    (fun v hv ↦ by simp [hQ0 v hv]) one_pos (fun v hv ↦ by simp [hQ0 v hv])
  refine ⟨h, hc, heq, fun ξ hξ ↦ ?_⟩
  have hκ₀' : κ₀ = 0 := le_antisymm hκ₀0 (by simpa [hQ0 ξ hξ] using hκ₀ ξ hξ)
  simpa [hκ₀'] using hle ξ hξ

end TauCeti
