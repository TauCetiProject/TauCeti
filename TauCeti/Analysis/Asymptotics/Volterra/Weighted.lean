/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Asymptotics.Volterra
import TauCeti.Analysis.ODE.Gronwall.Tail
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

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
integrates over rays `(s, ∞)`. A decreasing `C¹` bijection `τ` from `(0, ∞)` onto `I` (according
as `I` is `(a, b)`, `(a, ∞)`, `(-∞, b)` or `ℝ`) carries the ray `(s, ∞)` onto `(a, τ s)`, and the
change of variables `v = τ t` turns the equation on `I` into one on `(0, ∞)` with coefficients
`|τ'| • φ ∘ τ` and `|τ'| • ψ₀ ∘ τ`. The pulled-back solution `g` gives `h = g ∘ τ⁻¹`.
The half-line bounds carry the factors `∫ Q * ‖φ • J‖` and `∫ P₀ * Q * ‖ψ₀‖`, which the
hypotheses on `κ` and `κ₀` reduce to Olver's form. For the sharper bound, Grönwall's inequality
for tails is applied to `‖g‖ / P₀ ∘ τ + κ / κ₀`.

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

/-- The reparametrization `τ s = a + (b - a) / (1 + s)` of a bounded interval `(a, b)`. -/
private theorem nonempty_volterraReparam_Ioo {a b : ℝ} (hab : a < b) :
    Nonempty (VolterraReparam (Ioo a b)) := by
  have hab : 0 < b - a := sub_pos.2 hab
  refine ⟨⟨fun s ↦ a + (b - a) * (1 + s)⁻¹, fun x ↦ (b - a) / (x - a) - 1,
    fun s ↦ -((b - a) * ((1 + s) ^ 2)⁻¹), fun s (hs : 0 < s) ↦ ⟨?_, ?_⟩,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun s hs ↦ ?_, fun s (hs : 0 < s) ↦ ?_, ?_,
    fun s (hs : 0 < s) ↦ ?_, ?_⟩⟩
  · have : 0 < (b - a) * (1 + s)⁻¹ := by positivity
    linarith
  · have : (b - a) * (1 + s)⁻¹ < b - a :=
      mul_lt_of_lt_one_right hab (inv_lt_one_of_one_lt₀ (by linarith))
    linarith
  · obtain ⟨h1, h2⟩ := hx
    simp only [mem_Ioi]
    rw [sub_pos, one_lt_div (by linarith)]
    linarith
  · have : x - a ≠ 0 := by linarith [hx.1]
    have : b - a ≠ 0 := hab.ne'
    rw [add_sub_cancel]
    field_simp
    ring
  · have : (1 + s) ≠ 0 := by have : (0 : ℝ) < s := hs; linarith
    have : b - a ≠ 0 := hab.ne'
    rw [add_sub_cancel_left]
    field_simp
    ring
  · have hs' : (1 + s) ≠ 0 := by linarith
    refine (((((hasDerivAt_id s).const_add 1).inv hs').const_mul (b - a)).const_add
      a).congr_deriv ?_
    simp only [id]
    ring
  · refine ContinuousOn.neg (continuousOn_const.mul ((continuousOn_const.add
      continuousOn_id).pow 2 |>.inv₀ fun s (hs : 0 < s) ↦ pow_ne_zero 2 ?_))
    exact (show (0 : ℝ) < 1 + s by linarith).ne'
  · have : 0 < (b - a) * ((1 + s) ^ 2)⁻¹ := by positivity
    linarith
  · refine (contDiffOn_const.div (contDiffOn_id.sub contDiffOn_const) fun x hx ↦ ?_).sub
      contDiffOn_const
    have := hx.1
    simp only [id]
    linarith

/-- The reparametrization `τ s = a + 1 / s` of a half-line `(a, ∞)`. -/
private theorem nonempty_volterraReparam_Ioi (a : ℝ) : Nonempty (VolterraReparam (Ioi a)) := by
  refine ⟨⟨fun s ↦ a + s⁻¹, fun x ↦ (x - a)⁻¹, fun s ↦ -(s ^ 2)⁻¹,
    fun s (hs : 0 < s) ↦ ?_, fun x (hx : a < x) ↦ ?_, fun x _ ↦ ?_, fun s _ ↦ ?_,
    fun s (hs : 0 < s) ↦ ?_, ?_, fun s (hs : 0 < s) ↦ ?_, ?_⟩⟩
  · simp only [mem_Ioi]
    have : 0 < s⁻¹ := by positivity
    linarith
  · simp only [mem_Ioi]
    have : 0 < x - a := by linarith
    positivity
  · simp
  · simp
  · refine (((hasDerivAt_id s).inv hs.ne').const_add a).congr_deriv ?_
    simp only [id]
    ring
  · exact ((continuousOn_id.pow 2).inv₀ fun s (hs : 0 < s) ↦ pow_ne_zero 2 hs.ne').neg
  · have : 0 < (s ^ 2)⁻¹ := by positivity
    linarith
  · exact (contDiffOn_id.sub contDiffOn_const).inv fun x (hx : a < x) ↦ by
      simp only [id]
      linarith

/-- The reparametrization `τ s = b - s` of a half-line `(-∞, b)`. -/
private theorem nonempty_volterraReparam_Iio (b : ℝ) : Nonempty (VolterraReparam (Iio b)) :=
  ⟨⟨fun s ↦ b - s, fun x ↦ b - x, fun _ ↦ -1,
    fun s (hs : 0 < s) ↦ show b - s < b by linarith,
    fun x (hx : x < b) ↦ show 0 < b - x by linarith, fun x _ ↦ by simp, fun s _ ↦ by simp,
    fun s _ ↦ by simpa using (hasDerivAt_id s).const_sub b, continuousOn_const,
    fun s _ ↦ by norm_num, contDiffOn_const.sub contDiffOn_id⟩⟩

/-- The reparametrization `τ s = -log s` of the real line. -/
private theorem nonempty_volterraReparam_univ : Nonempty (VolterraReparam (univ : Set ℝ)) :=
  ⟨⟨fun s ↦ -Real.log s, fun x ↦ Real.exp (-x), fun s ↦ -s⁻¹, fun _ _ ↦ mem_univ _,
    fun x _ ↦ Real.exp_pos _, fun x _ ↦ by simp,
    fun s (hs : 0 < s) ↦ by simp [Real.exp_log hs], fun s (hs : 0 < s) ↦
      (Real.hasDerivAt_log hs.ne').neg, (continuousOn_id.inv₀ fun s (hs : 0 < s) ↦ hs.ne').neg,
    fun s (hs : 0 < s) ↦ by simpa using hs, (Real.contDiff_exp.comp contDiff_neg).contDiffOn⟩⟩

/-- Every nonempty open order-connected subset of `ℝ` is `(a, b)`, `(a, ∞)`, `(-∞, b)` or `ℝ`,
so it has a decreasing `C¹` reparametrization by `(0, ∞)`. -/
private theorem nonempty_volterraReparam {I : Set ℝ} (hI : IsOpen I) (hI' : I.OrdConnected)
    (hne : I.Nonempty) : Nonempty (VolterraReparam I) := by
  -- a point lies in `I` exactly when it lies strictly between two points of `I`
  have hmem : ∀ x, x ∈ I ↔ (∃ y ∈ I, y < x) ∧ ∃ z ∈ I, x < z := by
    refine fun x ↦ ⟨fun hx ↦ ?_, fun ⟨⟨y, hy, hyx⟩, ⟨z, hz, hxz⟩⟩ ↦
      hI'.out hy hz ⟨hyx.le, hxz.le⟩⟩
    have hl : ∀ᶠ y in 𝓝[<] x, y ∈ I := nhdsWithin_le_nhds (hI.mem_nhds hx)
    have hr : ∀ᶠ y in 𝓝[>] x, y ∈ I := nhdsWithin_le_nhds (hI.mem_nhds hx)
    exact ⟨(hl.and self_mem_nhdsWithin).exists, (hr.and self_mem_nhdsWithin).exists⟩
  by_cases hb : BddBelow I <;> by_cases ha : BddAbove I
  · have hI : I = Ioo (sInf I) (sSup I) := ext fun x ↦ by
      rw [hmem, mem_Ioo, csInf_lt_iff hb hne, lt_csSup_iff ha hne]
    obtain ⟨x₀, hx₀⟩ := hne
    have hx₀' := hI ▸ hx₀
    exact hI ▸ nonempty_volterraReparam_Ioo (hx₀'.1.trans hx₀'.2)
  · have hI : I = Ioi (sInf I) := ext fun x ↦ by
      rw [hmem, mem_Ioi, csInf_lt_iff hb hne]
      simp [not_bddAbove_iff.1 ha x]
    exact hI ▸ nonempty_volterraReparam_Ioi _
  · have hI : I = Iio (sSup I) := ext fun x ↦ by
      rw [hmem, mem_Iio, lt_csSup_iff ha hne]
      simp [not_bddBelow_iff.1 hb x]
    exact hI ▸ nonempty_volterraReparam_Iio _
  · have hI : I = univ := eq_univ_of_forall fun x ↦
      (hmem x).2 ⟨not_bddBelow_iff.1 hb x, not_bddAbove_iff.1 ha x⟩
    exact hI ▸ nonempty_volterraReparam_univ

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
  ext v
  constructor
  · rintro ⟨t, ht : s < t, rfl⟩
    exact ⟨T.strictAntiOn_τ hs (hs.trans ht) ht, T.mapsTo_τ (hs.trans ht)⟩
  · rintro ⟨hv : v < T.τ s, hvI⟩
    refine ⟨T.σ v, ?_, T.τ_σ v hvI⟩
    by_contra hle
    have := T.strictAntiOn_τ.antitoneOn (T.mapsTo_σ hvI) hs (not_lt.1 hle)
    rw [T.τ_σ v hvI] at this
    exact lt_irrefl _ (hv.trans_le this)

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

/-- A complex coefficient integrable on every region `(a, ξ)` pulls back to a coefficient
integrable on every ray `(s, ∞)`, `s > 0`. -/
private theorem integrableOn_coeff (T : VolterraReparam I) {ψ : ℝ → ℂ}
    (hψ : ∀ ξ ∈ I, IntegrableOn ψ (Iio ξ ∩ I)) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ ((|T.τ' t| : ℝ) : ℂ) * ψ (T.τ t)) (Ioi s) := by
  have h := hψ _ (T.mapsTo_τ hs)
  rw [← T.image_Ioi hs] at h
  simpa only [Complex.real_smul] using (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (fun t (ht : s < t) ↦ (T.hasDerivAt t (hs.trans ht)).hasDerivWithinAt)
    (T.strictAntiOn_τ.injOn.mono (Ioi_subset_Ioi hs.le)) ψ).1 h

private theorem aestronglyMeasurable_coeff (T : VolterraReparam I) {ψ : ℝ → ℂ}
    (hψ : ∀ ξ ∈ I, IntegrableOn ψ (Iio ξ ∩ I)) :
    AEStronglyMeasurable (fun t ↦ ((|T.τ' t| : ℝ) : ℂ) * ψ (T.τ t))
      (volume.restrict (Ioi 0)) :=
  LocallyIntegrableOn.aestronglyMeasurable fun x (hx : 0 < x) ↦
    ⟨Ioi (x / 2), mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self hx)),
      T.integrableOn_coeff hψ (half_pos hx)⟩

/-! #### The pulled-back kernel -/

section Kernel

variable {K K₁ : ℝ → ℝ → ℂ}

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
    ContinuousOn (fun y ↦ (T.τ' y : ℂ) * K₁ (T.τ y) (T.τ t)) (Ioo 0 t) :=
  (Complex.continuous_ofReal.comp_continuousOn
    (T.continuousOn_deriv.mono Ioo_subset_Ioi_self)).mul ((hK₁ _ (T.mapsTo_τ ht)).comp
      (T.continuousOn_τ.mono Ioo_subset_Ioi_self)
      fun _ hy ↦ ⟨(T.mapsTo_Ioi hy.1 hy.2).1, T.mapsTo_τ hy.1⟩)

private theorem hasDerivAt_kernel (T : VolterraReparam I)
    (hKderiv : ∀ ξ ∈ I, ∀ v ∈ Iic ξ ∩ I, HasDerivAt (fun ξ ↦ K ξ v) (K₁ ξ v) ξ)
    {t x : ℝ} (hx : x ∈ Ioo 0 t) :
    HasDerivAt (fun y ↦ K (T.τ y) (T.τ t)) ((T.τ' x : ℂ) * K₁ (T.τ x) (T.τ t)) x := by
  have h := (hKderiv _ (T.mapsTo_τ hx.1) _ ⟨(T.mapsTo_Ioi hx.1 hx.2).1.le,
    T.mapsTo_τ (hx.1.trans hx.2)⟩).scomp x (T.hasDerivAt x hx.1)
  rwa [Complex.real_smul] at h

/-- The pulled-back kernel bound, with `Q` replaced by its positive part. -/
private theorem norm_kernel_le (T : VolterraReparam I) {P Q : ℝ → ℝ} (hP0 : ∀ ξ ∈ I, 0 ≤ P ξ)
    (hKle : ∀ ξ ∈ I, ∀ v ∈ Iio ξ ∩ I, ‖K ξ v‖ ≤ P ξ * Q v) {s t : ℝ} (hs : 0 < s)
    (ht : t ∈ Ioi s) : ‖K (T.τ s) (T.τ t)‖ ≤ P (T.τ s) * max (Q (T.τ t)) 0 :=
  (hKle _ (T.mapsTo_τ hs) _ (T.mapsTo_Ioi hs ht)).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (hP0 _ (T.mapsTo_τ hs)))

/-- The bound on the derivative `τ' s * K₁ (τ s) (τ t)` of the pulled-back kernel. -/
private theorem norm_kernel_deriv_le (T : VolterraReparam I) {P Q : ℝ → ℝ}
    (hP0 : ∀ ξ ∈ I, 0 ≤ P ξ) (hK₁le : ∀ ξ ∈ I, ∀ v ∈ Iio ξ ∩ I, ‖K₁ ξ v‖ ≤ P ξ * Q v)
    {s t : ℝ} (hs : 0 < s) (ht : t ∈ Ioi s) :
    ‖(T.τ' s : ℂ) * K₁ (T.τ s) (T.τ t)‖ ≤ |T.τ' s| * P (T.τ s) * max (Q (T.τ t)) 0 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (T.norm_kernel_le hP0 hK₁le hs ht) (abs_nonneg _)

end Kernel

end VolterraReparam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]


/-- The positive part of a weight `Q` satisfying `Q * ‖J‖ ≤ κ` satisfies the same bound with
`max κ 0`. -/
private theorem max_mul_le_max {q j κ : ℝ} (h : q * j ≤ κ) :
    max q 0 * j ≤ max κ 0 := by
  rcases le_total q 0 with hq | hq
  · rw [max_eq_right hq, zero_mul]
    exact le_max_right _ _
  · rw [max_eq_left hq]
    exact h.trans (le_max_left _ _)

/-- The pulled-back forcing term `Q ∘ τ * ‖|τ'| • φ ∘ τ • J ∘ τ‖` is integrable on every ray. -/
private theorem integrableOn_pullback_forcing {I : Set ℝ} (T : VolterraReparam I) {J : ℝ → E}
    {φ : ℝ → ℂ} {Q : ℝ → ℝ} {κ : ℝ} (hJ : ContinuousOn J I) (hQ : ContinuousOn Q I)
    (hφ : ∀ ξ ∈ I, IntegrableOn φ (Iio ξ ∩ I)) (hκ : ∀ v ∈ I, Q v * ‖J v‖ ≤ κ) {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn (fun t ↦ max (Q (T.τ t)) 0 *
      ‖(((|T.τ' t| : ℝ) : ℂ) * φ (T.τ t)) • J (T.τ t)‖) (Ioi s) := by
  have hsub : Ioi s ⊆ Ioi 0 := Ioi_subset_Ioi hs.le
  refine Integrable.mono' ((T.integrableOn_coeff hφ hs).norm.const_mul (max κ 0))
    (((((hQ.comp T.continuousOn_τ T.mapsTo_τ).sup continuousOn_const).aestronglyMeasurable
      measurableSet_Ioi).mul ((T.aestronglyMeasurable_coeff hφ).smul
        ((hJ.comp T.continuousOn_τ T.mapsTo_τ).aestronglyMeasurable
          measurableSet_Ioi)).norm).mono_set hsub) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _)), norm_smul,
    mul_left_comm, mul_comm (max κ 0)]
  exact mul_le_mul_of_nonneg_left (max_mul_le_max (hκ _ (T.mapsTo_τ (hsub ht)))) (norm_nonneg _)

/-- The pulled-back coefficient term `P₀ ∘ τ * Q ∘ τ * ‖|τ'| • ψ ∘ τ‖` is integrable on every
ray. -/
private theorem integrableOn_pullback_coeff {I : Set ℝ} (T : VolterraReparam I) {ψ : ℝ → ℂ}
    {P₀ Q : ℝ → ℝ} {κ₀ : ℝ} (hP₀ : ContinuousOn P₀ I) (hQ : ContinuousOn Q I)
    (hP₀0 : ∀ ξ ∈ I, 0 ≤ P₀ ξ) (hψ : ∀ ξ ∈ I, IntegrableOn ψ (Iio ξ ∩ I))
    (hκ₀ : ∀ v ∈ I, P₀ v * Q v ≤ κ₀) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ P₀ (T.τ t) * max (Q (T.τ t)) 0 *
      ‖((|T.τ' t| : ℝ) : ℂ) * ψ (T.τ t)‖) (Ioi s) := by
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

/-- The pulled-back coefficient `Q ∘ τ * ‖|τ'| • ψ ∘ τ‖` is locally integrable on `(0, ∞)`. -/
private theorem locallyIntegrableOn_pullback_coeff {I : Set ℝ} (T : VolterraReparam I)
    {ψ : ℝ → ℂ} {Q : ℝ → ℝ} (hQ : ContinuousOn Q I) (hψ : ∀ ξ ∈ I, IntegrableOn ψ (Iio ξ ∩ I)) :
    LocallyIntegrableOn (fun t ↦ max (Q (T.τ t)) 0 * ‖((|T.τ' t| : ℝ) : ℂ) * ψ (T.τ t)‖)
      (Ioi 0) :=
  LocallyIntegrableOn.continuousOn_mul (fun x (hx : 0 < x) ↦
    ⟨Ioi (x / 2), mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (half_lt_self hx)),
      (T.integrableOn_coeff hψ (half_pos hx)).norm⟩)
    ((hQ.comp T.continuousOn_τ T.mapsTo_τ).sup continuousOn_const) isOpen_Ioi.isLocallyClosed

/-- The integral of the pulled-back forcing term over the ray `(s, ∞)` is the integral of
`Q * ‖φ • J‖` over `(a, τ s)`. -/
private theorem setIntegral_pullback_forcing {I : Set ℝ} (T : VolterraReparam I) {J : ℝ → E}
    {φ : ℝ → ℂ} {Q : ℝ → ℝ} {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi s, max (Q (T.τ t)) 0 * ‖(((|T.τ' t| : ℝ) : ℂ) * φ (T.τ t)) • J (T.τ t)‖ =
      ∫ v in Iio (T.τ s) ∩ I, max (Q v) 0 * ‖φ v • J v‖ := by
  rw [← T.setIntegral_comp hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [smul_eq_mul, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
  ring

/-- The integral of the pulled-back coefficient term over the ray `(s, ∞)` is the integral of
`P₀ * Q * ‖ψ‖` over `(a, τ s)`. -/
private theorem setIntegral_pullback_coeff {I : Set ℝ} (T : VolterraReparam I) {ψ : ℝ → ℂ}
    {P₀ Q : ℝ → ℝ} {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi s, P₀ (T.τ t) * max (Q (T.τ t)) 0 * ‖((|T.τ' t| : ℝ) : ℂ) * ψ (T.τ t)‖ =
      ∫ v in Iio (T.τ s) ∩ I, P₀ v * max (Q v) 0 * ‖ψ v‖ := by
  rw [← T.setIntegral_comp hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
  ring

/-- Pulled back along a reparametrization `τ`, the weighted Volterra equation on `I` becomes a
Volterra equation on the half-line `(0, ∞)`, which `exists_volterra_solution` solves. -/
private theorem exists_pullback_solution {I : Set ℝ} (T : VolterraReparam I)
    {K K₁ : ℝ → ℝ → ℂ} {J : ℝ → E} {φ ψ : ℝ → ℂ} {P₀ P₁ Q : ℝ → ℝ} {κ κ₀ : ℝ}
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
        ((((|T.τ' t| : ℝ) : ℂ) * φ (T.τ t)) • J (T.τ t) +
          (((|T.τ' t| : ℝ) : ℂ) * ψ (T.τ t)) • g t)) ∧
      (∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (∫ t in Ioi s, ((T.τ' s : ℂ) * K₁ (T.τ s) (T.τ t)) •
        ((((|T.τ' t| : ℝ) : ℂ) * φ (T.τ t)) • J (T.τ t) +
          (((|T.τ' t| : ℝ) : ℂ) * ψ (T.τ t)) • g t)) s) ∧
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
  have hJm : AEStronglyMeasurable (fun t ↦ (((|T.τ' t| : ℝ) : ℂ) * φ (T.τ t)) • J (T.τ t))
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
      ContinuousOn (fun y ↦ (T.τ' y : ℂ) * K₁ (T.τ y) (T.τ t)) (Ioo 0 t) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ T.continuousOn_kernel_deriv hK₁ ht
  have hKd : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ x ∈ Ioo 0 t,
      HasDerivAt (fun y ↦ K (T.τ y) (T.τ t)) ((T.τ' x : ℂ) * K₁ (T.τ x) (T.τ t)) x :=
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

/-- A solution `g` of the pulled-back equation on `(0, ∞)` gives the solution `g ∘ σ` of the
weighted equation on `I`. Since `g' (s) = τ' (s) • (g ∘ σ)' (τ s)`, a bound
`‖g' (σ ξ)‖ ≤ |τ' (σ ξ)| * B` gives `‖(g ∘ σ)' ξ‖ ≤ B`. -/
private theorem transfer_solution {I : Set ℝ} (T : VolterraReparam I)
    (hI : IsOpen I) {K : ℝ → ℝ → ℂ} {J : ℝ → E} {φ ψ : ℝ → ℂ} {g : ℝ → E}
    (hg : ContDiffOn ℝ 1 g (Ioi 0))
    (hg_eq : ∀ s ∈ Ioi (0 : ℝ), g s = ∫ t in Ioi s, K (T.τ s) (T.τ t) •
        ((((|T.τ' t| : ℝ) : ℂ) * φ (T.τ t)) • J (T.τ t) +
          (((|T.τ' t| : ℝ) : ℂ) * ψ (T.τ t)) • g t)) :
    ContDiffOn ℝ 1 (g ∘ T.σ) I ∧
      (∀ ξ ∈ I, (g ∘ T.σ) ξ = ∫ v in Iio ξ ∩ I, K ξ v • (φ v • J v + ψ v • (g ∘ T.σ) v)) ∧
      ∀ ξ ∈ I, ∀ B : ℝ, ‖deriv g (T.σ ξ)‖ ≤ |T.τ' (T.σ ξ)| * B → ‖deriv (g ∘ T.σ) ξ‖ ≤ B := by
  have hc : ContDiffOn ℝ 1 (g ∘ T.σ) I := hg.comp T.contDiffOn_σ T.mapsTo_σ
  refine ⟨hc, fun ξ hξ ↦ ?_, fun ξ hξ B hB ↦ ?_⟩
  · have hs : 0 < T.σ ξ := T.mapsTo_σ hξ
    have hτ := T.τ_σ ξ hξ
    rw [Function.comp_apply, hg_eq _ hs, hτ, ← hτ, ← T.setIntegral_comp hs, hτ]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : T.σ ξ < t) ↦ ?_
    simp only [Function.comp_apply, T.σ_τ t (hs.trans ht)]
    module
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

/-- The final estimate: a bound by `X * Φ * exp Ψ` with the pulled-back tails becomes Olver's bound
`X * κ * ∫ ‖φ‖ * exp (κ₀ * ∫ ‖ψ‖)`. Where `X > 0` the kernel bound makes `Q ≥ 0` on `R ξ`. -/
private theorem norm_le_weightedVolterra_bound {R : Set ℝ} {I : Set ℝ} (hRm : MeasurableSet R)
    (hRI : R ⊆ I) {J : ℝ → E} {φ ψ : ℝ → ℂ} {P₀ Q : ℝ → ℝ} {κ κ₀ X y : ℝ}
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
    rw [max_eq_left (hQ v hv), norm_smul, mul_left_comm, mul_comm κ]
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

/-- A kernel bound `‖k v‖ ≤ X * Q v` with `X > 0` forces `Q v ≥ 0`. -/
private theorem nonneg_of_norm_le_mul {k : ℝ → ℂ} {Q : ℝ → ℝ} {X : ℝ} {R : Set ℝ}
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
`Φ ξ = ∫ v in (a, ξ), ‖φ v‖` and `Ψ₀ ξ = ∫ v in (a, ξ), ‖ψ₀ v‖`. -/
theorem exists_weightedVolterra_solution {I : Set ℝ} (hI : IsOpen I) (hI' : I.OrdConnected)
    {K K₁ : ℝ → ℝ → ℂ} {J : ℝ → E} {φ ψ₀ : ℝ → ℂ} {P₀ P₁ Q : ℝ → ℝ} {κ κ₀ : ℝ}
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

/-! ### The sharpened bound on a half-line -/

/-- The integrand of a Volterra equation with forcing `w • j` and coefficient `w`, whose kernel is
bounded by `X * q t`, is bounded by `X * (κ₀ * ‖w t‖ * (‖g t‖ / p t + κ / κ₀))` when
`q * ‖j‖ ≤ κ` and `p * q ≤ κ₀`. -/
private theorem norm_kernel_smul_le {k w : ℂ} {j g : E} {X p q κ κ₀ : ℝ} (hX : 0 ≤ X)
    (hp : 0 < p) (hq : 0 ≤ q) (hκ₀ : 0 < κ₀) (hk : ‖k‖ ≤ X * q) (hj : q * ‖j‖ ≤ κ)
    (hpq : p * q ≤ κ₀) :
    ‖k • (w • j + w • g)‖ ≤ X * (κ₀ * ‖w‖ * (‖g‖ / p + κ / κ₀)) := by
  have hg : q * ‖g‖ ≤ κ₀ * (‖g‖ / p) := by
    rw [mul_div_assoc', le_div_iff₀ hp]
    nlinarith [norm_nonneg g]
  calc ‖k • (w • j + w • g)‖ ≤ X * q * (‖w‖ * (‖j‖ + ‖g‖)) := by
        rw [← smul_add, norm_smul, norm_smul]
        gcongr
        exact norm_add_le _ _
    _ = X * (‖w‖ * (q * ‖j‖ + q * ‖g‖)) := by ring
    _ ≤ X * (‖w‖ * (κ + κ₀ * (‖g‖ / p))) := by gcongr
    _ = X * (κ₀ * ‖w‖ * (‖g‖ / p + κ / κ₀)) := by field_simp; ring

/-- **Olver's sharpened bound on a half-line** (Olver, Chapter 6, Theorem 10.2). Let
`g y = ∫ t in (y, ∞), k y t • (w t • j t + w t • g t)` for `y > 0`, where `‖k y t‖ ≤ p y * q t` for
`t > y`, `p > 0`, `q ≥ 0`, `q * ‖j‖ ≤ κ` and `p * q ≤ κ₀` with `κ₀ > 0`, and `w` is integrable on
every ray `(s, ∞)`, `s > 0`. If `g / p` is bounded on every ray `[s, ∞)`, then
`‖g s‖ / p s ≤ (κ / κ₀) * (exp (κ₀ * ∫ t in (s, ∞), ‖w t‖) - 1)`. -/
private theorem norm_div_le_exp_sub_one {k : ℝ → ℝ → ℂ} {w : ℝ → ℂ} {j g : ℝ → E}
    {p q : ℝ → ℝ} {κ κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hp : ∀ t ∈ Ioi (0 : ℝ), 0 < p t)
    (hq : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ q t) (hk : ∀ y ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi y, ‖k y t‖ ≤ p y * q t)
    (hj : ∀ t ∈ Ioi (0 : ℝ), q t * ‖j t‖ ≤ κ) (hpq : ∀ t ∈ Ioi (0 : ℝ), p t * q t ≤ κ₀)
    (hw : ∀ s ∈ Ioi (0 : ℝ), IntegrableOn w (Ioi s))
    (hg : ∀ y ∈ Ioi (0 : ℝ), g y = ∫ t in Ioi y, k y t • (w t • j t + w t • g t))
    (hbdd : ∀ s ∈ Ioi (0 : ℝ), ∃ C, ∀ y ∈ Ici s, ‖g y‖ / p y ≤ C) {s : ℝ} (hs : 0 < s) :
    ‖g s‖ / p s ≤ κ / κ₀ * (Real.exp (κ₀ * ∫ t in Ioi s, ‖w t‖) - 1) := by
  obtain ⟨C, hC⟩ := hbdd s hs
  have hGi : IntegrableOn (fun t ↦ (fun _ ↦ (1 : ℝ)) t * (κ₀ * ‖w t‖)) (Ioi s) := by
    simpa only [one_mul, IntegrableOn] using (hw s hs).norm.const_mul κ₀
  -- Grönwall's inequality for `u = ‖g‖ / p + κ / κ₀`, with weight `κ₀ * ‖w‖`
  have hle := le_mul_exp_integral_Ioi_of_le_mul_add_integral_Ioi
    (u := fun y ↦ ‖g y‖ / p y + κ / κ₀) (A := κ / κ₀) (C := C + κ / κ₀) hGi
    (fun y hy ↦ by linarith [hC y hy]) fun y (hy : s ≤ y) b hb hbi ↦ by
      have hy0 : 0 < y := hs.trans_le hy
      suffices ‖g y‖ ≤ p y * ∫ t in Ioi y, κ₀ * ‖w t‖ * b t by
        rw [one_mul, add_comm (κ / κ₀)]
        gcongr
        rwa [div_le_iff₀ (hp y hy0), mul_comm]
      rw [hg y hy0, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hbi.const_mul (p y)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : y < t)
      have ht0 : 0 < t := hy0.trans ht
      refine (norm_kernel_smul_le (hp y hy0).le (hp t ht0) (hq t ht0) hκ₀ (hk y hy0 t ht)
        (hj t ht0) (hpq t ht0)).trans ?_
      have := (hp y hy0).le
      gcongr
      exact hb t ht
  simp only [one_mul, integral_const_mul] at hle
  linarith

/-- The derivative bound accompanying `norm_div_le_exp_sub_one`: if moreover `g` has the
derivative `∫ t in (s, ∞), k₁ s t • (w t • j t + w t • g t)` at `s`, with
`‖k₁ s t‖ ≤ p₁ * q t` for `t > s` and `p₁ ≥ 0`, then
`‖g' s‖ ≤ p₁ * (κ / κ₀) * (exp (κ₀ * ∫ t in (s, ∞), ‖w t‖) - 1)`. -/
private theorem norm_deriv_le_exp_sub_one {k : ℝ → ℝ → ℂ} {k₁ : ℝ → ℂ} {w : ℝ → ℂ}
    {j g : ℝ → E} {p q : ℝ → ℝ} {κ κ₀ p₁ : ℝ} (hκ₀ : 0 < κ₀) (hp : ∀ t ∈ Ioi (0 : ℝ), 0 < p t)
    (hq : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ q t) (hk : ∀ y ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi y, ‖k y t‖ ≤ p y * q t)
    (hj : ∀ t ∈ Ioi (0 : ℝ), q t * ‖j t‖ ≤ κ) (hpq : ∀ t ∈ Ioi (0 : ℝ), p t * q t ≤ κ₀)
    (hw : ∀ s ∈ Ioi (0 : ℝ), IntegrableOn w (Ioi s))
    (hg : ∀ y ∈ Ioi (0 : ℝ), g y = ∫ t in Ioi y, k y t • (w t • j t + w t • g t))
    (hbdd : ∀ s ∈ Ioi (0 : ℝ), ∃ C, ∀ y ∈ Ici s, ‖g y‖ / p y ≤ C) {s : ℝ} (hs : 0 < s)
    (hp₁ : 0 ≤ p₁) (hk₁ : ∀ t ∈ Ioi s, ‖k₁ t‖ ≤ p₁ * q t)
    (hd : HasDerivAt g (∫ t in Ioi s, k₁ t • (w t • j t + w t • g t)) s) :
    ‖deriv g s‖ ≤ p₁ * (κ / κ₀) * (Real.exp (κ₀ * ∫ t in Ioi s, ‖w t‖) - 1) := by
  set G : ℝ → ℝ := fun t ↦ κ₀ * ‖w t‖
  have hGi : IntegrableOn G (Ioi s) := (hw s hs).norm.const_mul κ₀
  have hint : IntegrableOn (fun t ↦ G t * Real.exp (∫ u in Ioi t, G u)) (Ioi s) :=
    hGi.mul_comp_integral_Ioi Real.continuous_exp.continuousOn
  have hexp : ∫ t in Ioi s, p₁ * (κ / κ₀ * (G t * Real.exp (∫ u in Ioi t, G u))) =
      p₁ * (κ / κ₀) * (Real.exp (κ₀ * ∫ t in Ioi s, ‖w t‖) - 1) := by
    rw [integral_const_mul, integral_const_mul, hGi.integral_Ioi_mul_exp_integral_Ioi,
      integral_const_mul, mul_assoc]
  rw [hd.deriv, ← hexp]
  refine norm_integral_le_of_norm_le ((hint.const_mul _).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : s < t)
  have ht0 : 0 < t := hs.trans ht
  have hbound := norm_div_le_exp_sub_one hκ₀ hp hq hk hj hpq hw hg hbdd ht0
  have he : ∫ u in Ioi t, G u = κ₀ * ∫ u in Ioi t, ‖w u‖ := integral_const_mul _ _
  refine (norm_kernel_smul_le hp₁ (hp t ht0) (hq t ht0) hκ₀ (hk₁ t ht) (hj t ht0)
    (hpq t ht0)).trans (mul_le_mul_of_nonneg_left ?_ hp₁)
  rw [he]
  calc κ₀ * ‖w t‖ * (‖g t‖ / p t + κ / κ₀)
      ≤ κ₀ * ‖w t‖ * (κ / κ₀ * (Real.exp (κ₀ * ∫ u in Ioi t, ‖w u‖) - 1) + κ / κ₀) := by
        gcongr
    _ = κ / κ₀ * (G t * Real.exp (κ₀ * ∫ u in Ioi t, ‖w u‖)) := by ring

/-- A solution of the pulled-back equation with `φ = ψ₀` satisfying the bound of
`exists_pullback_solution` has `‖g‖ / P₀ ∘ τ` bounded on every ray `[s, ∞)`. -/
private theorem exists_norm_div_le_of_pullback_bound {I : Set ℝ} (hI : IsOpen I)
    (T : VolterraReparam I) {K : ℝ → ℝ → ℂ} {J : ℝ → E} {ψ₀ : ℝ → ℂ} {P₀ Q : ℝ → ℝ}
    {κ κ₀ : ℝ} {g : ℝ → E} (hP₀pos : ∀ ξ ∈ I, 0 < P₀ ξ)
    (hKle : ∀ ξ ∈ I, ∀ v ∈ Iio ξ ∩ I, ‖K ξ v‖ ≤ P₀ ξ * Q v)
    (hψ₀ : ∀ ξ ∈ I, IntegrableOn ψ₀ (Iio ξ ∩ I))
    (hκ : ∀ v ∈ I, Q v * ‖J v‖ ≤ κ) (hκ₀ : ∀ v ∈ I, P₀ v * Q v ≤ κ₀)
    (hg_le : ∀ s ∈ Ioi (0 : ℝ),
      ‖g s‖ ≤ P₀ (T.τ s) * (∫ v in Iio (T.τ s) ∩ I, max (Q v) 0 * ‖ψ₀ v • J v‖) *
        Real.exp (∫ v in Iio (T.τ s) ∩ I, P₀ v * max (Q v) 0 * ‖ψ₀ v‖))
    {s : ℝ} (hs : 0 < s) : ∃ C, ∀ y ∈ Ici s, ‖g y‖ / P₀ (T.τ y) ≤ C := by
  have hP₀0 : ∀ ξ ∈ I, 0 ≤ P₀ ξ := fun ξ hξ ↦ (hP₀pos ξ hξ).le
  -- `κ, κ₀ ≥ 0`, since the kernel bound at `τ s` forces `Q (τ (2 s)) ≥ 0`
  have hmem : T.τ (2 * s) ∈ Iio (T.τ s) ∩ I := T.mapsTo_Ioi hs (lt_two_mul_self hs)
  have hQ0 := nonneg_of_norm_le_mul (hKle _ (T.mapsTo_τ hs)) (hP₀pos _ (T.mapsTo_τ hs)) _ hmem
  have hκ0 : 0 ≤ κ := (mul_nonneg hQ0 (norm_nonneg _)).trans (hκ _ hmem.2)
  have hκ₀0 : 0 ≤ κ₀ := (mul_nonneg (hP₀0 _ hmem.2) hQ0).trans (hκ₀ _ hmem.2)
  set B := ∫ v in Iio (T.τ s) ∩ I, ‖ψ₀ v‖
  refine ⟨κ * B * Real.exp (κ₀ * B), fun y (hy : s ≤ y) ↦ ?_⟩
  have hy0 : 0 < y := hs.trans_le hy
  have hyI := T.mapsTo_τ hy0
  have hsub : Iio (T.τ y) ∩ I ⊆ Iio (T.τ s) ∩ I := by
    rw [← T.image_Ioi hy0, ← T.image_Ioi hs]
    exact image_mono (Ioi_subset_Ioi hy)
  have hB : ∫ v in Iio (T.τ y) ∩ I, ‖ψ₀ v‖ ≤ B :=
    setIntegral_mono_set (hψ₀ _ (T.mapsTo_τ hs)).norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      hsub.eventuallySubset
  have h1 := norm_le_weightedVolterra_bound (measurableSet_Iio.inter hI.measurableSet)
    inter_subset_right hP₀0 (hP₀0 _ hyI) (nonneg_of_norm_le_mul (hKle _ hyI)) (hψ₀ _ hyI)
    (hψ₀ _ hyI) hκ hκ₀ (hg_le y hy0)
  rw [div_le_iff₀ (hP₀pos _ hyI)]
  refine h1.trans ?_
  rw [mul_comm _ (P₀ (T.τ y)), mul_assoc, mul_assoc, mul_assoc]
  gcongr
  exact hP₀0 _ hyI

/-- `exists_weightedVolterra_solution_of_eq` for `κ₀ > 0`. -/
private theorem exists_weightedVolterra_solution_of_eq_of_pos {I : Set ℝ} (hI : IsOpen I)
    (hI' : I.OrdConnected) {K K₁ : ℝ → ℝ → ℂ} {J : ℝ → E} {ψ₀ : ℝ → ℂ} {P₀ P₁ Q : ℝ → ℝ}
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
  have hbdd := fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ exists_norm_div_le_of_pullback_bound hI T hP₀pos
    hKle hψ₀ hκ hκ₀ (fun y hy ↦ (hg_le y hy).1) hs
  -- the integrals over the pulled-back rays are the integrals over the regions `(a, τ s)`
  have hwint : ∀ s ∈ Ioi (0 : ℝ), ∫ t in Ioi s, ‖((|T.τ' t| : ℝ) : ℂ) * ψ₀ (T.τ t)‖ =
      ∫ v in Iio (T.τ s) ∩ I, ‖ψ₀ v‖ := fun s (hs : 0 < s) ↦ by
    rw [← T.setIntegral_comp hs]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, smul_eq_mul]
  refine ⟨g ∘ T.σ, hc, fun ξ hξ ↦ by simp_rw [heq ξ hξ, smul_add], fun ξ hξ ↦ ?_⟩
  have hs : 0 < T.σ ξ := T.mapsTo_σ hξ
  have hτ := T.τ_σ ξ hξ
  have hp : ∀ t ∈ Ioi (0 : ℝ), 0 < P₀ (T.τ t) := fun t ht ↦ hP₀pos _ (hτI t ht)
  have hk : ∀ y ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi y, ‖K (T.τ y) (T.τ t)‖ ≤ P₀ (T.τ y) * Q (T.τ t) :=
    fun y hy t ht ↦ hKle _ (hτI y hy) _ (T.mapsTo_Ioi hy ht)
  have hw := fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ T.integrableOn_coeff hψ₀ hs
  have h1 := norm_div_le_exp_sub_one (j := fun t ↦ J (T.τ t)) (q := fun t ↦ Q (T.τ t)) hκ₀pos
    hp hQ0 hk (fun t ht ↦ hκ _ (hτI t ht))
    (fun t ht ↦ hκ₀ _ (hτI t ht)) hw hg_eq hbdd hs
  have h2 := norm_deriv_le_exp_sub_one (j := fun t ↦ J (T.τ t)) (q := fun t ↦ Q (T.τ t))
    (p₁ := |T.τ' (T.σ ξ)| * P₁ (T.τ (T.σ ξ))) hκ₀pos hp hQ0 hk
    (fun t ht ↦ hκ _ (hτI t ht)) (fun t ht ↦ hκ₀ _ (hτI t ht)) hw hg_eq hbdd hs
    (mul_nonneg (abs_nonneg _) (hP₁0 _ (hτI _ hs))) (fun t ht ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK₁le _ (hτI _ hs) _ (T.mapsTo_Ioi hs ht))
        (abs_nonneg _)) (hg_d _ hs)
  rw [hwint _ hs, hτ] at h1 h2
  rw [div_le_iff₀ (hP₀pos ξ hξ)] at h1
  exact ⟨by rw [Function.comp_apply]; linarith, hderiv ξ hξ _ (h2.trans_eq (by ring))⟩

/-- **Olver's sharpened weighted Volterra theorem** (Olver, Chapter 6, Theorem 10.2). Under the
hypotheses of `exists_weightedVolterra_solution` with `φ = ψ₀` and `P₀ > 0`, the equation
`h ξ = ∫ v in (a, ξ), K ξ v • ψ₀ v • (J v + h v)` has a solution `h`, continuously differentiable
on `I`, with `‖h ξ‖ ≤ P₀ ξ * (κ / κ₀) * (exp (κ₀ * Ψ₀ ξ) - 1)` and
`‖h' ξ‖ ≤ P₁ ξ * (κ / κ₀) * (exp (κ₀ * Ψ₀ ξ) - 1)`, where `Ψ₀ ξ = ∫ v in (a, ξ), ‖ψ₀ v‖`.
If `κ₀ ≤ 0`, the hypotheses force `Q = 0` on `I` and `κ₀ = 0`, and both bounds read `0`. -/
theorem exists_weightedVolterra_solution_of_eq {I : Set ℝ} (hI : IsOpen I)
    (hI' : I.OrdConnected) {K K₁ : ℝ → ℝ → ℂ} {J : ℝ → E} {ψ₀ : ℝ → ℂ} {P₀ P₁ Q : ℝ → ℝ}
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
