/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Bounded
import TauCeti.Topology.LimUnder

/-!
# The boundary function of a bounded holomorphic function on the upper half-plane

For `F : ℂ → ℂ`, the **boundary function** `F* = TauCeti.upperHalfPlaneBoundaryFun F` is the
nontangential limit of `F` at the points of `ℝ`: `F*(x)` is the limit of `F(z)` as `z → x`
through the cone `Γ¹(x) = {z : |Re z - x| < Im z}` (`TauCeti.nontangentialFilter 1 x`), where
that limit exists. It is the limit through cones of every aperture `α ≥ 1` wherever that exists
(`TauCeti.upperHalfPlaneBoundaryFun_eq_of_tendsto`).

For `F` holomorphic and bounded on `ℂ₊`, by `‖F‖ ≤ S` say:

* `F = P[w]` for a bounded measurable `w`
  (`TauCeti.exists_eq_upperHalfPlanePoissonIntegralFun_of_norm_le`), and Fatou's theorem for
  `w ∈ L¹(Π)` (`TauCeti.ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegralFun`) gives,
  for almost every `x`, `F → F*(x)` nontangentially through cones of every aperture
  (`TauCeti.ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun`), and `F* = w` almost
  everywhere.
* Hence `F = P[F*]` on `ℂ₊`
  (`TauCeti.eq_upperHalfPlanePoissonIntegralFun_upperHalfPlaneBoundaryFun`) and `‖F*‖ ≤ S`
  almost everywhere (`TauCeti.ae_norm_upperHalfPlaneBoundaryFun_le`), so
  `‖F*‖_∞ ≤ sup_{ℂ₊} ‖F‖`; conversely an almost everywhere bound of `F*` bounds `F` on `ℂ₊`
  (`DifferentiableOn.norm_le_of_ae_norm_upperHalfPlaneBoundaryFun_le`). In particular `F* ∈ L^∞(ℝ)`
  (`TauCeti.memLp_top_upperHalfPlaneBoundaryFun`) and `F* ∈ L¹(Π)`
  (`TauCeti.integrable_upperHalfPlanePoissonMeasure_upperHalfPlaneBoundaryFun`), with
  `∫ F* dΠ = π F(i)` (`TauCeti.integral_upperHalfPlanePoissonMeasure_upperHalfPlaneBoundaryFun`).
  Also `|F* - c|² ∈ L¹(Π)` for every constant `c`
  (`TauCeti.integrable_upperHalfPlanePoissonMeasure_norm_upperHalfPlaneBoundaryFun_sub_sq`).
  If `‖F‖ ≤ 1`, then `∫ |F* - 1|² dΠ ≤ 2π (1 - Re F(i))`
  (`TauCeti.integral_upperHalfPlanePoissonMeasure_norm_upperHalfPlaneBoundaryFun_sub_one_sq_le`),
  so `F*` is close to `1` in `L²(Π)` when `F(i)` is close to `1`.
* `F ↦ F*` is linear and multiplicative almost everywhere on bounded holomorphic functions
  (`TauCeti.upperHalfPlaneBoundaryFun_add_ae_eq`, `TauCeti.upperHalfPlaneBoundaryFun_smul_ae_eq`,
  `TauCeti.upperHalfPlaneBoundaryFun_mul_ae_eq`).
* Under an affine map `z ↦ a + b z`, `b > 0`, the boundary function of `w ↦ F(a + b w)` is
  `x ↦ F*(a + b x)` almost everywhere (`TauCeti.upperHalfPlaneBoundaryFun_comp_add_mul_ae_eq`).

If `F` is continuous at `x` within the closed half-plane, then `F*(x) = F(x)`
(`TauCeti.upperHalfPlaneBoundaryFun_eq_of_continuousWithinAt`); in particular the boundary
function of a constant is that constant.

## References

* J. B. Garnett, *Bounded Analytic Functions*, revised 1st ed., Springer (2007), Chapter I, §§3-5.
-/

public section

noncomputable section

namespace TauCeti

open Complex MeasureTheory Filter Set Topology
open scoped Real
open UpperHalfPlane (upperHalfPlaneSet)

/-- The **boundary function** `F*` of `F : ℂ → ℂ` on the upper half-plane: `F*(x)` is the
nontangential limit of `F` at `x ∈ ℝ` through the cone `|Re z - x| < Im z`, where it exists (and
an arbitrary value otherwise). -/
def upperHalfPlaneBoundaryFun (F : ℂ → ℂ) (x : ℝ) : ℂ :=
  limUnder (nontangentialFilter 1 x) F

/-- The defining formula of `TauCeti.upperHalfPlaneBoundaryFun`. -/
theorem upperHalfPlaneBoundaryFun_def (F : ℂ → ℂ) (x : ℝ) :
    upperHalfPlaneBoundaryFun F x = limUnder (nontangentialFilter 1 x) F :=
  (rfl)

/-- The boundary function is the nontangential limit through cones of any aperture `α ≥ 1`,
where that limit exists. -/
theorem upperHalfPlaneBoundaryFun_eq_of_tendsto {F : ℂ → ℂ} {α x : ℝ} {L : ℂ} (hα : 1 ≤ α)
    (hF : Tendsto F (nontangentialFilter α x) (𝓝 L)) : upperHalfPlaneBoundaryFun F x = L :=
  haveI := nontangentialFilter_neBot one_pos x
  (hF.mono_left (nontangentialFilter_mono hα x)).limUnder_eq

/-- At a point where `F` is continuous within the closed half-plane, its boundary function is its
value. -/
theorem upperHalfPlaneBoundaryFun_eq_of_continuousWithinAt {F : ℂ → ℂ} {x : ℝ}
    (hF : ContinuousWithinAt F {z | 0 ≤ z.im} x) : upperHalfPlaneBoundaryFun F x = F x := by
  refine upperHalfPlaneBoundaryFun_eq_of_tendsto le_rfl (hF.tendsto.mono_left ?_)
  rw [nontangentialFilter_def]
  refine nhdsWithin_mono _ fun z hz ↦ ?_
  exact (mem_nontangentialCone.1 hz).1.le

/-- The boundary function of a function continuous on the closed half-plane is its restriction
to `ℝ`. -/
theorem upperHalfPlaneBoundaryFun_eq_of_continuousOn {F : ℂ → ℂ}
    (hF : ContinuousOn F {z | 0 ≤ z.im}) (x : ℝ) : upperHalfPlaneBoundaryFun F x = F x :=
  upperHalfPlaneBoundaryFun_eq_of_continuousWithinAt (hF x (by simp))

/-- The boundary function of a constant is that constant. -/
@[simp]
theorem upperHalfPlaneBoundaryFun_const (c : ℂ) (x : ℝ) :
    upperHalfPlaneBoundaryFun (fun _ ↦ c) x = c :=
  upperHalfPlaneBoundaryFun_eq_of_continuousOn continuousOn_const x

/-- If `F = G` on the upper half-plane, then `F* = G*`. -/
theorem upperHalfPlaneBoundaryFun_congr {F G : ℂ → ℂ} (h : EqOn F G upperHalfPlaneSet) :
    upperHalfPlaneBoundaryFun F = upperHalfPlaneBoundaryFun G := by
  funext x
  refine limUnder_congr ?_
  filter_upwards [eventually_nontangentialFilter_abs_re_sub_le 1 x one_pos] with z hz
  exact h hz.1

section Bounded

variable {F G : ℂ → ℂ} {S T : ℝ}

/-- For `F` bounded and holomorphic on `ℂ₊`, the density of a Poisson representation `F = P[w]` is
the boundary function, almost everywhere, and `F → F*(x)` nontangentially through cones of every
aperture for almost every `x`. -/
private theorem exists_ae_eq_upperHalfPlaneBoundaryFun
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S) :
    ∃ w : ℝ → ℂ, Measurable w ∧ Integrable w upperHalfPlanePoissonMeasure ∧
      (∀ z ∈ upperHalfPlaneSet, F z = upperHalfPlanePoissonIntegralFun w z) ∧
      ∀ᵐ x, upperHalfPlaneBoundaryFun F x = w x ∧
        ∀ α : ℝ, Tendsto F (nontangentialFilter α x) (𝓝 (w x)) := by
  obtain ⟨w, hwm, -, hwi, hFw⟩ := exists_eq_upperHalfPlanePoissonIntegralFun_of_norm_le hF hS
  refine ⟨w, hwm, hwi, hFw, ?_⟩
  filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlanePoissonIntegralFun hwi] with x hx
  have hlim (α : ℝ) : Tendsto F (nontangentialFilter α x) (𝓝 (w x)) := by
    refine (hx α).congr' ?_
    filter_upwards [eventually_nontangentialFilter_abs_re_sub_le α x one_pos] with z hz
    exact (hFw z hz.1).symm
  exact ⟨upperHalfPlaneBoundaryFun_eq_of_tendsto le_rfl (hlim 1), hlim⟩

/-- **Nontangential limits of bounded holomorphic functions.** If `F` is holomorphic and bounded
on `ℂ₊`, then for almost every `x ∈ ℝ`, `F(z) → F*(x)` as `z → x` nontangentially, through cones
of every aperture. -/
theorem ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S) :
    ∀ᵐ x, ∀ α : ℝ, Tendsto F (nontangentialFilter α x) (𝓝 (upperHalfPlaneBoundaryFun F x)) := by
  obtain ⟨w, -, -, -, hw⟩ := exists_ae_eq_upperHalfPlaneBoundaryFun hF hS
  filter_upwards [hw] with x hx
  rw [hx.1]
  exact hx.2

/-- The boundary function of a bounded holomorphic function on `ℂ₊` is almost everywhere strongly
measurable. -/
theorem aestronglyMeasurable_upperHalfPlaneBoundaryFun
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S) :
    AEStronglyMeasurable (upperHalfPlaneBoundaryFun F) := by
  obtain ⟨w, hwm, -, -, hw⟩ := exists_ae_eq_upperHalfPlaneBoundaryFun hF hS
  exact hwm.aestronglyMeasurable.congr (hw.mono fun x hx ↦ hx.1.symm)

/-- **The boundary function is bounded by the supremum**: if `‖F‖ ≤ S` on `ℂ₊` for a holomorphic
`F`, then `‖F*‖ ≤ S` almost everywhere. -/
theorem ae_norm_upperHalfPlaneBoundaryFun_le (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S) :
    ∀ᵐ x, ‖upperHalfPlaneBoundaryFun F x‖ ≤ S := by
  filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun hF hS] with x hx
  have := nontangentialFilter_neBot one_pos x
  refine le_of_tendsto (hx 1).norm ?_
  filter_upwards [eventually_nontangentialFilter_abs_re_sub_le 1 x one_pos] with z hz
  exact hS z hz.1

/-- **The boundary function is essentially bounded**: for `F` bounded and holomorphic on `ℂ₊`,
`F* ∈ L^∞(ℝ)`. -/
theorem memLp_top_upperHalfPlaneBoundaryFun (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S) : MemLp (upperHalfPlaneBoundaryFun F) ⊤ :=
  memLp_top_of_bound (aestronglyMeasurable_upperHalfPlaneBoundaryFun hF hS) S
    (ae_norm_upperHalfPlaneBoundaryFun_le hF hS)

/-- The boundary function of a bounded holomorphic function on `ℂ₊` is integrable for the Poisson
measure `dx / (1 + x ^ 2)`. -/
theorem integrable_upperHalfPlanePoissonMeasure_upperHalfPlaneBoundaryFun
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S) :
    Integrable (upperHalfPlaneBoundaryFun F) upperHalfPlanePoissonMeasure := by
  obtain ⟨w, -, hwi, -, hw⟩ := exists_ae_eq_upperHalfPlaneBoundaryFun hF hS
  exact hwi.congr (upperHalfPlanePoissonMeasure_absolutelyContinuous.ae_le
    (hw.mono fun x hx ↦ hx.1.symm))

/-- **A bounded holomorphic function is the Poisson integral of its boundary function**:
`F = P[F*]` on `ℂ₊`. -/
theorem eq_upperHalfPlanePoissonIntegralFun_upperHalfPlaneBoundaryFun
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    F z = upperHalfPlanePoissonIntegralFun (upperHalfPlaneBoundaryFun F) z := by
  obtain ⟨w, -, -, hFw, hw⟩ := exists_ae_eq_upperHalfPlaneBoundaryFun hF hS
  rw [hFw z hz]
  exact upperHalfPlanePoissonIntegralFun_congr_ae (hw.mono fun x hx ↦ hx.1.symm) z

/-- A bounded holomorphic function on `ℂ₊` is bounded by any almost everywhere bound of its
boundary function, because it is the Poisson integral of the latter. Conversely see
`TauCeti.ae_norm_upperHalfPlaneBoundaryFun_le`. -/
theorem _root_.DifferentiableOn.norm_le_of_ae_norm_upperHalfPlaneBoundaryFun_le
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S)
    (hT : ∀ᵐ x, ‖upperHalfPlaneBoundaryFun F x‖ ≤ T) {z : ℂ} (hz : 0 < z.im) : ‖F z‖ ≤ T := by
  rw [eq_upperHalfPlanePoissonIntegralFun_upperHalfPlaneBoundaryFun hF hS hz,
    upperHalfPlanePoissonIntegralFun_def]
  refine (norm_integral_le_of_norm_le
    ((isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z).mul_const T)
    (hT.mono fun x hx ↦ ?_)).trans_eq ?_
  · have h0 := upperHalfPlanePoissonKernel_nonneg hz.le x
    rw [norm_smul, Real.norm_of_nonneg h0]
    gcongr
  · rw [integral_mul_const, integral_upperHalfPlanePoissonKernel hz, one_mul]

/-- The integral of the boundary function `F*` of a bounded holomorphic function `F` on `ℂ₊`
against the Poisson measure `Π = dx / (1 + x ^ 2)` is `π F(i)`. -/
theorem integral_upperHalfPlanePoissonMeasure_upperHalfPlaneBoundaryFun
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S) :
    ∫ x, upperHalfPlaneBoundaryFun F x ∂upperHalfPlanePoissonMeasure = π * F I := by
  rw [eq_upperHalfPlanePoissonIntegralFun_upperHalfPlaneBoundaryFun hF hS (z := I) (by simp),
    upperHalfPlanePoissonIntegralFun_def, upperHalfPlanePoissonMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 + x ^ 2)⁻¹),
    upperHalfPlanePoissonKernel_I, Complex.real_smul, mul_inv, ofReal_mul, ofReal_inv]
  field_simp

/-- If `F` is holomorphic and bounded on `ℂ₊`, then `|F* - c|²` is integrable for the Poisson
measure `Π = dx / (1 + x ^ 2)`, for every constant `c`. -/
theorem integrable_upperHalfPlanePoissonMeasure_norm_upperHalfPlaneBoundaryFun_sub_sq
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S)
    (c : ℂ) :
    Integrable (fun x ↦ ‖upperHalfPlaneBoundaryFun F x - c‖ ^ 2) upperHalfPlanePoissonMeasure := by
  refine Integrable.of_bound ((((aestronglyMeasurable_upperHalfPlaneBoundaryFun hF hS).mono_ac
    upperHalfPlanePoissonMeasure_absolutelyContinuous).sub aestronglyMeasurable_const).norm.pow
      2) ((S + ‖c‖) ^ 2) ?_
  filter_upwards [upperHalfPlanePoissonMeasure_absolutelyContinuous.ae_le
    (ae_norm_upperHalfPlaneBoundaryFun_le hF hS)] with x hx
  rw [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by gcongr)) 2

/-- If `F` is holomorphic on `ℂ₊` with `‖F‖ ≤ 1`, then its boundary function satisfies
`∫ |F* - 1|² dΠ ≤ 2π (1 - Re F(i))` for the Poisson measure `Π = dx / (1 + x ^ 2)`. -/
theorem integral_upperHalfPlanePoissonMeasure_norm_upperHalfPlaneBoundaryFun_sub_one_sq_le
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ 1) :
    ∫ x, ‖upperHalfPlaneBoundaryFun F x - 1‖ ^ 2 ∂upperHalfPlanePoissonMeasure ≤
      2 * π * (1 - (F I).re) := by
  have hi := integrable_upperHalfPlanePoissonMeasure_upperHalfPlaneBoundaryFun hF hS
  have hre : Integrable (fun x ↦ (upperHalfPlaneBoundaryFun F x).re)
      upperHalfPlanePoissonMeasure := hi.re
  have hg : Integrable (fun x ↦ 2 * (1 - (upperHalfPlaneBoundaryFun F x).re))
      upperHalfPlanePoissonMeasure := ((integrable_const 1).sub hre).const_mul 2
  -- `|w - 1|² = 1 - 2 Re w + |w|² ≤ 2 (1 - Re w)` when `|w| ≤ 1`
  have hpt : ∀ᵐ x ∂upperHalfPlanePoissonMeasure,
      ‖upperHalfPlaneBoundaryFun F x - 1‖ ^ 2 ≤ 2 * (1 - (upperHalfPlaneBoundaryFun F x).re) := by
    filter_upwards [upperHalfPlanePoissonMeasure_absolutelyContinuous.ae_le
      (ae_norm_upperHalfPlaneBoundaryFun_le hF hS)] with x hx
    have h1 := pow_le_one₀ (norm_nonneg _) hx (n := 2)
    rw [Complex.sq_norm, Complex.normSq_apply] at h1 ⊢
    simp only [sub_re, one_re, sub_im, one_im, sub_zero]
    nlinarith
  calc ∫ x, ‖upperHalfPlaneBoundaryFun F x - 1‖ ^ 2 ∂upperHalfPlanePoissonMeasure
      ≤ ∫ x, 2 * (1 - (upperHalfPlaneBoundaryFun F x).re) ∂upperHalfPlanePoissonMeasure :=
        integral_mono_ae
          (integrable_upperHalfPlanePoissonMeasure_norm_upperHalfPlaneBoundaryFun_sub_sq hF hS 1)
          hg hpt
    _ = 2 * π * (1 - (F I).re) := by
        have h : ∫ x, (upperHalfPlaneBoundaryFun F x).re ∂upperHalfPlanePoissonMeasure =
            π * (F I).re := by
          simpa [integral_upperHalfPlanePoissonMeasure_upperHalfPlaneBoundaryFun hF hS] using
            integral_re hi
        simp only [integral_const_mul, integral_sub (integrable_const 1) hre, h, integral_const,
          upperHalfPlanePoissonMeasure_real_univ, smul_eq_mul]
        ring

/-- On bounded holomorphic functions, `F ↦ F*` is additive almost everywhere. -/
theorem upperHalfPlaneBoundaryFun_add_ae_eq (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S) (hG : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hT : ∀ z ∈ upperHalfPlaneSet, ‖G z‖ ≤ T) :
    upperHalfPlaneBoundaryFun (F + G) =ᵐ[volume]
      upperHalfPlaneBoundaryFun F + upperHalfPlaneBoundaryFun G := by
  filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun hF hS,
    ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun hG hT] with x hFx hGx
  exact upperHalfPlaneBoundaryFun_eq_of_tendsto le_rfl ((hFx 1).add (hGx 1))

/-- On bounded holomorphic functions, `F ↦ F*` is multiplicative almost everywhere. -/
theorem upperHalfPlaneBoundaryFun_mul_ae_eq (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S) (hG : DifferentiableOn ℂ G upperHalfPlaneSet)
    (hT : ∀ z ∈ upperHalfPlaneSet, ‖G z‖ ≤ T) :
    upperHalfPlaneBoundaryFun (F * G) =ᵐ[volume]
      upperHalfPlaneBoundaryFun F * upperHalfPlaneBoundaryFun G := by
  filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun hF hS,
    ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun hG hT] with x hFx hGx
  exact upperHalfPlaneBoundaryFun_eq_of_tendsto le_rfl ((hFx 1).mul (hGx 1))

/-- On bounded holomorphic functions, `F ↦ F*` commutes with scalar multiplication almost
everywhere. -/
theorem upperHalfPlaneBoundaryFun_smul_ae_eq (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S) (c : ℂ) :
    upperHalfPlaneBoundaryFun (c • F) =ᵐ[volume] c • upperHalfPlaneBoundaryFun F := by
  filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun hF hS] with x hFx
  exact upperHalfPlaneBoundaryFun_eq_of_tendsto le_rfl ((hFx 1).const_smul c)

/-- **Boundary functions under affine maps.** If `F` is holomorphic and bounded on `ℂ₊` and
`b > 0`, then the boundary function of `w ↦ F(a + b w)` is `x ↦ F*(a + b x)` almost everywhere. -/
theorem upperHalfPlaneBoundaryFun_comp_add_mul_ae_eq (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hS : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ S) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    upperHalfPlaneBoundaryFun (fun w ↦ F ((a : ℂ) + b * w)) =ᵐ[volume]
      fun x ↦ upperHalfPlaneBoundaryFun F (a + b * x) := by
  -- `x ↦ a + b x` pulls almost-everywhere statements back to almost-everywhere statements
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ a + b * x) :=
    (measurePreserving_add_left volume a).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hb.ne')
  filter_upwards [hqmp.ae (ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun hF hS)]
    with x hx
  exact upperHalfPlaneBoundaryFun_eq_of_tendsto le_rfl
    ((hx 1).comp (tendsto_add_mul_nontangentialFilter a hb 1 x))

end Bounded

end TauCeti
