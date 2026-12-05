/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.Rotation
public import TauCeti.Analysis.Sobolev.Strip.Planar
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The cylinder `W^{1,p}` in planar coordinates, across the seam

The Sobolev space `W^{1,p}(ℝ × S¹, V)` of the cylinder (`TauCeti.CylinderSobolev.W1p V p`) carries
a translation-invariant norm: its elements are `Lᵖ` jets `(ξ, ξ_s, ξ_t)` on the fundamental domain
`ℝ × [0, 1]`. The planar Cauchy–Riemann theory works instead with the real-valued Sobolev spaces
`W^{1,p}(Ω)` of open subsets `Ω` of `ℂ`, reading a vector-valued map one continuous linear
functional at a time. This file compares the two in the coordinate `z = s + i t`, on every band
`{a < Im z < a + 1}` of height one (`TauCeti.CylinderSobolev.complexOpenBand a`). Such a band
covers the circle once, cut at the angle `a` rather than at the seam `t = 0` of the fundamental
domain, so every disc of radius at most `1/2` of the cylinder lies in one of them.

* **Free boundary values.** A test section of the cylinder is a test section of the strip with
  no boundary condition, so `W^{1,p}` of the cylinder is a closed subspace of the strip space
  `TauCeti.StripSobolev.W1p ⊤ ⊤ p`, with the same norm
  (`TauCeti.CylinderSobolev.W1p_le_stripW1p`, `TauCeti.CylinderSobolev.toStripW1p`).
* **Readings across the seam.** For a functional `ℓ` on `V`, the reading
  `z ↦ ℓ (ξ (Re z, fract (Im z)))` of `x = (ξ, ξ_s, ξ_t)` on the band is an element
  `TauCeti.CylinderSobolev.bandW1pL a ℓ x` of `W^{1,p}` of the band, with weak gradient
  `ℓ ξ_s + i ℓ ξ_t` at `(Re z, fract (Im z))`
  (`TauCeti.CylinderSobolev.value_bandW1pL_ae`, `TauCeti.CylinderSobolev.gradient_bandW1pL_ae`).
  It is the planar reading of the strip (`TauCeti.StripSobolev.planarW1pL`) of the rotation of `x`
  by `a` (`TauCeti.CylinderSobolev.rotate`), translated from the open strip `{0 < Im z < 1}` to
  the band. In particular the reading has no jump across the line `Im z = n`, `n ∈ ℤ`, where
  the band crosses the seam: it is weakly differentiable on the whole band.
* **Norm equivalence, uniformly in the angle.** The reading has norm at most `3 ‖ℓ‖ ‖x‖`
  (`TauCeti.CylinderSobolev.norm_bandW1pL_apply_le`). Conversely, if finitely many functionals
  `ℓ i` control the norm of `V`, `‖v‖ ≤ C ∑ i |ℓ i v|`, then
  `‖x‖ ≤ C ∑ i ‖bandW1pL a (ℓ i) x‖` (`TauCeti.CylinderSobolev.norm_le_mul_sum_norm_bandW1pL`).
  Both constants are independent of `a`, so the translation-invariant norm of the cylinder is
  equivalent to the planar norm of its readings on any band, and a norm built from one fixed
  chart of the circle would not have this uniformity.

## Main definitions

* `TauCeti.CylinderSobolev.toStripW1p`: `W^{1,p}` of the cylinder inside the strip space with free
  boundary values.
* `TauCeti.CylinderSobolev.complexOpenBand a`: the band `{a < Im z < a + 1}` of `ℂ`.
* `TauCeti.CylinderSobolev.bandW1pL a ℓ`: the reading of a cylinder section by `ℓ` on that band.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix B.1
  (Sobolev spaces on surfaces).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace Complex
open scoped ENNReal NNReal

namespace TauCeti.CylinderSobolev

open StripSobolev (stripMeasure jetClosure_mono complexOpenStrip
  measurePreserving_equivRealProdCLM_complexOpenStrip planarW1pL)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The cylinder inside the strip -/

/-- A test section of the cylinder is a test section of the strip with no boundary condition. -/
theorem testSection_le_stripTestSection :
    testSection V ≤ StripSobolev.testSection (⊤ : Submodule ℝ V) ⊤ := fun _ hξ ↦
  let ⟨h2, _, hR⟩ := mem_testSection_iff.1 hξ
  StripSobolev.mem_testSection_iff.2 ⟨h2, fun _ ↦ trivial, fun _ ↦ trivial, hR⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (V p) in
/-- **`W^{1,p}` of the cylinder lies in `W^{1,p}` of the strip with free boundary values**: both
are closures of jets in `Lᵖ(ℝ × [0, 1], V × V × V)`, of fewer test sections for the cylinder. -/
theorem W1p_le_stripW1p : W1p V p ≤ StripSobolev.W1p (⊤ : Submodule ℝ V) ⊤ p :=
  jetClosure_mono testSection_le_stripTestSection

variable (V p) in
/-- The inclusion of `W^{1,p}` of the cylinder into `W^{1,p}` of the strip with free boundary
values (`TauCeti.CylinderSobolev.W1p_le_stripW1p`), as a linear isometry. -/
def toStripW1p : W1p V p →ₗᵢ[ℝ] StripSobolev.W1p (⊤ : Submodule ℝ V) ⊤ p where
  toLinearMap := Submodule.inclusion (W1p_le_stripW1p V p)
  norm_map' _ := rfl

/-- The inclusion into the strip space does not change the `Lᵖ` jet. -/
@[simp]
theorem coe_toStripW1p (x : W1p V p) :
    (toStripW1p V p x : Lp (V × V × V) p stripMeasure) = x :=
  (rfl)

/-! ### Bands of height one -/

/-- The open band `{z | a < Im z < a + 1}` of the complex plane, which covers the circle of the
cylinder `ℝ × S¹` once in the coordinate `z = s + i t`. -/
def complexOpenBand (a : ℝ) : Opens ℂ :=
  ⟨im ⁻¹' Ioo a (a + 1), isOpen_Ioo.preimage continuous_im⟩

@[simp]
theorem mem_complexOpenBand {a : ℝ} {z : ℂ} : z ∈ complexOpenBand a ↔ a < z.im ∧ z.im < a + 1 :=
  Iff.rfl

/-- The translation `z ↦ z - a i`, which carries the band `{a < Im z < a + 1}` onto the open strip
`{0 < Im z < 1}`. -/
private def bandToStrip (a : ℝ) : ℂ ≃ᵃⁱ[ℝ] ℂ :=
  AffineIsometryEquiv.constVAdd ℝ ℂ (-(a * I))

private theorem bandToStrip_apply (a : ℝ) (z : ℂ) : bandToStrip a z = -(a * I) + z :=
  (rfl)

private theorem coe_complexOpenBand_eq_preimage (a : ℝ) :
    (complexOpenBand a : Set ℂ) = bandToStrip a ⁻¹' complexOpenStrip := by
  ext z
  simp only [SetLike.mem_coe, mem_complexOpenBand, mem_preimage, bandToStrip_apply,
    StripSobolev.mem_complexOpenStrip, add_im, neg_im, mul_im, ofReal_re, I_im, mul_one,
    ofReal_im, I_re, mul_zero, add_zero]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The translation `z ↦ z - a i` carries Lebesgue measure on the band to Lebesgue measure on the
open strip. -/
private theorem measurePreserving_bandToStrip (a : ℝ) :
    MeasurePreserving (bandToStrip a) (volume.restrict (complexOpenBand a))
      (volume.restrict (complexOpenStrip : Set ℂ)) := by
  rw [coe_complexOpenBand_eq_preimage]
  exact (bandToStrip a).measurePreserving.restrict_preimage complexOpenStrip.isOpen.measurableSet

/-- After the translation `z ↦ z - a i` and the rotation by `a`, a point of the band is read at
`(Re z, fract (Im z))`. -/
private theorem rotateStripMap_equivRealProdCLM_bandToStrip (a : ℝ) (z : ℂ) :
    rotateStripMap a (equivRealProdCLM (bandToStrip a z)) = (z.re, Int.fract z.im) := by
  simp [bandToStrip_apply]

/-- Almost everywhere on the band, the rotated section, read at the translated point, is the
section read at `(Re z, fract (Im z))`. -/
private theorem ae_rotate_equivRealProdCLM_bandToStrip (a : ℝ) (x : W1p V p) :
    ∀ᵐ z ∂volume.restrict (complexOpenBand a),
      (rotate V p a x : Lp (V × V × V) p stripMeasure) (equivRealProdCLM (bandToStrip a z)) =
        (x : Lp (V × V × V) p stripMeasure) (z.re, Int.fract z.im) := by
  have hmp := measurePreserving_equivRealProdCLM_complexOpenStrip.comp
    (measurePreserving_bandToStrip a)
  filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_rotate a x)] with z hz
  simp only [Function.comp_apply] at hz
  rw [hz, ← rotateStripMap_apply, rotateStripMap_equivRealProdCLM_bandToStrip]

/-! ### Readings across the seam -/

variable [CompleteSpace V]

/-- **The reading of a cylinder section on a band.** For `a : ℝ` and a continuous linear
functional `ℓ` on `V`, the map sending `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}(ℝ × S¹, V)` to
`z ↦ ℓ (ξ (Re z, fract (Im z)))` on the band `{a < Im z < a + 1}`, an element of `W^{1,p}` of
that planar domain with weak gradient `ℓ ξ_s + i ℓ ξ_t` at `(Re z, fract (Im z))`
(`TauCeti.CylinderSobolev.value_bandW1pL_ae`, `TauCeti.CylinderSobolev.gradient_bandW1pL_ae`).
Its norm is at most `3 ‖ℓ‖` (`TauCeti.CylinderSobolev.norm_bandW1pL_apply_le`). -/
def bandW1pL (a : ℝ) (ℓ : V →L[ℝ] ℝ) : W1p V p →L[ℝ] TauCeti.W1p volume (complexOpenBand a) p :=
  (TauCeti.W1p.compAffineIsometryEquivL (bandToStrip a) (coe_complexOpenBand_eq_preimage a)).comp
    ((planarW1pL ⊤ ⊤ p ℓ).comp ((toStripW1p V p).toContinuousLinearMap.comp
      (rotate V p a).toLinearIsometry.toContinuousLinearMap))

/-- The reading on the band is the planar reading of the rotated section, translated from the
open strip to the band. -/
private theorem bandW1pL_apply (a : ℝ) (ℓ : V →L[ℝ] ℝ) (x : W1p V p) :
    bandW1pL a ℓ x = TauCeti.W1p.compAffineIsometryEquivL (bandToStrip a)
      (coe_complexOpenBand_eq_preimage a) (planarW1pL ⊤ ⊤ p ℓ (toStripW1p V p (rotate V p a x))) :=
  (rfl)

/-- The value of the reading `TauCeti.CylinderSobolev.bandW1pL a ℓ` of `x = (ξ, ξ_s, ξ_t)` is
`z ↦ ℓ (ξ (Re z, fract (Im z)))` on the band. -/
theorem value_bandW1pL_ae (a : ℝ) (ℓ : V →L[ℝ] ℝ) (x : W1p V p) :
    TauCeti.W1p.value (bandW1pL a ℓ x) =ᵐ[volume.restrict (complexOpenBand a)]
      fun z ↦ ℓ ((x : Lp (V × V × V) p stripMeasure) (z.re, Int.fract z.im)).1 := by
  filter_upwards [TauCeti.W1p.value_compAffineIsometryEquivL_ae (bandToStrip a)
      (coe_complexOpenBand_eq_preimage a) (planarW1pL ⊤ ⊤ p ℓ (toStripW1p V p (rotate V p a x))),
    (measurePreserving_bandToStrip a).quasiMeasurePreserving.ae_eq_comp
      (StripSobolev.value_planarW1pL_ae ℓ (toStripW1p V p (rotate V p a x))),
    ae_rotate_equivRealProdCLM_bandToStrip a x] with z h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂
  rw [bandW1pL_apply, h₁, h₂, coe_toStripW1p, ← equivRealProdCLM_apply, h₃]

/-- The weak gradient of the reading `TauCeti.CylinderSobolev.bandW1pL a ℓ` of
`x = (ξ, ξ_s, ξ_t)` is `z ↦ ℓ ξ_s + i ℓ ξ_t` at `(Re z, fract (Im z))` on the band. -/
theorem gradient_bandW1pL_ae (a : ℝ) (ℓ : V →L[ℝ] ℝ) (x : W1p V p) :
    TauCeti.W1p.gradient (bandW1pL a ℓ x) =ᵐ[volume.restrict (complexOpenBand a)]
      fun z ↦ ⟨ℓ ((x : Lp (V × V × V) p stripMeasure) (z.re, Int.fract z.im)).2.1,
        ℓ ((x : Lp (V × V × V) p stripMeasure) (z.re, Int.fract z.im)).2.2⟩ := by
  filter_upwards [TauCeti.W1p.gradient_compAffineIsometryEquivL_ae (bandToStrip a)
      (coe_complexOpenBand_eq_preimage a) (planarW1pL ⊤ ⊤ p ℓ (toStripW1p V p (rotate V p a x))),
    (measurePreserving_bandToStrip a).quasiMeasurePreserving.ae_eq_comp
      (StripSobolev.gradient_planarW1pL_ae ℓ (toStripW1p V p (rotate V p a x))),
    ae_rotate_equivRealProdCLM_bandToStrip a x] with z h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂
  rw [bandW1pL_apply, h₁, h₂, coe_toStripW1p, ← equivRealProdCLM_apply, h₃]
  -- The linear part of a translation is the identity.
  rfl

/-- The reading on a band by `ℓ` is bounded by `3 ‖ℓ‖`, uniformly in the band. -/
theorem norm_bandW1pL_apply_le (a : ℝ) (ℓ : V →L[ℝ] ℝ) (x : W1p V p) :
    ‖bandW1pL a ℓ x‖ ≤ 3 * ‖ℓ‖ * ‖x‖ := by
  rw [bandW1pL_apply]
  refine (TauCeti.W1p.norm_compAffineIsometryEquivL_le _ _ _).trans ?_
  refine (StripSobolev.norm_planarW1pL_apply_le ℓ _).trans_eq ?_
  rw [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]

/-- **The cylinder norm is controlled by the readings on any band.** If finitely many functionals
`ℓ i` control the norm of `V`, `‖v‖ ≤ C ∑ i |ℓ i v|` (as the real and imaginary parts of the
coordinates do on `ℂⁿ`), then `‖x‖ ≤ C ∑ i ‖bandW1pL a (ℓ i) x‖` for every `a`. Together with
`TauCeti.CylinderSobolev.norm_bandW1pL_apply_le` this says that the translation-invariant
`W^{1,p}` norm of the cylinder is equivalent to the planar `W^{1,p}` norm of the readings on any
band `{a < Im z < a + 1}`, with constants independent of `a`. -/
theorem norm_le_mul_sum_norm_bandW1pL (a : ℝ) {ι : Type*} [Fintype ι] (ℓ : ι → V →L[ℝ] ℝ)
    {C : ℝ≥0} (hC : ∀ v, ‖v‖ ≤ C * ∑ i, |ℓ i v|) (x : W1p V p) :
    ‖x‖ ≤ C * ∑ i, ‖bandW1pL a (ℓ i) x‖ := by
  have hsymm : (complexOpenStrip : Set ℂ) = (bandToStrip a).symm ⁻¹' complexOpenBand a := by
    ext z
    simp [coe_complexOpenBand_eq_preimage]
  -- Translating back from the band to the open strip recovers the planar reading.
  have hnorm (u : TauCeti.W1p volume complexOpenStrip p) :
      ‖u‖ ≤ ‖TauCeti.W1p.compAffineIsometryEquivL (bandToStrip a)
        (coe_complexOpenBand_eq_preimage a) u‖ := by
    conv_lhs => rw [← TauCeti.W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
      (bandToStrip a) (coe_complexOpenBand_eq_preimage a) hsymm u]
    exact TauCeti.W1p.norm_compAffineIsometryEquivL_le _ _ _
  rw [← LinearIsometryEquiv.norm_map (rotate V p a), ← LinearIsometry.norm_map (toStripW1p V p)]
  refine (StripSobolev.norm_le_mul_sum_norm_planarW1pL ℓ hC _).trans ?_
  gcongr with i
  rw [bandW1pL_apply]
  exact hnorm _

end TauCeti.CylinderSobolev
