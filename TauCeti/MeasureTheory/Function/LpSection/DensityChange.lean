/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Basic
public import TauCeti.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# The unitary change of density on `L²` sections

Let `E` be a vector bundle over `𝕜 = ℝ` or `ℂ` with continuous fibre norms, `μ` a measure on the
base and `w : B → ℝ≥0∞` an almost everywhere measurable density with `0 < w < ∞` almost everywhere.
Multiplication by `√w` is a linear isometric equivalence

`L²(E, w μ) ≃ₗᵢ L²(E, μ)`, `s ↦ √w s`

(`TauCeti.LpSection.sqrtWithDensityEquiv`), with inverse multiplication by `(√w)⁻¹`. Neither `w` nor
`w⁻¹` is assumed to be bounded, so multiplication by `√w` need not preserve either of the two
spaces. The measures `μ` and `w μ` are mutually absolutely continuous
(`MeasureTheory.withDensity_absolutelyContinuous` and
`MeasureTheory.withDensity_absolutelyContinuous'`), so neither equality almost everywhere nor
almost everywhere strong measurability of sections
(`TauCeti.aestronglyMeasurableSection_withDensity_iff`) depends on which of them is used.

More generally, an almost everywhere nonzero measurable multiplier `g : B → 𝕜` gives the isometric
equivalence `s ↦ g s` from `L²(E, |g|² μ)` onto `L²(E, μ)`
(`TauCeti.LpSection.aeSMulWithDensityEquiv`). For a smooth nowhere vanishing `g` this is
`TauCeti.LpSection.smulWithDensityEquiv`. For functions in place of sections, the isometry of a real
weight is `TauCeti.weightL2Isometry`.

## Main definitions

* `TauCeti.LpSection.aeSMulWithDensityEquiv`: multiplication by `g`, as a linear isometric
  equivalence `L²(E, |g|² μ) ≃ₗᵢ L²(E, μ)`.
* `TauCeti.LpSection.sqrtWithDensityEquiv`: multiplication by `√w`, as a linear isometric
  equivalence `L²(E, w μ) ≃ₗᵢ L²(E, μ)`.

## Main results

* `TauCeti.eLpNorm_norm_smul_eq_eLpNorm_withDensity`: the seminorm identity behind both.
* `TauCeti.LpSection.coeFn_sqrtWithDensityEquiv`,
  `TauCeti.LpSection.coeFn_sqrtWithDensityEquiv_symm`: representatives of the images.
* `TauCeti.LpSection.sqrtWithDensityEquiv_mk`, `TauCeti.LpSection.sqrtWithDensityEquiv_symm_mk`:
  the values on classes of sections.
* `TauCeti.integral_norm_sq_sqrt_smul`, `TauCeti.integral_inner_sqrt_smul`: the identities
  `∫ ‖√w s‖² dμ = ∫ ‖s‖² d(w μ)` and `∫ ⟪√w s, √w t⟫ dμ = ∫ ⟪s, t⟫ d(w μ)`.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., §10.2.3, for the comparison
  of the `L²` spaces of sections for two densities.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {𝕜 B F : Type*} [RCLike 𝕜] [MeasurableSpace B] {μ ν : Measure B}

section Seminorm

variable {E : B → Type*} [∀ x, SeminormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] {g : B → 𝕜}

/-- **Seminorm identity.** The `L²(μ)` seminorm of the fibre norm of `g s` is the `L²(|g|² μ)`
seminorm of the fibre norm of `s`. The section `s` need not be measurable: both sides are infinite
if its norm is not almost everywhere strongly measurable for `|g|² μ`. -/
theorem eLpNorm_norm_smul_eq_eLpNorm_withDensity (hg : AEStronglyMeasurable g μ) (s : ∀ x, E x) :
    eLpNorm (fun x ↦ ‖g x • s x‖) 2 μ =
      eLpNorm (fun x ↦ ‖s x‖) 2 (μ.withDensity fun x ↦ ENNReal.ofReal (‖g x‖ ^ 2)) := by
  have hw : AEMeasurable (fun x ↦ ‖g x‖ ^ 2) μ := hg.norm.aemeasurable.pow_const 2
  -- A property holds almost everywhere for `|g|² μ` if it does for `μ` where `g` is nonzero.
  have hae (p : B → Prop) : (∀ᵐ x ∂μ.withDensity fun x ↦ ENNReal.ofReal (‖g x‖ ^ 2), p x) ↔
      ∀ᵐ x ∂μ, g x ≠ 0 → p x := by
    simp only [ae_withDensity_iff' hw.ennreal_ofReal, ne_eq, ENNReal.ofReal_eq_zero, not_le,
      sq_pos_iff, norm_eq_zero]
  by_cases hs : AEStronglyMeasurable (fun x ↦ ‖s x‖)
      (μ.withDensity fun x ↦ ENNReal.ofReal (‖g x‖ ^ 2))
  · obtain ⟨f, hf, hsf⟩ := hs
    have hgf : (fun x ↦ ‖g x • s x‖) =ᵐ[μ] fun x ↦ √(‖g x‖ ^ 2) • f x := by
      filter_upwards [(hae _).1 hsf] with x hx
      rw [norm_smul, Real.sqrt_sq (norm_nonneg _), smul_eq_mul]
      rcases eq_or_ne (g x) 0 with h₀ | h₀
      · rw [h₀, norm_zero, zero_mul, zero_mul]
      · rw [hx h₀]
    rw [eLpNorm_congr_ae hgf, eLpNorm_congr_ae hsf]
    exact eLpNorm_sqrt_smul_eq_eLpNorm_withDensity μ _ hw hf.aestronglyMeasurable
  · rw [eLpNorm_of_not_aestronglyMeasurable hs, eLpNorm_of_not_aestronglyMeasurable]
    refine fun h ↦ hs (((hg.norm.inv₀.mul h).mono_ac (withDensity_absolutelyContinuous _ _)).congr
      ((hae _).2 (.of_forall fun x hx ↦ ?_)))
    rw [Pi.mul_apply, Pi.inv_apply, norm_smul, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hx)]

/-- The norm of the section `g s` is square integrable for `μ` exactly when that of `s` is so for
`|g|² μ`. -/
theorem memLp_norm_smul_iff_withDensity (hg : AEStronglyMeasurable g μ) (s : ∀ x, E x) :
    MemLp (fun x ↦ ‖g x • s x‖) 2 μ ↔
      MemLp (fun x ↦ ‖s x‖) 2 (μ.withDensity fun x ↦ ENNReal.ofReal (‖g x‖ ^ 2)) := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_norm_smul_eq_eLpNorm_withDensity hg s]

/-- The norm of the section `g⁻¹ s` is square integrable for `|g|² μ` exactly when that of `s` is so
for `μ`, if `g` is nonzero almost everywhere. -/
theorem memLp_norm_inv_smul_iff_withDensity (hg : AEStronglyMeasurable g μ)
    (hg₀ : ∀ᵐ x ∂μ, g x ≠ 0) (s : ∀ x, E x) :
    MemLp (fun x ↦ ‖(g x)⁻¹ • s x‖) 2 (μ.withDensity fun x ↦ ENNReal.ofReal (‖g x‖ ^ 2)) ↔
      MemLp (fun x ↦ ‖s x‖) 2 μ := by
  rw [← memLp_norm_smul_iff_withDensity hg]
  exact memLp_congr_ae <| hg₀.mono fun x hx ↦ by simp only [smul_inv_smul₀ hx]

private theorem eLpNorm_smul_of_eq_withDensity (hg : AEStronglyMeasurable g μ)
    (hν : ν = μ.withDensity fun x ↦ ENNReal.ofReal (‖g x‖ ^ 2)) (s : ∀ x, E x) :
    eLpNorm (fun x ↦ ‖g x • s x‖) 2 μ = eLpNorm (fun x ↦ ‖s x‖) 2 ν := by
  rw [hν, eLpNorm_norm_smul_eq_eLpNorm_withDensity hg s]

private theorem eLpNorm_inv_smul_of_eq_withDensity (hg : AEStronglyMeasurable g μ)
    (hg₀ : ∀ᵐ x ∂μ, g x ≠ 0) (hν : ν = μ.withDensity fun x ↦ ENNReal.ofReal (‖g x‖ ^ 2))
    (s : ∀ x, E x) : eLpNorm (fun x ↦ ‖(g x)⁻¹ • s x‖) 2 ν = eLpNorm (fun x ↦ ‖s x‖) 2 μ := by
  rw [← eLpNorm_smul_of_eq_withDensity hg hν fun x ↦ (g x)⁻¹ • s x]
  refine eLpNorm_congr_ae (hg₀.mono fun x hx ↦ ?_)
  simp only [smul_smul, mul_inv_cancel₀ hx, one_smul]

end Seminorm

section Sections

variable [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

namespace LpSection

variable [OpensMeasurableSpace B] [SecondCountableTopology B] [ContinuousFiberNorm F E]

/-! ### Multiplication by a function which exchanges two seminorms -/

private theorem memLp_norm_smul {g : B → 𝕜}
    (h : ∀ s : ∀ x, E x,
      eLpNorm (fun x ↦ ‖g x • s x‖) 2 μ = eLpNorm (fun x ↦ ‖s x‖) 2 ν)
    (f : LpSection 𝕜 F E 2 ν) : MemLp (fun x ↦ ‖g x • f x‖) 2 μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, h f]
  exact f.memLp_norm.eLpNorm_lt_top

/-- Multiplication by `g` from `L²(E, ν)` to `L²(E, μ)`, as a linear map, when it takes the `L²(ν)`
seminorm to the `L²(μ)` seminorm. -/
private def smulₗ (g : B → 𝕜) (hg : AEStronglyMeasurable g μ) (hμν : μ ≪ ν)
    (h : ∀ s : ∀ x, E x,
      eLpNorm (fun x ↦ ‖g x • s x‖) 2 μ = eLpNorm (fun x ↦ ‖s x‖) 2 ν) :
    LpSection 𝕜 F E 2 ν →ₗ[𝕜] LpSection 𝕜 F E 2 μ where
  toFun f := mk (fun x ↦ g x • f x) (.smul hg (f.aestronglyMeasurableSection.mono_ac hμν))
    (memLp_norm_smul h f)
  map_add' f f' := by
    rw [mk_add, mk_eq_mk_iff]
    filter_upwards [(coeFn_add f f').filter_mono hμν.ae_le] with x hx
    rw [hx, smul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, mk_smul, mk_eq_mk_iff]
    filter_upwards [(coeFn_smul f c).filter_mono hμν.ae_le] with x hx
    rw [hx, smul_comm]

private theorem smulₗ_apply {g : B → 𝕜} (hg : AEStronglyMeasurable g μ) (hμν : μ ≪ ν)
    (h : ∀ s : ∀ x, E x,
      eLpNorm (fun x ↦ ‖g x • s x‖) 2 μ = eLpNorm (fun x ↦ ‖s x‖) 2 ν)
    (f : LpSection 𝕜 F E 2 ν) :
    smulₗ g hg hμν h f = mk (fun x ↦ g x • f x)
      (.smul hg (f.aestronglyMeasurableSection.mono_ac hμν)) (memLp_norm_smul h f) :=
  rfl

/-- Multiplication by `g` from `L²(E, ν)` to `L²(E, μ)`, as a linear isometry, when it takes the
`L²(ν)` seminorm to the `L²(μ)` seminorm. -/
private def smulₗᵢ (g : B → 𝕜) (hg : AEStronglyMeasurable g μ) (hμν : μ ≪ ν)
    (h : ∀ s : ∀ x, E x,
      eLpNorm (fun x ↦ ‖g x • s x‖) 2 μ = eLpNorm (fun x ↦ ‖s x‖) 2 ν) :
    LpSection 𝕜 F E 2 ν →ₗᵢ[𝕜] LpSection 𝕜 F E 2 μ where
  toLinearMap := smulₗ g hg hμν h
  norm_map' f := by
    rw [smulₗ_apply, norm_mk, norm_def, h f]

private theorem coeFn_smulₗᵢ {g : B → 𝕜} (hg : AEStronglyMeasurable g μ) (hμν : μ ≪ ν)
    (h : ∀ s : ∀ x, E x,
      eLpNorm (fun x ↦ ‖g x • s x‖) 2 μ = eLpNorm (fun x ↦ ‖s x‖) 2 ν)
    (f : LpSection 𝕜 F E 2 ν) : ∀ᵐ x ∂μ, smulₗᵢ g hg hμν h f x = g x • f x :=
  coeFn_mk (.smul hg (f.aestronglyMeasurableSection.mono_ac hμν)) (memLp_norm_smul h f)

/-- Multiplication by `g` followed by multiplication by `g'` is the identity if `g' g = 1`. -/
private theorem smulₗᵢ_smulₗᵢ {g g' : B → 𝕜} (hg : AEStronglyMeasurable g μ) (hμν : μ ≪ ν)
    (h : ∀ s : ∀ x, E x,
      eLpNorm (fun x ↦ ‖g x • s x‖) 2 μ = eLpNorm (fun x ↦ ‖s x‖) 2 ν)
    (hg' : AEStronglyMeasurable g' ν) (hνμ : ν ≪ μ)
    (h' : ∀ s : ∀ x, E x,
      eLpNorm (fun x ↦ ‖g' x • s x‖) 2 ν = eLpNorm (fun x ↦ ‖s x‖) 2 μ)
    (hgg' : ∀ᵐ x ∂ν, g' x * g x = 1) (f : LpSection 𝕜 F E 2 ν) :
    smulₗᵢ g' hg' hνμ h' (smulₗᵢ g hg hμν h f) = f := by
  refine (ext_iff _ _).2 ?_
  filter_upwards [coeFn_smulₗᵢ hg' hνμ h' (smulₗᵢ g hg hμν h f),
    (coeFn_smulₗᵢ hg hμν h f).filter_mono hνμ.ae_le, hgg'] with x h₁ h₂ h₃
  rw [h₁, h₂, smul_smul, h₃, one_smul]

/-! ### Multipliers with values in the scalars -/

section Multiplier

variable {g : B → 𝕜} (hg : AEStronglyMeasurable g μ) (hg₀ : ∀ᵐ x ∂μ, g x ≠ 0)
  (hν : ν = μ.withDensity fun x ↦ ENNReal.ofReal (‖g x‖ ^ 2))

/-- **Multiplication by a measurable function as a unitary.** For an almost everywhere strongly
measurable multiplier `g : B → 𝕜` which is nonzero almost everywhere, and the measure `ν = |g|² μ`,
multiplication by `g` is a linear isometric equivalence `L²(E, ν) ≃ₗᵢ[𝕜] L²(E, μ)`. Its inverse is
multiplication by `g⁻¹`. The multiplier need not be bounded, nor bounded away from zero. -/
def aeSMulWithDensityEquiv : LpSection 𝕜 F E 2 ν ≃ₗᵢ[𝕜] LpSection 𝕜 F E 2 μ :=
  have hμν : μ ≪ ν := hν ▸ absolutelyContinuous_withDensity_norm_sq hg hg₀
  have hνμ : ν ≪ μ := hν ▸ withDensity_absolutelyContinuous μ _
  have hg' : AEStronglyMeasurable (fun x ↦ (g x)⁻¹) ν := AEStronglyMeasurable.mono_ac hνμ hg.inv₀
  have h (s : ∀ x, E x) := eLpNorm_smul_of_eq_withDensity hg hν s
  have h' (s : ∀ x, E x) := eLpNorm_inv_smul_of_eq_withDensity hg hg₀ hν s
  .ofLinearIsometry (smulₗᵢ g hg hμν h) (smulₗᵢ (fun x ↦ (g x)⁻¹) hg' hνμ h').toLinearMap
    (LinearMap.ext <| smulₗᵢ_smulₗᵢ hg' hνμ h' hg hμν h (hg₀.mono fun _ hx ↦ mul_inv_cancel₀ hx))
    (LinearMap.ext <| smulₗᵢ_smulₗᵢ hg hμν h hg' hνμ h'
      ((hg₀.mono fun _ hx ↦ inv_mul_cancel₀ hx).filter_mono hνμ.ae_le))

/-- The image of `f` under `TauCeti.LpSection.aeSMulWithDensityEquiv` is `g f`, almost
everywhere. -/
theorem coeFn_aeSMulWithDensityEquiv (f : LpSection 𝕜 F E 2 ν) :
    ∀ᵐ x ∂μ, aeSMulWithDensityEquiv hg hg₀ hν f x = g x • f x :=
  coeFn_smulₗᵢ hg (hν ▸ absolutelyContinuous_withDensity_norm_sq hg hg₀)
    (eLpNorm_smul_of_eq_withDensity hg hν) f

/-- The image of `f` under the inverse of `TauCeti.LpSection.aeSMulWithDensityEquiv` is `g⁻¹ f`,
almost everywhere for `μ`, and hence also for `ν`. -/
theorem coeFn_aeSMulWithDensityEquiv_symm (f : LpSection 𝕜 F E 2 μ) :
    ∀ᵐ x ∂μ, (aeSMulWithDensityEquiv hg hg₀ hν).symm f x = (g x)⁻¹ • f x :=
  have hμν : μ ≪ ν := hν ▸ absolutelyContinuous_withDensity_norm_sq hg hg₀
  have hνμ : ν ≪ μ := hν ▸ withDensity_absolutelyContinuous μ _
  have h : ∀ᵐ x ∂ν, (aeSMulWithDensityEquiv hg hg₀ hν).symm f x = (g x)⁻¹ • f x :=
    coeFn_smulₗᵢ (AEStronglyMeasurable.mono_ac hνμ hg.inv₀) hνμ
      (eLpNorm_inv_smul_of_eq_withDensity hg hg₀ hν) f
  h.filter_mono hμν.ae_le

/-- `TauCeti.LpSection.aeSMulWithDensityEquiv` sends the class of a section `s` to the class of
`g s`. -/
@[simp]
theorem aeSMulWithDensityEquiv_mk {s : ∀ x, E x} (hs : AEStronglyMeasurableSection 𝕜 F ν s)
    (hsp : MemLp (fun x ↦ ‖s x‖) 2 ν) :
    aeSMulWithDensityEquiv hg hg₀ hν (mk s hs hsp) =
      mk (fun x ↦ g x • s x)
        (.smul hg (hs.mono_ac (hν ▸ absolutelyContinuous_withDensity_norm_sq hg hg₀)))
        ((memLp_norm_smul_iff_withDensity hg s).2 (hν ▸ hsp)) := by
  have hμν : μ ≪ ν := hν ▸ absolutelyContinuous_withDensity_norm_sq hg hg₀
  refine (ext_iff _ _).2 ?_
  filter_upwards [coeFn_aeSMulWithDensityEquiv hg hg₀ hν (mk s hs hsp),
    (coeFn_mk hs hsp).filter_mono hμν.ae_le, coeFn_mk (.smul hg (hs.mono_ac hμν))
      ((memLp_norm_smul_iff_withDensity hg s).2 (hν ▸ hsp))] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-- The inverse of `TauCeti.LpSection.aeSMulWithDensityEquiv` sends the class of a section `t` to
the class of `g⁻¹ t`. -/
@[simp]
theorem aeSMulWithDensityEquiv_symm_mk {t : ∀ x, E x} (ht : AEStronglyMeasurableSection 𝕜 F μ t)
    (htp : MemLp (fun x ↦ ‖t x‖) 2 μ) :
    (aeSMulWithDensityEquiv hg hg₀ hν).symm (mk t ht htp) =
      mk (fun x ↦ (g x)⁻¹ • t x)
        (.smul (hg.inv₀.mono_ac (hν ▸ withDensity_absolutelyContinuous μ _))
          (ht.mono_ac (hν ▸ withDensity_absolutelyContinuous μ _)))
        (hν ▸ (memLp_norm_inv_smul_iff_withDensity hg hg₀ t).2 htp) := by
  rw [LinearIsometryEquiv.symm_apply_eq, aeSMulWithDensityEquiv_mk, mk_eq_mk_iff]
  exact hg₀.mono fun x hx ↦ (smul_inv_smul₀ hx (t x)).symm

end Multiplier

end LpSection

end Sections

/-! ### Densities -/

section Density

variable {w : B → ℝ≥0∞} (hw : AEMeasurable w μ) (hw₀ : ∀ᵐ x ∂μ, w x ≠ 0)
  (hw₁ : ∀ᵐ x ∂μ, w x ≠ ∞)

variable (𝕜) in
include hw in
/-- The multiplier `√w` of an almost everywhere measurable density `w` is almost everywhere strongly
measurable. -/
theorem aestronglyMeasurable_sqrt_toReal :
    AEStronglyMeasurable (fun x ↦ ((√(w x).toReal : ℝ) : 𝕜)) μ :=
  RCLike.continuous_ofReal.comp_aestronglyMeasurable hw.ennreal_toReal.sqrt.aestronglyMeasurable

variable (𝕜) in
include hw₀ hw₁ in
/-- The multiplier `√w` of a density `w` with `0 < w < ∞` almost everywhere is nonzero almost
everywhere. -/
private theorem ae_sqrt_toReal_ne_zero : ∀ᵐ x ∂μ, ((√(w x).toReal : ℝ) : 𝕜) ≠ 0 := by
  filter_upwards [hw₀, hw₁] with x h₀ h₁
  exact RCLike.ofReal_ne_zero.2 (Real.sqrt_pos.2 (ENNReal.toReal_pos h₀ h₁)).ne'

variable (𝕜) in
include hw₁ in
/-- The density `w` is `|√w|²` almost everywhere. -/
private theorem withDensity_eq_withDensity_norm_sq_sqrt :
    μ.withDensity w =
      μ.withDensity fun x ↦ ENNReal.ofReal (‖((√(w x).toReal : ℝ) : 𝕜)‖ ^ 2) :=
  withDensity_congr_ae <| hw₁.mono fun x hx ↦ by
    simp only [RCLike.norm_ofReal, sq_abs, Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx]

section Seminorm

variable {E : B → Type*} [∀ x, SeminormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)]

variable (𝕜) in
include hw hw₁ in
/-- The norm of the section `√w s` is square integrable for `μ` exactly when that of `s` is so for
`w μ`. -/
theorem memLp_norm_sqrt_smul_iff_withDensity (s : ∀ x, E x) :
    MemLp (fun x ↦ ‖((√(w x).toReal : ℝ) : 𝕜) • s x‖) 2 μ ↔
      MemLp (fun x ↦ ‖s x‖) 2 (μ.withDensity w) := by
  rw [withDensity_eq_withDensity_norm_sq_sqrt 𝕜 hw₁,
    memLp_norm_smul_iff_withDensity (aestronglyMeasurable_sqrt_toReal 𝕜 hw)]

variable (𝕜) in
include hw hw₀ hw₁ in
/-- The norm of the section `(√w)⁻¹ s` is square integrable for `w μ` exactly when that of `s` is so
for `μ`. -/
theorem memLp_norm_inv_sqrt_smul_iff_withDensity (s : ∀ x, E x) :
    MemLp (fun x ↦ ‖((√(w x).toReal : ℝ) : 𝕜)⁻¹ • s x‖) 2 (μ.withDensity w) ↔
      MemLp (fun x ↦ ‖s x‖) 2 μ := by
  rw [withDensity_eq_withDensity_norm_sq_sqrt 𝕜 hw₁,
    memLp_norm_inv_smul_iff_withDensity (aestronglyMeasurable_sqrt_toReal 𝕜 hw)
      (ae_sqrt_toReal_ne_zero 𝕜 hw₀ hw₁)]

end Seminorm

section Integral

variable {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]

include hw hw₁

/-- **Change of density for the square of the norm**: `∫ ‖√w s‖² dμ = ∫ ‖s‖² d(w μ)`, for any
section `s`. -/
theorem integral_norm_sq_sqrt_smul [∀ x, NormedSpace 𝕜 (E x)] (s : ∀ x, E x) :
    ∫ x, ‖((√(w x).toReal : ℝ) : 𝕜) • s x‖ ^ 2 ∂μ = ∫ x, ‖s x‖ ^ 2 ∂μ.withDensity w := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw (hw₁.mono fun _ hx ↦ hx.lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs, Real.sq_sqrt ENNReal.toReal_nonneg,
    smul_eq_mul]

/-- **Change of density for the inner product**: `∫ ⟪√w s, √w t⟫ dμ = ∫ ⟪s, t⟫ d(w μ)`, for any
sections `s` and `t`. -/
theorem integral_inner_sqrt_smul [∀ x, InnerProductSpace 𝕜 (E x)] (s t : ∀ x, E x) :
    ∫ x, ⟪((√(w x).toReal : ℝ) : 𝕜) • s x, ((√(w x).toReal : ℝ) : 𝕜) • t x⟫_𝕜 ∂μ =
      ∫ x, ⟪s x, t x⟫_𝕜 ∂μ.withDensity w := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hw (hw₁.mono fun _ hx ↦ hx.lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc, ← RCLike.ofReal_mul,
    Real.mul_self_sqrt ENNReal.toReal_nonneg, RCLike.real_smul_eq_coe_mul]

end Integral

namespace LpSection

variable [TopologicalSpace B] [OpensMeasurableSpace B] [SecondCountableTopology B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]

/-- **The unitary change of density.** For an almost everywhere measurable density
`w : B → ℝ≥0∞` with `0 < w < ∞` almost everywhere, multiplication by `√w` is a linear isometric
equivalence `L²(E, w μ) ≃ₗᵢ[𝕜] L²(E, μ)`. Its inverse is multiplication by `(√w)⁻¹`. -/
def sqrtWithDensityEquiv :
    LpSection 𝕜 F E 2 (μ.withDensity w) ≃ₗᵢ[𝕜] LpSection 𝕜 F E 2 μ :=
  aeSMulWithDensityEquiv (aestronglyMeasurable_sqrt_toReal 𝕜 hw) (ae_sqrt_toReal_ne_zero 𝕜 hw₀ hw₁)
    (withDensity_eq_withDensity_norm_sq_sqrt 𝕜 hw₁)

/-- The image of `f` under `TauCeti.LpSection.sqrtWithDensityEquiv` is `√w f`, almost
everywhere. -/
theorem coeFn_sqrtWithDensityEquiv (f : LpSection 𝕜 F E 2 (μ.withDensity w)) :
    ∀ᵐ x ∂μ, sqrtWithDensityEquiv hw hw₀ hw₁ f x = ((√(w x).toReal : ℝ) : 𝕜) • f x :=
  coeFn_aeSMulWithDensityEquiv _ _ _ f

/-- The image of `f` under the inverse of `TauCeti.LpSection.sqrtWithDensityEquiv` is `(√w)⁻¹ f`,
almost everywhere. -/
theorem coeFn_sqrtWithDensityEquiv_symm (f : LpSection 𝕜 F E 2 μ) :
    ∀ᵐ x ∂μ, (sqrtWithDensityEquiv hw hw₀ hw₁).symm f x = ((√(w x).toReal : ℝ) : 𝕜)⁻¹ • f x :=
  coeFn_aeSMulWithDensityEquiv_symm _ _ _ f

/-- `TauCeti.LpSection.sqrtWithDensityEquiv` sends the class of a section `s` to the class of
`√w s`. -/
@[simp]
theorem sqrtWithDensityEquiv_mk {s : ∀ x, E x}
    (hs : AEStronglyMeasurableSection 𝕜 F (μ.withDensity w) s)
    (hsp : MemLp (fun x ↦ ‖s x‖) 2 (μ.withDensity w)) :
    sqrtWithDensityEquiv hw hw₀ hw₁ (mk s hs hsp) =
      mk (fun x ↦ ((√(w x).toReal : ℝ) : 𝕜) • s x)
        (.smul (aestronglyMeasurable_sqrt_toReal 𝕜 hw)
          ((aestronglyMeasurableSection_withDensity_iff hw hw₀).1 hs))
        ((memLp_norm_sqrt_smul_iff_withDensity 𝕜 hw hw₁ s).2 hsp) :=
  aeSMulWithDensityEquiv_mk _ _ _ hs hsp

/-- The inverse of `TauCeti.LpSection.sqrtWithDensityEquiv` sends the class of a section `t` to the
class of `(√w)⁻¹ t`. -/
@[simp]
theorem sqrtWithDensityEquiv_symm_mk {t : ∀ x, E x} (ht : AEStronglyMeasurableSection 𝕜 F μ t)
    (htp : MemLp (fun x ↦ ‖t x‖) 2 μ) :
    (sqrtWithDensityEquiv hw hw₀ hw₁).symm (mk t ht htp) =
      mk (fun x ↦ ((√(w x).toReal : ℝ) : 𝕜)⁻¹ • t x)
        (.smul ((aestronglyMeasurable_sqrt_toReal 𝕜 hw).inv₀.mono_ac
            (withDensity_absolutelyContinuous μ w))
          ((aestronglyMeasurableSection_withDensity_iff hw hw₀).2 ht))
        ((memLp_norm_inv_sqrt_smul_iff_withDensity 𝕜 hw hw₀ hw₁ t).2 htp) :=
  aeSMulWithDensityEquiv_symm_mk _ _ _ ht htp

end LpSection

end Density

end TauCeti
