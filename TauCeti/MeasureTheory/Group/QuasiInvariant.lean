/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Quasi-invariant measures and the Radon–Nikodym cocycle

Let a group `G` act measurably on a measurable space `X`. A measure `μ` on `X` is
**quasi-invariant with density** `ρ : G → X → ℝ≥0∞` when every translate of `μ` has density
`ρ g` with respect to `μ`:

`Measure.map (g • ·) μ = μ.withDensity (ρ g)`.

This is the setting of multiplier representations `(T(g) f)(x) = α(g, x) f(g⁻¹ • x)` on
`L²(X, μ)`: the change of variables `x = g • y` turns their unitarity into the condition
`|α(g, x)|² = ρ(g, x)`. The densities of a quasi-invariant measure are not arbitrary. For
σ-finite `μ` they form a cocycle almost everywhere,

`ρ(gh, x) = ρ(g, x) ρ(h, g⁻¹ • x)` for `μ`-almost every `x`

(Wawrzyńczyk, Proposition 1.7.2), the same identity as for multiplier cocycles. Consequently
`ρ(1, ·) = 1` and `0 < ρ(g, ·) < ∞` almost everywhere, and `μ` and its translates are mutually
absolutely continuous. Conversely, a σ-finite measure whose translates are all absolutely
continuous with respect to it is quasi-invariant, with the Radon–Nikodym derivatives as
densities, and these densities are unique almost everywhere.

## Main definitions

* `MeasureTheory.Measure.IsQuasiInvariantWith μ ρ`: `Measure.map (g • ·) μ = μ.withDensity (ρ g)`
  for every `g`.

## Main results

* `MeasureTheory.Measure.IsQuasiInvariantWith.cocycle`: the **Radon–Nikodym cocycle** identity
  `ρ(gh, x) = ρ(g, x) ρ(h, g⁻¹ • x)` almost everywhere.
* `MeasureTheory.Measure.IsQuasiInvariantWith.ae_eq_one`, `.ae_pos`, `.ae_lt_top`: `ρ(1, ·) = 1`
  and `0 < ρ(g, ·) < ∞` almost everywhere.
* `MeasureTheory.Measure.IsQuasiInvariantWith.quasiMeasurePreserving_smul`,
  `.absolutelyContinuous_map_smul`: `μ` and `Measure.map (g • ·) μ` are mutually absolutely
  continuous.
* `MeasureTheory.Measure.IsQuasiInvariantWith.lintegral_comp_smul`: the change of variables
  `∫⁻ f(g • x) dμ(x) = ∫⁻ ρ(g, x) f(x) dμ(x)`.
* `MeasureTheory.Measure.IsQuasiInvariantWith.integral_comp_smul`: the analogous change of
  variables for the Bochner integral.
* `MeasureTheory.Measure.IsQuasiInvariantWith.ae_eq_rnDeriv`: the density `ρ g` is the
  Radon–Nikodym derivative of `Measure.map (g • ·) μ` with respect to `μ`.
* `MeasureTheory.Measure.exists_isQuasiInvariantWith_iff`: a σ-finite measure is quasi-invariant
  with measurable densities exactly when every `g • ·` is quasi-measure-preserving.
* `MeasureTheory.Measure.isQuasiInvariantWith_one_iff`: the density `1` describes exactly the
  invariant measures; for instance a left Haar measure of `G` acting on itself.
* `MeasureTheory.Measure.isQuasiInvariantWith_withDensity`: an invariant measure weighted by an
  almost everywhere positive and finite `w` is quasi-invariant with density `w(g⁻¹ • x) / w(x)`.

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §1.7,
  (1.7.1)–(1.7.3) and Propositions 1.7.1–1.7.2, pp. 85–86.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §1.2.6, pp. 62–64.

The predicate `IsQuasiInvariantWith` and the statement of its cocycle identity follow the names
and statements of lean-SFVK (<https://github.com/bjbraams/lean-SFVK>, Apache-2.0),
`SFVKMathlib/MeasureTheory/Group/Multiplier.lean`; the proofs here are written independently.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {G X : Type*} [MeasurableSpace X]

section SMul

variable [SMul G X] {μ : Measure X} {ρ ρ' : G → X → ℝ≥0∞}

/-- The measure `μ` is **quasi-invariant with density** `ρ`: every translate
`Measure.map (g • ·) μ` of `μ` has density `ρ g` with respect to `μ`. -/
def IsQuasiInvariantWith (μ : Measure X) (ρ : G → X → ℝ≥0∞) : Prop :=
  ∀ g : G, μ.map (g • ·) = μ.withDensity (ρ g)

/-- Quasi-invariance with density `ρ`, unfolded: each translate `Measure.map (g • ·) μ` is
`μ.withDensity (ρ g)`. -/
theorem isQuasiInvariantWith_iff :
    μ.IsQuasiInvariantWith ρ ↔ ∀ g : G, μ.map (g • ·) = μ.withDensity (ρ g) :=
  Iff.rfl

/-- The translate of a quasi-invariant measure by `g` has density `ρ g`. -/
theorem IsQuasiInvariantWith.map_smul (hρ : μ.IsQuasiInvariantWith ρ) (g : G) :
    μ.map (g • ·) = μ.withDensity (ρ g) :=
  isQuasiInvariantWith_iff.1 hρ g

/-- Densities of a quasi-invariant measure may be changed on null sets. -/
theorem IsQuasiInvariantWith.congr (hρ : μ.IsQuasiInvariantWith ρ)
    (h : ∀ g, ρ g =ᵐ[μ] ρ' g) : μ.IsQuasiInvariantWith ρ' :=
  isQuasiInvariantWith_iff.2 fun g ↦ (hρ.map_smul g).trans (withDensity_congr_ae (h g))

/-- The densities of a quasi-invariant σ-finite measure are unique almost everywhere. -/
theorem IsQuasiInvariantWith.ae_eq [SigmaFinite μ] (hρ : μ.IsQuasiInvariantWith ρ)
    (hρ' : μ.IsQuasiInvariantWith ρ') {g : G} (hρm : AEMeasurable (ρ g) μ)
    (hρm' : AEMeasurable (ρ' g) μ) : ρ g =ᵐ[μ] ρ' g :=
  (withDensity_eq_iff_of_sigmaFinite hρm hρm').1 ((hρ.map_smul g).symm.trans (hρ'.map_smul g))

/-- The density `ρ g` is the Radon–Nikodym derivative of the translate `Measure.map (g • ·) μ`
with respect to `μ`. -/
theorem IsQuasiInvariantWith.ae_eq_rnDeriv [SigmaFinite μ] (hρ : μ.IsQuasiInvariantWith ρ)
    {g : G} (hρm : AEMeasurable (ρ g) μ) : ρ g =ᵐ[μ] (μ.map (g • ·)).rnDeriv μ := by
  rw [hρ.map_smul g]
  exact (rnDeriv_withDensity₀ μ hρm).symm

/-- The translates of a quasi-invariant measure are absolutely continuous with respect to it. -/
theorem IsQuasiInvariantWith.map_smul_absolutelyContinuous (hρ : μ.IsQuasiInvariantWith ρ)
    (g : G) : μ.map (g • ·) ≪ μ := by
  rw [hρ.map_smul g]
  exact withDensity_absolutelyContinuous μ (ρ g)

/-- For a quasi-invariant measure every translation `g • ·` is quasi-measure-preserving. -/
theorem IsQuasiInvariantWith.quasiMeasurePreserving_smul [MeasurableConstSMul G X]
    (hρ : μ.IsQuasiInvariantWith ρ) (g : G) : QuasiMeasurePreserving (g • ·) μ μ :=
  ⟨(measurable_const_smul g).aemeasurable, hρ.map_smul_absolutelyContinuous g⟩

/-- The measure of the preimage of a measurable set `s` under `g • ·` is the integral of the
density `ρ g` over `s`. -/
theorem IsQuasiInvariantWith.measure_preimage_smul [MeasurableConstSMul G X]
    (hρ : μ.IsQuasiInvariantWith ρ) (g : G) {s : Set X} (hs : MeasurableSet s) :
    μ ((g • ·) ⁻¹' s) = ∫⁻ x in s, ρ g x ∂μ := by
  rw [← withDensity_apply _ hs, ← hρ.map_smul g, map_apply (measurable_const_smul g) hs]

end SMul

section Group

variable [Group G] [MulAction G X] [MeasurableConstSMul G X] {μ : Measure X}
  {ρ : G → X → ℝ≥0∞}

/-- Translating the measure weighted by `ρ g` back by `g⁻¹` recovers the original measure. -/
theorem IsQuasiInvariantWith.map_withDensity_smul_inv (hρ : μ.IsQuasiInvariantWith ρ) (g : G) :
    (μ.withDensity (ρ g)).map (MeasurableEquiv.smul g⁻¹) = μ := by
  rw [← hρ.map_smul g, ← MeasurableEquiv.smul_apply, ← MeasurableEquiv.symm_smul,
    MeasurableEquiv.map_symm_map]

/-- **Change of variables** for a quasi-invariant measure:
`∫⁻ f(g • x) dμ(x) = ∫⁻ ρ(g, x) f(x) dμ(x)`. -/
theorem IsQuasiInvariantWith.lintegral_comp_smul (hρ : μ.IsQuasiInvariantWith ρ) {g : G}
    (hρm : AEMeasurable (ρ g) μ) {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ x, f (g • x) ∂μ = ∫⁻ x, ρ g x * f x ∂μ := by
  calc ∫⁻ x, f (g • x) ∂μ = ∫⁻ x, f x ∂μ.map (MeasurableEquiv.smul g) := by
        rw [lintegral_map_equiv]
        simp only [MeasurableEquiv.smul_apply]
    _ = ∫⁻ x, f x ∂μ.withDensity (ρ g) := by rw [MeasurableEquiv.smul_apply, hρ.map_smul g]
    _ = ∫⁻ x, ρ g x * f x ∂μ := lintegral_withDensity_eq_lintegral_mul₀ hρm hf

/-- **Change of variables** for the Bochner integral under a quasi-invariant measure:
`∫ f(g • x) dμ(x) = ∫ ρ(g, x).toReal • f(x) dμ(x)`. -/
theorem IsQuasiInvariantWith.integral_comp_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hρ : μ.IsQuasiInvariantWith ρ) {g : G}
    (hρm : AEMeasurable (ρ g) μ) (hρ_top : ∀ᵐ x ∂μ, ρ g x < ∞) (f : X → E) :
    ∫ x, f (g • x) ∂μ = ∫ x, (ρ g x).toReal • f x ∂μ := by
  have hmap := (MeasurableEquiv.smul g).measurableEmbedding.integral_map (μ := μ) f
  simp only [MeasurableEquiv.smul_apply] at hmap
  rw [← hmap, hρ.map_smul g, integral_withDensity_eq_integral_toReal_smul₀ hρm hρ_top]

/-- **Radon–Nikodym cocycle.** The densities of a quasi-invariant σ-finite measure satisfy
`ρ(gh, x) = ρ(g, x) ρ(h, g⁻¹ • x)` for `μ`-almost every `x`. -/
theorem IsQuasiInvariantWith.cocycle [SigmaFinite μ] (hρ : μ.IsQuasiInvariantWith ρ)
    (hρm : ∀ g, AEMeasurable (ρ g) μ) (g h : G) :
    ∀ᵐ x ∂μ, ρ (g * h) x = ρ g x * ρ h (g⁻¹ • x) := by
  have hm : AEMeasurable (fun x ↦ ρ h (g⁻¹ • x)) μ :=
    (hρm h).comp_quasiMeasurePreserving (hρ.quasiMeasurePreserving_smul g⁻¹)
  refine (withDensity_eq_iff_of_sigmaFinite (hρm _) ((hρm g).mul hm)).1 ?_
  -- Translate by `h` and then by `g`, moving the density `ρ h` along the second translation.
  calc μ.withDensity (ρ (g * h))
      = (μ.map (h • ·)).map (MeasurableEquiv.smul g) := by
        rw [← hρ.map_smul, map_map (MeasurableEquiv.smul g).measurable
          (measurable_const_smul h)]
        congr 1
        ext x
        simp [mul_smul]
    _ = (μ.withDensity (ρ g)).withDensity fun x ↦ ρ h (g⁻¹ • x) := by
        rw [hρ.map_smul h, MeasurableEquiv.map_withDensity, MeasurableEquiv.symm_smul]
        simp only [MeasurableEquiv.smul_apply]
        rw [hρ.map_smul g]
    _ = μ.withDensity fun x ↦ ρ g x * ρ h (g⁻¹ • x) := (withDensity_mul₀ (hρm g) hm).symm

omit [MeasurableConstSMul G X] in
/-- The density of the identity is `1` almost everywhere. -/
theorem IsQuasiInvariantWith.ae_eq_one [SigmaFinite μ] (hρ : μ.IsQuasiInvariantWith ρ)
    (hρm : AEMeasurable (ρ 1) μ) : ρ 1 =ᵐ[μ] 1 := by
  refine (withDensity_eq_iff_of_sigmaFinite hρm measurable_one.aemeasurable).1 ?_
  rw [← hρ.map_smul, withDensity_one]
  simp

/-- The densities of `g` and `g⁻¹` are reciprocal: `ρ(g, x) ρ(g⁻¹, g⁻¹ • x) = 1` almost
everywhere. -/
theorem IsQuasiInvariantWith.ae_mul_inv_smul_eq_one [SigmaFinite μ]
    (hρ : μ.IsQuasiInvariantWith ρ) (hρm : ∀ g, AEMeasurable (ρ g) μ) (g : G) :
    ∀ᵐ x ∂μ, ρ g x * ρ g⁻¹ (g⁻¹ • x) = 1 := by
  filter_upwards [hρ.cocycle hρm g g⁻¹, hρ.ae_eq_one (hρm 1)] with x hx h₁
  rw [← hx, mul_inv_cancel, h₁, Pi.one_apply]

/-- The densities of a quasi-invariant σ-finite measure are positive almost everywhere. -/
theorem IsQuasiInvariantWith.ae_pos [SigmaFinite μ] (hρ : μ.IsQuasiInvariantWith ρ)
    (hρm : ∀ g, AEMeasurable (ρ g) μ) (g : G) : ∀ᵐ x ∂μ, 0 < ρ g x := by
  filter_upwards [hρ.ae_mul_inv_smul_eq_one hρm g] with x hx
  exact pos_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one hx)

/-- The densities of a quasi-invariant σ-finite measure are finite almost everywhere. -/
theorem IsQuasiInvariantWith.ae_lt_top [SigmaFinite μ] (hρ : μ.IsQuasiInvariantWith ρ)
    (hρm : ∀ g, AEMeasurable (ρ g) μ) (g : G) : ∀ᵐ x ∂μ, ρ g x < ∞ := by
  filter_upwards [hρ.ae_mul_inv_smul_eq_one hρm g] with x hx
  refine lt_top_iff_ne_top.2 fun htop ↦ ?_
  rw [htop, ENNReal.top_mul (right_ne_zero_of_mul_eq_one hx)] at hx
  exact ENNReal.top_ne_one hx

/-- A quasi-invariant σ-finite measure is absolutely continuous with respect to each of its
translates; with `map_smul_absolutelyContinuous`, `μ` and `Measure.map (g • ·) μ` are mutually
absolutely continuous. -/
theorem IsQuasiInvariantWith.absolutelyContinuous_map_smul [SigmaFinite μ]
    (hρ : μ.IsQuasiInvariantWith ρ) (hρm : ∀ g, AEMeasurable (ρ g) μ) (g : G) :
    μ ≪ μ.map (g • ·) := by
  rw [hρ.map_smul g]
  exact withDensity_absolutelyContinuous' (hρm g) ((hρ.ae_pos hρm g).mono fun _ hx ↦ hx.ne')

/-- A σ-finite measure whose translates are absolutely continuous with respect to it is
quasi-invariant, with the Radon–Nikodym derivatives as densities. -/
theorem isQuasiInvariantWith_rnDeriv [SigmaFinite μ] (h : ∀ g : G, μ.map (g • ·) ≪ μ) :
    μ.IsQuasiInvariantWith fun g : G ↦ (μ.map (g • ·)).rnDeriv μ :=
  isQuasiInvariantWith_iff.2 fun g ↦ by
    have : SigmaFinite (μ.map (g • ·)) := (MeasurableEquiv.smul g).sigmaFinite_map
    exact (withDensity_rnDeriv_eq _ _ (h g)).symm

/-- A σ-finite measure is quasi-invariant with measurable densities exactly when every
translation `g • ·` is quasi-measure-preserving. -/
theorem exists_isQuasiInvariantWith_iff [SigmaFinite μ] :
    (∃ ρ : G → X → ℝ≥0∞, (∀ g, Measurable (ρ g)) ∧ μ.IsQuasiInvariantWith ρ) ↔
      ∀ g : G, QuasiMeasurePreserving (g • ·) μ μ :=
  ⟨fun ⟨_, _, hρ⟩ ↦ hρ.quasiMeasurePreserving_smul, fun h ↦ ⟨_, fun _ ↦ measurable_rnDeriv _ _,
    isQuasiInvariantWith_rnDeriv fun g ↦ (h g).absolutelyContinuous⟩⟩

/-- The constant density `1` describes exactly the invariant measures. -/
theorem isQuasiInvariantWith_one_iff :
    μ.IsQuasiInvariantWith (1 : G → X → ℝ≥0∞) ↔ SMulInvariantMeasure G X μ := by
  simp only [isQuasiInvariantWith_iff, Pi.one_apply, withDensity_one]
  exact ((smulInvariantMeasure_tfae G μ).out 1 6).symm

/-- An invariant measure is quasi-invariant with density `1`. This applies to a left Haar measure
of a group acting on itself by left multiplication. -/
theorem isQuasiInvariantWith_one [SMulInvariantMeasure G X μ] :
    μ.IsQuasiInvariantWith (1 : G → X → ℝ≥0∞) :=
  isQuasiInvariantWith_one_iff.2 ‹_›

/-- **A reweighted invariant measure is quasi-invariant.** If `ν` is invariant and the weight `w`
is almost everywhere positive and finite, then `ν.withDensity w` is quasi-invariant with density
`ρ(g, x) = w(g⁻¹ • x) / w(x)`. -/
theorem isQuasiInvariantWith_withDensity {ν : Measure X} [SMulInvariantMeasure G X ν]
    {w : X → ℝ≥0∞} (hw : AEMeasurable w ν) (hw₀ : ∀ᵐ x ∂ν, w x ≠ 0)
    (hw_top : ∀ᵐ x ∂ν, w x ≠ ∞) :
    (ν.withDensity w).IsQuasiInvariantWith fun (g : G) x ↦ w (g⁻¹ • x) / w x := by
  refine isQuasiInvariantWith_iff.2 fun g ↦ ?_
  -- Both sides are `ν` weighted by `x ↦ w (g⁻¹ • x)`: the left by invariance of `ν`, the right
  -- because the weights `w` and `w (g⁻¹ • ·) / w` multiply to it where `0 < w < ∞`.
  have hl : (ν.withDensity w).map (g • ·) = ν.withDensity fun x ↦ w (g⁻¹ • x) := by
    rw [← MeasurableEquiv.smul_apply, MeasurableEquiv.map_withDensity, MeasurableEquiv.symm_smul,
      MeasurableEquiv.smul_apply, MeasureTheory.map_smul]
    simp only [MeasurableEquiv.smul_apply]
  rw [hl]
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hw.restrict
      (ae_restrict_of_ae (hw_top.mono fun _ hx ↦ lt_top_iff_ne_top.2 hx))]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hw₀, hw_top] with x hx₀ hx_top
  rw [Pi.mul_apply, mul_comm, ENNReal.div_mul_cancel hx₀ hx_top]

end Group

end MeasureTheory.Measure
