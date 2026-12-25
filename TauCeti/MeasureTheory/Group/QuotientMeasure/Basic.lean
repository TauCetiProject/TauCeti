/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Quotient
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Quotient measures on orbit spaces

Let a group `H` with a right invariant measure `ν` act on a measurable space `X`, and let
`H \ X` be the orbit space `MulAction.orbitRel.Quotient H X` with its quotient σ-algebra. This file
sets up the correspondence between measures on `H \ X` and measures on `X`.

* In one direction, a measure `ρ` on `H \ X` *unfolds* to the measure `ν.orbitUnfold ρ` on `X`
  with `∫_X f d(ν.orbitUnfold ρ) = ∫_{H \ X} ∫_H f (h • x) dν(h) dρ`.
* In the other, a measure `μ` on `X` has the *quotient measure* `ν.quotientMeasure μ`, the image of
  `β μ` for an orbit cutoff `β` (`MeasureTheory.IsOrbitCutoff`), a weight with integral one on
  every orbit.

If the action has an orbit cutoff, then `ν.quotientMeasure (ν.orbitUnfold ρ) = ρ`
(`MeasureTheory.Measure.quotientMeasure_orbitUnfold`). So at most one measure on `H \ X` unfolds
to a given `μ`, and it is `ν.quotientMeasure μ` if it exists. It exists when
`(x, h) ↦ h • x` carries `ν.cutoffMeasure μ × ν` to `μ`
(`MeasureTheory.Measure.orbitUnfold_quotientMeasure`). That hypothesis holds if `ν` is inversion
invariant and `μ` is `H`-invariant (`MeasureTheory.measurePreserving_cutoffMeasure`), and if `H`
scales `μ` by the modular character
(`MeasureTheory.IsOrbitCutoff.measurePreserving_smul_of_map_smul_eq`). Under it, this file gives
the integration formula for measurable functions with values in `[0, ∞]` and for integrable
functions.

The integral of `f` along the orbit `q` is written `∫ h, f (h • q.out) ∂ν`. By right invariance
of `ν` it does not depend on the representative (`MeasureTheory.lintegral_smul_out`,
`MeasureTheory.integral_smul_out`).

## Main definitions

* `MeasureTheory.Measure.orbitUnfold ν ρ`: the measure on `X` to which `ρ` unfolds.
* `MeasureTheory.Measure.quotientMeasure ν μ`: the quotient measure on `H \ X`.

## Main results

* `MeasureTheory.Measure.lintegral_quotientMeasure_lintegral`,
  `MeasureTheory.Measure.integral_quotientMeasure_integral`: the integration formula.
* `MeasureTheory.Measure.eq_quotientMeasure_iff`: uniqueness.
* `MeasureTheory.Measure.quotientMeasure_smul_left`,
  `MeasureTheory.Measure.quotientMeasure_smul_right`: scaling in `ν` and in `μ`.
* `MeasureTheory.Measure.measurePreserving_orbitRelQuotientMap_quotientMeasure`,
  `MeasureTheory.Measure.smulInvariantMeasure_quotientMeasure`: an equivariant map of `X`, or an
  action on `X` commuting with that of `H`, that preserves `μ` induces a map of `H \ X`, or an
  action on it, that preserves the quotient measure.

## References

* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure MulAction

open scoped ENNReal

namespace MeasureTheory

variable {H X : Type*} [Group H] [MulAction H X] [MeasurableSpace H] [MeasurableSpace X]

/-! ### Integrals along an orbit -/

section Orbit

variable {ν : Measure H} [ν.IsMulRightInvariant] [MeasurableMul H]

omit [MeasurableSpace X] in
/-- The lower integral of `f` along the orbit of `x` may be computed from the chosen representative
of the orbit. -/
theorem lintegral_smul_out (f : X → ℝ≥0∞) (x : X) :
    ∫⁻ h, f (h • (Quotient.mk (orbitRel H X) x).out) ∂ν = ∫⁻ h, f (h • x) ∂ν := by
  obtain ⟨g, hg⟩ := TauCeti.MulAction.exists_smul_out_eq (G := H) (y := x) rfl
  conv_rhs => rw [← hg]
  simp only [smul_smul]
  exact (lintegral_mul_right_eq_self (fun h ↦ f (h • Quotient.out _)) g).symm

omit [MeasurableSpace X] in
/-- Integrability of `f` along the orbit of `x` may be tested from the chosen representative of the
orbit. -/
theorem integrable_smul_out_iff {E : Type*} [NormedAddCommGroup E] (f : X → E) (x : X) :
    Integrable (fun h ↦ f (h • (Quotient.mk (orbitRel H X) x).out)) ν ↔
      Integrable (fun h ↦ f (h • x)) ν := by
  obtain ⟨g, hg⟩ := TauCeti.MulAction.exists_smul_out_eq (G := H) (y := x) rfl
  conv_rhs => rw [← hg]
  simp only [smul_smul]
  exact ((measurePreserving_mul_right ν g).integrable_comp_emb (measurableEmbedding_mulRight g)
    (g := fun h ↦ f (h • Quotient.out _))).symm

omit [MeasurableSpace X] in
/-- The integral of `f` along the orbit of `x` may be computed from the chosen representative of
the orbit. -/
theorem integral_smul_out {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E)
    (x : X) :
    ∫ h, f (h • (Quotient.mk (orbitRel H X) x).out) ∂ν = ∫ h, f (h • x) ∂ν := by
  obtain ⟨g, hg⟩ := TauCeti.MulAction.exists_smul_out_eq (G := H) (y := x) rfl
  conv_rhs => rw [← hg]
  simp only [smul_smul]
  exact (integral_mul_right_eq_self (fun h ↦ f (h • Quotient.out _)) g).symm

variable [SFinite ν] [MeasurableSMul₂ H X]

/-- The lower integral of a measurable function along the orbits is measurable on the orbit
space. -/
theorem _root_.Measurable.lintegral_smul_out {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun q : orbitRel.Quotient H X ↦ ∫⁻ h, f (h • q.out) ∂ν := by
  refine measurable_from_quotient.2 ?_
  have h : Measurable fun x : X ↦ ∫⁻ h, f (h • x) ∂ν :=
    Measurable.lintegral_prod_right' (f := fun p : X × H ↦ f (p.2 • p.1)) (by fun_prop)
  simpa only [Function.comp_def, MeasureTheory.lintegral_smul_out] using h

/-- The integral of a strongly measurable function along the orbits is strongly measurable on the
orbit space. -/
theorem StronglyMeasurable.integral_smul_out {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : X → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun q : orbitRel.Quotient H X ↦ ∫ h, f (h • q.out) ∂ν := by
  refine stronglyMeasurable_from_quotient.2 ?_
  have h : StronglyMeasurable fun x : X ↦ ∫ h, f (h • x) ∂ν :=
    StronglyMeasurable.integral_prod_right' (f := fun p : X × H ↦ f (p.2 • p.1))
      (hf.comp_measurable (by fun_prop))
  simpa only [Function.comp_def, MeasureTheory.integral_smul_out] using h

end Orbit

namespace Measure

/-! ### Unfolding a measure on the orbit space -/

/-- The measure on `X` to which a measure `ρ` on the orbit space `H \ X` **unfolds**: the integral
over `ρ` of the images of `ν` on the orbits. For `ν` right invariant,
`∫_X f d(ν.orbitUnfold ρ) = ∫_{H \ X} ∫_H f (h • x) dν(h) dρ`
(`MeasureTheory.Measure.lintegral_orbitUnfold`). -/
noncomputable def orbitUnfold (ν : Measure H) (ρ : Measure (orbitRel.Quotient H X)) : Measure X :=
  ρ.bind fun q ↦ ν.map (· • q.out)

variable (ν : Measure H)

theorem orbitUnfold_def (ρ : Measure (orbitRel.Quotient H X)) :
    ν.orbitUnfold ρ = ρ.bind fun q ↦ ν.map (· • q.out) :=
  (rfl)

/-- The zero measure on the orbit space unfolds to the zero measure. -/
@[simp]
theorem orbitUnfold_zero : ν.orbitUnfold (0 : Measure (orbitRel.Quotient H X)) = 0 := by
  rw [orbitUnfold_def, bind_zero_left]

/-- The **quotient measure** on the orbit space `H \ X` of a measure `μ` on `X`, for a measure `ν`
on `H`: the image of `μ` weighted by an orbit cutoff. When the action has an orbit cutoff and
`(x, h) ↦ h • x` carries `ν.cutoffMeasure μ × ν` to `μ`, it is the only measure on `H \ X` with
`∫_{H \ X} ∫_H f (h • x) dν(h) = ∫_X f dμ` for all measurable `f ≥ 0`
(`MeasureTheory.Measure.eq_quotientMeasure_iff`). -/
noncomputable def quotientMeasure (μ : Measure X) : Measure (orbitRel.Quotient H X) :=
  (ν.cutoffMeasure μ).map (Quotient.mk (orbitRel H X))

theorem quotientMeasure_def (μ : Measure X) :
    ν.quotientMeasure μ = (ν.cutoffMeasure μ).map (Quotient.mk (orbitRel H X)) :=
  (rfl)

/-- The quotient map carries the cutoff measure to the quotient measure. -/
theorem measurePreserving_quotientMk_quotientMeasure (μ : Measure X) :
    MeasurePreserving (Quotient.mk (orbitRel H X)) (ν.cutoffMeasure μ) (ν.quotientMeasure μ) :=
  ⟨measurable_quotient_mk'', (quotientMeasure_def ν μ).symm⟩

@[simp]
theorem quotientMeasure_zero : ν.quotientMeasure (0 : Measure X) = 0 := by
  rw [quotientMeasure_def, cutoffMeasure_zero, Measure.map_zero]

/-- The quotient measure is additive in the measure on `X`. -/
@[simp]
theorem quotientMeasure_add (μ μ' : Measure X) :
    ν.quotientMeasure (μ + μ') = ν.quotientMeasure μ + ν.quotientMeasure μ' := by
  rw [quotientMeasure_def, cutoffMeasure_add, Measure.map_add _ _ measurable_quotient_mk'',
    ← quotientMeasure_def, ← quotientMeasure_def]

/-- Scaling the measure on `X` scales the quotient measure by the same factor. -/
@[simp]
theorem quotientMeasure_smul_right (c : ℝ≥0∞) (μ : Measure X) :
    ν.quotientMeasure (c • μ) = c • ν.quotientMeasure μ := by
  rw [quotientMeasure_def, cutoffMeasure_smul,
    Measure.map_smul _ measurable_quotient_mk''.aemeasurable, ← quotientMeasure_def]

/-- The quotient measure of a measurable set `U` of orbits is the cutoff measure of the union of the
orbits in `U`. -/
@[simp]
theorem quotientMeasure_apply (μ : Measure X) {U : Set (orbitRel.Quotient H X)}
    (hU : MeasurableSet U) :
    ν.quotientMeasure μ U = ν.cutoffMeasure μ (Quotient.mk (orbitRel H X) ⁻¹' U) := by
  rw [quotientMeasure_def, map_apply measurable_quotient_mk'' hU]

variable {ν} {μ : Measure X} {ρ : Measure (orbitRel.Quotient H X)}

theorem lintegral_quotientMeasure {F : orbitRel.Quotient H X → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂ν.quotientMeasure μ = ∫⁻ x, F (Quotient.mk _ x) ∂ν.cutoffMeasure μ := by
  rw [quotientMeasure_def, lintegral_map hF measurable_quotient_mk'']

variable [MeasurableMul H] [ν.IsMulRightInvariant] [SFinite ν] [MeasurableSMul₂ H X]

omit [MeasurableMul H] [ν.IsMulRightInvariant] [SFinite ν] in
private theorem lintegral_map_smul {f : X → ℝ≥0∞} (hf : Measurable f) (x : X) :
    ∫⁻ y, f y ∂ν.map (· • x) = ∫⁻ h, f (h • x) ∂ν :=
  lintegral_map hf (measurable_smul_const x)

private theorem measurable_map_smul_out :
    Measurable fun q : orbitRel.Quotient H X ↦ ν.map (· • q.out) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h := (measurable_one.indicator hs : Measurable (s.indicator (1 : X → ℝ≥0∞)))
  simpa only [← lintegral_map_smul h, lintegral_indicator_one hs] using
    h.lintegral_smul_out (H := H) (ν := ν)

/-- **Unfolding**: `∫_X f d(ν.orbitUnfold ρ) = ∫_{H \ X} ∫_H f (h • x) dν(h) dρ` for measurable
`f ≥ 0`. -/
theorem lintegral_orbitUnfold (ρ : Measure (orbitRel.Quotient H X)) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂ν.orbitUnfold ρ = ∫⁻ q, ∫⁻ h, f (h • q.out) ∂ν ∂ρ := by
  rw [orbitUnfold_def, lintegral_bind measurable_map_smul_out.aemeasurable hf.aemeasurable]
  simp only [lintegral_map_smul hf]

/-- The unfolding of `ρ` gives a measurable set `s` the integral over `ρ` of the mass of the part
of each orbit in `s`. -/
theorem orbitUnfold_apply (ρ : Measure (orbitRel.Quotient H X)) {s : Set X}
    (hs : MeasurableSet s) :
    ν.orbitUnfold ρ s = ∫⁻ q, ν {h | h • q.out ∈ s} ∂ρ := by
  rw [orbitUnfold_def, bind_apply hs measurable_map_smul_out.aemeasurable]
  exact lintegral_congr fun q ↦ map_apply (measurable_smul_const q.out) hs

/-- Unfolding is additive in the measure on the orbit space. -/
@[simp]
theorem orbitUnfold_add (ρ ρ' : Measure (orbitRel.Quotient H X)) :
    ν.orbitUnfold (ρ + ρ') = ν.orbitUnfold ρ + ν.orbitUnfold ρ' := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  simp only [lintegral_add_measure, lintegral_orbitUnfold _ hf]

/-- Unfolding commutes with scaling the measure on the orbit space. -/
@[simp]
theorem orbitUnfold_smul_right (c : ℝ≥0∞) (ρ : Measure (orbitRel.Quotient H X)) :
    ν.orbitUnfold (c • ρ) = c • ν.orbitUnfold ρ := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  simp only [lintegral_smul_measure, lintegral_orbitUnfold _ hf]

/-- Unfolding commutes with scaling the measure on `H`. -/
@[simp]
theorem orbitUnfold_smul_left (c : ℝ≥0∞) (ρ : Measure (orbitRel.Quotient H X)) :
    (c • ν).orbitUnfold ρ = c • ν.orbitUnfold ρ := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  simp only [lintegral_smul_measure, lintegral_orbitUnfold _ hf, smul_eq_mul,
    lintegral_const_mul _ (hf.lintegral_smul_out (H := H) (ν := ν))]

/-- For any orbit cutoff `β`, a measure `ρ` on the orbit space is the image of its unfolding
weighted by `β`. -/
theorem map_quotientMk_withDensity_orbitUnfold {β : X → ℝ≥0∞} (hβ : IsOrbitCutoff ν β)
    (ρ : Measure (orbitRel.Quotient H X)) :
    ((ν.orbitUnfold ρ).withDensity β).map (Quotient.mk (orbitRel H X)) = ρ := by
  have hβm := hβ.measurable
  refine ext_of_lintegral _ fun F hF ↦ ?_
  have hFm : Measurable fun x : X ↦ F (Quotient.mk _ x) := hF.comp measurable_quotient_mk''
  rw [lintegral_map hF measurable_quotient_mk'',
    lintegral_withDensity_eq_lintegral_mul _ hβm hFm, lintegral_orbitUnfold _ (hβm.mul hFm)]
  refine lintegral_congr fun q ↦ ?_
  have hq (h : H) : Quotient.mk (orbitRel H X) (h • q.out) = q :=
    (Quotient.sound (mem_orbit q.out h)).trans q.out_eq
  simp only [Pi.mul_apply, hq]
  rw [lintegral_mul_const _ (by fun_prop), hβ.lintegral_smul, one_mul]

section Cutoff

variable [HasOrbitCutoff ν X]

/-- The quotient measure of the unfolding of `ρ` is `ρ`. -/
@[simp]
theorem quotientMeasure_orbitUnfold (ρ : Measure (orbitRel.Quotient H X)) :
    ν.quotientMeasure (ν.orbitUnfold ρ) = ρ := by
  rw [quotientMeasure_def, cutoffMeasure_def]
  exact map_quotientMk_withDensity_orbitUnfold (isOrbitCutoff_orbitCutoff ν) ρ

/-- A measure on the orbit space is determined by the measure on `X` to which it unfolds. -/
theorem orbitUnfold_injective :
    Function.Injective (ν.orbitUnfold : Measure (orbitRel.Quotient H X) → Measure X) :=
  Function.LeftInverse.injective quotientMeasure_orbitUnfold

end Cutoff

/-- If `(x, h) ↦ h • x` carries `ν.cutoffMeasure μ × ν` to `μ`, then the quotient measure of `μ`
unfolds to `μ`. -/
theorem orbitUnfold_quotientMeasure
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ) :
    ν.orbitUnfold (ν.quotientMeasure μ) = μ := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_orbitUnfold _ hf, lintegral_quotientMeasure hf.lintegral_smul_out,
    ← hμ.lintegral_comp hf, lintegral_prod _ (by fun_prop)]
  simp only [lintegral_smul_out]

/-- **The integration formula for nonnegative functions**:
`∫_{H \ X} ∫_H f (h • x) dν(h) = ∫_X f dμ` for measurable `f` with values in `[0, ∞]`. -/
theorem lintegral_quotientMeasure_lintegral
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, ∫⁻ h, f (h • q.out) ∂ν ∂ν.quotientMeasure μ = ∫⁻ x, f x ∂μ := by
  rw [← lintegral_orbitUnfold _ hf, orbitUnfold_quotientMeasure hμ]

/-- **Uniqueness of the quotient measure**: `ν.quotientMeasure μ` is the only measure on the orbit
space for which the integration formula holds for all measurable `f ≥ 0`. -/
theorem eq_quotientMeasure_iff [HasOrbitCutoff ν X]
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ) :
    ρ = ν.quotientMeasure μ ↔ ∀ f : X → ℝ≥0∞, Measurable f →
      ∫⁻ q, ∫⁻ h, f (h • q.out) ∂ν ∂ρ = ∫⁻ x, f x ∂μ := by
  refine ⟨fun h f hf ↦ h ▸ lintegral_quotientMeasure_lintegral hμ hf, fun h ↦ ?_⟩
  have h_unfold : ν.orbitUnfold ρ = μ :=
    ext_of_lintegral _ fun f hf ↦ by rw [lintegral_orbitUnfold _ hf, h f hf]
  rw [← h_unfold, quotientMeasure_orbitUnfold]

/-- Scaling the measure on `H` by `c` scales the quotient measure by `c⁻¹`. -/
theorem quotientMeasure_smul_left [HasOrbitCutoff ν X]
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) :
    (c • ν).quotientMeasure μ = c⁻¹ • ν.quotientMeasure μ := by
  have : HasOrbitCutoff (c • ν) X := by
    refine ⟨fun x ↦ c⁻¹ * ν.orbitCutoff x, ?_, fun x ↦ ?_⟩
    · exact (isOrbitCutoff_orbitCutoff ν).measurable.const_mul _
    · have h_meas := (isOrbitCutoff_orbitCutoff (X := X) ν).measurable
      rw [lintegral_smul_measure, lintegral_const_mul _ (by fun_prop),
        (isOrbitCutoff_orbitCutoff ν).lintegral_smul, mul_one, smul_eq_mul,
        ENNReal.mul_inv_cancel hc hc']
  have h_unfold : (c • ν).orbitUnfold (c⁻¹ • ν.quotientMeasure μ) = μ := by
    rw [orbitUnfold_smul_left, orbitUnfold_smul_right, orbitUnfold_quotientMeasure hμ, smul_smul,
      ENNReal.mul_inv_cancel hc hc', one_smul]
  rw [← quotientMeasure_orbitUnfold (ν := c • ν) (c⁻¹ • ν.quotientMeasure μ), h_unfold]

/-! ### Integrable functions -/

/-- A property that holds almost everywhere on `X` holds almost everywhere on almost every
orbit. -/
theorem ae_ae_smul_out_of_ae
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ q ∂ν.quotientMeasure μ, ∀ᵐ h ∂ν, p (h • q.out) := by
  -- Integrate the indicator of a measurable null set containing the exceptional points.
  obtain ⟨s, hs_sub, hs, hs_null⟩ := exists_measurable_superset_of_null hp
  have h_ind : Measurable (s.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hs
  have h_int : ∫⁻ q, ∫⁻ h, s.indicator 1 (h • q.out) ∂ν ∂ν.quotientMeasure μ = 0 := by
    rw [lintegral_quotientMeasure_lintegral hμ h_ind, lintegral_indicator_one hs, hs_null]
  filter_upwards [(lintegral_eq_zero_iff h_ind.lintegral_smul_out).1 h_int] with q hq
  have hq' := (lintegral_eq_zero_iff (h_ind.comp (measurable_smul_const q.out))).1 hq
  filter_upwards [hq'] with h hh
  by_contra h_not
  have h_mem : h • q.out ∈ s := hs_sub h_not
  simp [h_mem] at hh

variable {E : Type*} [NormedAddCommGroup E] {f : X → E}

/-- A function integrable on `X` is integrable along almost every orbit. -/
theorem ae_integrable_smul_out
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    (hf : Integrable f μ) :
    ∀ᵐ q ∂ν.quotientMeasure μ, Integrable (fun h ↦ f (h • q.out)) ν := by
  obtain ⟨g, hg, hfg⟩ := hf.aestronglyMeasurable
  have h_eNorm : Measurable fun x ↦ ‖g x‖ₑ := hg.eNorm
  have h_fin : ∫⁻ q, ∫⁻ h, ‖g (h • q.out)‖ₑ ∂ν ∂ν.quotientMeasure μ ≠ ∞ := by
    rw [lintegral_quotientMeasure_lintegral hμ h_eNorm]
    exact ((integrable_congr hfg).1 hf).2.ne
  filter_upwards [ae_lt_top h_eNorm.lintegral_smul_out h_fin, ae_ae_smul_out_of_ae hμ hfg]
    with q hq hq'
  exact (integrable_congr hq').2
    ⟨(hg.comp_measurable (measurable_smul_const q.out)).aestronglyMeasurable, hq⟩

variable [NormedSpace ℝ E]

/-- The integral of an integrable function along the orbits is integrable for the quotient
measure. -/
theorem integrable_integral_smul_out
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    (hf : Integrable f μ) :
    Integrable (fun q ↦ ∫ h, f (h • q.out) ∂ν) (ν.quotientMeasure μ) := by
  obtain ⟨g, hg, hfg⟩ := hf.aestronglyMeasurable
  have h_congr : (fun q : orbitRel.Quotient H X ↦ ∫ h, f (h • q.out) ∂ν)
      =ᵐ[ν.quotientMeasure μ] fun q ↦ ∫ h, g (h • q.out) ∂ν :=
    (ae_ae_smul_out_of_ae hμ hfg).mono fun q hq ↦ integral_congr_ae hq
  have h_eNorm : Measurable fun x ↦ ‖g x‖ₑ := hg.eNorm
  have h_fin : ∫⁻ x, ‖g x‖ₑ ∂μ < ∞ :=
    hasFiniteIntegral_iff_eNorm.1 ((integrable_congr hfg).1 hf).2
  refine (integrable_congr h_congr).2
    ⟨hg.integral_smul_out.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 ?_⟩
  calc ∫⁻ q, ‖∫ h, g (h • q.out) ∂ν‖ₑ ∂ν.quotientMeasure μ
      ≤ ∫⁻ q, ∫⁻ h, ‖g (h • q.out)‖ₑ ∂ν ∂ν.quotientMeasure μ :=
        lintegral_mono fun q ↦ eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ x, ‖g x‖ₑ ∂μ :=
        lintegral_quotientMeasure_lintegral hμ (f := fun x ↦ ‖g x‖ₑ) h_eNorm
    _ < ∞ := h_fin

/-- **The integration formula for integrable functions**:
`∫_{H \ X} ∫_H f (h • x) dν(h) = ∫_X f dμ` for `f` integrable with values in a real normed space.
The inner integral exists on almost every orbit
(`MeasureTheory.Measure.ae_integrable_smul_out`) and is integrable on the orbit space
(`MeasureTheory.Measure.integrable_integral_smul_out`). -/
theorem integral_quotientMeasure_integral [SFinite μ]
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    (hf : Integrable f μ) :
    ∫ q, ∫ h, f (h • q.out) ∂ν ∂ν.quotientMeasure μ = ∫ x, f x ∂μ := by
  have h_meas := (integrable_integral_smul_out hμ hf).aestronglyMeasurable
  rw [← (measurePreserving_quotientMk_quotientMeasure ν μ).map_eq] at h_meas ⊢
  rw [integral_map measurable_quotient_mk''.aemeasurable h_meas]
  simp only [integral_smul_out]
  exact hμ.integral_integral_comp hf

/-! ### Maps of orbit spaces -/

omit [MeasurableMul H] [ν.IsMulRightInvariant] in
/-- An `H`-equivariant map `φ : X → X` that preserves `μ` induces a map of the orbit space that
preserves the quotient measure. -/
theorem measurePreserving_orbitRelQuotientMap_quotientMeasure [HasOrbitCutoff ν X]
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    (φ : X →[H] X) (hφ : MeasurePreserving φ μ μ) :
    MeasurePreserving φ.orbitRelQuotientMap (ν.quotientMeasure μ) (ν.quotientMeasure μ) := by
  have hπ : Measurable (Quotient.mk (orbitRel H X)) := measurable_quotient_mk''
  have h_meas : Measurable φ.orbitRelQuotientMap :=
    measurable_from_quotient.2 (φ.orbitRelQuotientMap_comp_mk ▸ hπ.comp hφ.measurable)
  refine ⟨h_meas, ?_⟩
  -- `(x, h) ↦ h • φ x` also carries `ν.cutoffMeasure μ × ν` to `μ`.
  have h_unfold : MeasurePreserving (fun p : X × H ↦ p.2 • φ p.1)
      ((ν.cutoffMeasure μ).prod ν) μ := by
    simpa only [Function.comp_def, map_smul] using hφ.comp hμ
  have h_dist := identDistrib_cutoffMeasure_of_measurePreserving (.id ν) h_unfold hπ hφ.measurable
    fun h x ↦ Quotient.sound (mem_orbit x h)
  rw [quotientMeasure_def, Measure.map_map h_meas hπ, φ.orbitRelQuotientMap_comp_mk]
  exact h_dist.map_eq.symm

omit [MeasurableMul H] [ν.IsMulRightInvariant] in
/-- If an action on `X` commutes with the action of `H` and preserves `μ`, then the induced action
on the orbit space preserves the quotient measure. -/
theorem smulInvariantMeasure_quotientMeasure [HasOrbitCutoff ν X]
    (hμ : MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ)
    (L : Type*) [Monoid L] [MulAction L X] [SMulCommClass L H X] [MeasurableConstSMul L X]
    [SMulInvariantMeasure L X μ] :
    SMulInvariantMeasure L (orbitRel.Quotient H X) (ν.quotientMeasure μ) := by
  refine ⟨fun l s hs ↦ ?_⟩
  have h_map : (SMulCommClass.toMulActionHom H X l).orbitRelQuotientMap = (l • ·) := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => exact MulActionHom.orbitRelQuotientMap_mk _ x
  have h := measurePreserving_orbitRelQuotientMap_quotientMeasure hμ
    (SMulCommClass.toMulActionHom H X l) (measurePreserving_smul l μ)
  rw [h_map] at h
  exact h.measure_preimage hs.nullMeasurableSet

end Measure

end MeasureTheory
