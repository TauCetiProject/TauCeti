/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.ModularCharacter.RightInvariant
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Proper

/-!
# Weil's quotient measure on `H \ G`

Let `G` be a second countable locally compact Hausdorff group with a right Haar measure `μ`, and
`H` a closed subgroup with a right Haar measure `ν`. The orbit space `H \ G` of the action of `H`
on `G` by left multiplication is `MulAction.orbitRel.Quotient H G`, and `G` acts on it by right
translation, `H x ↦ H (x g)`. Suppose that the modular characters of `G` and of `H` agree on `H`.
Then `ν.quotientMeasure μ` (`TauCeti/MeasureTheory/Group/QuotientMeasure/Basic.lean`) is the unique
Radon measure on `H \ G` with Weil's integration formula
`∫_G f(g) dμ = ∫_{H \ G} ∫_H f(h g) dν(h)`, and it is invariant under right translation.

The integration formula extends from compactly supported continuous functions to measurable
functions with values in `[0, ∞]` and to integrable functions. Replacing `ν` by `c • ν` replaces
the quotient measure by its multiple by `c⁻¹`
(`MeasureTheory.Measure.quotientMeasure_smul_left`).

The hypothesis on the modular characters is necessary: if `H \ G` has any nonzero right invariant
measure that is finite on compact sets, then the modular characters agree on `H`
(`Subgroup.modularCharacter_coe_eq_of_smulInvariantMeasure`). When they agree, every such measure is
a multiple of the quotient measure (`Subgroup.exists_eq_smul_quotientMeasure`).

A right Haar measure is a measure that is right invariant, finite on compact sets and positive on
nonempty open sets. Since `G` is second countable, a measure on `H \ G` that is finite on compact
sets is regular, that is a Radon measure
(`MeasureTheory.Measure.regular_of_isFiniteMeasureOnCompacts_orbitRel_quotient`). A coset is written
`q`, with representative `q.out`. Right translation by `g` is `q ↦ MulOpposite.op g • q`, for the
action of `Gᵐᵒᵖ` on `H \ G` (`MulAction.orbitRel.Quotient.instMulActionOfSMulCommClass`), and right
invariance of a measure `ρ` on `H \ G` is
`MeasureTheory.SMulInvariantMeasure Gᵐᵒᵖ (MulAction.orbitRel.Quotient H G) ρ`.

## Main results

* `Subgroup.exists_unique_quotientMeasure`: existence and uniqueness of the quotient measure.
* `Subgroup.lintegral_quotientMeasure_lintegral`, `Subgroup.integral_quotientMeasure_integral`:
  Weil's integration formula for nonnegative measurable and for integrable functions.
* `Subgroup.ae_integrable_smul_out`, `Subgroup.integrable_integral_smul_out`: for an integrable
  function, the inner integral of the formula exists almost everywhere and is integrable.
* `Subgroup.smulInvariantMeasure_quotientMeasure`: right invariance.
* `Subgroup.modularCharacter_coe_eq_of_smulInvariantMeasure`,
  `Subgroup.exists_eq_smul_quotientMeasure`: the condition on the modular characters is necessary,
  and the invariant measure is unique up to scaling.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press, 1995, §2.6.
* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal NNReal

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] (H : Subgroup G) [IsClosed (H : Set G)] [LocallyCompactSpace H]
  {μ : Measure G} [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
  {ν : Measure H} [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]

section Matching

/-- **Unfolding.** If the modular characters of `G` and of the closed subgroup `H` agree on `H`,
then `(x, h) ↦ h x` carries `ν.cutoffMeasure μ × ν` to `μ`, for right Haar measures `μ` on `G` and
`ν` on `H`. This is the hypothesis of the results of
`TauCeti/MeasureTheory/Group/QuotientMeasure/Basic.lean`. -/
theorem measurePreserving_smul_cutoffMeasure
    (hmod : ∀ h : H, modularCharacter (h : G) = modularCharacter h) :
    MeasurePreserving (fun p : G × H ↦ p.2 • p.1) ((ν.cutoffMeasure μ).prod ν) μ := by
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  rw [cutoffMeasure_def]
  refine (isOrbitCutoff_orbitCutoff ν).measurePreserving_smul_of_map_smul_eq fun h ↦ ?_
  rw [← hmod, coe_inv]
  exact map_left_mul_eq_modularCharacter_inv_smul (h : G)

/-- **Weil's integration formula for nonnegative functions**:
`∫_{H \ G} ∫_H f(h g) dν(h) = ∫_G f dμ` for measurable `f` with values in `[0, ∞]`. -/
theorem lintegral_quotientMeasure_lintegral
    (hmod : ∀ h : H, modularCharacter (h : G) = modularCharacter h)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, ∫⁻ h : H, f (h * q.out) ∂ν ∂ν.quotientMeasure μ = ∫⁻ g, f g ∂μ := by
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  exact Measure.lintegral_quotientMeasure_lintegral (H.measurePreserving_smul_cutoffMeasure hmod) hf

/-- For `f` integrable on `G`, the function `h ↦ f(h g)` is integrable on `H` for almost every coset
`H g`. -/
theorem ae_integrable_smul_out
    (hmod : ∀ h : H, modularCharacter (h : G) = modularCharacter h)
    {E : Type*} [NormedAddCommGroup E] {f : G → E} (hf : Integrable f μ) :
    ∀ᵐ q ∂ν.quotientMeasure μ, Integrable (fun h : H ↦ f (h * q.out)) ν := by
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  exact Measure.ae_integrable_smul_out (H.measurePreserving_smul_cutoffMeasure hmod) hf

/-- For `f` integrable on `G`, the integral `∫_H f(h g) dν(h)` is integrable over `H \ G`. -/
theorem integrable_integral_smul_out
    (hmod : ∀ h : H, modularCharacter (h : G) = modularCharacter h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} (hf : Integrable f μ) :
    Integrable (fun q ↦ ∫ h : H, f (h * q.out) ∂ν) (ν.quotientMeasure μ) := by
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  exact Measure.integrable_integral_smul_out (H.measurePreserving_smul_cutoffMeasure hmod) hf

/-- **Weil's integration formula for integrable functions**:
`∫_{H \ G} ∫_H f(h g) dν(h) = ∫_G f dμ` for `f` integrable on `G`. The inner integral exists for
almost every coset (`Subgroup.ae_integrable_smul_out`) and is integrable over `H \ G`
(`Subgroup.integrable_integral_smul_out`). -/
theorem integral_quotientMeasure_integral
    (hmod : ∀ h : H, modularCharacter (h : G) = modularCharacter h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E} (hf : Integrable f μ) :
    ∫ q, ∫ h : H, f (h * q.out) ∂ν ∂ν.quotientMeasure μ = ∫ g, f g ∂μ := by
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  exact Measure.integral_quotientMeasure_integral (H.measurePreserving_smul_cutoffMeasure hmod) hf

/-- **Right invariance of the quotient measure**: the right translations `H x ↦ H (x g)`, that is
the action of `Gᵐᵒᵖ` on `H \ G`, preserve it. -/
theorem smulInvariantMeasure_quotientMeasure
    (hmod : ∀ h : H, modularCharacter (h : G) = modularCharacter h) :
    SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) (ν.quotientMeasure μ) := by
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  exact Measure.smulInvariantMeasure_quotientMeasure (H.measurePreserving_smul_cutoffMeasure hmod) _

/-- **Weil's quotient measure.** Let `H` be a closed subgroup of a second countable locally compact
Hausdorff group `G` such that the modular characters of `G` and `H` agree on `H`, and let `μ` and
`ν` be right Haar measures on `G` and `H`. There is exactly one right invariant measure `ρ` on
`H \ G`, finite on compact sets, with `∫_G f dμ = ∫_{H \ G} ∫_H f(h g) dν(h) dρ` for every
compactly supported continuous `f`. It is `ν.quotientMeasure μ`. -/
theorem exists_unique_quotientMeasure (H : Subgroup G) (hH : IsClosed (H : Set G))
    [LocallyCompactSpace H] (μ : Measure G) [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
    (ν : Measure H) [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    (hmod : ∀ h : H, modularCharacter (h : G) = modularCharacter h) :
    ∃! ρ : Measure (orbitRel.Quotient H G), IsFiniteMeasureOnCompacts ρ ∧
      (∀ g : G, ρ.map (fun q ↦ Quotient.mk (orbitRel H G) (q.out * g)) = ρ) ∧
      ∀ f : G → ℝ, Continuous f → HasCompactSupport f →
        ∫ g, f g ∂μ = ∫ q, ∫ h : H, f (h * q.out) ∂ν ∂ρ := by
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  refine ⟨ν.quotientMeasure μ, ⟨?_, fun g ↦ ?_, fun f hf hfc ↦ ?_⟩, fun ρ ⟨_, _, hρ⟩ ↦ ?_⟩
  · exact isFiniteMeasureOnCompacts_quotientMeasure (H.measurePreserving_smul_cutoffMeasure hmod)
  · have := H.smulInvariantMeasure_quotientMeasure (μ := μ) (ν := ν) hmod
    -- `q ↦ H (q.out * g)` is the action of `g` on `H \ G`.
    have h_smul : (fun q : orbitRel.Quotient H G ↦ Quotient.mk (orbitRel H G) (q.out * g)) =
        (MulOpposite.op g • ·) :=
      funext fun q ↦ (orbitRel.Quotient.smul_mk (MulOpposite.op g) q.out).symm.trans
        (congrArg _ q.out_eq)
    rw [h_smul]
    exact (measurePreserving_smul (MulOpposite.op g) _).map_eq
  · exact (H.integral_quotientMeasure_integral hmod (hf.integrable_of_hasCompactSupport hfc)).symm
  · exact eq_quotientMeasure_of_integral_eq fun f hf hfc ↦ (hρ f hf hfc).symm

end Matching

/-! ### Invariant measures on `H \ G` -/

section Invariant

variable {ρ : Measure (orbitRel.Quotient H G)}

omit [LocallyCompactSpace G] [T2Space G] [IsClosed (H : Set G)] [ν.IsOpenPosMeasure] in
/-- A right invariant measure on `H \ G` unfolds to a right invariant measure on `G`. -/
theorem isMulRightInvariant_orbitUnfold
    [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] :
    (ν.orbitUnfold ρ).IsMulRightInvariant := by
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  refine ⟨fun g ↦ ext_of_lintegral _ fun f hf ↦ ?_⟩
  have hfg : Measurable fun x ↦ f (x * g) := hf.comp (measurable_mul_const g)
  rw [lintegral_map hf (measurable_mul_const g), lintegral_orbitUnfold ρ hfg,
    lintegral_orbitUnfold ρ hf,
    ← (measurePreserving_smul (MulOpposite.op g) ρ).lintegral_comp
      (hf.lintegral_smul_out (H := H) (ν := ν))]
  refine lintegral_congr fun q ↦ ?_
  induction q using Quotient.inductionOn with
  | h x =>
    rw [orbitRel.Quotient.smul_mk, lintegral_smul_out (fun x ↦ f (x * g)), lintegral_smul_out]
    simp only [op_smul_eq_mul, smul_mul_assoc]

variable [IsFiniteMeasureOnCompacts ρ]

/-- **The condition on the modular characters is necessary.** If `H \ G` has a nonzero right
invariant measure that is finite on compact sets, then the modular characters of `G` and of `H`
agree on `H`. -/
theorem modularCharacter_coe_eq_of_smulInvariantMeasure [NeZero ρ]
    [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] (h : H) :
    modularCharacter (h : G) = modularCharacter h := by
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  -- The unfolding `m` of `ρ` along a right Haar measure `ν` of `H` is a right Haar measure of `G`.
  -- Left translation by `h` scales `ν`, hence `m`, by `Δ_H(h⁻¹)`, and `m` by `Δ_G(h⁻¹)`.
  let ν : Measure H := (haar : Measure H).inv
  have : ν.IsMulRightInvariant := inferInstance
  have : IsFiniteMeasureOnCompacts ν := inferInstance
  have : ν.IsOpenPosMeasure := inferInstance
  let m : Measure G := ν.orbitUnfold ρ
  have : m.IsMulRightInvariant := H.isMulRightInvariant_orbitUnfold
  have : IsFiniteMeasureOnCompacts m := isFiniteMeasureOnCompacts_orbitUnfold ρ
  have hm : m ≠ 0 := fun h0 ↦ NeZero.ne ρ <| by
    rw [← quotientMeasure_orbitUnfold (ν := ν) ρ, show ν.orbitUnfold ρ = 0 from h0,
      quotientMeasure_zero]
  have h_left (a : H) : (modularCharacter (a⁻¹ : G) : ℝ≥0) • m = modularCharacter a⁻¹ • m := by
    rw [← map_left_mul_eq_modularCharacter_inv_smul (a : G)]
    refine ext_of_lintegral _ fun f hf ↦ ?_
    have hfa : Measurable fun x ↦ f ((a : G) * x) := hf.comp (measurable_const_mul _)
    have h_ν (x : G) : ∫⁻ b : H, f ((a : G) * (b • x)) ∂ν =
        modularCharacter a⁻¹ * ∫⁻ b : H, f (b • x) ∂ν := by
      have h_map := lintegral_map (μ := ν) (f := fun b : H ↦ f (b • x)) (g := (a * ·))
        (hf.comp (measurable_smul_const x)) (measurable_const_mul a)
      rw [map_left_mul_eq_modularCharacter_inv_smul, ← coe_nnreal_smul,
        lintegral_smul_measure, smul_eq_mul] at h_map
      simpa only [mul_smul, Subgroup.smul_def a, smul_eq_mul] using h_map.symm
    rw [lintegral_map hf (measurable_const_mul _), lintegral_orbitUnfold ρ hfa,
      ← coe_nnreal_smul, lintegral_smul_measure, lintegral_orbitUnfold ρ hf, smul_eq_mul,
      ← lintegral_const_mul _ hf.lintegral_smul_out]
    simp only [h_ν]
  obtain ⟨s, -, -, hs_pos, hs_fin⟩ :=
    m.exists_subset_measure_lt_top .univ (measure_univ_pos.2 hm)
  have h_s := congrArg (fun m' : Measure G ↦ m' s) (h_left h⁻¹)
  simpa [← coe_nnreal_smul, ENNReal.mul_left_inj hs_pos.ne' hs_fin.ne] using h_s

/-- **Uniqueness of the invariant measure on `H \ G`.** Suppose that the modular characters of `G`
and `H` agree on `H`. Every right invariant measure on `H \ G` that is finite on compact sets is a
scalar multiple of the quotient measure. -/
theorem exists_eq_smul_quotientMeasure [μ.IsOpenPosMeasure]
    [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ] :
    ∃ c : ℝ≥0, ρ = c • ν.quotientMeasure μ := by
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have : (ν.orbitUnfold ρ).IsMulRightInvariant := H.isMulRightInvariant_orbitUnfold
  have : IsFiniteMeasureOnCompacts (ν.orbitUnfold ρ) := isFiniteMeasureOnCompacts_orbitUnfold ρ
  have : μ.inv.IsHaarMeasure := {}
  -- Uniqueness of left Haar measure, applied to the inverses of the right invariant measures.
  have h_inv := isMulLeftInvariant_eq_smul (ν.orbitUnfold ρ).inv μ.inv
  set c := haarScalarFactor (ν.orbitUnfold ρ).inv μ.inv
  have h_unfold : ν.orbitUnfold ρ = c • μ := by
    rw [← Measure.inv_inv (ν.orbitUnfold ρ), h_inv, Measure.inv_def,
      Measure.map_smul _ measurable_inv.aemeasurable, ← Measure.inv_def, Measure.inv_inv]
  refine ⟨c, ?_⟩
  rw [← quotientMeasure_orbitUnfold (ν := ν) ρ, h_unfold, ← coe_nnreal_smul,
    quotientMeasure_smul_right, coe_nnreal_smul]

end Invariant

end Subgroup
