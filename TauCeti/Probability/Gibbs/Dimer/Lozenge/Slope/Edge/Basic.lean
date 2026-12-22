/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Slope.Basic
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Frozen.Basic
public import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import TauCeti.Dynamics.SymbolicDynamics.Shift

/-!
# Invariant Gibbs measures on the edge `t = 0` of the slope triangle

Let `Φ₂` be the plane tilings with no lozenge of type 2 (`TauCeti.typeTwoFreeTilings`), the row
tilings `M_ε`, and `rowCode ω = (x ↦ ω ⟨(x, 0), 0⟩)` the row code; the shift is
`σ ε = (x ↦ ε (x − 1))`, which is `SymbolicDynamics.FullShift.shift (-1)`.

A translation-invariant probability measure `μ` carried by plane tilings has slope `(s, 0)` if and
only if it is carried by `Φ₂` and gives the edge `⟨0, 0⟩` probability `s`
(`TauCeti.lozengeSlope_eq_mk_zero_iff`): density `0` of the direction `e₂` puts no edge of that
direction in the tiling almost surely, by invariance and countability.

The push-forward along `rowCode` is then a bijection from the invariant lozenge Gibbs measures of
slope `(s, 0)` onto the probability measures `ν` on `ℤ → Bool` preserved by `σ` with
`ν {ε | ε 0 = true} = s` (`TauCeti.bijOn_map_rowCode`): on `Φ₂` the row code is inverted by
`rowTiling` (`TauCeti.map_rowTiling_map_rowCode`), the translation by `e₁` becomes `σ` and the
translation by `e₂` acts trivially, and every probability measure carried by `Φ₂` is lozenge Gibbs.
Such a measure is ergodic under `ℤ²` exactly when its push-forward is ergodic under `σ`
(`TauCeti.ergodicVAdd_iff_ergodic_map_rowCode`): on `Φ₂` the row code turns the translation by `w`
into the shift by `-w.1` (`TauCeti.rowCode_vadd_of_mem_typeTwoFreeTilings`), and a `σ`-invariant
set is invariant under every shift.

The row-code identities used here (`TauCeti.rowCode_vadd_mk_zero`,
`TauCeti.preimage_rowTiling_preimage_vadd`) and the measurability of `Φ₂`
(`TauCeti.measurableSet_typeTwoFreeTilings`) live with the row code, and the passage from `σ` to
every shift is `MeasureTheory.MeasurePreserving.shift_zsmul`.

## Main statements

* `TauCeti.lozengeSlope_eq_mk_zero_iff`: characterisation of the measures of slope `(s, 0)`;
  `TauCeti.lozengeSlope_eq_mk_zero_iff_of_mem_lozengeGibbsInvariant` for invariant Gibbs measures.
* `TauCeti.bijOn_map_rowCode`: the push-forward along the row code is a bijection onto the
  `σ`-invariant measures of density `s`.
* `TauCeti.ergodicVAdd_iff_ergodic_map_rowCode`: it preserves and reflects ergodicity.
* `TauCeti.slopeEdge_ergodicGibbs_equiv`: the two together, for the measures of slope `(s, 0)`.
* `TauCeti.slopeEdgeHomeomorph`: the bijection is a homeomorphism for convergence in
  distribution, with inverse the push-forward along `rowTiling`.

## References

* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Exercise 13.
* S. Sheffield, *Random surfaces*, Astérisque 304 (2005), Theorem 9.5.1.
-/

public section

noncomputable section

open MeasureTheory Set SymbolicDynamics.FullShift

namespace TauCeti

/-! ### Slopes on the edge `t = 0` -/

section Slope

variable {μ : Measure (TriEdge → Bool)} [IsProbabilityMeasure μ]
  [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ]

/-- A translation-invariant probability measure carried by plane tilings is carried by `Φ₂`
exactly when the density of the direction `e₂` vanishes. -/
theorem ae_mem_typeTwoFreeTilings_iff (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) :
    (∀ᵐ ω ∂μ, ω ∈ typeTwoFreeTilings) ↔ lozengeEdgeDensity μ 1 = 0 := by
  rw [lozengeEdgeDensity_def, measureReal_eq_zero_iff]
  constructor
  · intro h
    exact measure_eq_zero_iff_ae_notMem.2 (h.mono fun ω hω h1 => by
      simp [(mem_typeTwoFreeTilings.1 hω).2 0] at h1)
  · intro h0
    have hnull : ∀ v : ℤ × ℤ, μ {ω | ω ⟨v, 1⟩ = true} = 0 := fun v => by
      rw [← measureReal_eq_zero_iff, measureReal_setOf_apply_eq_true_eq_lozengeEdgeDensity,
        lozengeEdgeDensity_def, measureReal_eq_zero_iff]
      exact h0
    have hall : ∀ᵐ ω ∂μ, ∀ v : ℤ × ℤ, ω ⟨v, 1⟩ = false := by
      rw [ae_all_iff]
      exact fun v => (measure_eq_zero_iff_ae_notMem.1 (hnull v)).mono fun ω hω => by
        simpa using hω
    filter_upwards [hμ, hall] with ω h1 h2
    exact mem_typeTwoFreeTilings.2 ⟨h1, h2⟩

/-- **Slopes on the edge `t = 0`.** A translation-invariant probability measure carried by plane
tilings has slope `(s, 0)` if and only if it is carried by `Φ₂` and contains the edge `⟨0, 0⟩`
with probability `s`. -/
theorem lozengeSlope_eq_mk_zero_iff (hμ : ∀ᵐ ω ∂μ, IsTiling univ {e | ω e = true}) (s : ℝ) :
    lozengeSlope μ = (s, 0) ↔
      (∀ᵐ ω ∂μ, ω ∈ typeTwoFreeTilings) ∧ μ.real {ω | ω ⟨0, 0⟩ = true} = s := by
  rw [ae_mem_typeTwoFreeTilings_iff hμ, Prod.ext_iff, lozengeSlope_fst, lozengeSlope_snd,
    lozengeEdgeDensity_def μ 0]
  exact and_comm

end Slope

/-- `TauCeti.lozengeSlope_eq_mk_zero_iff` for an invariant lozenge Gibbs measure: it has slope
`(s, 0)` if and only if it is carried by `Φ₂` and contains the edge `⟨0, 0⟩` with probability
`s`. -/
theorem lozengeSlope_eq_mk_zero_iff_of_mem_lozengeGibbsInvariant {μ : Measure (TriEdge → Bool)}
    (hμ : μ ∈ lozengeGibbsInvariant) (s : ℝ) :
    lozengeSlope μ = (s, 0) ↔
      (∀ᵐ ω ∂μ, ω ∈ typeTwoFreeTilings) ∧ μ.real {ω | ω ⟨0, 0⟩ = true} = s := by
  obtain ⟨hG, hinv⟩ := mem_lozengeGibbsInvariant_iff.1 hμ
  have := hG.isProbabilityMeasure
  exact lozengeSlope_eq_mk_zero_iff hG.ae_isTiling s

/-- An invariant lozenge Gibbs measure of slope `(s, 0)` is carried by `Φ₂`. -/
theorem ae_mem_typeTwoFreeTilings_of_lozengeSlope_eq_mk_zero {μ : Measure (TriEdge → Bool)}
    (hμ : μ ∈ lozengeGibbsInvariant) {s : ℝ} (hs : lozengeSlope μ = (s, 0)) :
    ∀ᵐ ω ∂μ, ω ∈ typeTwoFreeTilings :=
  ((lozengeSlope_eq_mk_zero_iff_of_mem_lozengeGibbsInvariant hμ s).1 hs).1

/-! ### The row code -/

/-- On `Φ₂` the row tiling inverts the row code, so a measure carried by `Φ₂` is the push-forward
along `rowTiling` of its push-forward along `rowCode`. -/
theorem map_rowTiling_map_rowCode {μ : Measure (TriEdge → Bool)}
    (hμ : ∀ᵐ ω ∂μ, ω ∈ typeTwoFreeTilings) : (μ.map rowCode).map rowTiling = μ := by
  rw [Measure.map_map continuous_rowTiling.measurable measurable_rowCode]
  conv_rhs => rw [← Measure.map_id (μ := μ)]
  exact Measure.map_congr (hμ.mono fun ω hω => rowTiling_rowCode_of_mem_typeTwoFreeTilings hω)

/-- The push-forward along `rowCode` of the push-forward along `rowTiling` is the identity. -/
@[simp] theorem map_rowCode_map_rowTiling (ν : Measure (ℤ → Bool)) :
    (ν.map rowTiling).map rowCode = ν := by
  rw [Measure.map_map measurable_rowCode continuous_rowTiling.measurable]
  have : rowCode ∘ rowTiling = id := funext rowCode_rowTiling
  rw [this, Measure.map_id]

/-- The push-forward along `rowTiling` of a measure preserved by `σ` is translation-invariant. -/
theorem vaddInvariantMeasure_map_rowTiling {ν : Measure (ℤ → Bool)}
    (h : MeasurePreserving (shift (-1)) ν ν) :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (ν.map rowTiling) := by
  refine ⟨fun w A hA => MeasurePreserving.measure_preimage ?_ hA.nullMeasurableSet⟩
  refine (continuous_rowTiling.measurable.measurePreserving ν).of_semiconj
    (by simpa using h.shift_zsmul w.1 : MeasurePreserving (shift (-w.1)) ν ν) (fun ε => ?_)
    (measurable_const_vadd w)
  rw [rowTiling_vadd, shift_neg_eq]

/-- The push-forward along `rowCode` of a translation-invariant measure is preserved by
`σ = shift (-1)`. -/
theorem measurePreserving_shift_map_rowCode (μ : Measure (TriEdge → Bool))
    [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ] :
    MeasurePreserving (shift (-1)) (μ.map rowCode) (μ.map rowCode) := by
  refine (measurable_rowCode.measurePreserving μ).of_semiconj
    (measurePreserving_vadd ((1, 0) : ℤ × ℤ) μ) (fun ω => ?_) (measurable_shift _)
  rw [rowCode_vadd_mk_zero, shift_neg_eq]

/-- **The row code bijection.** For every `s`, the push-forward along the row code is a bijection
from the invariant lozenge Gibbs measures of slope `(s, 0)` onto the probability measures on
`ℤ → Bool` preserved by `σ = shift (-1)` in which `ε 0` holds with probability `s`. -/
theorem bijOn_map_rowCode (s : ℝ) :
    BijOn (fun μ : Measure (TriEdge → Bool) => μ.map rowCode)
      {μ | μ ∈ lozengeGibbsInvariant ∧ lozengeSlope μ = (s, 0)}
      {ν | IsProbabilityMeasure ν ∧ MeasurePreserving (shift (-1)) ν ν ∧
        ν.real {ε | ε 0 = true} = s} := by
  refine ⟨fun μ hμ => ?_, fun μ hμ μ' hμ' h => ?_, fun ν hν => ?_⟩
  · obtain ⟨hG, hinv⟩ := mem_lozengeGibbsInvariant_iff.1 hμ.1
    have := hG.isProbabilityMeasure
    refine ⟨inferInstance, measurePreserving_shift_map_rowCode μ, ?_⟩
    · rw [map_measureReal_apply measurable_rowCode (measurableSet_setOf_apply_eq_true _)]
      simpa [Prod.mk_zero_zero] using
        ((lozengeSlope_eq_mk_zero_iff_of_mem_lozengeGibbsInvariant hμ.1 s).1 hμ.2).2
  · rw [← map_rowTiling_map_rowCode
        (ae_mem_typeTwoFreeTilings_of_lozengeSlope_eq_mk_zero hμ.1 hμ.2),
      ← map_rowTiling_map_rowCode
        (ae_mem_typeTwoFreeTilings_of_lozengeSlope_eq_mk_zero hμ'.1 hμ'.2)]
    exact congrArg (fun ν => ν.map rowTiling) h
  · obtain ⟨hprob, hσ, hs⟩ := hν
    have hae : ∀ᵐ ω ∂(ν.map rowTiling), ω ∈ typeTwoFreeTilings :=
      (ae_map_iff continuous_rowTiling.aemeasurable measurableSet_typeTwoFreeTilings).2
        (ae_of_all _ rowTiling_mem_typeTwoFreeTilings)
    have := vaddInvariantMeasure_map_rowTiling hσ
    refine ⟨ν.map rowTiling, ⟨?_, ?_⟩, map_rowCode_map_rowTiling ν⟩
    · exact mem_lozengeGibbsInvariant_iff.2 ⟨isLozengeGibbs_of_ae_mem_typeTwoFreeTilings hae,
        inferInstance⟩
    · refine (lozengeSlope_eq_mk_zero_iff (hae.mono fun ω h => (mem_typeTwoFreeTilings.1 h).1)
        s).2 ⟨hae, ?_⟩
      rw [map_measureReal_apply continuous_rowTiling.measurable
        (measurableSet_setOf_apply_eq_true _)]
      simpa using hs

/-! ### Ergodicity -/

/-- **Ergodicity on the edge `t = 0`.** A translation-invariant probability measure carried by
`Φ₂` is ergodic under `ℤ²` exactly when its push-forward along the row code is ergodic under
`σ = shift (-1)`. -/
theorem ergodicVAdd_iff_ergodic_map_rowCode {μ : Measure (TriEdge → Bool)}
    [VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) μ] (hμ : ∀ᵐ ω ∂μ, ω ∈ typeTwoFreeTilings) :
    ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ ↔ Ergodic (shift (-1)) (μ.map rowCode) := by
  have hσ := measurePreserving_shift_map_rowCode μ
  constructor
  · intro herg
    refine ⟨hσ, PreErgodic.of_preimage_eq_of_measurable (measurable_shift _)
      hσ.quasiMeasurePreserving fun A hA hAσ => ?_⟩
    rw [← (measurable_rowCode.measurePreserving μ).aeconst_preimage hA.nullMeasurableSet]
    refine herg.aeconst_of_forall_preimage_vadd_ae_eq (measurable_rowCode hA) fun w => ?_
    have hAw : shift (-w.1) ⁻¹' A = A := by
      simpa using preimage_shift_zsmul_eq_of_preimage_shift_eq hAσ w.1
    filter_upwards [hμ] with ω hω
    simp only [mem_preimage]
    rw [rowCode_vadd_of_mem_typeTwoFreeTilings w hω, ← mem_preimage (f := shift (-w.1)), hAw]
  · intro herg
    refine (ergodicVAdd_iff _ _ _).2 ⟨inferInstance, fun {s} hs hinv => ?_⟩
    have hT : MeasurePreserving rowTiling (μ.map rowCode) μ :=
      ⟨continuous_rowTiling.measurable, map_rowTiling_map_rowCode hμ⟩
    have hA : shift (-1) ⁻¹' (rowTiling ⁻¹' s) =ᵐ[μ.map rowCode] rowTiling ⁻¹' s := by
      rw [← preimage_rowTiling_preimage_vadd (1, 0)]
      exact hT.quasiMeasurePreserving.preimage_ae_eq (hinv (1, 0))
    exact (hT.aeconst_preimage hs.nullMeasurableSet).1
      (herg.aeconst_set (continuous_rowTiling.measurable hs).nullMeasurableSet hA)

/-- **The edge `t = 0` of the slope triangle.** For every `s`, the push-forward along the row code
is a bijection from the invariant lozenge Gibbs measures of slope `(s, 0)` onto the probability
measures on `ℤ → Bool` preserved by `σ = shift (-1)` in which `ε 0` holds with probability `s`,
and such a Gibbs measure is ergodic under `ℤ²` exactly when its push-forward is ergodic under `σ`.
-/
theorem slopeEdge_ergodicGibbs_equiv (s : ℝ) :
    BijOn (fun μ : Measure (TriEdge → Bool) => μ.map rowCode)
      {μ | μ ∈ lozengeGibbsInvariant ∧ lozengeSlope μ = (s, 0)}
      {ν | IsProbabilityMeasure ν ∧ MeasurePreserving (shift (-1)) ν ν ∧
        ν.real {ε | ε 0 = true} = s} ∧
      ∀ μ ∈ lozengeGibbsInvariant, lozengeSlope μ = (s, 0) →
        (ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ ↔ Ergodic (shift (-1)) (μ.map rowCode)) := by
  refine ⟨bijOn_map_rowCode s, fun μ hμ hslope => ?_⟩
  have := (mem_lozengeGibbsInvariant_iff.1 hμ).2
  exact ergodicVAdd_iff_ergodic_map_rowCode
    (ae_mem_typeTwoFreeTilings_of_lozengeSlope_eq_mk_zero hμ hslope)

/-! ### The row code as a homeomorphism -/

/-- **The row code bijection is a homeomorphism.** For every `s`, the push-forward along the row
code is a homeomorphism, for the topologies of convergence in distribution, from the invariant
lozenge Gibbs probability measures of slope `(s, 0)` onto the probability measures on `ℤ → Bool`
preserved by `σ = shift (-1)` in which `ε 0` holds with probability `s`. Its inverse is the
push-forward along `rowTiling`, and both are continuous since `rowCode` and `rowTiling` are. Both
are restrictions of push-forwards of measures, so they are affine (`Measure.map_add`,
`Measure.map_smul`). -/
def slopeEdgeHomeomorph (s : ℝ) :
    {μ : ProbabilityMeasure (TriEdge → Bool) //
      (μ : Measure (TriEdge → Bool)) ∈ lozengeGibbsInvariant ∧ lozengeSlope μ = (s, 0)} ≃ₜ
    {ν : ProbabilityMeasure (ℤ → Bool) //
      MeasurePreserving (shift (-1)) (ν : Measure (ℤ → Bool)) ν ∧
        (ν : Measure (ℤ → Bool)).real {ε | ε 0 = true} = s} where
  toFun μ := ⟨μ.val.map rowCode, ((bijOn_map_rowCode s).mapsTo μ.prop).2⟩
  invFun ν := ⟨ν.val.map rowTiling, by
    obtain ⟨μ, hμ, hμν⟩ := (bijOn_map_rowCode s).surjOn
      (show (ν.val : Measure (ℤ → Bool)) ∈ _ from ⟨inferInstance, ν.prop⟩)
    rw [ProbabilityMeasure.toMeasure_map, ← hμν,
      map_rowTiling_map_rowCode (ae_mem_typeTwoFreeTilings_of_lozengeSlope_eq_mk_zero hμ.1 hμ.2)]
    exact hμ⟩
  left_inv μ := Subtype.ext <| ProbabilityMeasure.toMeasure_injective <| by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    exact map_rowTiling_map_rowCode
      (ae_mem_typeTwoFreeTilings_of_lozengeSlope_eq_mk_zero μ.prop.1 μ.prop.2)
  right_inv ν := Subtype.ext <| ProbabilityMeasure.toMeasure_injective <| by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    exact map_rowCode_map_rowTiling ν.val
  continuous_toFun := ((ProbabilityMeasure.continuous_map continuous_rowCode).comp
    continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((ProbabilityMeasure.continuous_map continuous_rowTiling).comp
    continuous_subtypeVal).subtype_mk _

@[simp] theorem coe_slopeEdgeHomeomorph_apply (s : ℝ)
    (μ : {μ : ProbabilityMeasure (TriEdge → Bool) //
      (μ : Measure (TriEdge → Bool)) ∈ lozengeGibbsInvariant ∧ lozengeSlope μ = (s, 0)}) :
    ((slopeEdgeHomeomorph s μ).val : Measure (ℤ → Bool)) = (μ.val : Measure _).map rowCode :=
  (rfl)

@[simp] theorem coe_slopeEdgeHomeomorph_symm_apply (s : ℝ)
    (ν : {ν : ProbabilityMeasure (ℤ → Bool) //
      MeasurePreserving (shift (-1)) (ν : Measure (ℤ → Bool)) ν ∧
        (ν : Measure (ℤ → Bool)).real {ε | ε 0 = true} = s}) :
    (((slopeEdgeHomeomorph s).symm ν).val : Measure (TriEdge → Bool)) =
      (ν.val : Measure _).map rowTiling :=
  (rfl)

end TauCeti
