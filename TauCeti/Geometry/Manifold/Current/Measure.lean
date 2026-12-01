/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Mass
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.ContentOfOpens
import TauCeti.MeasureTheory.Measure.Regular

/-!
# The mass measure of a current

`Current.massMeasure` uses `contentOfOpens` to extend `Current.localMass` from open sets
to a Radon measure for locally finite mass currents. Its total mass is then `Current.mass`.
For currents without locally finite mass it is zero. `Current.massMeasure_le_of_enorm_apply_le`
compares it with outer regular measures satisfying an integral bound on evaluations.
The reverse bound need not hold for a discontinuous fibre metric: lowering the comass at a
single point does not relax the unit comass constraint on continuous forms there if the
comass off that point already imposes a stricter bound.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.5 and §4.1.7 (the variation measure of a current).
-/

public noncomputable section

open Bundle MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Current

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [T2Space M] {k : ℕ}

/-- Implementation content on the subtype of `⊤ : Opens M`; its pushforward defines
`massMeasure` on the manifold. -/
private def massContent (T : Current I M k) (hT : T.HasLocallyFiniteMass) : Content (⊤ : Opens M) :=
  contentOfOpens (m := fun U ↦ T.localMass U)
    (fun _ _ h ↦ localMass_mono h)
    (fun U V _ _ ↦ localMass_union_le U.isOpen V.isOpen)
    (fun _ _ _ _ h ↦ localMass_add_localMass_le (Opens.coe_disjoint.2 h))
    fun _ hK _ ↦ by
      obtain ⟨V, hV, hKV, -, -, hfin⟩ :=
        hT.exists_open_localMass_ne_top hK isOpen_univ (subset_univ _)
      exact ⟨⟨V, hV⟩, hKV, hfin⟩

variable [MeasurableSpace M] [BorelSpace M]
/-- The Borel mass measure of `T`, obtained from its variational mass on open sets by
`contentOfOpens` when `T` has locally finite mass, and zero otherwise. -/
def massMeasure (T : Current I M k) : Measure M :=
  open scoped Classical in
  if hT : T.HasLocallyFiniteMass then
    -- `Opens.coe_top` identifies the content domain with `Set.univ`.
    (massContent T hT).measure.map
      ((Homeomorph.setCongr Opens.coe_top).trans (Homeomorph.Set.univ M))
  else 0

/-- The mass measure is zero by convention when `T` does not have locally finite mass. -/
@[simp] theorem massMeasure_of_not_hasLocallyFiniteMass {T : Current I M k}
    (hT : ¬T.HasLocallyFiniteMass) : T.massMeasure = 0 := by
  rw [massMeasure, dite_eq_right hT]

/-- On an open set the mass measure agrees with the variational local mass. -/
theorem massMeasure_apply_isOpen (T : Current I M k) (hT : T.HasLocallyFiniteMass)
    {U : Set M} (hU : IsOpen U) : T.massMeasure U = T.localMass U := by
  let e := (Homeomorph.setCongr (Opens.coe_top (α := M))).trans (Homeomorph.Set.univ M)
  have he : (e : (⊤ : Opens M) → M) = Subtype.val := by
    funext x
    simp only [e, Homeomorph.trans_apply, Homeomorph.Set.univ_apply, Homeomorph.setCongr,
      Homeomorph.homeomorph_mk_coe, Set.equivOfEq_apply]
  rw [massMeasure, dite_eq_left hT, Measure.map_apply e.continuous.measurable hU.measurableSet, he]
  apply contentOfOpens_measure_preimage_coe (U := ⟨U, hU⟩)
  rw [localMass_eq_iSup_isCompact]
  refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun hKU ↦ ?_
  let L : Compacts (⊤ : Opens M) := ⟨e ⁻¹' K, e.isCompact_preimage.2 hK⟩
  have hLU : (L : Set (⊤ : Opens M)) ⊆ Subtype.val ⁻¹' U := by
    have h := preimage_mono (f := e) hKU
    rwa [he] at h
  have hLK : Subtype.val '' (L : Set (⊤ : Opens M)) = K := by
    have h := e.surjective.image_preimage K
    rwa [he] at h
  refine le_iSup_of_le L (le_iSup_of_le hLU (le_opensInf fun V hLV _ ↦ ?_))
  exact localMass_mono (hLK ▸ hLV)

/-- The mass measure of the whole manifold is the total mass of the current. -/
@[simp] theorem massMeasure_univ (T : Current I M k) (hT : T.HasLocallyFiniteMass) :
    T.massMeasure univ = T.mass := by
  exact (T.massMeasure_apply_isOpen hT isOpen_univ).trans (T.localMass_univ)

/-- The mass measure is finite exactly when the current has finite total mass. -/
@[simp] theorem isFiniteMeasure_massMeasure_iff {T : Current I M k} (hT : T.HasLocallyFiniteMass) :
    IsFiniteMeasure T.massMeasure ↔ T.mass ≠ ⊤ := by
  rw [isFiniteMeasure_iff, T.massMeasure_univ hT, lt_top_iff_ne_top]

/-- The mass measure is regular, including the zero measure in the convention without locally
finite mass. -/
instance (T : Current I M k) : T.massMeasure.Regular := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace (⊤ : Opens M) := (⊤ : Opens M).isOpen.locallyCompactSpace
  by_cases hT : T.HasLocallyFiniteMass
  · rw [massMeasure, dite_eq_left hT]
    exact Measure.Regular.map (μ := (massContent T hT).measure)
      ((Homeomorph.setCongr Opens.coe_top).trans (Homeomorph.Set.univ M))
  · rw [massMeasure_of_not_hasLocallyFiniteMass hT]
    infer_instance

/-- The mass measure is locally finite on a finite-dimensional manifold. -/
instance (T : Current I M k) : IsLocallyFiniteMeasure T.massMeasure := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  infer_instance

/-- The mass measure is σ-finite on a second-countable manifold. -/
instance [SecondCountableTopology M] (T : Current I M k) : SigmaFinite T.massMeasure :=
  inferInstance

/-- An outer regular measure is determined by its values on open sets, so the mass measure is
unique among outer regular measures agreeing with local mass on open sets. -/
theorem eq_massMeasure_of_isOpen (T : Current I M k) (hT : T.HasLocallyFiniteMass)
    (ν : Measure M) [ν.OuterRegular]
    (hν : ∀ U, IsOpen U → ν U = T.localMass U) : ν = T.massMeasure := by
  refine Measure.OuterRegular.ext_isOpen fun U hU ↦ ?_
  rw [hν U hU, T.massMeasure_apply_isOpen hT hU]

variable {T S : Current I M k}

/-- An outer regular measure whose comass integral bounds every evaluation dominates
`Current.massMeasure`. -/
theorem massMeasure_le_of_enorm_apply_le (T : Current I M k) (ν : Measure M) [ν.OuterRegular]
    (h : ∀ s : TestForm I M k, ‖T s‖ₑ ≤ ∫⁻ x, ‖TestForm.formEquiv s x‖ₑ ∂ν) :
    T.massMeasure ≤ ν := by
  by_cases hT : T.HasLocallyFiniteMass
  swap
  · rw [massMeasure_of_not_hasLocallyFiniteMass hT]
    exact Measure.zero_le ν
  refine Measure.le_iff'.2 fun A => ?_
  rw [A.measure_eq_iInf_isOpen T.massMeasure, A.measure_eq_iInf_isOpen ν]
  refine iInf₂_mono fun U _ => iInf_mono fun hU => ?_
  rw [T.massMeasure_apply_isOpen hT hU]
  refine localMass_le_iff.2 fun s hs h₁ => (h s).trans ?_
  rw [← lintegral_indicator_one hU.measurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, ← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (h₁ x)
  · have hz : s x = 0 := by
      by_contra hn
      exact hx (hs (subset_closure hn))
    have hzero : ‖TestForm.formEquiv s x‖ = 0 :=
      (congrArg norm (TestForm.formEquiv_apply_eq_zero_iff.2 hz)).trans
        (norm_zero (E := TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))
    rw [← ofReal_norm, hzero, ENNReal.ofReal_zero]
    exact zero_le

/-- The mass measure is subadditive if at least one summand has locally finite mass. -/
theorem massMeasure_add_le (h : T.HasLocallyFiniteMass ∨ S.HasLocallyFiniteMass) :
    (T + S).massMeasure ≤ T.massMeasure + S.massMeasure := by
  by_cases hsum : (T + S).HasLocallyFiniteMass
  swap
  · rw [massMeasure_of_not_hasLocallyFiniteMass hsum]
    exact Measure.zero_le _
  have ⟨hT, hS⟩ : T.HasLocallyFiniteMass ∧ S.HasLocallyFiniteMass :=
    h.elim (fun hT ↦ ⟨hT, by simpa only [add_comm T S, add_sub_cancel_right] using hsum.sub hT⟩)
      (fun hS ↦ ⟨by simpa only [add_sub_cancel_right] using hsum.sub hS, hS⟩)
  refine Measure.le_iff'.2 fun A => ?_
  rw [A.measure_eq_iInf_isOpen (T + S).massMeasure,
    A.measure_eq_iInf_isOpen (T.massMeasure + S.massMeasure)]
  refine iInf₂_mono fun U _ => iInf_mono fun hU => ?_
  rw [add_apply, (T + S).massMeasure_apply_isOpen hsum hU,
    T.massMeasure_apply_isOpen hT hU, S.massMeasure_apply_isOpen hS hU]
  exact localMass_add_le

/-- Real scalar multiplication scales the mass measure by the absolute value of the scalar. -/
@[simp] theorem massMeasure_smul (a : ℝ) (T : Current I M k) :
    (a • T).massMeasure = ‖a‖ₑ • T.massMeasure := by
  have := Measure.OuterRegular.smul T.massMeasure (eNorm_ne_top : ‖a‖ₑ ≠ ⊤)
  refine Measure.OuterRegular.ext_isOpen fun U hU => ?_
  by_cases hT : T.HasLocallyFiniteMass
  · rw [(a • T).massMeasure_apply_isOpen (hT.smul a) hU, smul_apply, smul_eq_mul,
      T.massMeasure_apply_isOpen hT hU, localMass_smul]
  · rw [massMeasure_of_not_hasLocallyFiniteMass hT, smul_zero]
    rcases eq_or_ne a 0 with rfl | ha
    · rw [zero_smul, (0 : Current I M k).massMeasure_apply_isOpen hasLocallyFiniteMass_zero hU,
        localMass_zero, zero_apply]
    · have hnot : ¬ (a • T).HasLocallyFiniteMass := fun h =>
        hT (by simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using h.smul a⁻¹)
      rw [massMeasure_of_not_hasLocallyFiniteMass hnot]

/-- Changing the sign of a current preserves its mass measure. -/
@[simp] theorem massMeasure_neg (T : Current I M k) : (-T).massMeasure = T.massMeasure := by
  simpa only [neg_one_smul, eNorm_neg, eNorm_one, one_smul] using T.massMeasure_smul (-1)

end TauCeti.Current
