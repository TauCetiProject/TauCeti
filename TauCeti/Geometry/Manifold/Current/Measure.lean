/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Mass
public import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Measure.ContentOfOpens

/-!
# The mass measure of a current

`Current.massMeasure` uses `contentOfOpens` to extend `Current.localMass` from open sets
to a Radon measure for locally finite mass currents. Its total mass is then `Current.mass`.
For currents without locally finite mass it is zero.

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

/-- The auxiliary content on the subtype of `⊤ : Opens M` used to construct `massMeasure`. -/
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
    (massContent T hT).measure.map (Homeomorph.Set.univ M)
  else 0

/-- The mass measure is zero by convention when `T` does not have locally finite mass. -/
@[simp] theorem massMeasure_of_not_hasLocallyFiniteMass {T : Current I M k}
    (hT : ¬T.HasLocallyFiniteMass) : T.massMeasure = 0 := by
  rw [massMeasure, dite_eq_right hT]

/-- On an open set the mass measure agrees with the variational local mass. -/
@[simp] theorem massMeasure_apply_isOpen (T : Current I M k) (hT : T.HasLocallyFiniteMass)
    {U : Set M} (hU : IsOpen U) : T.massMeasure U = T.localMass U := by
  let e := Homeomorph.Set.univ M
  rw [massMeasure, dite_eq_left hT, Measure.map_apply e.continuous.measurable hU.measurableSet]
  apply contentOfOpens_measure_preimage_coe (U := ⟨U, hU⟩)
  rw [localMass_eq_iSup_isCompact]
  refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun hKU ↦ ?_
  let L : Compacts (⊤ : Opens M) := ⟨e ⁻¹' K, e.isCompact_preimage.2 hK⟩
  have hLU : (L : Set (⊤ : Opens M)) ⊆ Subtype.val ⁻¹' U := preimage_mono hKU
  have hLK : Subtype.val '' (L : Set (⊤ : Opens M)) = K := by
    exact e.surjective.image_preimage K
  refine le_iSup_of_le L (le_iSup_of_le hLU (le_opensInf fun V hLV _ ↦ ?_))
  exact localMass_mono (hLK ▸ hLV)

/-- The mass measure of the whole manifold is the total mass of the current. -/
theorem massMeasure_univ (T : Current I M k) (hT : T.HasLocallyFiniteMass) :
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
  have : LocallyCompactSpace (⊤ : Opens M) := isOpen_univ.locallyCompactSpace
  by_cases hT : T.HasLocallyFiniteMass
  · rw [massMeasure, dite_eq_left hT]
    exact Measure.Regular.map (μ := (massContent T hT).measure) (Homeomorph.Set.univ M)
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

end TauCeti.Current
