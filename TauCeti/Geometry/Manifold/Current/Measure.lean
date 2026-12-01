/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Mass
public import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Measure.ContentOfOpens
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The mass measure of a current

`Current.massMeasure` uses `contentOfOpens` to extend `Current.localMass` from open sets
to a Radon measure for locally finite mass currents. Its total mass is `Current.mass`.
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
/-- The Borel mass measure of a locally finite mass current `T`, obtained from its
variational mass on open sets by `contentOfOpens`. -/
def massMeasure (T : Current I M k) (hT : T.HasLocallyFiniteMass) : Measure M :=
  (massContent T hT).measure.map (Homeomorph.Set.univ M)

/-- On an open set the mass measure agrees with the variational local mass. -/
@[simp] theorem massMeasure_apply_isOpen (T : Current I M k) (hT : T.HasLocallyFiniteMass)
    {U : Set M} (hU : IsOpen U) : T.massMeasure hT U = T.localMass U := by
  let e := Homeomorph.Set.univ M
  rw [massMeasure, Measure.map_apply e.continuous.measurable hU.measurableSet]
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
    T.massMeasure hT univ = T.mass := by
  exact (T.massMeasure_apply_isOpen hT isOpen_univ).trans (T.localMass_univ)

/-- The mass measure is finite exactly when the current has finite total mass. -/
@[simp] theorem isFiniteMeasure_massMeasure_iff {T : Current I M k} (hT : T.HasLocallyFiniteMass) :
    IsFiniteMeasure (T.massMeasure hT) ↔ T.mass ≠ ⊤ := by
  rw [isFiniteMeasure_iff, massMeasure_univ, lt_top_iff_ne_top]

/-- The mass measure of a locally finite mass current is Radon. -/
instance (T : Current I M k) (hT : T.HasLocallyFiniteMass) : (T.massMeasure hT).Regular := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace (⊤ : Opens M) := isOpen_univ.locallyCompactSpace
  exact Measure.Regular.map (μ := (massContent T hT).measure) (Homeomorph.Set.univ M)

end TauCeti.Current
