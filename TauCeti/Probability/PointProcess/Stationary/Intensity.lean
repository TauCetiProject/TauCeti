/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Stationary.Basic
public import TauCeti.Probability.PointProcess.Window.Cube
public import TauCeti.Probability.RandomMeasure.Intensity
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The intensity of a stationary point process

The *intensity density* of a random locally finite measure `Λ` on a set `U` is its mean mass
`𝔼 Λ(U)` (`TauCeti.Probability.intensityDensity`); for a point process on `ℝ^d` one takes for `U`
the unit cube `[0, 1)^d`.

The intensity measure of a stationary point process is invariant under translation. On a locally
compact, second countable abelian group, a translation-invariant measure that is finite on a set
with nonempty interior is finite on compact sets, hence a multiple of Haar measure. On `ℝ^d`, with
`γ = 𝔼 N([0, 1)^d)` finite, this says that the intensity measure is `γ · volume`.

## Main definitions

* `TauCeti.Probability.intensityDensity P Λ U`: the mean mass `𝔼 Λ(U)` of the set `U`.
* `TauCeti.lawIntensity P` is the mean number of points in the unit cube under a law
  `P` on point measures. For stationary laws this gives the mean per unit volume. For other
  laws the value can depend on the location of the cube.

## Main results

* `TauCeti.Probability.IsStationary.isAddRightInvariant_intensity`: the intensity measure of a
  stationary point process is translation invariant.
* `TauCeti.Probability.IsStationary.intensity_eq_smul`: on a locally compact, second countable
  abelian group, if the intensity measure of a stationary point process is finite on a set with
  nonempty interior, it is a multiple of any Haar measure.
* `TauCeti.Probability.IsStationary.intensity_eq`: a stationary point process on `ℝ^d` with finite
  intensity density `γ` on the unit cube has intensity measure `γ · volume`.
* `TauCeti.lawIntensity_eq_intensityDensity`: `lawIntensity P` is the intensity density on the
  unit cube of the identity process under `P`.
* `TauCeti.lawIntensity_dirac`: the law `δ_γ` concentrated at one point measure `γ` has intensity
  `γ([0, 1)^d)`; in particular the law `δ_0` of the empty configuration has intensity `0`.
* `TauCeti.lawIntensity_zero`: the zero measure has intensity `0`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Proposition 8.2, p. 70.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, manuscript, 2024, Lemma 6.1.17, p. 302.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω]

section Density

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

/-- The **intensity density** of a random locally finite measure `Λ` on a set `U`: the mean mass
`𝔼 Λ(U)`, the value at `U` of the intensity measure. -/
def intensityDensity (P : Measure Ω) (Λ : Ω → LocallyFiniteMeasure G) (U : Set G) : ℝ≥0∞ :=
  Measure.intensity P (fun ω ↦ (Λ ω : Measure G)) U

/-- The intensity density is the intensity measure of the set. -/
theorem intensityDensity_def (P : Measure Ω) (Λ : Ω → LocallyFiniteMeasure G) (U : Set G) :
    intensityDensity P Λ U = Measure.intensity P (fun ω ↦ (Λ ω : Measure G)) U :=
  (rfl)

/-- The intensity density of a point process is the intensity of the set. -/
@[simp]
theorem intensityDensity_toLocallyFinite (P : Measure Ω) (N : Ω → PointMeasure G) (U : Set G) :
    intensityDensity P (fun ω ↦ (N ω : LocallyFiniteMeasure G)) U =
      Measure.intensity P (fun ω ↦ (N ω : Measure G)) U := by
  simp only [intensityDensity_def, PointMeasure.toMeasure_toLocallyFinite]

end Density

section Invariance

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [AddGroup G]
  [IsTopologicalAddGroup G] {P : Measure Ω} {N : Ω → PointMeasure G}

/-- **The intensity of a stationary point process is translation invariant**: it is unchanged by
every translation `y ↦ y + x`. -/
theorem IsStationary.isAddRightInvariant_intensity (hN : AEMeasurable N P)
    (hst : IsStationary P N) :
    (Measure.intensity P fun ω ↦ (N ω : Measure G)).IsAddRightInvariant := by
  have hT := PointMeasure.measurable_toMeasure (S := G)
  have hNT : AEMeasurable (fun ω ↦ (N ω : Measure G)) P := hT.comp_aemeasurable hN
  refine ⟨fun x ↦ ?_⟩
  have hx : AEMeasurable (fun ω ↦ -x +ᵥ N ω) P := (measurable_const_vadd (-x)).comp_aemeasurable hN
  -- Translating the intensity by `x` gives the intensity of `-x +ᵥ N`, which has the law of `N`.
  have hsub : (· + x) = (· - -x) := funext fun y ↦ (sub_neg_eq_add y x).symm
  rw [Measure.intensity_def, Measure.map_bind hNT (measurable_add_const x).aemeasurable, hsub]
  simp only [← PointMeasure.toMeasure_vadd]
  rw [← Measure.bind_map hx hT.aemeasurable, (isStationary_iff_map_vadd hN).1 hst,
    Measure.bind_map hN hT.aemeasurable]

end Invariance

section Haar

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [AddCommGroup G]
  [IsTopologicalAddGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  {P : Measure Ω} {N : Ω → PointMeasure G}

/-- **The intensity of a stationary point process is a multiple of Haar measure**: on a locally
compact, second countable abelian group, if the intensity measure of a stationary point process is
finite on some set `U` with nonempty interior, it is `c • ν` for every Haar measure `ν` and some
finite constant `c`. -/
theorem IsStationary.intensity_eq_smul (hN : AEMeasurable N P) (hst : IsStationary P N)
    (ν : Measure G) [ν.IsAddHaarMeasure] {U : Set G} (hU : (interior U).Nonempty)
    (hfin : Measure.intensity P (fun ω ↦ (N ω : Measure G)) U ≠ ∞) :
    ∃ c : ℝ≥0, Measure.intensity P (fun ω ↦ (N ω : Measure G)) = (c : ℝ≥0∞) • ν := by
  have := hst.isAddRightInvariant_intensity hN
  -- In an abelian group, right invariance is left invariance.
  have : (Measure.intensity P fun ω ↦ (N ω : Measure G)).IsAddLeftInvariant :=
    ⟨fun x ↦ by simpa only [add_comm x] using map_add_right_eq_self _ x⟩
  have : IsFiniteMeasureOnCompacts (Measure.intensity P fun ω ↦ (N ω : Measure G)) :=
    ⟨fun _ hK ↦ measure_lt_top_of_isCompact_of_isAddLeftInvariant' hU hfin hK⟩
  exact ⟨_, (Measure.isAddLeftInvariant_eq_smul _ ν).trans (ENNReal.smul_def _ _)⟩

/-- **Intensity of a stationary point process on `ℝ^d`**: if the intensity density
`γ = 𝔼 N([0, 1)^d)` is finite, the intensity measure is `γ · volume`. -/
theorem IsStationary.intensity_eq {d : ℕ} {N : Ω → PointMeasure (EuclideanSpace ℝ (Fin d))}
    (hN : AEMeasurable N P) (hst : IsStationary P N)
    (hγ : intensityDensity P (fun ω ↦ (N ω : LocallyFiniteMeasure (EuclideanSpace ℝ (Fin d))))
      (unitCube d) < ∞) :
    Measure.intensity P (fun ω ↦ (N ω : Measure (EuclideanSpace ℝ (Fin d)))) =
      intensityDensity P (fun ω ↦ (N ω : LocallyFiniteMeasure (EuclideanSpace ℝ (Fin d))))
        (unitCube d) • volume := by
  rw [intensityDensity_toLocallyFinite] at hγ ⊢
  obtain ⟨c, h⟩ := hst.intensity_eq_smul hN volume (interior_unitCube_nonempty d) hγ.ne
  -- Evaluating at the unit cube, of volume `1`, identifies the constant.
  rw [h, smul_apply, volume_unitCube, smul_eq_mul, mul_one]

end Haar

end TauCeti.Probability

namespace TauCeti

variable {d : ℕ}

/-- The **intensity of a law of a point process** on `ℝ^d`: the mean number
`∫⁻ γ([0, 1)^d) dP` of points in the half-open unit cube. -/
def lawIntensity (P : Measure (PointMeasure (EuclideanSpace ℝ (Fin d)))) : ℝ≥0∞ :=
  ∫⁻ γ, (γ : Measure (EuclideanSpace ℝ (Fin d))) (unitCube d) ∂P

theorem lawIntensity_def (P : Measure (PointMeasure (EuclideanSpace ℝ (Fin d)))) :
    lawIntensity P = ∫⁻ γ, (γ : Measure (EuclideanSpace ℝ (Fin d))) (unitCube d) ∂P :=
  (rfl)

/-- The intensity of the law of a point process is its intensity density on the unit cube. -/
theorem lawIntensity_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → PointMeasure (EuclideanSpace ℝ (Fin d))} (hN : AEMeasurable N P) :
    lawIntensity (P.map N) = Probability.intensityDensity P
      (fun ω ↦ (N ω : LocallyFiniteMeasure (EuclideanSpace ℝ (Fin d)))) (unitCube d) := by
  have h : AEMeasurable (fun ω ↦ (N ω : Measure (EuclideanSpace ℝ (Fin d)))) P :=
    PointMeasure.measurable_toMeasure.comp_aemeasurable hN
  rw [lawIntensity_def, Probability.intensityDensity_toLocallyFinite,
    Measure.intensity_apply h (measurableSet_unitCube d)]
  exact lintegral_map' ((Measure.measurable_coe (measurableSet_unitCube d)).comp
    PointMeasure.measurable_toMeasure).aemeasurable hN

/-- The intensity of a law is the intensity density on the unit cube of the identity process
under the law. -/
theorem lawIntensity_eq_intensityDensity (P : Measure (PointMeasure (EuclideanSpace ℝ (Fin d)))) :
    lawIntensity P = Probability.intensityDensity P
      (fun γ ↦ (γ : LocallyFiniteMeasure (EuclideanSpace ℝ (Fin d)))) (unitCube d) := by
  simpa only [Measure.map_id, id_eq] using lawIntensity_map (P := P) aemeasurable_id

/-- The law concentrated at one point measure `γ` has intensity `γ([0, 1)^d)`. -/
@[simp]
theorem lawIntensity_dirac (γ : PointMeasure (EuclideanSpace ℝ (Fin d))) :
    lawIntensity (Measure.dirac γ) = (γ : Measure (EuclideanSpace ℝ (Fin d))) (unitCube d) := by
  rw [lawIntensity_def]
  exact lintegral_dirac' γ
    ((Measure.measurable_coe (measurableSet_unitCube d)).comp PointMeasure.measurable_toMeasure)

/-- The zero measure has intensity `0`. -/
@[simp]
theorem lawIntensity_zero :
    lawIntensity (0 : Measure (PointMeasure (EuclideanSpace ℝ (Fin d)))) = 0 := by
  rw [lawIntensity_def, lintegral_zero_measure]

end TauCeti
