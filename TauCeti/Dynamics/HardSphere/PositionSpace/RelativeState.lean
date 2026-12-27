/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace
import TauCeti.Dynamics.HardSphere.PositionSpace.Measure
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Conditions on the relative state of a pair

In a flat position space `X` with injectivity radius `ρ`, the relative state of two particles `i`
and `j` at distance less than `ρ` is the pair `(ℓ(x_i − x_j), v_i − v_j)` of vectors of
`E = ℝᵈ`, with `ℓ` the short lift. The configurations of `N` particles whose relative state
satisfies a condition holding only on a null set of `E × E` form a null set
(`TauCeti.HardSphere.volume_relativeState_mem_eq_zero`). This carries statements on the Euclidean
two-body problem to pairs of particles on a torus.
-/

public section

open Function MeasureTheory Set

namespace TauCeti.HardSphere

open FlatPositionSpace

variable {d N : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [FlatPositionSpace d X]

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The relative states in `X × E` with position below the injectivity radius that satisfy the
condition `P`. -/
private def relativeSet (X : Type*) [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
    [BorelSpace X] [FlatPositionSpace d X] (P : Set (E[d] × E[d])) : Set (X × E[d]) :=
  {r | ‖r.1‖ₑ < radius d X ∧ (shortLift r.1, r.2) ∈ P}

/-- These are the images under the cover of the states satisfying `P` in the injectivity ball. -/
private theorem relativeSet_eq_image (P : Set (E[d] × E[d])) :
    relativeSet X P = Prod.map cover id '' (P ∩ (Metric.eball 0 (radius d X) ×ˢ univ)) := by
  ext ⟨x, v⟩
  constructor
  · rintro ⟨hx, hP⟩
    refine ⟨(shortLift x, v), ⟨hP, ?_, mem_univ _⟩, Prod.ext (cover_shortLift hx) rfl⟩
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_shortLift hx, ofReal_norm]
    exact hx
  · rintro ⟨⟨a, u⟩, ⟨hP, ha, -⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    rw [Metric.mem_eball, edist_zero_right] at ha
    refine ⟨?_, by simpa only [Prod.map_fst, Prod.map_snd, id_eq, shortLift_cover ha] using hP⟩
    rw [← ofReal_norm] at ha ⊢
    rwa [Prod.map_fst, norm_cover_eq ha]

private theorem measurableSet_relativeSet {P : Set (E[d] × E[d])} (hP : MeasurableSet P) :
    MeasurableSet (relativeSet X P) := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  exact (measurableSet_lt (f := fun r : X × E[d] ↦ ‖r.1‖ₑ) (by fun_prop) measurable_const).inter
    (hP.preimage (f := fun r : X × E[d] ↦ (shortLift r.1, r.2)) (by fun_prop))

private theorem volume_relativeSet_eq_zero {P : Set (E[d] × E[d])} (hP : MeasurableSet P)
    (h₀ : volume P = 0) : volume (relativeSet X P) = 0 := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  -- For almost every velocity the positions satisfying `P` are null, and so are their images.
  rw [Measure.volume_eq_prod, ← (Measure.measurePreserving_swap (μ := (volume : Measure E[d]))
    (ν := (volume : Measure X))).measure_preimage (measurableSet_relativeSet hP).nullMeasurableSet]
  refine Measure.measure_prod_null_of_ae_null (measurable_swap (measurableSet_relativeSet hP)) ?_
  have hslice : ∀ᵐ v : E[d], volume {a : E[d] | (a, v) ∈ P} = 0 := by
    have h := (Measure.measurePreserving_swap (μ := (volume : Measure E[d]))
      (ν := (volume : Measure E[d]))).measure_preimage hP.nullMeasurableSet
    exact Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 (h.trans h₀)) |>.mono
      fun v hv ↦ measure_eq_zero_iff_ae_notMem.2 hv
  filter_upwards [hslice] with v hv
  have himage : Prod.mk v ⁻¹' (Prod.swap ⁻¹' relativeSet X P) =
      cover '' ({a : E[d] | (a, v) ∈ P} ∩ Metric.eball 0 (radius d X)) := by
    ext x
    rw [relativeSet_eq_image]
    simp [and_assoc]
  have hmeas : MeasurableSet {a : E[d] | (a, v) ∈ P} := measurable_prodMk_right hP
  rw [himage, volume_image_cover _ (hmeas.inter Metric.isOpen_eball.measurableSet)
    (inter_subset_right.trans (eball_zero_eq d X).subset)]
  exact measure_mono_null inter_subset_left hv

/-- **A null condition on the relative state of a pair is null**: for two particles `i ≠ j`, the
configurations in which they are at distance less than the injectivity radius and their relative
state lies in a null set `P` form a null set. -/
theorem volume_relativeState_mem_eq_zero {P : Set (E[d] × E[d])} (h₀ : volume P = 0) {i j : Fin N}
    (hij : i ≠ j) :
    volume {Z : Fin N → X × E[d] | ‖(Z i).1 - (Z j).1‖ₑ < radius d X ∧
      (shortLift ((Z i).1 - (Z j).1), (Z i).2 - (Z j).2) ∈ P} = 0 := by
  have := secondCountableTopology_of_cover (d := d) (X := X)
  have := sigmaFinite_volume (d := d) (X := X)
  have := isAddLeftInvariant_volume (d := d) (X := X)
  have : (volume : Measure (X × E[d])).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  -- `Z ↦ Z i - Z j` is a coordinate after a shear preserving the volume.
  have h := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin N ↦ (volume : Measure (X × E[d]))) i).comp
      (measurePreserving_update_sub (volume : Measure (X × E[d])) hij.symm).quasiMeasurePreserving
  set P' := toMeasurable volume P
  have h' := h.preimage_null (volume_relativeSet_eq_zero (X := X) (measurableSet_toMeasurable _ P)
    (measure_toMeasurable P ▸ h₀))
  -- The preimage is the set of configurations whose relative state lies in `P'`.
  have hpre : (eval i ∘ fun Z : Fin N → X × E[d] ↦ update Z i (Z i - Z j)) ⁻¹' relativeSet X P' =
      {Z | ‖(Z i).1 - (Z j).1‖ₑ < radius d X ∧
        (shortLift ((Z i).1 - (Z j).1), (Z i).2 - (Z j).2) ∈ P'} := by
    ext Z
    simp only [relativeSet, mem_preimage, comp_apply, eval, update_self, mem_ofPred_eq,
      Prod.fst_sub, Prod.snd_sub]
  rw [volume_pi]
  rw [hpre] at h'
  refine measure_mono_null ?_ h'
  exact fun Z hZ ↦ ⟨hZ.1, subset_toMeasurable volume P hZ.2⟩

end TauCeti.HardSphere
