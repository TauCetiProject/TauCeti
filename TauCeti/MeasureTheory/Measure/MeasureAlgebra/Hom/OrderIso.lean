/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.FiniteMeasuredSets
public import TauCeti.MeasureTheory.Measure.MeasureAlgebra.Hom

/-!
# Representatives of isometric order isomorphisms of measure algebras

The metric quotient of finite-measure sets records intersections as meets and measures as
distances to the empty set. Thus an order isomorphism of these quotients is isometric exactly
when it admits representatives satisfying `TauCeti.IsMeasureAlgebraHom`. This lets one apply
integration results stated on representatives to an abstract isomorphism, without a map of
the underlying point spaces.

## References

* D. H. Fremlin, *Measure Theory*, Volume 3, §§321 and 324 (measure algebras and homomorphisms).
-/

public section

open MeasureTheory SeparationQuotient Set TauCeti TauCeti.FiniteMeasuredSets
open scoped ENNReal

namespace OrderIso

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {μ : Measure S} {ν : Measure T}

/-- An order isomorphism of finite-measure sets modulo null sets preserves distances if and
only if it is represented by a measure-preserving homomorphism on measurable sets. The formula
for `θ` specifies its values up to null sets on precisely the measurable sets of finite measure. -/
theorem isometry_iff_exists_isMeasureAlgebraHom
    (e : SeparationQuotient (FiniteMeasuredSets μ) ≃o SeparationQuotient (FiniteMeasuredSets ν)) :
    Isometry e ↔ ∃ θ : Set S → Set T, IsMeasureAlgebraHom θ μ ν ∧
      ∀ (s : FiniteMeasuredSets μ) (t : FiniteMeasuredSets ν),
        e (mk s) = mk t ↔ θ s =ᵐ[ν] (t : Set T) := by
  constructor
  · intro he
    classical
    choose! u hu using fun (s : Set S) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) ↦
      surjective_mk (e (mk (ofMeasurableSet s hs hμs)))
    have h (s : FiniteMeasuredSets μ) : mk (u s) = e (mk s) := by
      rw [hu s s.measurableSet s.measure_ne_top]
      exact congrArg (fun a ↦ e (mk a)) (SetLike.coe_injective (coe_ofMeasurableSet _ _ _))
    refine ⟨fun s ↦ u s, ⟨fun s _ _ ↦ (u s).measurableSet, ?_⟩, fun s t ↦ ?_⟩
    · intro s t hs hμs ht hμt
      let a := ofMeasurableSet s hs hμs
      let b := ofMeasurableSet t ht hμt
      have hab : mk (u s ⊓ u t) = e (mk (a ⊓ b)) := by
        rw [mk_inf, mk_inf, map_inf, hu s hs hμs, hu t ht hμt]
      simpa only [edist_mk_bot, coe_inf, a, b, coe_ofMeasurableSet] using
        calc
          edist (mk (u s ⊓ u t)) ⊥ = edist (e (mk (a ⊓ b))) (e ⊥) := by rw [hab, map_bot]
          _ = edist (mk (a ⊓ b)) ⊥ := he _ _
    · rw [← h s, mk_eq_mk_iff_ae_eq]
  · rintro ⟨θ, hθ, h⟩
    have hmk (s : FiniteMeasuredSets μ) :
        e (mk s) = mk (ofMeasurableSet (θ s) (hθ.measurableSet s.measurableSet s.measure_ne_top)
          (hθ.measure_ne_top s.measurableSet s.measure_ne_top)) :=
      (h s _).2 (by simp)
    intro a b
    obtain ⟨s, rfl⟩ := surjective_mk a
    obtain ⟨t, rfl⟩ := surjective_mk b
    simp only [hmk, edist_mk_mk, coe_ofMeasurableSet]
    exact hθ.measure_symmDiff s.measurableSet s.measure_ne_top t.measurableSet t.measure_ne_top

variable
  (e : SeparationQuotient (FiniteMeasuredSets μ) ≃o SeparationQuotient (FiniteMeasuredSets ν))

/-- Any map representing `e` on finite-measure sets is surjective modulo null sets there. -/
theorem exists_ae_eq_of_apply_mk {θ : Set S → Set T}
    (h : ∀ (s : FiniteMeasuredSets μ) (t : FiniteMeasuredSets ν),
      e (mk s) = mk t → θ s =ᵐ[ν] (t : Set T)) :
    ∀ t, MeasurableSet t → ν t ≠ ∞ → ∃ s, MeasurableSet s ∧ μ s ≠ ∞ ∧ θ s =ᵐ[ν] t := by
  intro t ht hνt
  obtain ⟨s, hs⟩ := (e.surjective.comp surjective_mk) (mk (ofMeasurableSet t ht hνt))
  refine ⟨s, s.measurableSet, s.measure_ne_top, ?_⟩
  simpa only [coe_ofMeasurableSet] using h s _ hs

/-- If the target is σ-finite, an isometric order isomorphism bounds its total mass by
the total mass of the source. -/
theorem measure_univ_le (he : Isometry e) [SigmaFinite ν] : ν univ ≤ μ univ := by
  obtain ⟨θ, hθ, h⟩ := e.isometry_iff_exists_isMeasureAlgebraHom.mp he
  exact hθ.measure_univ_le (e.exists_ae_eq_of_apply_mk fun s t ↦ (h s t).mp)

end OrderIso
