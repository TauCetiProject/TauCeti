/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Translate
public import TauCeti.MeasureTheory.Measure.PointMeasure.Tuple

/-!
# Images of point measures under homeomorphisms

A homeomorphism `e : S ≃ₜ T` of topological spaces with their Borel σ-algebras moves a point
measure `ξ` on `S` to the point measure `ξ.map e` on `T`, which has a point at `e x` for every
point `x` of `ξ`. Its underlying measure is the pushforward of `ξ` along `e`, so it counts in
`A ⊆ T` the points of `ξ` in `e ⁻¹' A`. The image is again finite on compact sets, because `e`
pulls compact sets back to compact sets, and it is integer-valued because pushforwards preserve
integrality.

The map is additive, sends `δ_x` to `δ_{e x}`, is functorial in `e`, measurable in `ξ`, and
preserves simplicity. Factorial count moments of `ξ.map e` on windows `Bⱼ` are those of `ξ` on
the preimages `e ⁻¹' Bⱼ`. Translation of point measures on a topological group is the image under
the homeomorphism `y ↦ y - x`. For instance, the image of a point measure `N` on the real line
under the rescaling `x ↦ c (x - a)`, `c ≠ 0`, counts `N'(B) = N {x | c (x - a) ∈ B}` points in `B`,
the form in which eigenvalues of random matrices are rescaled for local limits.

## Main definitions

* `TauCeti.PointMeasure.map`: the image `ξ.map e` of a point measure under a homeomorphism.

## Main results

* `TauCeti.PointMeasure.toMeasure_map`: the underlying measure of `ξ.map e` is the pushforward of
  `ξ` along `e`.
* `TauCeti.PointMeasure.count_map`: `(ξ.map e).count A = ξ.count (e ⁻¹' A)` for every set `A`.
* `TauCeti.PointMeasure.factorialCountMoment_map`: the factorial count moments of `ξ.map e` are
  those of `ξ` on the preimage windows.
* `TauCeti.PointMeasure.map_dirac`, `TauCeti.PointMeasure.map_ofTuple`: the image of a finite
  configuration is the configuration of the images.
* `TauCeti.PointMeasure.map_map`, `TauCeti.PointMeasure.map_symm_map`: functoriality.
* `TauCeti.PointMeasure.measurable_map`: `ξ ↦ ξ.map e` is measurable.
* `TauCeti.PointMeasure.isSimple_map_iff`: `ξ.map e` is simple exactly when `ξ` is.
* `TauCeti.PointMeasure.vadd_eq_map`: translation is the image under `y ↦ y - x`.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Chapter 5 (mappings of point processes).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Finset

namespace TauCeti

namespace PointMeasure

variable {S T U : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T]
  [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]

/-- The image of a point measure under a homeomorphism `e`: every point `x` of `ξ` is moved to
`e x`, so `(ξ.map e)(A) = ξ(e ⁻¹' A)`. It is finite on compact sets since `e` pulls compact sets
back to compact sets. -/
def map (e : S ≃ₜ T) (ξ : PointMeasure S) : PointMeasure T :=
  have : IsFiniteMeasureOnCompacts ((ξ : Measure S).map e) :=
    Measure.IsFiniteMeasureOnCompacts.map (ξ : Measure S) e
  mk ((ξ : Measure S).map e) ξ.isIntegerValued.map

/-- The underlying measure of the image `ξ.map e` is the pushforward of `ξ` along `e`. -/
@[simp]
theorem toMeasure_map (e : S ≃ₜ T) (ξ : PointMeasure S) :
    (ξ.map e : Measure T) = (ξ : Measure S).map e :=
  -- The instance argument is the one built in the definition, found by unification.
  @toMeasure_mk _ _ _ _ (_) _

/-- The image `ξ.map e` gives a set `A` the mass of `e ⁻¹' A`; no measurability of `A` is
needed, since a homeomorphism is a measurable equivalence. -/
theorem map_apply (e : S ≃ₜ T) (ξ : PointMeasure S) (A : Set T) :
    (ξ.map e : Measure T) A = (ξ : Measure S) (e ⁻¹' A) := by
  rw [toMeasure_map, ← e.toMeasurableEquiv_coe, MeasurableEquiv.map_apply]

/-- **Counts of an image.** The image `ξ.map e` counts in `A` the points of `ξ` in `e ⁻¹' A`; no
measurability of `A` is needed. -/
@[simp]
theorem count_map (e : S ≃ₜ T) (ξ : PointMeasure S) (A : Set T) :
    (ξ.map e).count A = ξ.count (e ⁻¹' A) := by
  rw [count_def, count_def, map_apply]

/-- The image of the one-point configuration at `x` is the one-point configuration at `e x`. -/
@[simp]
theorem map_dirac (e : S ≃ₜ T) (x : S) :
    (PointMeasure.dirac x).map e = PointMeasure.dirac (e x) :=
  ext (by rw [toMeasure_map, toMeasure_dirac, toMeasure_dirac, Measure.map_dirac' e.measurable])

@[simp]
theorem map_zero (e : S ≃ₜ T) : (0 : PointMeasure S).map e = 0 :=
  ext (by rw [toMeasure_map, toMeasure_zero, toMeasure_zero, Measure.map_zero])

/-- The image of a superposition is the superposition of the images. -/
@[simp]
theorem map_add (e : S ≃ₜ T) (ξ η : PointMeasure S) : (ξ + η).map e = ξ.map e + η.map e :=
  ext (by rw [toMeasure_map, toMeasure_add, toMeasure_add, toMeasure_map, toMeasure_map,
    Measure.map_add _ _ e.measurable])

/-- The image under a homeomorphism, as an additive monoid homomorphism of point measures. -/
def mapAddMonoidHom (e : S ≃ₜ T) : PointMeasure S →+ PointMeasure T where
  toFun := map e
  map_zero' := map_zero e
  map_add' := map_add e

@[simp]
theorem mapAddMonoidHom_apply (e : S ≃ₜ T) (ξ : PointMeasure S) :
    mapAddMonoidHom e ξ = ξ.map e := (rfl)

/-- The image of a finite superposition is the superposition of the images. -/
@[simp]
theorem map_finsetSum {ι : Type*} (e : S ≃ₜ T) (s : Finset ι) (ξ : ι → PointMeasure S) :
    (∑ i ∈ s, ξ i).map e = ∑ i ∈ s, (ξ i).map e :=
  map_sum (mapAddMonoidHom e) ξ s

/-- The image of the configuration of a tuple of points is the configuration of the image
tuple. -/
@[simp]
theorem map_ofTuple {n : ℕ} (e : S ≃ₜ T) (x : Fin n → S) : (ofTuple x).map e = ofTuple (e ∘ x) := by
  simp [ofTuple_def]

/-- Mapping along the identity does not move any point. -/
@[simp]
theorem map_refl (ξ : PointMeasure S) : ξ.map (Homeomorph.refl S) = ξ :=
  ext (by rw [toMeasure_map]; exact Measure.map_id)

/-- Mapping along `e`, then along `e'`, is mapping along their composite. -/
theorem map_map (e : S ≃ₜ T) (e' : T ≃ₜ U) (ξ : PointMeasure S) :
    (ξ.map e).map e' = ξ.map (e.trans e') := by
  have he : ⇑(e.trans e') = e' ∘ e := funext (e.trans_apply e')
  apply ext
  rw [toMeasure_map, toMeasure_map, toMeasure_map, Measure.map_map e'.measurable e.measurable, he]

/-- Mapping along `e`, then back along `e.symm`, returns the original point measure. -/
@[simp]
theorem map_symm_map (e : S ≃ₜ T) (ξ : PointMeasure S) : (ξ.map e).map e.symm = ξ := by
  rw [map_map, Homeomorph.self_trans_symm, map_refl]

/-- Mapping along `e.symm`, then along `e`, returns the original point measure. -/
@[simp]
theorem map_map_symm (e : S ≃ₜ T) (ξ : PointMeasure T) : (ξ.map e.symm).map e = ξ := by
  simpa using map_symm_map e.symm ξ

/-- Mapping along a homeomorphism is injective. -/
theorem map_injective (e : S ≃ₜ T) : Function.Injective (map e) :=
  Function.LeftInverse.injective (map_symm_map e)

/-- Mapping along a homeomorphism is a measurable map of point measures. -/
@[fun_prop]
theorem measurable_map (e : S ≃ₜ T) : Measurable (map e) :=
  measurable_iff.2 <| by
    simpa only [toMeasure_map, Function.comp_def] using
      (Measure.measurable_map _ e.measurable).comp measurable_toMeasure

/-- The image `ξ.map e` is simple exactly when `ξ` is: a homeomorphism neither merges nor splits
points. -/
@[simp]
theorem isSimple_map_iff (e : S ≃ₜ T) {ξ : PointMeasure S} : (ξ.map e).IsSimple ↔ ξ.IsSimple := by
  simp only [isSimple_def, map_apply]
  refine e.surjective.forall.trans (forall_congr' fun x ↦ ?_)
  rw [← image_singleton, e.preimage_image]

section FactorialCountMoment

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Factorial count moments of an image.** The factorial count moments of `ξ.map e` on the
windows `B j` are those of `ξ` on the preimage windows `e ⁻¹' B j`. -/
@[simp]
theorem factorialCountMoment_map (e : S ≃ₜ T) (ξ : PointMeasure S) (B : κ → Set T) (c : ι → κ) :
    (ξ.map e).factorialCountMoment B c = ξ.factorialCountMoment (fun j ↦ e ⁻¹' B j) c := by
  simp only [factorialCountMoment_def, count_map]

end FactorialCountMoment

/-- **Translation is an image.** On a topological additive group, translating a point measure by
`x` is mapping it along the homeomorphism `y ↦ y - x`. -/
theorem vadd_eq_map {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [AddGroup G] [IsTopologicalAddGroup G] (x : G) (ξ : PointMeasure G) :
    x +ᵥ ξ = ξ.map (Homeomorph.subRight x) :=
  ext (by rw [toMeasure_vadd, toMeasure_map, Homeomorph.coe_subRight])

end PointMeasure

end TauCeti
