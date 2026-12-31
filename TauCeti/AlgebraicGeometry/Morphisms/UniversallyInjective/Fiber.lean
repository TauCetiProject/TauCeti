/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Fiber
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Universal injectivity is detected on fibres

A morphism of schemes `f : X ⟶ Y` is universally injective exactly when its base change along every
point of `Y` with values in a field is, and exactly when each of its fibres `f⁻¹(y) ⟶ Spec κ(y)` is.
Nothing is assumed of `f`: universal injectivity says that `f` is injective on points with values in
any field (Stacks, Tag 01S4), and two such points with the same image are points of one fibre.

## Main results

* `AlgebraicGeometry.universallyInjective_iff_forall_pullback_snd`: detection on the base changes
  along field-valued points.
* `AlgebraicGeometry.universallyInjective_iff_forall_fiberToSpecResidueField`: detection on the
  fibres over the residue fields.

## References

* [Stacks Project, Tag 01S4](https://stacks.math.columbia.edu/tag/01S4).
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Universal injectivity is detected on field-valued points of the target.** A morphism is
universally injective if and only if its base change along every point of the target with values in
a field is universally injective. -/
theorem universallyInjective_iff_forall_pullback_snd :
    UniversallyInjective f ↔ ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ Y),
      UniversallyInjective (pullback.snd f s) := by
  refine ⟨fun hf K _ s ↦
    MorphismProperty.of_isPullback (P := @UniversallyInjective) (.of_hasPullback f s) hf,
    fun h ↦ ?_⟩
  have hinj (K : Type u) [Field K] :
      Function.Injective (fun x : Spec (.of K) ⟶ X ↦ x ≫ f) := fun x y hxy ↦ by
    replace hxy : x ≫ f = y ≫ f := hxy
    have hfib : ∀ (L : Type u) [Field L],
        Function.Injective (fun z : Spec (.of L) ⟶ _ ↦ z ≫ pullback.snd f (x ≫ f)) :=
      ((tfae_universallyInjective _).out 1 2).mp (h K (x ≫ f))
    -- Both points are sections of the fibre over their common image.
    have he : pullback.lift x (𝟙 _) (Category.id_comp (x ≫ f)).symm =
        pullback.lift y (𝟙 _) (hxy.symm.trans (Category.id_comp (x ≫ f)).symm) :=
      hfib K (by simp)
    simpa only [pullback.lift_fst] using congrArg (· ≫ pullback.fst f (x ≫ f)) he
  exact ((tfae_universallyInjective f).out 1 2).mpr @hinj

/-- **Universal injectivity is detected on fibres.** A morphism is universally injective if and
only if all its fibres `f⁻¹(y) ⟶ Spec κ(y)` are. -/
theorem universallyInjective_iff_forall_fiberToSpecResidueField :
    UniversallyInjective f ↔ ∀ y : Y, UniversallyInjective (f.fiberToSpecResidueField y) := by
  refine ⟨fun hf y ↦ MorphismProperty.of_isPullback (P := @UniversallyInjective)
      (.of_hasPullback f (Y.fromSpecResidueField y)) hf, fun h ↦
    (universallyInjective_iff_forall_pullback_snd f).mpr fun K _ s ↦ ?_⟩
  rw [← Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y s]
  exact MorphismProperty.pullback_snd_comp (P := @UniversallyInjective) f _ _ (h _)

end AlgebraicGeometry
