/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Coherent higher direct images for proper morphisms

The affine-base cohomology finiteness theorem implies that the higher direct images of
a coherent module under a proper morphism to a locally Noetherian scheme are coherent
(`AlgebraicGeometry.Scheme.Hom.isFinitePresentation_higherDirectImage_of_isProper`). In degree
zero this says that the pushforward of a coherent module is coherent
(`AlgebraicGeometry.Scheme.Hom.isFinitePresentation_pushforward_of_isProper`).

Over a field, every higher direct image of a finitely presented module on a proper scheme
is finite locally free
(`AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_higherDirectImage_of_isProper_of_field`).

## References

* [The Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5).
-/

public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Every higher direct image of a coherent module along a proper morphism to a
locally Noetherian scheme is coherent. -/
@[stacks 02O5]
theorem isFinitePresentation_higherDirectImage_of_isProper
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y]
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    ((f.higherDirectImage q).obj M).IsFinitePresentation := by
  refine isFinitePresentation_of_isFinitePresentation_restrict _ (fun U : Y.affineOpens ↦ U.val)
    (iSup_affineOpens_eq_top Y) fun U ↦ ?_
  let e := U.property.isoSpec
  let g := f ∣_ U.val
  let N := M.restrict (f ⁻¹ᵁ U.val).ι
  let R := Γ(Y, U.val)
  let := f.preimageOverAffineOpen U.property
  have : IsProper ((f ⁻¹ᵁ U.val).toScheme ↘ Spec R) :=
    f.property_preimageOverAffineOpen U.property @IsProper inferInstance
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  have : N.IsFinitePresentation :=
    inferInstanceAs (M.restrict (f ⁻¹ᵁ U.val).ι).IsFinitePresentation
  have := f.finite_cohomology_preimageOverAffineOpen M U.property q
  have : Module.Finite R (Cohomology N q) := Module.Finite.equiv
    (cohomologyBaseLinearEquivOfIso R ((restrictFunctorIsoPullback _).app M) q).symm
  have h := (N.isFinitePresentation_higherDirectImage_Spec_iff R q).mpr
    (Module.finitePresentation_of_finite R (Cohomology N q))
  rw [f.preimageOverAffineOpen_over U.property] at h
  have hN : ((g.higherDirectImage q).obj N).IsFinitePresentation :=
    (isFinitePresentation_restrict_iff_of_isIso _ e.inv).mp
      ((SheafOfModules.isFinitePresentation (Spec R).ringCatSheaf).prop_of_iso
        ((g.higherDirectImageRestrictInvIso e q).app N).symm h)
  exact (SheafOfModules.isFinitePresentation U.val.toScheme.ringCatSheaf).prop_of_iso
    ((f.higherDirectImageRestrictIso U.val q).app M).symm hN

/-- The pushforward of a coherent module along a proper morphism to a locally Noetherian scheme is
coherent. -/
@[stacks 02O5]
theorem isFinitePresentation_pushforward_of_isProper
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y]
    (M : X.Modules) [M.IsFinitePresentation] :
    ((Scheme.Modules.pushforward f).obj M).IsFinitePresentation :=
  (SheafOfModules.isFinitePresentation Y.ringCatSheaf).prop_of_iso
    (f.higherDirectImageZeroIso.app M) (f.isFinitePresentation_higherDirectImage_of_isProper M 0)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

/-- Over a field, every higher direct image of a finitely presented module on a proper scheme
is finite locally free. -/
theorem isFiniteLocallyFree_higherDirectImage_of_isProper_of_field
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    isFiniteLocallyFree (Spec (.of k)) (((X ↘ Spec (.of k)).higherDirectImage q).obj M) := by
  have := finite_cohomology_of_isProper k M q
  let N := ModuleCat.of (CommRingCat.of k) (Cohomology M q)
  exact (isFiniteLocallyFree (Spec (.of k))).prop_of_iso (M.tildeCohomologyIsoHigherDirectImage k q)
    ((isFiniteLocallyFree_tilde_iff N).mpr ⟨inferInstance, inferInstance⟩)

end AlgebraicGeometry.Scheme.Modules
