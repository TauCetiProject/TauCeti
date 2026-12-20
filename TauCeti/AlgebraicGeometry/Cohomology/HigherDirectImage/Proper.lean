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
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Coherent higher direct images for proper morphisms

The affine-base cohomology finiteness theorem implies that the higher direct images of
a coherent module under a proper morphism to a locally Noetherian scheme are coherent
(`AlgebraicGeometry.Scheme.Hom.isFinitePresentation_higherDirectImage_of_isProper`).

The same affine reduction gives finite local freeness over a single affine open `U ≅ Spec R` of
the base: if `Hⁿ(f⁻¹ U, M)` is projective over `R`, then `Rⁿ f_* M` is finite locally free on `U`.
This is `isFiniteLocallyFree_restrict_higherDirectImage_of_isAffineOpen_of_projective`, in the
namespace `AlgebraicGeometry.Scheme.Hom`.

## References

* [The Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5).
-/

public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

universe u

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
  let : (f ⁻¹ᵁ U.val).toScheme.Over (Spec R) := ⟨g ≫ e.hom⟩
  have : IsProper ((f ⁻¹ᵁ U.val).toScheme ↘ Spec R) :=
    inferInstanceAs (IsProper (g ≫ e.hom))
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  have : N.IsFinitePresentation :=
    inferInstanceAs (M.restrict (f ⁻¹ᵁ U.val).ι).IsFinitePresentation
  have : Module.Finite R (Cohomology N q) := finite_cohomology_of_isProper R N q
  have h := (N.isFinitePresentation_higherDirectImage_Spec_iff R q).mpr
    (Module.finitePresentation_of_finite R (Cohomology N q))
  have hN : ((g.higherDirectImage q).obj N).IsFinitePresentation :=
    (isFinitePresentation_restrict_iff_of_isIso _ e.inv).mp
      ((SheafOfModules.isFinitePresentation (Spec R).ringCatSheaf).prop_of_iso
        ((g.higherDirectImageRestrictInvIso e q).app N).symm h)
  exact (SheafOfModules.isFinitePresentation U.val.toScheme.ringCatSheaf).prop_of_iso
    ((f.higherDirectImageRestrictIso U.val q).app M).symm hN

/-- Let `f : X ⟶ S` be a proper morphism to a locally Noetherian scheme and `M` a coherent
sheaf on `X`. Over an affine open `U` of `S`, if `Hⁿ(f⁻¹ U, M)` is a projective `Γ(S, U)`-module,
for the structure of a scheme over `Spec Γ(S, U)` given by `f ∣_ U` and `U ≅ Spec Γ(S, U)`, then
the restriction of `Rⁿ f_* M` to `U` is finite locally free. -/
theorem isFiniteLocallyFree_restrict_higherDirectImage_of_isAffineOpen_of_projective
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S]
    (M : X.Modules) [M.IsFinitePresentation] {U : S.Opens}
    (hU : IsAffineOpen U) (n : ℕ)
    (h : letI : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(S, U))) := ⟨f ∣_ U ≫ hU.isoSpec.hom⟩
      Module.Projective Γ(S, U) (Cohomology (M.restrict (f ⁻¹ᵁ U).ι) n)) :
    isFiniteLocallyFree U.toScheme (((f.higherDirectImage n).obj M).restrict U.ι) := by
  let e := hU.isoSpec
  let g := f ∣_ U
  let N := M.restrict (f ⁻¹ᵁ U).ι
  let R := Γ(S, U)
  let : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of R)) := ⟨g ≫ e.hom⟩
  have : IsProper ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of R)) :=
    inferInstanceAs (IsProper (g ≫ e.hom))
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : N.IsFinitePresentation := inferInstanceAs (M.restrict (f ⁻¹ᵁ U).ι).IsFinitePresentation
  have : Module.Finite R (Cohomology N n) := finite_cohomology_of_isProper R N n
  -- Over `Spec R`, the higher direct image is the sheaf of the finite projective module `Hⁿ`.
  have hR : isFiniteLocallyFree (Spec (.of R))
      ((((f ⁻¹ᵁ U).toScheme ↘ Spec (.of R)).higherDirectImage n).obj N) :=
    (isFiniteLocallyFree (Spec (.of R))).prop_of_iso (N.tildeCohomologyIsoHigherDirectImage R n)
      (isFiniteLocallyFree_tilde (ModuleCat.of (CommRingCat.of R) (Cohomology N n)))
  -- Transport along `U ≅ Spec R`, then along the restriction of `Rⁿ f_*` to `U`.
  have hg : isFiniteLocallyFree U.toScheme ((g.higherDirectImage n).obj N) :=
    (isFiniteLocallyFree U.toScheme).prop_of_iso
      ((Scheme.Modules.restrictFunctorInvCompHomIso (asIso e.inv).symm).app _)
      (isFiniteLocallyFree_restrict (inv e.inv)
        ((isFiniteLocallyFree (Spec (.of R))).prop_of_iso
          ((g.higherDirectImageRestrictInvIso e n).app N).symm hR))
  exact (isFiniteLocallyFree U.toScheme).prop_of_iso
    ((f.higherDirectImageRestrictIso U n).app M).symm hg

end AlgebraicGeometry.Scheme.Hom
