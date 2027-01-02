/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Restricting the sheaf of a module to an open subscheme of an affine scheme

Let `M` be a module over a commutative ring `R`, let `M~` be the associated sheaf on `Spec R`, and
let `U ⊆ Spec R` be an open subset, not necessarily affine. If `U` is covered by basic opens
`D(f) ⊆ U` such that `M_f` is a finite projective `R_f`-module, then the restriction of `M~` to `U`
is a finite locally free sheaf. For `U = Spec R` this is
`TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde`.

No finiteness condition on `M` itself is needed. The module `M` need not be finite projective even
if `M~` restricts to a finite locally free sheaf on a large open subset.

## Main results

* `TauCeti.AlgebraicGeometry.isFiniteLocallyFree_restrict_tilde`: the criterion above.

## References

* R. Hartshorne, *Algebraic Geometry*, Section II.5.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R)

/-- Let `U` be an open subset of `Spec R` such that every point of `U` lies in some basic open
`D(f) ⊆ U` for which `M_f` is a finite projective `R_f`-module. Then the restriction to `U` of the
sheaf associated with `M` is finite locally free. -/
theorem isFiniteLocallyFree_restrict_tilde (U : (Spec R).Opens)
    (h : ∀ x : PrimeSpectrum R, x ∈ U → ∃ f ∉ x.asIdeal,
      (∀ y : PrimeSpectrum R, f ∉ y.asIdeal → y ∈ U) ∧
      Module.Finite (Localization.Away f) (LocalizedModule.Away f M) ∧
      Module.Projective (Localization.Away f) (LocalizedModule.Away f M)) :
    Scheme.Modules.isFiniteLocallyFree U.toScheme ((tilde M).restrict U.ι) := by
  choose f hxf hfU hfin hproj using fun x : U ↦ h x.val x.property
  let Y (x : U) : Scheme.{u} := Spec (.of (Localization.Away (f x)))
  let j (x : U) : Y x ⟶ Spec R :=
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (f x))))
  -- The image of `j x` is the basic open `D(f x)`, which is contained in `U`.
  have hj (x : U) (y : PrimeSpectrum R) : y ∈ Set.range (j x) ↔ f x ∉ y.asIdeal :=
    Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range (Localization.Away (f x)) (f x)) y
  have hjU (x : U) : Set.range (j x) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact fun y hy ↦ hfU x y ((hj x y).mp hy)
  let g (x : U) : Y x ⟶ U.toScheme := IsOpenImmersion.lift U.ι (j x) (hjU x)
  have hg (x : U) : g x ≫ U.ι = j x := IsOpenImmersion.lift_fac _ _ _
  have hgo (x : U) : IsOpenImmersion (g x) :=
    have : IsOpenImmersion (g x ≫ U.ι) := hg x ▸ inferInstance
    .of_comp (g x) U.ι
  let 𝒰 : U.toScheme.OpenCover := Scheme.Cover.mkOfCovers U Y g (fun x ↦ by
    obtain ⟨y, hy⟩ := (hj x x.val).mpr (hxf x)
    exact ⟨x, y, U.ι.isOpenEmbedding.injective
      ((Scheme.Hom.comp_apply (g x) U.ι y).symm.trans (congr($(hg x) y).trans hy))⟩) hgo
  refine (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰 _).mpr fun (x : U) ↦ ?_
  have := hfin x
  have := hproj x
  -- The pullback of `M~` to `D(f x)` is the sheaf attached to the localization of `M` at `f x`.
  let e : tilde (R := .of (Localization.Away (f x))) (.of _ (LocalizedModule.Away (f x) M)) ≅
      (Scheme.Modules.pullback (g x)).obj ((tilde M).restrict U.ι) :=
    ((tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap R (Localization.Away (f x))))).app
        M ≪≫ (tilde.functor _).mapIso (M.extendScalarsLocalizationIso _)).symm ≪≫
      (pullbackCongr (hg x).symm).app (tilde M) ≪≫
      ((pullbackComp (g x) U.ι).app (tilde M)).symm ≪≫
      (Scheme.Modules.pullback (g x)).mapIso ((restrictFunctorIsoPullback U.ι).app (tilde M)).symm
  exact (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso e (isFiniteLocallyFree_tilde _)

end TauCeti.AlgebraicGeometry

end
