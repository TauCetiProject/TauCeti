/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.FittingIdeal
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Colength
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteSupport
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Cokernel

/-!
# Cokernel lengths and top exterior powers on curves

For a map of vector bundles of the same constant rank that is injective at a point, passing to
the top exterior power preserves the length of the cokernel stalk whenever the local ring is
a Noetherian domain of dimension at most one. The equality of zeroth Fitting ideal sheaves
computes both lengths as the colength of the same ideal. This works at singular points as well
as regular ones.

For a monomorphism on a scheme of dimension at most one over a field whose local rings are
domains and whose cokernel has finite support, the two cokernels have the same Euler
characteristic. This is the local-to-global comparison used to identify the degree of a vector
bundle with that of its determinant.

## References

* The Stacks Project, Lemma 33.44.8, Tag 0DJ5 (degree and determinant).
* W. Fulton, *Intersection Theory*, Appendix A.2 (cokernel length and determinant).
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

local notation "fit₀(" M ")" =>
  Scheme.Modules.fittingIdeal M
    (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0

variable {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X} {n : ℕ}

/-- Passing to the top exterior power preserves the length of a cokernel stalk of an injective
map between vector bundles of equal constant rank, over a Noetherian local domain of dimension
at most one. In particular the point may be singular. -/
theorem length_stalk_cokernel_exteriorPower_top (f : E ⟶ F)
    (hE : ∀ x, E.rank x = n) (hF : ∀ x, F.rank x = n) (x : X)
    [IsDomain (X.presheaf.stalk x)] [IsNoetherianRing (X.presheaf.stalk x)]
    [Ring.KrullDimLE 1 (X.presheaf.stalk x)] (hf : Function.Injective (f.hom.stalkₗ x)) :
    Module.length (X.presheaf.stalk x)
        ((cokernel ((FiniteLocallyFreeSheaf.exteriorPower X n).map f).hom).presheaf.stalk x) =
      Module.length (X.presheaf.stalk x) ((cokernel f.hom).presheaf.stalk x) := by
  let E' := (FiniteLocallyFreeSheaf.exteriorPower X n).obj E
  let F' := (FiniteLocallyFreeSheaf.exteriorPower X n).obj F
  let f' : E'.obj ⟶ F'.obj := ((FiniteLocallyFreeSheaf.exteriorPower X n).map f).hom
  have hr : E.rank x = F.rank x := (hE x).trans (hF x).symm
  have hr' : E'.rank x = F'.rank x := by
    simp only [E', F', FiniteLocallyFreeSheaf.rank_exteriorPower_apply, hE, hF]
  -- The unbundled exterior-power functor needs its cokernel taken in `X.Modules` explicitly.
  have : (cokernel (C := X.Modules)
      ((SheafOfModules.exteriorPower X.sheaf n).map f.hom)).IsQuasicoherent :=
    isQuasicoherent_cokernel (X := X) _
  have : (cokernel (C := X.Modules)
      ((SheafOfModules.exteriorPower X.sheaf n).map f.hom)).IsFiniteType :=
    isFiniteType_cokernel (X := X) _
  have hfit : fit₀(cokernel f') = fit₀(cokernel f.hom) := by
    refine (fittingIdeal_cokernel_congr
      (eqToIso (FiniteLocallyFreeSheaf.exteriorPower_obj_obj n E))
      (eqToIso (FiniteLocallyFreeSheaf.exteriorPower_obj_obj n F)) ?_ 0).trans
      (fittingIdeal_zero_cokernel_exteriorPower_top f.hom hE hF)
    -- Normalize the `eqToIso` projections in `X.Modules`: the generic exterior power uses
    -- the definitionally equal category of modules over the ring sheaf of `X.sheaf`.
    change f' ≫ eqToHom (FiniteLocallyFreeSheaf.exteriorPower_obj_obj n F) =
      eqToHom (FiniteLocallyFreeSheaf.exteriorPower_obj_obj n E) ≫
        (SheafOfModules.exteriorPower X.sheaf n).map f.hom
    dsimp only [f']
    erw [FiniteLocallyFreeSheaf.exteriorPower_map_hom]
    erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hne := (f.hom.stalkIdeal_fittingIdeal_cokernel_ne_bot_iff x hr).mpr hf
  have hne' : fit₀(cokernel f').stalkIdeal x ≠ ⊥ := by
    rw [hfit]
    exact hne
  rw [f'.length_stalk_cokernel_eq_length_quotient_fittingIdeal x hr' hne', hfit,
    f.hom.length_stalk_cokernel_eq_length_quotient_fittingIdeal x hr hne]

/-- On a scheme of dimension at most one locally of finite type over a field whose local rings
are domains, the cokernels of a monomorphism between vector bundles of equal constant rank and
of its top exterior power have the same Euler characteristic when the original cokernel has
finite support. Properness and regularity are unnecessary. -/
theorem eulerCharBelow_cokernel_exteriorPower_top (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [∀ x : X, IsDomain (X.presheaf.stalk x)] (hX : ∀ x : X, Order.coheight x ≤ 1)
    (f : E ⟶ F) [Mono f.hom] (hE : ∀ x, E.rank x = n) (hF : ∀ x, F.rank x = n)
    (hfin : {x : X | Nontrivial ((cokernel f.hom).presheaf.stalk x)}.Finite) (m : ℕ) :
    eulerCharBelow k X (cokernel ((FiniteLocallyFreeSheaf.exteriorPower X n).map f).hom) (m + 1) =
      eulerCharBelow k X (cokernel f.hom) (m + 1) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have hlen (x : X) :
      Module.length (X.presheaf.stalk x)
          ((cokernel ((FiniteLocallyFreeSheaf.exteriorPower X n).map f).hom).presheaf.stalk x) =
        Module.length (X.presheaf.stalk x) ((cokernel f.hom).presheaf.stalk x) := by
    have := krullDimLE_of_coheight_le (hX x)
    exact length_stalk_cokernel_exteriorPower_top f hE hF x (f.hom.stalkₗ_injective_of_mono x)
  have hfin' : {x : X | Nontrivial
      ((cokernel ((FiniteLocallyFreeSheaf.exteriorPower X n).map f).hom).presheaf.stalk
        x)}.Finite := by
    refine hfin.subset fun x hx ↦ ?_
    by_contra h
    have hsub := not_nontrivial_iff_subsingleton.mp h
    have hzero := (hlen x).trans (Module.length_eq_zero_iff.mpr hsub)
    exact not_nontrivial_iff_subsingleton.mpr (Module.length_eq_zero_iff.mp hzero) hx
  rw [eulerCharBelow_eq_finsum_of_finite_support k _ hfin' m,
    eulerCharBelow_eq_finsum_of_finite_support k _ hfin m]
  congr 1
  exact finsum_congr fun x ↦ by rw [hlen x]

end

end AlgebraicGeometry.Scheme.Modules
