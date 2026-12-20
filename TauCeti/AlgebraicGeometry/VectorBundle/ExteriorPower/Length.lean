/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Colength
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteSupport
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Stalk
import TauCeti.RingTheory.FittingIdeal.ExteriorPower
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Cokernel
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Cokernel lengths and top exterior powers on curves

For a map of vector bundles of equal rank at a point where it is injective, passing to
the top exterior power preserves the length of the cokernel stalk whenever the local ring is
a Noetherian domain of dimension at most one. The equality of zeroth Fitting ideals on stalks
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
map between vector bundles of equal rank at that point, over a Noetherian local domain of dimension
at most one. In particular the point may be singular. -/
theorem length_stalk_cokernel_exteriorPower_top (f : E ⟶ F)
    (x : X) (hE : E.rank x = n) (hF : F.rank x = n)
    [IsDomain (X.presheaf.stalk x)] [IsNoetherianRing (X.presheaf.stalk x)]
    [Ring.KrullDimLE 1 (X.presheaf.stalk x)] (hf : Function.Injective (f.hom.stalkₗ x)) :
    Module.length (X.presheaf.stalk x)
        ((cokernel ((FiniteLocallyFreeSheaf.exteriorPower X n).map f).hom).presheaf.stalk x) =
      Module.length (X.presheaf.stalk x) ((cokernel f.hom).presheaf.stalk x) := by
  let E' := (FiniteLocallyFreeSheaf.exteriorPower X n).obj E
  let F' := (FiniteLocallyFreeSheaf.exteriorPower X n).obj F
  let f' : E'.obj ⟶ F'.obj := ((FiniteLocallyFreeSheaf.exteriorPower X n).map f).hom
  have hr : E.rank x = F.rank x := hE.trans hF.symm
  have hr' : E'.rank x = F'.rank x := by
    simp only [E', F', FiniteLocallyFreeSheaf.rank_exteriorPower_apply, hE, hF]
  let E₀ : X.Modules := (SheafOfModules.exteriorPower X.sheaf n).obj E.obj
  let F₀ : X.Modules := (SheafOfModules.exteriorPower X.sheaf n).obj F.obj
  let eE : E₀.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      ⋀[X.presheaf.stalk x]^n (E.obj.presheaf.stalk x) := E.obj.exteriorPowerStalkEquiv x n
  let eF : F₀.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      ⋀[X.presheaf.stalk x]^n (F.obj.presheaf.stalk x) := F.obj.exteriorPowerStalkEquiv x n
  let g : E₀ ⟶ F₀ := (SheafOfModules.exteriorPower X.sheaf n).map f.hom
  -- Identify the scheme and generic presheaf stalk maps through their underlying functions.
  have hstalk {M N : X.Modules} (φ : M ⟶ N) :
      φ.stalkₗ x = PresheafOfModules.stalkMapCommRing (S := X.presheaf) x φ.val := by
    ext t
    exact (congrFun (Hom.coe_stalkₗ φ x) t).trans
      (congrFun (PresheafOfModules.coe_stalkMapCommRing (S := X.presheaf) x φ.val) t).symm
  have hnat : eF.toLinearMap ∘ₗ Hom.stalkₗ g x =
      exteriorPower.map n (f.hom.stalkₗ x) ∘ₗ eE.toLinearMap := by
    rw [hstalk, hstalk]
    exact E.obj.exteriorPowerStalkEquiv_naturality x n f.hom
  let e := Submodule.Quotient.equiv (R := X.presheaf.stalk x) (LinearMap.range (Hom.stalkₗ g x))
    (LinearMap.range (exteriorPower.map n (f.hom.stalkₗ x))) eF (by
      rw [← LinearMap.range_comp, hnat, eE.range_comp])
  have : (cokernel (C := X.Modules) g).IsQuasicoherent := isQuasicoherent_cokernel _
  have : (cokernel (C := X.Modules) g).IsFiniteType := isFiniteType_cokernel _
  have htransport : fit₀(cokernel f') = fit₀(cokernel (C := X.Modules) g) := by
    refine fittingIdeal_cokernel_congr
      (eqToIso (FiniteLocallyFreeSheaf.exteriorPower_obj_obj n E))
      (eqToIso (FiniteLocallyFreeSheaf.exteriorPower_obj_obj n F)) ?_ 0
    -- Normalize the transports in `X.Modules`: the generic exterior power uses
    -- the definitionally equal category of modules over the ring sheaf of `X.sheaf`.
    change f' ≫ eqToHom (FiniteLocallyFreeSheaf.exteriorPower_obj_obj n F) =
      eqToHom (FiniteLocallyFreeSheaf.exteriorPower_obj_obj n E) ≫ g
    dsimp only [f', g]
    erw [FiniteLocallyFreeSheaf.exteriorPower_map_hom]
    erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hfit : fit₀(cokernel f').stalkIdeal x = fit₀(cokernel f.hom).stalkIdeal x := by
    rw [htransport, stalkIdeal_fittingIdeal, stalkIdeal_fittingIdeal,
      ← TauCeti.fittingIdeal_congr (Hom.cokernelStalkLinearEquiv g x) 0,
      TauCeti.fittingIdeal_congr e 0, ← TauCeti.fittingIdeal_congr
        (f.hom.cokernelStalkLinearEquiv x) 0]
    exact (f.hom.stalkₗ x).fittingIdeal_coker_zero_exteriorPower_top
      (E.finrank_stalk x |>.trans hE) (F.finrank_stalk x |>.trans hF)
  have hne := (f.hom.stalkIdeal_fittingIdeal_cokernel_ne_bot_iff x hr).mpr hf
  have hne' : fit₀(cokernel f').stalkIdeal x ≠ ⊥ := hfit ▸ hne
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
    exact length_stalk_cokernel_exteriorPower_top f x (hE x) (hF x)
      (f.hom.stalkₗ_injective_of_mono x)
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
