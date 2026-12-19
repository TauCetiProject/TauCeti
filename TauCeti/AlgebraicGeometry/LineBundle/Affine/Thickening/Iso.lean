/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Thickening.Basic

/-!
# Lifting line-bundle isomorphisms on affine thickenings

An isomorphism between the pullbacks of two line bundles along a nilpotent closed immersion into
an affine scheme lifts to an isomorphism of the original bundles. Their Picard classes agree
on the ambient affine scheme, where an isomorphism can be adjusted by lifting a global unit
of the closed subscheme.
-/

public section

open AlgebraicGeometry CategoryTheory Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X Y : Scheme.{u}}

/-- Pullback along a nilpotent closed immersion into an affine scheme is surjective on
isomorphisms between any two line bundles. -/
theorem pullback_mapIso_surjective_of_isNilpotent_ker (i : X ⟶ Y) [IsAffine Y]
    [IsClosedImmersion i] (hnil : IsNilpotent i.ker) (L M : InvertibleSheaf Y) :
    Function.Surjective (fun e : L.obj ≅ M.obj ↦ (Scheme.Modules.pullback i).mapIso e) := by
  intro e
  have hc : LineBundleClass.pullback i (LineBundleClass.mk L) =
      LineBundleClass.pullback i (LineBundleClass.mk M) := by
    simp only [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff,
      InvertibleSheaf.pullback_obj_obj]
    exact ⟨e⟩
  obtain ⟨e₀⟩ := LineBundleClass.mk_eq_mk_iff.mp
    ((LineBundleClass.pullback_bijective_of_isNilpotent_ker i hnil).1 hc)
  let e₁ := (Scheme.Modules.pullback i).mapIso e₀
  let v := (unitsGlobalSectionsMulEquivAut _).symm (Aut.of (e₁.symm ≪≫ e))
  let : IsThickening i := isThickening_of_isNilpotent_ker i hnil
  obtain ⟨u, hu⟩ := i.units_map_appTop_surjective_of_isThickening v
  refine ⟨e₀ ≪≫ (unitsGlobalSectionsMulEquivAut M.obj u).asIso, ?_⟩
  apply Iso.ext
  have hv : i.appTop.hom u = v := congrArg Units.val hu
  simp only [Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp,
    unitsGlobalSectionsMulEquivAut_apply_hom, pullback_map_globalSectionsSmul]
  rw [hv, globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm]
  exact Iso.hom_inv_id_assoc e₁ e.hom

end TauCeti.AlgebraicGeometry.InvertibleSheaf
