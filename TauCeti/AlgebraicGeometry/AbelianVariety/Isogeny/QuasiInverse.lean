/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.FactorisationDual

/-!
# Integral quasi-inverses of isogenies

An isogeny of abelian varieties admits a reverse homomorphism whose two composites with the
isogeny are multiplication by its degree. The construction uses
`GroupScheme.factorisationDual`, which descends multiplication through the scheme-theoretic
kernel and thus applies to inseparable isogenies. See Milne, *Abelian Varieties* (2008),
Chapter I, Remark 8.6 and §10.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

open scoped Hom CategoryTheory.MonObj

/-- An isogeny admits a homomorphism in the reverse direction whose two composites with the
isogeny are multiplication by its degree. -/
theorem IsIsogeny.exists_comp_eq_mulBy_deg {f : A ⟶ B} (hf : IsIsogeny f) :
    ∃ g : B ⟶ A, f ≫ g = mulBy A (deg f) ∧ g ≫ f = mulBy B (deg f) := by
  have hforget : (CommGrp.forget₂Grp _).map f.hom = f.hom.hom := by
    apply Grp.hom_ext
    rw [CommGrp.forget₂Grp_map_hom]
  have hd : GroupScheme.IsogenyOfDegree f.hom.hom (deg f) := hforget ▸ hf.isogenyOfDegree_deg
  have : LocallyOfFinitePresentation f.hom.hom.hom.hom.left := by
    rw [← hforget, ← toOverHom_eq_forget₂Grp_map]
    have := hf.isFinite
    infer_instance
  let g : B ⟶ A := InducedCategory.homMk (GroupScheme.factorisationDual f.hom hd)
  exact ⟨g,
    InducedCategory.hom_ext ((GroupScheme.comp_factorisationDual f.hom hd).trans
      (natCast_asHom_eq_mulBy_hom A _)),
    InducedCategory.hom_ext ((GroupScheme.factorisationDual_comp f.hom hd).trans
      (natCast_asHom_eq_mulBy_hom B _))⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
