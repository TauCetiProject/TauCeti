/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.FactorisationDual

/-!
# Integral quasi-inverses of isogenies

An isogeny of abelian varieties admits a reverse homomorphism whose two composites with the
isogeny are multiplication by its rank at the target identity. The construction uses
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

private lemma intCast_asHom_eq_mulBy_hom (X : AbelianVariety K) (n : ℤ) :
    (n : CategoryTheory.End (CommGrp.mk X.toOver)).asHom = (mulBy X n).hom := by
  apply CommGrp.hom_ext
  rw [CommGrp.intCast_hom_hom_hom, mulBy_eq_zpow, ← Hom.homMulEquiv_apply,
    map_zpow, Hom.homMulEquiv_apply, Grp.Hom.hom_hom_zpow, ← CommGrp.forget₂Grp_map_hom,
    ← toOverHom_eq_forget₂Grp_map, Hom.toOverHom_id]

/-- An isogeny admits a homomorphism in the reverse direction whose two composites with the
isogeny are multiplication by its rank at the target identity. -/
theorem IsIsogeny.exists_comp_eq_mulBy_finrank {f : A ⟶ B} (hf : IsIsogeny f) :
    ∃ g : B ⟶ A,
      f ≫ g = mulBy A ((Hom.toSchemeHom f).finrank B.zeroPoint) ∧
      g ≫ f = mulBy B ((Hom.toSchemeHom f).finrank B.zeroPoint) := by
  let d := (Hom.toSchemeHom f).finrank B.zeroPoint
  let F := f.hom.hom
  have hforget : (CommGrp.forget₂Grp _).map f.hom = F := by
    apply Grp.hom_ext
    rw [CommGrp.forget₂Grp_map_hom]
  have hF : GroupScheme.IsIsogeny F :=
    hforget ▸ (isIsogeny_iff_groupScheme_isIsogeny f).mp hf
  have hmap : F.hom.hom.left = Hom.toSchemeHom f := by
    rw [← hforget, ← toOverHom_eq_forget₂Grp_map]
  have := hF.isFinite
  have := hF.flat
  have : LocallyOfFinitePresentation F.hom.hom.left := by
    have : IsLocallyNoetherian B.toScheme := inferInstance
    infer_instance
  have hd : GroupScheme.IsogenyOfDegree f.hom.hom d := by
    refine ⟨hF, fun s ↦ ?_⟩
    let s₀ : Spec (.of K) := IsLocalRing.closedPoint K
    calc
      _ = GroupScheme.degree F s₀ := congrArg _ (Subsingleton.elim s s₀)
      _ = _ := GroupScheme.degree_eq_finrank F s₀
      _ = d := by
        rw [hmap]
        exact congrArg (Hom.toSchemeHom f).finrank B.zeroPoint_def.symm
  let g : B ⟶ A := InducedCategory.homMk (GroupScheme.factorisationDual f.hom hd)
  have hcast (X : AbelianVariety K) :
      (d : CategoryTheory.End (CommGrp.mk X.toOver)).asHom = (mulBy X d).hom := by
    rw [← Int.cast_natCast]
    exact intCast_asHom_eq_mulBy_hom X d
  exact ⟨g,
    InducedCategory.hom_ext ((GroupScheme.comp_factorisationDual f.hom hd).trans (hcast A)),
    InducedCategory.hom_ext ((GroupScheme.factorisationDual_comp f.hom hd).trans (hcast B))⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
