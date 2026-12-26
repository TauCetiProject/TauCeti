/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Quasicoherent
public import TauCeti.AlgebraicGeometry.Sites.Fppf.EtaleComparison
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Quasicoherent
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge.Basic

import TauCeti.AlgebraicGeometry.Sites.Etale.Covering
import TauCeti.CategoryTheory.Sites.ExactImageSieve
import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution.FreeSheafSections

/-!
# Acyclicity of quasi-coherent modules for the fppf-to-étale comparison

For a quasi-coherent module `F` on a scheme `S`, let `F^a` be its sheaf of pullback sections on
the big fppf site, with coefficients in `AddCommGrpCat.{u + 1}`. The higher direct images of
`F^a` along `a_S : (Sch/S)_fppf → S_ét` vanish. Consequently the Leray edge map
`Hⁿ(S_ét, a_S* F^a) → Hⁿ(S_fppf, F^a)` is an isomorphism in every degree.

The coefficient universe is `u + 1` on both sites in this comparison. Thus the source is the
cohomology of the universe lift of the usual small étale sheaf of pullback sections, rather
than its cohomology with coefficients in `AddCommGrpCat.{u}`.

An injective resolution on the big fppf site becomes exact in positive degrees after restriction
to the small étale site: over every affine étale object its section complex is exact, by affine
fppf vanishing, and every étale object is covered by affine open subschemes. This gives the
vanishing of the higher direct images without identifying them with sheafified cohomology
presheaves in a different coefficient universe.

## References

* The Stacks Project, Proposition 35.9.3 (tag 03DW), quasi-coherent sheaves and topologies.
* The Stacks Project, Lemma 21.14.6 (tag 0733), Leray's acyclicity theorem.
-/

public noncomputable section

open CategoryTheory Limits Opposite TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {S : Scheme.{u}}

/-- Restricting the fppf sheaf of pullback sections to the small étale site gives the universe
lift of the usual étale sheaf of a quasi-coherent module. -/
def aXPushforwardObjFppfSheafIso (F : S.Modules) [F.IsQuasicoherent] :
    (aXPushforward S AddCommGrpCat.{u + 1}).obj (fppfSheaf F) ≅
      (sheafCompose (smallEtaleTopology S) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (etaleSheaf F) :=
  -- Both underlying presheaves restrict `bigPresheaf F` along `Etale.forget S` and lift
  -- its coefficients. These operations commute definitionally, including on restriction maps.
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (Iso.refl _)

/-- On the underlying presheaf the restriction comparison is the identity. -/
@[simp]
lemma aXPushforwardObjFppfSheafIso_hom_hom (F : S.Modules) [F.IsQuasicoherent] :
    (aXPushforwardObjFppfSheafIso F).hom.hom = 𝟙 _ :=
  (rfl)

/-- On the underlying presheaf the inverse restriction comparison is the identity. -/
@[simp]
lemma aXPushforwardObjFppfSheafIso_inv_hom (F : S.Modules) [F.IsQuasicoherent] :
    (aXPushforwardObjFppfSheafIso F).inv.hom = 𝟙 _ :=
  (rfl)

/-- A quasi-coherent module, viewed as a big fppf sheaf of pullback sections, has no positive
higher direct images along the comparison with the small étale site. -/
theorem isZero_sheafHigherDirectImage_aX_fppfSheaf_succ (F : S.Modules) [F.IsQuasicoherent]
    (q : ℕ) :
    IsZero (((Etale.forget S).sheafHigherDirectImage AddCommGrpCat.{u + 1}
      (smallEtaleTopology S) (fppfTopology.over S) (q + 1)).obj (fppfSheaf F)) := by
  let I := injectiveResolution (fppfSheaf F)
  let p := aXPushforward S AddCommGrpCat.{u + 1}
  let L := (p.mapHomologicalComplex _).obj I.cocomplex
  refine IsZero.of_iso ((L.exactAt_iff_isZero_homology (q + 1)).1 ?_)
    (I.isoRightDerivedObj p (q + 1))
  rw [L.exactAt_iff' q (q + 1) (q + 2) (by simp) (by simp)]
  refine (L.sc' q (q + 1) (q + 2)).exact_iff_imageSieve_mem.2 fun {U} s hs ↦ ?_
  dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'] at s hs
  refine (mem_smallEtaleTopology_iff _).2 fun x ↦ ?_
  obtain ⟨i, y, hy⟩ := U.left.affineCover.exists_eq x
  let g : U.left.affineCover.X i ⟶ U.left := U.left.affineCover.f i
  have : IsOpenImmersion g := U.left.affineCover.map_prop i
  let V : S.Etale := Etale.mk (g ≫ U.hom)
  let k : V ⟶ U := MorphismProperty.Over.homMk g rfl
  let t := (L.X (q + 1)).obj.map k.op s
  have ht : (L.d (q + 1) (q + 2)).hom.app (op V) t = 0 := by
    rw [NatTrans.naturality_apply, hs, map_zero]
  have : IsAffine ((Etale.forget S).obj V).left :=
    inferInstanceAs (IsAffine (U.left.affineCover.X i))
  -- Restriction along `Etale.forget S` evaluates the original resolution at its image;
  -- in particular, `t` and `ht` are a cycle in that fppf section complex.
  obtain ⟨b, hb⟩ := FreeSheafSections.exists_d_hom_app_eq_of_resolution
      (uliftFreeYonedaSheafSections.{u + 1} (fppfTopology.over S))
      (I.ι.f 0) I.ι_f_zero_comp_complex_d I.exact₀
      I.cocomplex_exactAt_succ ((Etale.forget S).obj V)
      (fun _ _ ↦ Abelian.Ext.subsingleton_of_injective _ _ _) q
      (subsingleton_fppfCohomology_fppfSheaf_succ_of_isAffine q F _) t ht
  exact ⟨V, k, y, ⟨b, hb⟩, hy⟩

/-- The Leray edge map for `a_S`, with coefficients in the fppf sheaf of a quasi-coherent
module, is bijective in every degree. Both sheaf categories use coefficients in universe
`u + 1`. -/
theorem lerayEdge_aX_fppfSheaf_bijective (F : S.Modules) [F.IsQuasicoherent] (n : ℕ) :
    Function.Bijective (Sheaf.H.lerayEdge (aXAdjunction S AddCommGrpCat.{u + 1})
      (aXPullbackConstantSheafIso S AddCommGrpCat.{u + 1}
        (AddCommGrpCat.of (ULift ℤ))).inv (fppfSheaf F) n) :=
  Sheaf.H.lerayEdge_sheafAdjunctionContinuous_bijective _
    (isZero_sheafHigherDirectImage_aX_fppfSheaf_succ F) n

/-- The cohomology of the lifted étale sheaf of a quasi-coherent module agrees with its big
fppf cohomology, through the Leray edge map for `a_S`. Both coefficient categories are in
universe `u + 1`. -/
def etaleLiftCohomologyEquivFppf (F : S.Modules) [F.IsQuasicoherent] (n : ℕ) :
    ((sheafCompose (smallEtaleTopology S) AddCommGrpCat.uliftFunctor.{u + 1}).obj
      (etaleSheaf F)).H.{u + 1} n ≃+
        fppfCohomology (fppfSheaf F) (Over.mk (𝟙 S)) n :=
  (TauCeti.extAddEquivOfIso (Iso.refl _) (aXPushforwardObjFppfSheafIso F).symm n).trans
      ((AddEquiv.ofBijective _ (lerayEdge_aX_fppfSheaf_bijective F n)).trans
        (fppfCohomology.equivH (fppfSheaf F) n).symm)

/-- The comparison with fppf cohomology is induced by the restriction identification followed
by the Leray edge map; `fppfCohomology.equivH` reads its value as sheaf cohomology. -/
lemma equivH_etaleLiftCohomologyEquivFppf (F : S.Modules) [F.IsQuasicoherent] (n : ℕ)
    (x : ((sheafCompose (smallEtaleTopology S) AddCommGrpCat.uliftFunctor.{u + 1}).obj
      (etaleSheaf F)).H.{u + 1} n) :
    fppfCohomology.equivH (fppfSheaf F) n (etaleLiftCohomologyEquivFppf F n x) =
      Sheaf.H.lerayEdge (aXAdjunction S AddCommGrpCat.{u + 1})
        (aXPullbackConstantSheafIso S AddCommGrpCat.{u + 1}
          (AddCommGrpCat.of (ULift ℤ))).inv (fppfSheaf F) n
          (Sheaf.H.map (aXPushforwardObjFppfSheafIso F).inv n x) := by
  rw [etaleLiftCohomologyEquivFppf, AddEquiv.trans_apply, AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply, AddEquiv.ofBijective_apply, TauCeti.extAddEquivOfIso_apply]
  simp only [Iso.refl_inv, Iso.symm_hom, Abelian.Ext.mk₀_id_comp]
  -- `H.map` is postcomposition by the degree-zero Ext class of the coefficient map.
  rfl

end AlgebraicGeometry.Scheme.Modules
