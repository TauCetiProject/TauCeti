/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage
public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution.FreeSheafSections

import TauCeti.CategoryTheory.Sites.ExactImageSieve

/-!
# Vanishing of higher direct images from local vanishing of classes

For a continuous functor `u : C ⥤ D` between sites, a positive higher direct image of an
abelian sheaf `F` vanishes if every cohomology class over `u(U)` becomes zero on a covering
sieve of `U`. Cohomology is expressed as `Ext` from a functor of free sheaves representing
sections, so its coefficient universe is independent of the universes of either site.

This criterion allows vanishing on a covering family of objects to imply vanishing of higher
direct images, for example when comparing cohomology in different topologies on a scheme.

## References

* The Stacks Project, Lemma 21.7.4 (tag 072W), higher direct images and local cohomology.
-/

public noncomputable section

open CategoryTheory Limits Opposite Abelian TauCeti.CategoryTheory

universe w' w v₁ u₁ v₂ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [u.IsContinuous J K] [HasSheafify J AddCommGrpCat.{w}]
  [HasSheafify K AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf K AddCommGrpCat.{w})]
  [HasInjectiveResolutions (Sheaf K AddCommGrpCat.{w})]

/-- A positive higher direct image vanishes if every Ext class over `u(U)` restricts to zero
on some covering sieve of `U`. The free sheaves `Φ` may represent sections with coefficients
in any universe. -/
theorem isZero_sheafHigherDirectImage_succ_of_locally_eq_zero
    {Φ : D ⥤ Sheaf K AddCommGrpCat.{w}} (e : FreeSheafSections Φ)
    (F : Sheaf K AddCommGrpCat.{w}) (q : ℕ)
    (hF : ∀ U (x : Ext.{w'} (Φ.obj (u.obj U)) F (q + 1)),
      ∃ R ∈ J U, ∀ ⦃V⦄ (f : V ⟶ U), R f →
        (Ext.mk₀ (Φ.map (u.map f))).comp x (zero_add _) = 0) :
    IsZero ((u.sheafHigherDirectImage AddCommGrpCat.{w} J K (q + 1)).obj F) := by
  let I := injectiveResolution F
  let p := u.sheafPushforwardContinuous AddCommGrpCat.{w} J K
  let L := (p.mapHomologicalComplex _).obj I.cocomplex
  refine IsZero.of_iso ((L.exactAt_iff_isZero_homology (q + 1)).1 ?_)
    (I.isoRightDerivedObj p (q + 1))
  rw [L.exactAt_iff' q (q + 1) (q + 2) (by simp) (by simp)]
  refine (L.sc' q (q + 1) (q + 2)).exact_iff_imageSieve_mem.2 fun {U} s hs ↦ ?_
  dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'] at s hs
  -- Normalize evaluation of the pushforward before using the section equivalences;
  -- this also identifies the abelian-group instances coming from the two sites.
  change (I.cocomplex.X (q + 1)).obj.obj (op (u.obj U)) at s
  have hs' : (I.cocomplex.d (q + 1) (q + 2)).hom.app (op (u.obj U)) s = 0 := hs
  let a := (e.equiv (u.obj U) (I.cocomplex.X (q + 1))).symm s
  have ha : a ≫ I.cocomplex.d (q + 1) (q + 1 + 1) = 0 := by
    dsimp only [a]
    rw [e.equiv_symm_comp, hs', map_zero]
  obtain ⟨R, hR, h⟩ := hF U (I.cocomplex.extMk (I.ι.f 0)
    I.ι_f_zero_comp_complex_d I.exact₀ I.cocomplex_exactAt_succ a ha)
  refine J.superset_covering (fun V f hf ↦ ?_) hR
  let t := (I.cocomplex.X (q + 1)).obj.map (u.map f).op s
  have ht : (I.cocomplex.d (q + 1) (q + 2)).hom.app (op (u.obj V)) t = 0 := by
    dsimp only [t]
    rw [NatTrans.naturality_apply, hs', map_zero]
  have he : Φ.map (u.map f) ≫ a =
      (e.equiv (u.obj V) (I.cocomplex.X (q + 1))).symm t := by
    apply (e.equiv (u.obj V) _).injective
    dsimp only [a]
    rw [e.equiv_map_comp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  have hz := h f hf
  rw [CochainComplex.mk₀_comp_extMk] at hz
  -- Pushforward evaluates the original resolution at `u(V)`, so `t` and `ht` are
  -- a cycle there, and a boundary is precisely membership in the image sieve.
  exact (e.extMk_succ_eq_zero_iff (I.ι.f 0) I.ι_f_zero_comp_complex_d I.exact₀
    I.cocomplex_exactAt_succ (u.obj V)
    (fun _ _ ↦ Ext.subsingleton_of_injective _ _ _) t ht).1 (by simpa only [he] using hz)

end CategoryTheory.Functor
