/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule

import TauCeti.Algebra.Category.ModuleCat.Kernels

/-!
# Quotient modules under functors to modules over a preadditive category

Let `G` be a functor from modules over a ring `R` to modules over a preadditive category `C` that
preserves cokernels, and let `e : G(M) ≅ P` identify the image of an `R`-module `M` with a
`C`-module `P`. For a submodule `p` of `M`, the quotient module `M ⧸ p` is the cokernel of the
inclusion of `p` (`Submodule.cokernelSubtypeIso`), so `G(M ⧸ p)` is the quotient of `P` by the
submodule `range (G(p ↪ M) ≫ e)` (`CategoryTheory.Functor.mapQuotientIso`), compatibly with the
two quotient maps.

This is the form in which a cyclic module over a ring, transported to modules over a preadditive
category, becomes the quotient of a representable functor by a submodule.

## Main definitions

* `CategoryTheory.Functor.mapQuotientIso G e p`: `G(M ⧸ p)` is the quotient of `P` by the image
  of `G(p)`.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti

universe u v w

namespace CategoryTheory.Functor

variable {R : Type u} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
  {C : Type w} [Category.{v} C] [Preadditive C] (G : ModuleCat.{u} R ⥤ ModCat.{u} C)
  [G.PreservesZeroMorphisms] [PreservesColimitsOfShape WalkingParallelPair G]
  {P : ModCat.{u} C} (e : G.obj (ModuleCat.of R M) ≅ P) (p : Submodule R M)

/-- If `G` preserves cokernels and `e` identifies `G(M)` with `P`, then `G(M ⧸ p)` is the quotient
of `P` by the image of `G(p)`. -/
def mapQuotientIso :
    G.obj (ModuleCat.of R (M ⧸ p)) ≅
      cokernel (ModCat.Submodule.range (G.map (ModuleCat.ofHom p.subtype) ≫ e.hom)).ι :=
  G.mapIso p.cokernelSubtypeIso.symm ≪≫ PreservesCokernel.iso _ _ ≪≫
    (cokernelCompIsIso _ _).symm ≪≫ (ModCat.Submodule.cokernelRangeIso _).symm

/-- The comparison `G.mapQuotientIso e p` matches the two quotient maps. -/
@[reassoc (attr := simp)]
theorem map_mkQ_comp_mapQuotientIso_hom :
    G.map (ModuleCat.ofHom p.mkQ) ≫ (G.mapQuotientIso e p).hom =
      e.hom ≫ cokernel.π
        (ModCat.Submodule.range (G.map (ModuleCat.ofHom p.subtype) ≫ e.hom)).ι := by
  rw [mapQuotientIso, Iso.trans_hom, Functor.mapIso_hom, ← Functor.map_comp_assoc, Iso.symm_hom,
    Submodule.ofHom_mkQ_cokernelSubtypeIso_inv]
  simp

/-- The compatibility square of `G.mapQuotientIso e p`, evaluated at an element `x` of `G(M)`. -/
theorem mapQuotientIso_hom_hom_app_apply (X : Cᵒᵖ) (x : (G.obj (ModuleCat.of R M)).obj.obj X) :
    (G.mapQuotientIso e p).hom.hom.app X ((G.map (ModuleCat.ofHom p.mkQ)).hom.app X x) =
      (cokernel.π (ModCat.Submodule.range (G.map (ModuleCat.ofHom p.subtype) ≫ e.hom)).ι).hom.app X
        (e.hom.hom.app X x) := by
  simpa only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app X)
      (G.map_mkQ_comp_mapQuotientIso_hom e p)) x

end CategoryTheory.Functor
