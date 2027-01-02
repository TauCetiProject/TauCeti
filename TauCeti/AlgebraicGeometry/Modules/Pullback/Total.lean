/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-!
# Morphisms out of pullbacks of modules as morphisms of one category

Let `M` be a module on `X` and `N` a module on `Y`. A morphism `f^* M ⟶ N` along a morphism of
schemes `f : Y ⟶ X` is a morphism from `(X, M)` to `(Y, N)` in the Grothendieck construction of the
pseudofunctor `X ↦ X.Modules`, with pullbacks as transition functors. Composition there is
`g^* f^* M ⟶ g^* N ⟶ K`, precomposed with the comparison `(g ≫ f)^* M ≅ g^* f^* M`. Since the
Grothendieck construction is a category, an identity between composites of such morphisms can be
checked without the coherence isomorphisms of pullbacks.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.TotalCategory`: the Grothendieck construction, with objects
  `AlgebraicGeometry.Scheme.Modules.totalObj X M`.
* `AlgebraicGeometry.Scheme.Modules.totalHom`: the morphism of the total category given by
  `f^* M ⟶ N`, with its identities (`totalHom_id`), composites (`totalHom_comp_totalHom`) and
  transport along equalities of morphisms of schemes (`totalHom_congr`).
* `AlgebraicGeometry.Scheme.Modules.totalHom_injective`: `totalHom f` is injective.
* `AlgebraicGeometry.Scheme.Modules.totalHom_comp_cancel`: a morphism given by an isomorphism
  `f^* M ≅ N` can be cancelled on the left of two composites over the same morphism of schemes.
-/

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

/-- The category of pairs of a scheme `X` and a module on `X`, in which a morphism from `(X, M)` to
`(Y, N)` is a morphism of schemes `f : Y ⟶ X` with a morphism `f^* M ⟶ N`. -/
abbrev TotalCategory : Type _ :=
  Pseudofunctor.Grothendieck modulesPseudofunctor.{u}

/-- The object `(X, M)` of the total category. -/
@[expose] def totalObj (X : Scheme.{u}) (M : X.Modules) : TotalCategory.{u} :=
  ⟨op X, M⟩

variable {X Y Z : Scheme.{u}}

/-- The morphism `(X, M) ⟶ (Y, N)` of the total category given by `f : Y ⟶ X` and
`f^* M ⟶ N`. -/
def totalHom (f : Y ⟶ X) {M : X.Modules} {N : Y.Modules} (φ : (pullback f).obj M ⟶ N) :
    totalObj X M ⟶ totalObj Y N :=
  ⟨f.op, φ⟩

/-- The morphism of schemes underlying `totalHom f φ` is `f`. -/
@[simp]
lemma totalHom_base (f : Y ⟶ X) {M : X.Modules} {N : Y.Modules} (φ : (pullback f).obj M ⟶ N) :
    (totalHom f φ).base = f.op :=
  (rfl)

/-- The identity of `(X, M)` is given by the unitor `(𝟙 X)^* M ≅ M`. -/
lemma totalHom_id (M : X.Modules) :
    totalHom (𝟙 X) ((pullbackId X).hom.app M) = 𝟙 (totalObj X M) := by
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
  simp only [totalHom, totalObj, Pseudofunctor.Grothendieck.categoryStruct_id_fiber,
    modulesPseudofunctor_mapId_hom_toNatTrans]
  -- The transport is along `(𝟙 X).op = 𝟙 (op X)`, which holds by definition.
  exact Category.id_comp _

/-- The composite of the morphisms given by `f^* M ⟶ N` and `g^* N ⟶ K` is given by
`(g ≫ f)^* M ≅ g^* f^* M ⟶ g^* N ⟶ K`. -/
lemma totalHom_comp_totalHom (f : Y ⟶ X) (g : Z ⟶ Y) {M : X.Modules} {N : Y.Modules}
    {K : Z.Modules} (φ : (pullback f).obj M ⟶ N) (ψ : (pullback g).obj N ⟶ K) :
    totalHom f φ ≫ totalHom g ψ =
      totalHom (g ≫ f) ((pullbackComp g f).inv.app M ≫ (pullback g).map φ ≫ ψ) := by
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
  simp only [totalHom, totalObj, Pseudofunctor.Grothendieck.categoryStruct_comp_fiber,
    modulesPseudofunctor_mapComp_hom_toNatTrans]
  -- The transport is along `(g ≫ f).op = f.op ≫ g.op`, which holds by definition, and
  -- `modulesPseudofunctor.map g.op.toLoc` is `pullback g` by `modulesPseudofunctor_map_toFunctor`.
  exact Category.id_comp _

/-- Transport of `totalHom` along an equality of morphisms of schemes. -/
lemma totalHom_congr {f f' : Y ⟶ X} (h : f = f') {M : X.Modules} {N : Y.Modules}
    (φ : (pullback f').obj M ⟶ N) :
    totalHom f ((pullbackCongr h).hom.app M ≫ φ) = totalHom f' φ := by
  subst h
  simp [pullbackCongr]

/-- A morphism `f^* M ⟶ N` is determined by the morphism of the total category it gives. -/
lemma totalHom_injective (f : Y ⟶ X) {M : X.Modules} {N : Y.Modules} :
    Function.Injective (totalHom f : ((pullback f).obj M ⟶ N) → _) :=
  fun _ _ h ↦ eq_of_heq (Pseudofunctor.Grothendieck.Hom.mk.inj h).2

/-- Two morphisms `f^* M ⟶ N` are equal if and only if they give the same morphism of the total
category. -/
@[simp]
lemma totalHom_inj {f : Y ⟶ X} {M : X.Modules} {N : Y.Modules} {φ ψ : (pullback f).obj M ⟶ N} :
    totalHom f φ = totalHom f ψ ↔ φ = ψ :=
  (totalHom_injective f).eq_iff

/-- Every morphism of the total category is given by a morphism out of a pullback. -/
lemma exists_eq_totalHom {M : X.Modules} {N : Y.Modules} (a : totalObj X M ⟶ totalObj Y N) :
    ∃ (f : Y ⟶ X) (φ : (pullback f).obj M ⟶ N), a = totalHom f φ :=
  ⟨a.base.unop, a.fiber, rfl⟩

/-- A morphism of the total category given by an isomorphism `f^* M ≅ N` can be cancelled on the
left of two composites with the same underlying morphism of schemes. -/
lemma totalHom_comp_cancel {f : Y ⟶ X} {M : X.Modules} {N : Y.Modules}
    (φ : (pullback f).obj M ⟶ N) [IsIso φ] {K : Z.Modules} {a b : totalObj Y N ⟶ totalObj Z K}
    (hbase : a.base = b.base) (h : totalHom f φ ≫ a = totalHom f φ ≫ b) : a = b := by
  obtain ⟨g, ψ, rfl⟩ := exists_eq_totalHom a
  obtain ⟨g', ψ', rfl⟩ := exists_eq_totalHom b
  obtain rfl : g = g' := Quiver.Hom.op_inj hbase
  rw [totalHom_comp_totalHom, totalHom_comp_totalHom, totalHom_inj] at h
  rw [totalHom_inj]
  exact (cancel_epi ((pullback g).map φ)).mp ((cancel_epi ((pullbackComp g f).inv.app M)).mp h)

end

end AlgebraicGeometry.Scheme.Modules
