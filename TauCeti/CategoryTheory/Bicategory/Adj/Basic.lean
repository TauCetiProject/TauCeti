/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Extensionality for specified adjunction arrows

An arrow of `Bicategory.Adj` retains both adjoints and its specified unit and counit.
Equality of all four pieces therefore determines the arrow, even when the adjoints
are given only up to equality. The triangle identities are proof fields. Conversely, equal
arrows have equal specified adjunctions after transport along the equalities of their adjoints
(`Hom.ofEq_adj_of_eq`). Isomorphisms between
identified adjunction arrows are determined by their forward left components (`iso₂_hext`).
We also record
the left and right components of equality 2-cells `eqToHom` in `Bicategory.Adj`, and
upgrade Mathlib's forgetful pseudofunctor `Adj.forget₁` to a strict pseudofunctor
`CategoryTheory.Bicategory.Adj.forget₁Strict` without assuming `B` is strict.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory.Adj

variable {B : Type u} [Bicategory.{w, v} B]

/-- Specified adjunctions are determined by both adjoints and their unit and counit. -/
@[ext]
theorem Hom.ext {a b : B} {f g : Hom a b}
    (hl : f.l = g.l) (hr : f.r = g.r)
    (hu : f.adj.unit ≍ g.adj.unit) (hc : f.adj.counit ≍ g.adj.counit) : f = g := by
  cases f with | mk f =>
    cases g with | mk g =>
      cases hl
      cases hr
      congr 1
      exact Adjunction.ext (eq_of_heq hu) (eq_of_heq hc)

/-- Specified adjunction arrows with equal adjoints and heterogeneously equal specified
adjunctions are equal. -/
theorem Hom.ext_of_adj_heq {a b : B} {f g : Hom a b}
    (hl : f.l = g.l) (hr : f.r = g.r) (h : f.adj ≍ g.adj) : f = g := by
  cases f with | mk f =>
    cases g with | mk g =>
      cases hl
      cases hr
      congr 1
      exact eq_of_heq h

/-- Equal specified adjunction arrows have equal specified adjunctions once the first is
transported by `Adjunction.ofEq` along the induced equalities of the adjoints, so that their
units and counits agree up to the induced equality 2-cells. This is a converse of
`Hom.ext_of_adj_heq` without heterogeneous equality. -/
theorem Hom.ofEq_adj_of_eq {a b : B} {F G : Hom a b} (e : F = G) :
    F.adj.ofEq (congrArg Hom.l e) (congrArg Hom.r e) = G.adj := by
  subst e
  ext <;> simp

/-- Isomorphisms of specified adjunctions with identified boundaries are determined by
the left component of their forward conjugate pair. -/
theorem iso₂_hext {a b : Adj B} {f g f' g' : a ⟶ b}
    (hf : f = f') (hg : g = g') {e : f ≅ g} {e' : f' ≅ g'}
    (h : e.hom.τl ≍ e'.hom.τl) : e ≍ e' := by
  subst hf hg
  exact heq_of_eq (Iso.ext (hom₂_ext (eq_of_heq h)))

/-- The left component of an equality 2-cell in `Adj B` is the equality 2-cell on left
adjoints. -/
@[simp]
theorem eqToHom_τl {x y : Adj B} {f g : x ⟶ y} (e : f = g) :
    (eqToHom e).τl = eqToHom (congrArg Adj.Hom.l e) := by
  subst e
  rfl

/-- The right component of an equality 2-cell in `Adj B` is the opposite equality 2-cell on
right adjoints. -/
@[simp]
theorem eqToHom_τr {x y : Adj B} {f g : x ⟶ y} (e : f = g) :
    (eqToHom e).τr = eqToHom (congrArg Adj.Hom.r e.symm) := by
  subst e
  rfl

/-- The forgetful pseudofunctor `Adj.forget₁` from specified adjunctions to their left adjoints,
upgraded to a strict pseudofunctor without assuming `B` is strict. Its body is exposed and
reducible during elaboration, overriding `obj` and `map` from `forget₁`, because those maps
occur in the dependent types of `forget₁Strict.map` and `forget₁Strict.map₂`. -/
@[expose, implicit_reducible]
def forget₁Strict : StrictPseudofunctor (Adj B) B where
  toPseudofunctor :=
    { forget₁ with
      obj := fun a ↦ a.obj
      map := fun f ↦ f.l }
  map_id _ := rfl
  mapId_eq_eqToIso _ := rfl
  map_comp _ _ := rfl
  mapComp_eq_eqToIso _ _ := rfl

/-- Forgetting strictness of `forget₁Strict` recovers Mathlib's `Adj.forget₁`. -/
-- Not `@[simp]`: `forget₁Strict_obj` would fail `simpNF` via `forget₁_obj`.
theorem forget₁Strict_toPseudofunctor :
    (forget₁Strict (B := B)).toPseudofunctor = forget₁ := (rfl)

/-- The action of `forget₁Strict` on objects is the underlying object. -/
@[simp]
theorem forget₁Strict_obj (a : Adj B) :
    (forget₁Strict (B := B)).obj a = a.obj := (rfl)

/-- The action of `forget₁Strict` on `1`-morphisms is the left adjoint. -/
@[simp]
theorem forget₁Strict_map {a b : Adj B} (f : a ⟶ b) :
    (forget₁Strict (B := B)).map f = f.l := (rfl)

/-- The action of `forget₁Strict` on `2`-morphisms is the left conjugate component. -/
@[simp]
theorem forget₁Strict_map₂ {a b : Adj B} {f g : a ⟶ b} (α : f ⟶ g) :
    (forget₁Strict (B := B)).map₂ α = α.τl := (rfl)

end CategoryTheory.Bicategory.Adj
