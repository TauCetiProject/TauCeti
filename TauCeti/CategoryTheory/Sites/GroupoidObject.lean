/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.MulActionSheaf
import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Groupoid objects in presheaves and sheaves of sets

A groupoid object in the category of presheaves of sets on `C` consists of a presheaf of
objects `X`, a presheaf of arrows `R`, source and target morphisms `s t : R ⟶ X`, identities
`e : X ⟶ R`, a composition `c : R ×_{t, X, s} R ⟶ R` and inverses `i : R ⟶ R`, such that for
every object `U` the sections `(X(U), R(U))` form a groupoid (Stacks, Definition 39.13.1 (0231),
there for schemes). The sections of the fibre product `R ×_{t, X, s} R` over `U` are the pairs of
sections `(f, g)` of `R` over `U` with `t f = s g`, so a morphism of presheaves out of it is a
family of maps on such pairs which commutes with restriction; the composition is stated in this
form. The arrow `f` goes from `s f` to `t f`, and `c f g` is the composite of `f` followed by `g`.

For a topology `J` on `C`, a groupoid object in `J`-sheaves of sets is one for which `X` and `R` are
sheaves. The sheaf conditions are not part of the structure, because the groupoids of sections and
their restriction functors do not depend on them; they are hypotheses of the results which need
them.

The groupoid of sections over `U` is `GroupoidObject.Fiber G U`, with objects the sections of `X`
over `U` and morphisms `x ⟶ y` the sections `r` of `R` over `U` with `s r = x` and `t r = y`.
These fibres are the fibres of the pseudofunctor of `G`
(`TauCeti.CategoryTheory.GroupoidObject.toPseudofunctor`, in
`TauCeti.CategoryTheory.Sites.Descent.GroupoidObject`). When `R` is a sheaf it is a prestack,
whose stackification is the quotient stack `[X/R]`.

The basic example is the action groupoid `MulActionSheaf.actionGroupoid` of a sheaf of groups `G`
acting on a sheaf of sets `X`: its presheaf of arrows is the sheaf `G × X`, with `(g, x)` an
arrow from `x` to `g • x` (Stacks, Lemma 39.16.1 (0234), there for group schemes).

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject C`: groupoid objects in presheaves of sets on `C`.
* `TauCeti.CategoryTheory.GroupoidObject.isSplitEpi_s`: the source `s` is a split epimorphism, and
  `TauCeti.CategoryTheory.GroupoidObject.isSplitEpi_t`: so is the target `t`.
* `TauCeti.CategoryTheory.GroupoidObject.e_unique`, `TauCeti.CategoryTheory.GroupoidObject.i_i`: the
  identities are determined by the other data, and the inverse is an involution.
* `TauCeti.CategoryTheory.GroupoidObject.i_app_c`: the inverse of a composite.
* `TauCeti.CategoryTheory.GroupoidObject.c_i_c`, `TauCeti.CategoryTheory.GroupoidObject.i_c_c`,
  `TauCeti.CategoryTheory.GroupoidObject.c_i_c_right`,
  `TauCeti.CategoryTheory.GroupoidObject.c_c_i_right`: the cancellation laws of composition with an
  inverse.
* `TauCeti.CategoryTheory.GroupoidObject.isIso_i`: the inverse is an automorphism of `R`.
* `TauCeti.CategoryTheory.GroupoidObject.isSeparated_X`: `X` is separated if `R` is.
* `TauCeti.CategoryTheory.GroupoidObject.Fiber G U`: the groupoid of sections of `G` over `U`,
  with `Fiber.Hom.arr` the underlying section of `R` of a morphism.
* `TauCeti.CategoryTheory.GroupoidObject.Hom`: morphisms of groupoid objects, pairs of morphisms
  `X ⟶ X'` and `R ⟶ R'` compatible with sources, targets and composition, and hence with
  identities (`Hom.homR_e`) and inverses (`Hom.homR_i`), with identities `Hom.id` and composites
  `Hom.comp`.
* `CategoryTheory.Sheaf.MulActionSheaf.actionGroupoid X`: the action groupoid of a sheaf of sets
  with an action of a sheaf of groups, with `actionGroupoid.homEquiv` identifying its morphisms
  `x ⟶ y` over `U` with the sections `g` of the group with `g • x = y`, and `isSheaf_R` the sheaf
  condition for its presheaf of arrows.
* `CategoryTheory.Sheaf.MulActionSheaf.actionGroupoid.hom τ f hf`: the morphism of action groupoids
  induced by a morphism `τ` of sheaves of groups and a `τ`-equivariant morphism `f` of sheaves.
* `CategoryTheory.Sheaf.MulActionSheaf.pointHom φ`: the morphism between the action groupoids on the
  point induced by a morphism `φ` of sheaves of groups.

## References

* [Stacks Project, Definition 39.13.1](https://stacks.math.columbia.edu/tag/0231)
* [Stacks Project, Lemma 39.16.1](https://stacks.math.columbia.edu/tag/0234)
-/

public section

universe w' w v u

open CategoryTheory Opposite

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A groupoid object `(X, R, s, t, e, c, i)` in the category of presheaves of sets on `C`:
presheaves `X` of objects and `R` of arrows, the source and target `s t : R ⟶ X`, the identities
`e : X ⟶ R`, the inverses `i : R ⟶ R` and the composition `c`, defined on the sections `(f, g)` of
the fibre product `R ×_{t, X, s} R` and commuting with restriction, such that the sections over
every object form a groupoid in which `f` is an arrow from `s f` to `t f` and `c f g` is `f`
followed by `g` (Stacks, Definition 39.13.1 (0231)). A groupoid object in sheaves for a topology is
one for which `X` and `R` are sheaves. -/
@[stacks 0231]
structure GroupoidObject (C : Type u) [Category.{v} C] where
  /-- The presheaf of objects. -/
  X : Cᵒᵖ ⥤ Type w
  /-- The presheaf of arrows. -/
  R : Cᵒᵖ ⥤ Type w
  /-- The source of an arrow. -/
  s : R ⟶ X
  /-- The target of an arrow. -/
  t : R ⟶ X
  /-- The identity arrow of an object. -/
  e : X ⟶ R
  /-- The inverse of an arrow. -/
  i : R ⟶ R
  /-- The composite of an arrow `f` followed by an arrow `g` whose source is the target of `f`. -/
  c ⦃U : Cᵒᵖ⦄ (f g : R.obj U) (h : t.app U f = s.app U g) : R.obj U
  /-- Composition commutes with restriction. -/
  map_c ⦃U V : Cᵒᵖ⦄ (φ : U ⟶ V) (f g : R.obj U) (h : t.app U f = s.app U g) :
    R.map φ (c f g h) = c (R.map φ f) (R.map φ g) (by
      simp only [NatTrans.naturality_apply, h])
  /-- The identity of `x` is an arrow from `x`. -/
  s_e ⦃U : Cᵒᵖ⦄ (x : X.obj U) : s.app U (e.app U x) = x
  /-- The identity of `x` is an arrow to `x`. -/
  t_e ⦃U : Cᵒᵖ⦄ (x : X.obj U) : t.app U (e.app U x) = x
  /-- The source of a composite is the source of its first arrow. -/
  s_c ⦃U : Cᵒᵖ⦄ (f g : R.obj U) (h : t.app U f = s.app U g) :
    s.app U (c f g h) = s.app U f
  /-- The target of a composite is the target of its second arrow. -/
  t_c ⦃U : Cᵒᵖ⦄ (f g : R.obj U) (h : t.app U f = s.app U g) :
    t.app U (c f g h) = t.app U g
  /-- The identity of the source of `f` followed by `f` is `f`. -/
  e_c ⦃U : Cᵒᵖ⦄ (f : R.obj U) : c (e.app U (s.app U f)) f (t_e _) = f
  /-- `f` followed by the identity of the target of `f` is `f`. -/
  c_e ⦃U : Cᵒᵖ⦄ (f : R.obj U) : c f (e.app U (t.app U f)) (s_e _).symm = f
  /-- Composition is associative. -/
  c_assoc ⦃U : Cᵒᵖ⦄ (f g k : R.obj U) (h₁ : t.app U f = s.app U g)
    (h₂ : t.app U g = s.app U k) :
    c (c f g h₁) k ((t_c f g h₁).trans h₂) = c f (c g k h₂) (h₁.trans (s_c g k h₂).symm)
  /-- The inverse of `f` is an arrow from the target of `f`. -/
  s_i ⦃U : Cᵒᵖ⦄ (f : R.obj U) : s.app U (i.app U f) = t.app U f
  /-- The inverse of `f` is an arrow to the source of `f`. -/
  t_i ⦃U : Cᵒᵖ⦄ (f : R.obj U) : t.app U (i.app U f) = s.app U f
  /-- `f` followed by its inverse is the identity of the source of `f`. -/
  c_i ⦃U : Cᵒᵖ⦄ (f : R.obj U) : c f (i.app U f) (s_i f).symm = e.app U (s.app U f)
  /-- The inverse of `f` followed by `f` is the identity of the target of `f`. -/
  i_c ⦃U : Cᵒᵖ⦄ (f : R.obj U) : c (i.app U f) f (t_i f) = e.app U (t.app U f)

namespace GroupoidObject

attribute [simp] s_e t_e s_c t_c s_i t_i c_i i_c

variable (G : GroupoidObject.{w} C)

/-- The identity of any object followed by an arrow `f` is `f`. -/
@[simp]
lemma e_c' {U : Cᵒᵖ} (x : G.X.obj U) (f : G.R.obj U)
    (h : G.t.app U (G.e.app U x) = G.s.app U f) : G.c (G.e.app U x) f h = f := by
  obtain rfl : x = G.s.app U f := (G.t_e x).symm.trans h
  exact G.e_c f

/-- An arrow `f` followed by the identity of any object is `f`. -/
@[simp]
lemma c_e' {U : Cᵒᵖ} (f : G.R.obj U) (y : G.X.obj U)
    (h : G.t.app U f = G.s.app U (G.e.app U y)) : G.c f (G.e.app U y) h = f := by
  obtain rfl : y = G.t.app U f := (G.s_e y).symm.trans h.symm
  exact G.c_e f

/-- The composite of arrows depends only on the arrows. -/
lemma c_congr {U : Cᵒᵖ} {f f' g g' : G.R.obj U} (hf : f = f') (hg : g = g')
    (h : G.t.app U f = G.s.app U g) : G.c f g h = G.c f' g' (by rw [← hf, ← hg, h]) := by
  subst hf hg
  rfl

variable {G} in
/-- **Identities are unique**: a morphism `e' : X ⟶ R` which sends `x` to an arrow with target `x`
that is a left unit for composition is `e`. -/
lemma e_unique {e' : G.X ⟶ G.R}
    (ht : ∀ ⦃U⦄ (x : G.X.obj U), G.t.app U (e'.app U x) = x)
    (h : ∀ ⦃U⦄ (f : G.R.obj U), G.c (e'.app U (G.s.app U f)) f (ht _) = f) : e' = G.e := by
  ext U x
  have h₁ := h (G.e.app U x)
  rw [c_e'] at h₁
  rwa [G.s_e] at h₁

/-- The source `s : R ⟶ X` is a split epimorphism, because the identities `e : X ⟶ R` are a section
of it. -/
instance isSplitEpi_s : IsSplitEpi G.s :=
  .mk' ⟨G.e, by ext U x; simp⟩

/-- The target `t : R ⟶ X` is a split epimorphism, because the identities `e : X ⟶ R` are a section
of it. -/
instance isSplitEpi_t : IsSplitEpi G.t :=
  .mk' ⟨G.e, by ext U x; simp⟩

variable {G} in
/-- If the presheaf of arrows is separated, so is the presheaf of objects, since the identities
`e : X ⟶ R` are a section of the source `s : R ⟶ X`. -/
lemma isSeparated_X {J : GrothendieckTopology C} (hR : Presieve.IsSeparated J G.R) :
    Presieve.IsSeparated J G.X := by
  have : IsSplitMono G.e := .mk' ⟨G.s, by ext U x; simp⟩
  exact fun _ S hS ↦ (hR S hS).of_mono G.e

/-- The objects of the groupoid of sections of `G` over `U`: the sections of the presheaf of objects
over `U`, lifted to the universe `max w w'` so that the groupoids can be the fibres of a
pseudofunctor with values in a larger universe of objects. -/
@[ext]
structure Fiber (U : Cᵒᵖ) : Type max w w' where
  /-- The section of the presheaf of objects underlying an object of the groupoid of sections. -/
  as : G.X.obj U

variable {G}

/-- A morphism `x ⟶ y` of the groupoid of sections of `G` over `U`: a section of the presheaf of
arrows over `U` from `x` to `y`. -/
@[ext]
structure Fiber.Hom {U : Cᵒᵖ} (x y : Fiber.{w'} G U) : Type w where
  /-- The section of the presheaf of arrows underlying a morphism. -/
  arr : G.R.obj U
  /-- The source of the underlying arrow. -/
  s_arr : G.s.app U arr = x.as
  /-- The target of the underlying arrow. -/
  t_arr : G.t.app U arr = y.as

attribute [simp] Fiber.Hom.s_arr Fiber.Hom.t_arr

/-- The sections of a groupoid object over `U` form a groupoid: the identity of `x` is `e x`,
the composite of `φ` and `ψ` is `c φ ψ` and the inverse of `φ` is `i φ`. -/
instance (U : Cᵒᵖ) : Groupoid (Fiber.{w'} G U) where
  Hom := Fiber.Hom
  id x := ⟨G.e.app U x.as, G.s_e _, G.t_e _⟩
  comp φ ψ := ⟨G.c φ.arr ψ.arr (φ.t_arr.trans ψ.s_arr.symm), (G.s_c _ _ _).trans φ.s_arr,
    (G.t_c _ _ _).trans ψ.t_arr⟩
  id_comp _ := Fiber.Hom.ext (G.e_c' _ _ _)
  comp_id _ := Fiber.Hom.ext (G.c_e' _ _ _)
  assoc _ _ _ := Fiber.Hom.ext (G.c_assoc _ _ _ _ _)
  inv φ := ⟨G.i.app U φ.arr, (G.s_i _).trans φ.t_arr, (G.t_i _).trans φ.s_arr⟩
  inv_comp φ := Fiber.Hom.ext ((G.i_c φ.arr).trans (congrArg _ φ.t_arr))
  comp_inv φ := Fiber.Hom.ext ((G.c_i φ.arr).trans (congrArg _ φ.s_arr))

namespace Fiber

variable {U : Cᵒᵖ}

/-- Morphisms of the groupoid of sections are determined by their underlying arrows. -/
@[ext]
lemma hom_ext {x y : Fiber.{w'} G U} {φ ψ : x ⟶ y} (h : φ.arr = ψ.arr) : φ = ψ :=
  Fiber.Hom.ext h

/-- The identity of `x` is the identity arrow `e x`. -/
@[simp]
lemma id_arr (x : Fiber.{w'} G U) : Hom.arr (𝟙 x) = G.e.app U x.as :=
  (rfl)

/-- The composite of `φ` and `ψ` is the composite `c φ ψ` of the underlying arrows. -/
@[simp]
lemma comp_arr {x y z : Fiber.{w'} G U} (φ : x ⟶ y) (ψ : y ⟶ z) :
    (φ ≫ ψ).arr = G.c φ.arr ψ.arr (φ.t_arr.trans ψ.s_arr.symm) :=
  (rfl)

/-- The inverse of `φ` is the inverse `i φ` of the underlying arrow. -/
@[simp]
lemma inv_arr {x y : Fiber.{w'} G U} (φ : x ⟶ y) : (inv φ).arr = G.i.app U φ.arr := by
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- The morphism `eqToHom h` is the identity arrow of its source. -/
@[simp]
lemma eqToHom_arr {x y : Fiber.{w'} G U} (h : x = y) :
    (eqToHom h).arr = G.e.app U x.as := by
  subst h
  rfl

/-- Morphisms with the same underlying arrow between objects which are equal agree up to the
`eqToHom` identifications of their sources and targets. -/
lemma hom_eq_eqToHom_comp {x y x' y' : Fiber.{w'} G U} (φ : x ⟶ y) (ψ : x' ⟶ y') (hx : x = x')
    (hy : y = y') (h : φ.arr = ψ.arr) : φ = eqToHom hx ≫ ψ ≫ eqToHom hy.symm := by
  subst hx hy
  simpa using hom_ext h

/-- Functors to the groupoid of sections are equal if they have the same underlying sections of
`X` on objects and the same underlying sections of `R` on morphisms. -/
lemma functor_ext {D : Type*} [Category* D] {F F' : D ⥤ Fiber.{w'} G U}
    (hobj : ∀ x : D, (F.obj x).as = (F'.obj x).as)
    (hmap : ∀ ⦃x y : D⦄ (f : x ⟶ y), (F.map f).arr = (F'.map f).arr) : F = F' :=
  _root_.CategoryTheory.Functor.ext (fun x ↦ Fiber.ext (hobj x))
    (fun _ _ f ↦ hom_eq_eqToHom_comp _ _ (Fiber.ext (hobj _)) (Fiber.ext (hobj _)) (hmap f))

/-- Two parallel morphisms of the groupoid of sections of `G` whose underlying arrows are identity
arrows are equal. -/
lemma hom_ext_of_arr_eq_e {x y : Fiber.{w'} G U} {φ ψ : x ⟶ y} {z z' : G.X.obj U}
    (hφ : φ.arr = G.e.app U z) (hψ : ψ.arr = G.e.app U z') : φ = ψ := by
  have h₁ : z = x.as := by rw [← G.s_e z, ← hφ, φ.s_arr]
  have h₂ : z' = x.as := by rw [← G.s_e z', ← hψ, ψ.s_arr]
  exact hom_ext (by rw [hφ, hψ, h₁, h₂])

/-- A composite of identity arrows of the groupoid of sections of `G` is an identity arrow. -/
lemma comp_arr_of_arr_eq_e {x y z : Fiber.{w'} G U} {φ : x ⟶ y} {ψ : y ⟶ z}
    {a b : G.X.obj U} (hφ : φ.arr = G.e.app U a) (hψ : ψ.arr = G.e.app U b) :
    (φ ≫ ψ).arr = G.e.app U b := by
  rw [comp_arr]
  exact (G.c_congr hφ hψ _).trans (G.e_c' _ _ _)

end Fiber

/-- An arrow from `x` to `x` which is equal to its square is the identity arrow of `x`. -/
lemma eq_e_of_c_self (G : GroupoidObject.{w} C) {U : Cᵒᵖ} {r : G.R.obj U} {x : G.X.obj U}
    (hs : G.s.app U r = x) (ht : G.t.app U r = x) (h : G.c r r (ht.trans hs.symm) = r) :
    r = G.e.app U x := by
  let φ : (⟨x⟩ : Fiber.{w} G U) ⟶ ⟨x⟩ := ⟨r, hs, ht⟩
  have hφ : φ ≫ φ = φ ≫ 𝟙 _ := (Fiber.hom_ext h).trans (Category.comp_id φ).symm
  exact congrArg Fiber.Hom.arr ((cancel_epi φ).1 hφ)

/-- **The inverse is an involution.** -/
@[simp]
lemma i_i (G : GroupoidObject.{w} C) {U : Cᵒᵖ} (f : G.R.obj U) :
    G.i.app U (G.i.app U f) = f := by
  let φ : (⟨G.s.app U f⟩ : Fiber.{w} G U) ⟶ ⟨G.t.app U f⟩ := ⟨f, rfl, rfl⟩
  have h := congrArg Fiber.Hom.arr (IsIso.inv_inv (f := φ))
  rwa [Fiber.inv_arr, Fiber.inv_arr] at h

/-- The inverse of the composite of `f` and `g` is the composite of the inverses of `g` and `f`. -/
@[simp]
lemma i_app_c (G : GroupoidObject.{w} C) {U : Cᵒᵖ} (f g : G.R.obj U)
    (h : G.t.app U f = G.s.app U g) :
    G.i.app U (G.c f g h) = G.c (G.i.app U g) (G.i.app U f) (by simp [h]) := by
  let φ : (⟨G.s.app U f⟩ : Fiber.{w} G U) ⟶ ⟨G.s.app U g⟩ := ⟨f, rfl, h⟩
  let ψ : (⟨G.s.app U g⟩ : Fiber.{w} G U) ⟶ ⟨G.t.app U g⟩ := ⟨g, rfl, rfl⟩
  have h' := congrArg Fiber.Hom.arr (IsIso.inv_comp (f := φ) (h := ψ))
  rw [Fiber.inv_arr, Fiber.comp_arr, Fiber.comp_arr] at h'
  exact h'.trans (G.c_congr (Fiber.inv_arr ψ) (Fiber.inv_arr φ) _)

section Laws

variable (G)

/-- An arrow `f` followed by the composite of its inverse and `g` is `g`. -/
@[simp]
lemma c_i_c {U : Cᵒᵖ} (f g : G.R.obj U) (h : G.t.app U (G.i.app U f) = G.s.app U g)
    (h' : G.t.app U f = G.s.app U (G.c (G.i.app U f) g h)) :
    G.c f (G.c (G.i.app U f) g h) h' = g := by
  rw [← G.c_assoc _ _ _ (G.s_i f).symm h]
  exact (G.c_congr (G.c_i f) rfl _).trans (G.e_c' _ _ _)

/-- The inverse of an arrow `f` followed by the composite of `f` and `g` is `g`. -/
@[simp]
lemma i_c_c {U : Cᵒᵖ} (f g : G.R.obj U) (h : G.t.app U f = G.s.app U g)
    (h' : G.t.app U (G.i.app U f) = G.s.app U (G.c f g h)) :
    G.c (G.i.app U f) (G.c f g h) h' = g := by
  rw [← G.c_assoc _ _ _ (G.t_i f) h]
  exact (G.c_congr (G.i_c f) rfl _).trans (G.e_c' _ _ _)

/-- The composite of `f` and the inverse of `g`, followed by `g`, is `f`. -/
@[simp]
lemma c_i_c_right {U : Cᵒᵖ} (f g : G.R.obj U) (h : G.t.app U f = G.s.app U (G.i.app U g))
    (h' : G.t.app U (G.c f (G.i.app U g) h) = G.s.app U g) :
    G.c (G.c f (G.i.app U g) h) g h' = f := by
  rw [G.c_assoc _ _ _ h (G.t_i g)]
  exact (G.c_congr rfl (G.i_c g) _).trans (G.c_e' _ _ _)

/-- The composite of `f` and `g`, followed by the inverse of `g`, is `f`. -/
@[simp]
lemma c_c_i_right {U : Cᵒᵖ} (f g : G.R.obj U) (h : G.t.app U f = G.s.app U g)
    (h' : G.t.app U (G.c f g h) = G.s.app U (G.i.app U g)) :
    G.c (G.c f g h) (G.i.app U g) h' = f := by
  rw [G.c_assoc _ _ _ h (G.s_i g).symm]
  exact (G.c_congr rfl (G.c_i g) _).trans (G.c_e' _ _ _)

/-- The source of the identity of an object is the object. -/
@[reassoc (attr := simp)]
lemma e_comp_s : G.e ≫ G.s = 𝟙 G.X := by
  ext U x
  exact G.s_e x

/-- The target of the identity of an object is the object. -/
@[reassoc (attr := simp)]
lemma e_comp_t : G.e ≫ G.t = 𝟙 G.X := by
  ext U x
  exact G.t_e x

/-- The source of the inverse of an arrow is its target. -/
@[reassoc (attr := simp)]
lemma i_comp_s : G.i ≫ G.s = G.t := by
  ext U a
  exact G.s_i _

/-- The target of the inverse of an arrow is its source. -/
@[reassoc (attr := simp)]
lemma i_comp_t : G.i ≫ G.t = G.s := by
  ext U a
  exact G.t_i _

/-- Taking inverses twice is the identity. -/
@[reassoc (attr := simp)]
lemma i_comp_i : G.i ≫ G.i = 𝟙 G.R := by
  ext U a
  exact G.i_i a

/-- Taking inverses is an automorphism of the presheaf of arrows. -/
instance isIso_i : IsIso G.i :=
  ⟨G.i, G.i_comp_i, G.i_comp_i⟩

end Laws

section Hom

variable (G) (G' : GroupoidObject.{w} C)

/-- A morphism of groupoid objects `(X, R) ⟶ (X', R')`: morphisms `X ⟶ X'` and `R ⟶ R'` compatible
with sources, targets and composition. -/
@[ext]
structure Hom where
  /-- The morphism on objects. -/
  homX : G.X ⟶ G'.X
  /-- The morphism on arrows. -/
  homR : G.R ⟶ G'.R
  /-- Compatibility with sources. -/
  s_homR ⦃U : Cᵒᵖ⦄ (r : G.R.obj U) : G'.s.app U (homR.app U r) = homX.app U (G.s.app U r)
  /-- Compatibility with targets. -/
  t_homR ⦃U : Cᵒᵖ⦄ (r : G.R.obj U) : G'.t.app U (homR.app U r) = homX.app U (G.t.app U r)
  /-- Compatibility with composition. -/
  homR_c ⦃U : Cᵒᵖ⦄ (r r' : G.R.obj U) (h : G.t.app U r = G.s.app U r') :
    homR.app U (G.c r r' h) =
      G'.c (homR.app U r) (homR.app U r') (by rw [t_homR, s_homR, h])

namespace Hom

variable {G G'} {G'' : GroupoidObject.{w} C} (F : Hom G G')

/-- A morphism of groupoid objects is compatible with identities. -/
@[simp]
lemma homR_e {U : Cᵒᵖ} (x : G.X.obj U) :
    F.homR.app U (G.e.app U x) = G'.e.app U (F.homX.app U x) :=
  G'.eq_e_of_c_self (by rw [F.s_homR, G.s_e]) (by rw [F.t_homR, G.t_e])
    (by rw [← F.homR_c _ _ (by rw [G.s_e, G.t_e]), G.e_c'])

/-- A morphism of groupoid objects is compatible with inverses. -/
@[simp]
lemma homR_i {U : Cᵒᵖ} (r : G.R.obj U) :
    F.homR.app U (G.i.app U r) = G'.i.app U (F.homR.app U r) := by
  let φ : (⟨G'.s.app U (F.homR.app U r)⟩ : Fiber.{w} G' U) ⟶ ⟨G'.t.app U (F.homR.app U r)⟩ :=
    ⟨F.homR.app U r, rfl, rfl⟩
  let ψ : (⟨G'.t.app U (F.homR.app U r)⟩ : Fiber.{w} G' U) ⟶ ⟨G'.s.app U (F.homR.app U r)⟩ :=
    ⟨F.homR.app U (G.i.app U r), by rw [F.s_homR, G.s_i, F.t_homR],
      by rw [F.t_homR, G.t_i, F.s_homR]⟩
  have h : φ ≫ ψ = 𝟙 _ := Fiber.hom_ext <| by
    rw [Fiber.comp_arr, Fiber.id_arr, ← F.homR_c _ _ (G.s_i r).symm, G.c_i, homR_e, F.s_homR]
  rw [← Fiber.inv_arr φ, IsIso.inv_eq_of_hom_inv_id h]

/-- A morphism of groupoid objects which is an isomorphism on arrows is an isomorphism on objects:
`X ⟶ X'` is a retract of `R ⟶ R'`, through the identities and the sources. -/
lemma isIso_homX_of_isIso_homR [IsIso F.homR] : IsIso F.homX :=
  MorphismProperty.of_retract (P := MorphismProperty.isomorphisms _)
    { i := Arrow.homMk' G.e G'.e (by ext U x; exact F.homR_e x)
      r := Arrow.homMk' G.s G'.s (by ext U r; exact (F.s_homR r).symm)
      retract := by
        ext U x
        · exact G.s_e x
        · exact G'.s_e x } ‹_›

/-- If the composites of `π : X' ⟶ B` with the source and the target of `G'` agree, then so do the
composites of `X ⟶ X' ⟶ B` with the source and the target of `G`: a groupoid object with a morphism
to one over `B` is over `B`. -/
lemma s_comp_homX_comp {B : Cᵒᵖ ⥤ Type w} (π : G'.X ⟶ B) (h : G'.s ≫ π = G'.t ≫ π) :
    G.s ≫ F.homX ≫ π = G.t ≫ F.homX ≫ π := by
  ext U r
  exact (congrArg (π.app U) (F.s_homR r).symm).trans
    (congr($(h).app U (F.homR.app U r)).trans (congrArg (π.app U) (F.t_homR r)))

variable (G) in
/-- The identity morphism of a groupoid object. -/
@[expose, simps]
def id : Hom G G where
  homX := 𝟙 _
  homR := 𝟙 _
  s_homR _ _ := rfl
  t_homR _ _ := rfl
  homR_c _ _ _ _ := rfl

/-- The composite of two morphisms of groupoid objects. -/
@[expose, simps]
def comp (F' : Hom G' G'') : Hom G G'' where
  homX := F.homX ≫ F'.homX
  homR := F.homR ≫ F'.homR
  s_homR _ r := (F'.s_homR _).trans (congrArg (F'.homX.app _) (F.s_homR r))
  t_homR _ r := (F'.t_homR _).trans (congrArg (F'.homX.app _) (F.t_homR r))
  homR_c _ r r' h := (congrArg (F'.homR.app _) (F.homR_c r r' h)).trans (F'.homR_c _ _ _)

end Hom

end Hom

end GroupoidObject

end TauCeti.CategoryTheory

namespace CategoryTheory.Sheaf.MulActionSheaf

open TauCeti.CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{w}}
  (X : MulActionSheaf G)

/-- The action groupoid of a sheaf of sets `X` with an action of a sheaf of groups `G`: the
presheaf of objects is `X`, the presheaf of arrows is `G × X`, an arrow `(g, x)` goes from `x` to
`g • x`, the composite of `(g, x)` followed by `(h, g • x)` is `(h * g, x)`, the identity of `x`
is `(1, x)` and the inverse of `(g, x)` is `(g⁻¹, g • x)` (Stacks, Lemma 39.16.1 (0234)).

It is an abbreviation because the sections of the presheaves of objects and of arrows are, by
definition, the sections of `X` and the pairs of sections of `G` and `X`; statements about the
action groupoid apply the action and the group operations to them. -/
@[stacks 0234]
abbrev actionGroupoid : GroupoidObject.{w} C where
  X := X.sheaf.obj
  R :=
    { obj U := G.obj.obj U × X.sheaf.obj.obj U
      map f := ↾fun a ↦ (G.obj.map f a.1, X.sheaf.obj.map f a.2)
      map_id U := by ext a <;> simp
      map_comp f g := by ext a <;> simp }
  s := { app U := ↾fun a ↦ a.2 }
  t :=
    { app U := ↾fun a : G.obj.obj U × X.sheaf.obj.obj U ↦ a.1 • a.2
      naturality _ _ f := by
        ext a
        exact (X.map_smul f a.1 a.2).symm }
  e :=
    { app U := ↾fun x : X.sheaf.obj.obj U ↦ ((1 : G.obj.obj U), x)
      naturality _ _ f := by
        ext x
        · exact (map_one (G.obj.map f).hom).symm
        · rfl }
  i :=
    { app U := ↾fun a : G.obj.obj U × X.sheaf.obj.obj U ↦ ((a.1⁻¹ : G.obj.obj U), a.1 • a.2)
      naturality _ _ f := by
        ext a
        · exact (map_inv (G.obj.map f).hom a.1).symm
        · exact (X.map_smul f a.1 a.2).symm }
  c U := fun (f g : G.obj.obj U × X.sheaf.obj.obj U) _ ↦ (g.1 * f.1, f.2)
  map_c _ _ φ := fun (f g : G.obj.obj _ × X.sheaf.obj.obj _) _ ↦
    Prod.ext (map_mul (G.obj.map φ).hom g.1 f.1) rfl
  s_e _ _ := rfl
  t_e U x := one_smul (G.obj.obj U) x
  s_c _ _ _ _ := rfl
  t_c U := fun (f g : G.obj.obj U × X.sheaf.obj.obj U) (h : f.1 • f.2 = g.2) ↦
    (mul_smul g.1 f.1 f.2).trans (congrArg (g.1 • ·) h)
  e_c U := fun (f : G.obj.obj U × X.sheaf.obj.obj U) ↦ Prod.ext (mul_one f.1) rfl
  c_e U := fun (f : G.obj.obj U × X.sheaf.obj.obj U) ↦ Prod.ext (one_mul f.1) rfl
  c_assoc U := fun (f g k : G.obj.obj U × X.sheaf.obj.obj U) _ _ ↦
    Prod.ext (mul_assoc k.1 g.1 f.1).symm rfl
  s_i _ _ := rfl
  t_i U := fun (f : G.obj.obj U × X.sheaf.obj.obj U) ↦ inv_smul_smul f.1 f.2
  c_i U := fun (f : G.obj.obj U × X.sheaf.obj.obj U) ↦ Prod.ext (inv_mul_cancel f.1) rfl
  i_c U := fun (f : G.obj.obj U × X.sheaf.obj.obj U) ↦ Prod.ext (mul_inv_cancel f.1) rfl

variable {X}

namespace actionGroupoid

/-- Restricting an arrow `(g, x)` of the action groupoid restricts both components. This lemma and
the following ones, for the structure maps, are not `simp` lemmas because `simp` already proves
them by unfolding the abbreviation `actionGroupoid`; use them with `rw`. -/
lemma R_map_apply {U V : Cᵒᵖ} (f : U ⟶ V) (a : G.obj.obj U × X.sheaf.obj.obj U) :
    X.actionGroupoid.R.map f a = (G.obj.map f a.1, X.sheaf.obj.map f a.2) :=
  (rfl)

/-- The source of an arrow `(g, x)` of the action groupoid is `x`. -/
lemma s_app_apply {U : Cᵒᵖ} (a : G.obj.obj U × X.sheaf.obj.obj U) :
    X.actionGroupoid.s.app U a = a.2 :=
  (rfl)

/-- The target of an arrow `(g, x)` of the action groupoid is `g • x`. -/
lemma t_app_apply {U : Cᵒᵖ} (a : G.obj.obj U × X.sheaf.obj.obj U) :
    X.actionGroupoid.t.app U a = a.1 • a.2 :=
  (rfl)

/-- The identity of `x` in the action groupoid is `(1, x)`. -/
lemma e_app_apply {U : Cᵒᵖ} (x : X.sheaf.obj.obj U) :
    X.actionGroupoid.e.app U x = ((1 : G.obj.obj U), x) :=
  (rfl)

/-- The inverse of an arrow `(g, x)` of the action groupoid is `(g⁻¹, g • x)`. -/
lemma i_app_apply {U : Cᵒᵖ} (a : G.obj.obj U × X.sheaf.obj.obj U) :
    X.actionGroupoid.i.app U a = ((a.1⁻¹ : G.obj.obj U), a.1 • a.2) :=
  (rfl)

/-- The composite of `a = (g, x)` followed by `b = (h, g • x)` in the action groupoid is
`(h * g, x)`. -/
lemma c_apply {U : Cᵒᵖ} (a b : G.obj.obj U × X.sheaf.obj.obj U)
    (h : X.actionGroupoid.t.app U a = X.actionGroupoid.s.app U b) :
    X.actionGroupoid.c a b h = (b.1 * a.1, a.2) :=
  (rfl)

variable (X) in
/-- The presheaf of arrows of the action groupoid is a sheaf: it is isomorphic to the product of
the underlying sheaf of sets of `G` and `X`. -/
lemma isSheaf_R : Presieve.IsSheaf J X.actionGroupoid.R := by
  -- The isomorphism is the identity on sections, since `A ⊗ B` is `A × B` for types `A` and `B`
  -- (`types_tensorObj_def`); it is natural since both restriction maps are componentwise.
  let i : ((sheafCompose J (forget GrpCat.{w})).obj G).obj ⊗ X.sheaf.obj ≅ X.actionGroupoid.R :=
    NatIso.ofComponents (fun U ↦ Equiv.toIso (Equiv.refl (G.obj.obj U × X.sheaf.obj.obj U)))
      (fun f ↦ by
        refine ConcreteCategory.hom_ext _ _ fun a ↦ ?_
        exact (tensor_apply _ _ a).trans (R_map_apply f a).symm)
  exact Presieve.isSheaf_iso J i ((isSheaf_iff_isSheaf_of_type _ _).1 (tensorProd_isSheaf J _ _))

/-- A morphism `x ⟶ y` of the groupoid of sections of the action groupoid over `U` is a section
`g` of the group over `U` with `g • x = y`. -/
def homEquiv {U : Cᵒᵖ} (x y : GroupoidObject.Fiber.{w'} X.actionGroupoid U) :
    (x ⟶ y) ≃ {g : G.obj.obj U // g • x.as = y.as} where
  toFun φ := ⟨_root_.Prod.fst (α := G.obj.obj U) (β := X.sheaf.obj.obj U) φ.arr, by
    obtain ⟨⟨g, z⟩, hs, ht⟩ := φ
    exact hs ▸ ht⟩
  invFun g := ⟨(g.val, x.as), rfl, g.property⟩
  left_inv φ := by
    obtain ⟨⟨g, z⟩, hs, ht⟩ := φ
    obtain rfl : z = x.as := hs
    rfl
  right_inv _ := rfl

/-- The element of the group given by a morphism is the first component of the underlying
arrow. -/
lemma homEquiv_apply_coe {U : Cᵒᵖ} {x y : GroupoidObject.Fiber.{w'} X.actionGroupoid U}
    (φ : x ⟶ y) : (homEquiv x y φ : G.obj.obj U) = φ.arr.1 :=
  (rfl)

/-- The morphism given by a section `g` of the group with `g • x = y` has underlying arrow
`(g, x)`. -/
@[simp]
lemma homEquiv_symm_apply_arr {U : Cᵒᵖ} {x y : GroupoidObject.Fiber.{w'} X.actionGroupoid U}
    (g : {g : G.obj.obj U // g • x.as = y.as}) : ((homEquiv x y).symm g).arr = (g.val, x.as) :=
  (rfl)

/-- The identity of `x` corresponds to the unit of the group. -/
@[simp]
lemma homEquiv_id {U : Cᵒᵖ} (x : GroupoidObject.Fiber.{w'} X.actionGroupoid U) :
    (homEquiv x x (𝟙 x) : G.obj.obj U) = 1 := by
  rw [homEquiv_apply_coe, GroupoidObject.Fiber.id_arr, e_app_apply]

/-- Composition corresponds to multiplication in the group, in the opposite order. -/
@[simp]
lemma homEquiv_comp {U : Cᵒᵖ} {x y z : GroupoidObject.Fiber.{w'} X.actionGroupoid U}
    (φ : x ⟶ y) (ψ : y ⟶ z) :
    (homEquiv x z (φ ≫ ψ) : G.obj.obj U) = homEquiv y z ψ * homEquiv x y φ := by
  rw [homEquiv_apply_coe, GroupoidObject.Fiber.comp_arr, c_apply, homEquiv_apply_coe,
    homEquiv_apply_coe]

/-- Inverses correspond to inverses in the group. -/
@[simp]
lemma homEquiv_inv {U : Cᵒᵖ} {x y : GroupoidObject.Fiber.{w'} X.actionGroupoid U}
    (φ : x ⟶ y) : (homEquiv y x (inv φ) : G.obj.obj U) = (homEquiv x y φ : G.obj.obj U)⁻¹ := by
  rw [homEquiv_apply_coe, GroupoidObject.Fiber.inv_arr, i_app_apply, homEquiv_apply_coe]

section Hom

variable {H G : Sheaf J GrpCat.{w}} {X : MulActionSheaf H} {Y : MulActionSheaf G}

/-- The morphism from the action groupoid of `H` on `X` to that of `G` on `Y` induced by a morphism
`τ : H ⟶ G` of sheaves of groups and a morphism `f : X ⟶ Y` with `f (h • x) = τ h • f x`: it is `f`
on objects and `(h, x) ↦ (τ h, f x)` on arrows. -/
def hom (τ : H ⟶ G) (f : X.sheaf ⟶ Y.sheaf)
    (hf : ∀ (U : Cᵒᵖ) (h : H.obj.obj U) (x : X.sheaf.obj.obj U),
      f.hom.app U (h • x) = τ.hom.app U h • f.hom.app U x) :
    GroupoidObject.Hom X.actionGroupoid Y.actionGroupoid where
  homX := f.hom
  homR :=
    { app U := ↾fun a : H.obj.obj U × X.sheaf.obj.obj U ↦
        ((τ.hom.app U a.1 : G.obj.obj U), f.hom.app U a.2)
      naturality _ _ φ := by
        ext a
        · exact NatTrans.naturality_apply τ.hom φ a.1
        · exact NatTrans.naturality_apply f.hom φ a.2 }
  s_homR _ _ := rfl
  t_homR U a := (hf U a.1 a.2).symm
  homR_c U r r' _ := Prod.ext (map_mul (τ.hom.app U).hom r'.1 r.1) rfl

section

variable (τ : H ⟶ G) (f : X.sheaf ⟶ Y.sheaf)
  (hf : ∀ (U : Cᵒᵖ) (h : H.obj.obj U) (x : X.sheaf.obj.obj U),
    f.hom.app U (h • x) = τ.hom.app U h • f.hom.app U x)

/-- The morphism of action groupoids induced by `(τ, f)` is `f` on objects. -/
@[simp]
lemma hom_homX : (hom τ f hf).homX = f.hom :=
  (rfl)

/-- The morphism of action groupoids induced by `(τ, f)` sends `(h, x)` to `(τ h, f x)`. -/
@[simp]
lemma hom_homR_app_apply {U : Cᵒᵖ} (a : H.obj.obj U × X.sheaf.obj.obj U) :
    (hom τ f hf).homR.app U a = (τ.hom.app U a.1, f.hom.app U a.2) :=
  (rfl)

end

end Hom

end actionGroupoid

/-- A morphism `φ : H ⟶ G` of sheaves of groups induces a morphism from the action groupoid of `H`
on the point to the action groupoid of `G` on the point, given by `φ` on arrows. -/
def pointHom {H G : Sheaf J GrpCat.{w}} (φ : H ⟶ G) :
    GroupoidObject.Hom (point H).actionGroupoid (point G).actionGroupoid :=
  actionGroupoid.hom φ (𝟙 (Sheaf.terminal J Limits.Types.isTerminalPUnit)) fun _ _ _ ↦ rfl

/-- The morphism `pointHom φ` is the morphism of action groupoids induced by `φ` and the identity of
the point. -/
lemma pointHom_def {H G : Sheaf J GrpCat.{w}} (φ : H ⟶ G) :
    pointHom φ = actionGroupoid.hom (X := point H) (Y := point G) φ
      (𝟙 (Sheaf.terminal J Limits.Types.isTerminalPUnit)) fun _ _ _ ↦ rfl :=
  (rfl)

/-- The morphism induced by `φ` is the identity on objects. -/
@[simp]
lemma pointHom_homX {H G : Sheaf J GrpCat.{w}} (φ : H ⟶ G) : (pointHom φ).homX = 𝟙 _ :=
  (rfl)

/-- The morphism induced by `φ` applies `φ` to the group component of an arrow. -/
@[simp]
lemma pointHom_homR_app {H G : Sheaf J GrpCat.{w}} (φ : H ⟶ G) (U : Cᵒᵖ) :
    (pointHom φ).homR.app U = ↾fun a ↦ (φ.hom.app U a.1, a.2) :=
  (rfl)

/-- The identity of a sheaf of groups induces the identity of its action groupoid on the point. -/
lemma pointHom_id (G : Sheaf J GrpCat.{w}) :
    pointHom (𝟙 G) = GroupoidObject.Hom.id (point G).actionGroupoid :=
  GroupoidObject.Hom.ext (by simp)
    (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by simp))

/-- The morphism of action groupoids on the point induced by a composite is the composite of the
induced morphisms. -/
lemma pointHom_comp {H G K : Sheaf J GrpCat.{w}} (φ : H ⟶ G) (ψ : G ⟶ K) :
    pointHom (φ ≫ ψ) = (pointHom φ).comp (pointHom ψ) :=
  -- Both point sheaves are the terminal sheaf, so the identities on objects compose.
  GroupoidObject.Hom.ext
    (by
      simp only [pointHom_homX, GroupoidObject.Hom.comp_homX]
      exact (Category.comp_id _).symm)
    (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by simp))

end CategoryTheory.Sheaf.MulActionSheaf
