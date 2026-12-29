/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Linear.Functor
public import TauCeti.CategoryTheory.Linear.Free
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The free linear bicategory on a bicategory

For a commutative ring `R` and a bicategory `B`, the *linearization* `Linearization R B` has the
objects and the `1`-morphisms of `B`, and its `2`-morphisms `f ⟶ g` are the formal `R`-linear
combinations of the `2`-morphisms `f ⟶ g` of `B`: its hom-categories are Mathlib's
`CategoryTheory.Free R (a ⟶ b)`. Whiskering is extended linearly, so `Linearization R B` is locally
`R`-linear, and it is strict when `B` is.

The `2`-morphisms of `B` form a basis of the `2`-morphisms of `Linearization R B`
(`Linearization.basis`). Consequently a pseudofunctor from `B` to a locally `R`-linear bicategory
`C` extends uniquely to a locally `R`-linear pseudofunctor on `Linearization R B`. This is the
bicategorical counterpart of `CategoryTheory.Free.lift`.

## Main definitions

* `TauCeti.Bicategory.Linearization R B`: the linearization, with its locally linear bicategory
  structure.
* `TauCeti.Bicategory.Linearization.embedding`: the strict pseudofunctor from `B`.
* `TauCeti.Bicategory.Linearization.basis`: the basis of each module of `2`-morphisms.
* `TauCeti.Bicategory.Linearization.lift`, `TauCeti.Bicategory.Linearization.strictLift`: the
  linear extension of a pseudofunctor, respectively of a strict pseudofunctor.
* `TauCeti.Bicategory.Linearization.liftEquiv`,
  `TauCeti.Bicategory.Linearization.strictLiftEquiv`: the universal property.
-/

public noncomputable section

universe w' w w₂ v v₂ u u₂

namespace TauCeti.Bicategory

open CategoryTheory Bicategory

/-- A copy of the objects of a bicategory `B`, carrying the bicategory whose `1`-morphisms are
those of `B` and whose `2`-morphisms are formal `R`-linear combinations of those of `B`. -/
structure Linearization (R : Type w') (B : Type u) where
  /-- The underlying object of `B`. -/
  as : B

namespace Linearization

variable (R : Type w') [CommRing R] {B : Type u} [Bicategory.{w, v} B]

/-! ### Whiskering of formal linear combinations

The laws are proved on the categories `Free R (a ⟶ b)`, for the objects of `B` itself, where each
of them is the naturality of a family of morphisms, which can be checked on the `2`-morphisms of
`B`. -/

section Whiskering

/-- Precomposition with a `1`-morphism of `B`, extended linearly. -/
private def pre {a b : B} (c : B) (f : a ⟶ b) : Free R (b ⟶ c) ⥤ Free R (a ⟶ c) :=
  Free.liftOfUniverse R (precomp c f ⋙ Free.embedding R (a ⟶ c))
  deriving Functor.Additive, Functor.Linear R

/-- Postcomposition with a `1`-morphism of `B`, extended linearly. -/
private def post (a : B) {b c : B} (h : b ⟶ c) : Free R (a ⟶ b) ⥤ Free R (a ⟶ c) :=
  Free.liftOfUniverse R (postcomp a h ⋙ Free.embedding R (a ⟶ c))
  deriving Functor.Additive, Functor.Linear R

private abbrev emb (a b : B) : (a ⟶ b) ⥤ Free R (a ⟶ b) :=
  Free.embedding R (a ⟶ b)

variable {a b c d : B}

private theorem pre_emb (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    (pre R c f).map ((emb R b c).map η) = (emb R a c).map (f ◁ η) :=
  Free.liftOfUniverse_map_embedding_map ..

private theorem post_emb {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    (post R a h).map ((emb R a b).map η) = (emb R a c).map (η ▷ h) :=
  Free.liftOfUniverse_map_embedding_map ..

-- In the next five conjugation proofs, the closing rfl unfolds mapIso.hom/mapIso.inv
-- (and Iso.symm for post_comp), together with the identity or composite functor's map.
-- Thus the conjugating maps are exactly the embedded unitors or associators displayed above.
private theorem pre_id {f g : a ⟶ b} (η : (emb R a b).obj f ⟶ (emb R a b).obj g) :
    (pre R b (𝟙 a)).map η = (emb R a b).map (λ_ f).hom ≫ η ≫ (emb R a b).map (λ_ g).inv := by
  refine Free.map_eq_conj_of_embedding R (F := pre R b (𝟙 a)) (G := 𝟭 (Free R (a ⟶ b)))
    (fun f ↦ (emb R a b).mapIso (λ_ f)) (fun η ↦ ?_) η
  rw [pre_emb, id_whiskerLeft, Functor.map_comp, Functor.map_comp]
  rfl

private theorem post_id {f g : a ⟶ b} (η : (emb R a b).obj f ⟶ (emb R a b).obj g) :
    (post R a (𝟙 b)).map η = (emb R a b).map (ρ_ f).hom ≫ η ≫ (emb R a b).map (ρ_ g).inv := by
  refine Free.map_eq_conj_of_embedding R (F := post R a (𝟙 b)) (G := 𝟭 (Free R (a ⟶ b)))
    (fun f ↦ (emb R a b).mapIso (ρ_ f)) (fun η ↦ ?_) η
  rw [post_emb, whiskerRight_id, Functor.map_comp, Functor.map_comp]
  rfl

private theorem pre_comp (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d}
    (η : (emb R c d).obj h ⟶ (emb R c d).obj h') :
    (pre R d (f ≫ g)).map η = (emb R a d).map (α_ f g h).hom ≫
      (pre R d f).map ((pre R d g).map η) ≫ (emb R a d).map (α_ f g h').inv := by
  refine Free.map_eq_conj_of_embedding R (F := pre R d (f ≫ g)) (G := pre R d g ⋙ pre R d f)
    (fun h ↦ (emb R a d).mapIso (α_ f g h)) (fun η ↦ ?_) η
  rw [pre_emb, comp_whiskerLeft, Functor.map_comp, Functor.map_comp, ← pre_emb, ← pre_emb]
  rfl

private theorem post_comp {f f' : a ⟶ b} (g : b ⟶ c) (h : c ⟶ d)
    (η : (emb R a b).obj f ⟶ (emb R a b).obj f') :
    (post R a (g ≫ h)).map η = (emb R a d).map (α_ f g h).inv ≫
      (post R a h).map ((post R a g).map η) ≫ (emb R a d).map (α_ f' g h).hom := by
  refine Free.map_eq_conj_of_embedding R (F := post R a (g ≫ h)) (G := post R a g ⋙ post R a h)
    (fun f ↦ (emb R a d).mapIso (α_ f g h).symm) (fun η ↦ ?_) η
  rw [post_emb, whiskerRight_comp, Functor.map_comp, Functor.map_comp, ← post_emb, ← post_emb]
  rfl

private theorem post_pre (f : a ⟶ b) {g g' : b ⟶ c}
    (η : (emb R b c).obj g ⟶ (emb R b c).obj g') (h : c ⟶ d) :
    (post R a h).map ((pre R c f).map η) = (emb R a d).map (α_ f g h).hom ≫
      (pre R d f).map ((post R b h).map η) ≫ (emb R a d).map (α_ f g' h).inv := by
  refine Free.map_eq_conj_of_embedding R (F := pre R c f ⋙ post R a h)
    (G := post R b h ⋙ pre R d f) (fun g ↦ (emb R a d).mapIso (α_ f g h)) (fun η ↦ ?_) η
  refine (congrArg (post R a h).map (pre_emb R f η)).trans ((post_emb R (f ◁ η) h).trans ?_)
  rw [whisker_assoc, Functor.map_comp, Functor.map_comp, ← pre_emb, ← post_emb]
  rfl

private theorem pre_post_exchange {f g : a ⟶ b} {h i : b ⟶ c}
    (η : (emb R a b).obj f ⟶ (emb R a b).obj g) (θ : (emb R b c).obj h ⟶ (emb R b c).obj i) :
    (pre R c f).map θ ≫ (post R a i).map η = (post R a h).map η ≫ (pre R c g).map θ := by
  refine (Free.naturality_of_embedding R (F := post R a h) (G := post R a i)
    (fun f ↦ (pre R c f).map θ) (fun {f g} η ↦ ?_) η).symm
  refine (Free.naturality_of_embedding R (F := pre R c f) (G := pre R c g)
    (fun h ↦ (post R a h).map ((emb R a b).map η)) (fun θ ↦ ?_) θ).symm
  have h := congrArg (emb R a c).map (whisker_exchange η θ)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact (congrArg₂ (· ≫ ·) (pre_emb R f θ) (post_emb R η _)).trans
    (h.trans (congrArg₂ (· ≫ ·) (post_emb R η _) (pre_emb R g θ)).symm)

private theorem pre_post_pentagon {e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    (post R a i).map ((emb R a d).map (α_ f g h).hom) ≫ (emb R a e).map (α_ f (g ≫ h) i).hom ≫
        (pre R e f).map ((emb R b e).map (α_ g h i).hom) =
      (emb R a e).map (α_ (f ≫ g) h i).hom ≫ (emb R a e).map (α_ f g (h ≫ i)).hom := by
  have H := congrArg (emb R a e).map (pentagon f g h i)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at H
  exact (congrArg₂ (fun x y ↦ x ≫ (emb R a e).map (α_ f (g ≫ h) i).hom ≫ y)
    (post_emb R _ i) (pre_emb R f _)).trans H

private theorem pre_post_triangle (f : a ⟶ b) (g : b ⟶ c) :
    (emb R a c).map (α_ f (𝟙 b) g).hom ≫ (pre R c f).map ((emb R b c).map (λ_ g).hom) =
      (post R a g).map ((emb R a b).map (ρ_ f).hom) := by
  have H := congrArg (emb R a c).map (triangle f g)
  rw [Functor.map_comp] at H
  exact (congrArg ((emb R a c).map (α_ f (𝟙 b) g).hom ≫ ·) (pre_emb R f _)).trans
    (H.trans (post_emb R _ g).symm)

end Whiskering

/-! ### The bicategory -/

instance : CategoryStruct.{v} (Linearization R B) where
  Hom x y := Free R (x.as ⟶ y.as)
  id x := Free.of R (𝟙 x.as)
  comp {x y z} f g := Free.of R (CategoryStruct.comp (X := x.as) (Y := y.as) (Z := z.as) f g)

instance homCategory (x y : Linearization R B) : Category.{max w w'} (x ⟶ y) :=
  inferInstanceAs (Category (Free R (x.as ⟶ y.as)))

instance (x y : Linearization R B) : Preadditive (x ⟶ y) :=
  inferInstanceAs (Preadditive (Free R (x.as ⟶ y.as)))

instance (x y : Linearization R B) : Linear R (x ⟶ y) :=
  inferInstanceAs (Linear R (Free R (x.as ⟶ y.as)))

/-- The bicategory structure: composition of `1`-morphisms and the coherence isomorphisms are those
of `B`, and whiskering is that of `B`, extended linearly. -/
-- Whiskering is definitionally pre/post on Free hom-categories. Their bodies are repeated
-- here to expose the data for reduction outside this module, while pre/post remain private.
-- The by exact proofs let elaboration unfold these wrappers when matching the laws.
instance bicategory : Bicategory.{max w w', v} (Linearization R B) where
  homCategory := homCategory R
  whiskerLeft {x y z} f _ _ η :=
    (Free.liftOfUniverse R
      (precomp (a := x.as) (b := y.as) z.as f ⋙ Free.embedding R (x.as ⟶ z.as))).map η
  whiskerRight {x y z} _ _ η h :=
    (Free.liftOfUniverse R
      (postcomp x.as (b := y.as) (c := z.as) h ⋙ Free.embedding R (x.as ⟶ z.as))).map η
  associator {x y z t} f g h :=
    (Free.embedding R (x.as ⟶ t.as)).mapIso (associator (b := y.as) (c := z.as) f g h)
  leftUnitor {x y} f := (Free.embedding R (x.as ⟶ y.as)).mapIso (leftUnitor (a := x.as) f)
  rightUnitor {x y} f := (Free.embedding R (x.as ⟶ y.as)).mapIso (rightUnitor (a := x.as) f)
  whiskerLeft_id {_ y z} f g := by exact (pre R (b := y.as) z.as f).map_id g
  whiskerLeft_comp {_ y z} f _ _ _ η θ := by exact (pre R (b := y.as) z.as f).map_comp η θ
  id_whiskerRight {x y z} f g := by exact (post R x.as (b := y.as) (c := z.as) g).map_id f
  comp_whiskerRight {x y z} _ _ _ η θ i := by
    exact (post R x.as (b := y.as) (c := z.as) i).map_comp η θ
  id_whiskerLeft {x y} _ _ η := by exact pre_id R (a := x.as) (b := y.as) η
  comp_whiskerLeft {x y z t} f g _ _ η := by
    exact pre_comp R (a := x.as) (b := y.as) (c := z.as) (d := t.as) f g η
  whiskerRight_id {x y} _ _ η := by exact post_id R (a := x.as) (b := y.as) η
  whiskerRight_comp {x y z t} _ _ η g h := by
    exact post_comp R (a := x.as) (b := y.as) (c := z.as) (d := t.as) g h η
  whisker_assoc {x y z t} f _ _ η h := by
    exact post_pre R (a := x.as) (b := y.as) (c := z.as) (d := t.as) f η h
  whisker_exchange {x y z} _ _ _ _ η θ := by
    exact pre_post_exchange R (a := x.as) (b := y.as) (c := z.as) η θ
  pentagon {x y z t s} f g h i := by
    exact pre_post_pentagon R (a := x.as) (b := y.as) (c := z.as) (d := t.as) (e := s.as) f g h i
  triangle {x y z} f g := by
    exact pre_post_triangle R (a := x.as) (b := y.as) (c := z.as) f g

/-- The strict pseudofunctor from `B` to its linearization, which is the identity on objects and
`1`-morphisms and sends a `2`-morphism to the corresponding basis element. -/
-- The object and arrow maps must compute in the types of `2`-morphisms during simplification.
-- The pre/post identifications are the definitional ones documented at bicategory.
-- The coherence fields below also use that the linearization's unitors and associators
-- are definitionally Free.embedding.mapIso of those of B, and mapId/mapComp are Iso.refl.
@[expose, implicit_reducible]
def embedding : StrictPseudofunctor B (Linearization R B) where
  obj a := ⟨a⟩
  map {a b} f := Free.of R (C := a ⟶ b) f
  map₂ {a b _ _} η := (Free.embedding R (a ⟶ b)).map η
  map₂_id {a b} f := (Free.embedding R (a ⟶ b)).map_id f
  map₂_comp {a b} _ _ _ η θ := (Free.embedding R (a ⟶ b)).map_comp η θ
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left f _ _ η := by
    dsimp only [Iso.refl_hom, Iso.refl_inv]
    -- erw unfolds homCategory: these identities and composites are in Free R (a ⟶ c),
    -- while the goal presents them through the Linearization hom-category instance.
    erw [Category.id_comp, Category.comp_id]
    exact (pre_emb R f η).symm
  map₂_whisker_right η h := by
    dsimp only [Iso.refl_hom, Iso.refl_inv]
    -- As above, erw identifies the Free and Linearization hom-category instances.
    erw [Category.id_comp, Category.comp_id]
    exact (post_emb R η h).symm
  map₂_left_unitor {a b} f := by
    let f' : (⟨a⟩ : Linearization R B) ⟶ ⟨b⟩ := f
    change (λ_ f').hom = 𝟙 _ ≫ 𝟙 _ ▷ f' ≫ (λ_ f').hom
    simp
  map₂_right_unitor {a b} f := by
    let f' : (⟨a⟩ : Linearization R B) ⟶ ⟨b⟩ := f
    change (ρ_ f').hom = 𝟙 _ ≫ f' ◁ 𝟙 _ ≫ (ρ_ f').hom
    simp
  map₂_associator {a b c d} f g h := by
    let f' : (⟨a⟩ : Linearization R B) ⟶ ⟨b⟩ := f
    let g' : (⟨b⟩ : Linearization R B) ⟶ ⟨c⟩ := g
    let h' : (⟨c⟩ : Linearization R B) ⟶ ⟨d⟩ := h
    change (α_ f' g' h').hom =
      𝟙 _ ≫ 𝟙 _ ▷ h' ≫ (α_ f' g' h').hom ≫ f' ◁ 𝟙 _ ≫ 𝟙 _
    simp

@[simp]
theorem embedding_mapId (a : B) : (embedding R).mapId a = Iso.refl _ := rfl

@[simp]
theorem embedding_mapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (embedding R).mapComp f g = Iso.refl _ := rfl

variable {R}

theorem embedding_obj (a : B) : (embedding R).obj a = ⟨a⟩ := rfl

/-- To prove a property of the `2`-morphisms of the linearization, it suffices to prove it for zero
and for the `2`-morphisms of `B`, and to prove that it is preserved by sums and scalar multiples. -/
@[elab_as_elim]
theorem hom₂_induction_on {a b : B} {f g : a ⟶ b}
    {P : ((embedding R).map f ⟶ (embedding R).map g) → Prop}
    (η : (embedding R).map f ⟶ (embedding R).map g) (zero : P 0)
    (embedding_map₂ : ∀ η : f ⟶ g, P ((embedding R).map₂ η))
    (add : ∀ η θ, P η → P θ → P (η + θ)) (smul : ∀ (r : R) η, P η → P (r • η)) : P η :=
  Free.hom_induction_on R (C := a ⟶ b) (X := f) (Y := g) η zero embedding_map₂ add smul

variable (R) in
/-- The `2`-morphisms `f ⟶ g` of `B` form a basis of the module of `2`-morphisms between `f` and
`g` in the linearization. -/
def basis {a b : B} (f g : a ⟶ b) :
    Module.Basis (f ⟶ g) R ((embedding R).map f ⟶ (embedding R).map g) :=
  -- The Free hom module, including addition and scalar multiplication, is definitionally
  -- Finsupp; embedding.map₂ sends η to Finsupp.single η 1.
  Finsupp.basisSingleOne

@[simp]
theorem basis_apply {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    basis R f g η = (embedding R).map₂ η := (rfl)

-- These instances use the same definitional pre/post identifications as bicategory.
instance locallyPreadditive : LocallyPreadditive (Linearization R B) where
  whiskerLeft_zero {x y z} f _ _ :=
    let f' : x.as ⟶ y.as := f
    (pre R z.as f').map_zero _ _
  zero_whiskerRight {x y z} _ _ h :=
    let h' : y.as ⟶ z.as := h
    (post R x.as h').map_zero _ _
  whiskerLeft_add {x y z} f _ _ _ _ :=
    let f' : x.as ⟶ y.as := f
    (pre R z.as f').map_add
  add_whiskerRight {x y z} _ _ _ _ h :=
    let h' : y.as ⟶ z.as := h
    (post R x.as h').map_add

instance locallyLinear : LocallyLinear R (Linearization R B) where
  whiskerLeft_smul {x y z} f _ _ r η :=
    let f' : x.as ⟶ y.as := f
    (pre R z.as f').map_smul r η
  smul_whiskerRight {x y z} _ _ r η h :=
    let h' : y.as ⟶ z.as := h
    (post R x.as h').map_smul r η

/-- The linearization of a strict bicategory is strict. -/
instance strict [Bicategory.Strict B] : Bicategory.Strict (Linearization R B) where
  id_comp {x y} f := Strict.id_comp (a := x.as) (b := y.as) f
  comp_id {x y} f := Strict.comp_id (a := x.as) (b := y.as) f
  assoc {x y z t} f g h := Strict.assoc (a := x.as) (b := y.as) (c := z.as) (d := t.as) f g h
  leftUnitor_eqToIso {x y} f :=
    (congrArg (Free.embedding R (x.as ⟶ y.as)).mapIso
      (Strict.leftUnitor_eqToIso (a := x.as) (b := y.as) f)).trans (eqToIso_map _ _)
  rightUnitor_eqToIso {x y} f :=
    (congrArg (Free.embedding R (x.as ⟶ y.as)).mapIso
      (Strict.rightUnitor_eqToIso (a := x.as) (b := y.as) f)).trans (eqToIso_map _ _)
  associator_eqToIso {x y z t} f g h :=
    (congrArg (Free.embedding R (x.as ⟶ t.as)).mapIso
      (Strict.associator_eqToIso (a := x.as) (b := y.as) (c := z.as) (d := t.as) f g h)).trans
      (eqToIso_map _ _)

/-! ### The universal property -/

section Lift

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear R (a ⟶ b)] [LocallyPreadditive C] [LocallyLinear R C]

private theorem linearLift_pre (F : B ⥤ᵖ C) {a b c : B} (f : a ⟶ b) {g h : b ⟶ c}
    (η : (emb R b c).obj g ⟶ (emb R b c).obj h) :
    (Free.liftOfUniverse R (F.mapFunctor a c)).map ((pre R c f).map η) =
      (F.mapComp f g).hom ≫ F.map f ◁ (Free.liftOfUniverse R (F.mapFunctor b c)).map η ≫
        (F.mapComp f h).inv := by
  refine Free.map_eq_conj_of_embedding R
    (F := pre R c f ⋙ Free.liftOfUniverse R (F.mapFunctor a c))
    (G := Free.liftOfUniverse R (F.mapFunctor b c) ⋙ precomp _ (F.map f))
    (fun g ↦ F.mapComp f g) (fun η ↦ ?_) η
  refine (congrArg (Free.liftOfUniverse R (F.mapFunctor a c)).map (pre_emb R f η)).trans ?_
  refine (Free.liftOfUniverse_map_embedding_map R (F.mapFunctor a c) (f ◁ η)).trans ?_
  refine (F.map₂_whisker_left f η).trans ?_
  exact congrArg (fun θ ↦ (F.mapComp f _).hom ≫ F.map f ◁ θ ≫ (F.mapComp f _).inv)
    (Free.liftOfUniverse_map_embedding_map R (F.mapFunctor b c) η).symm

private theorem linearLift_post (F : B ⥤ᵖ C) {a b c : B} {f g : a ⟶ b}
    (η : (emb R a b).obj f ⟶ (emb R a b).obj g) (h : b ⟶ c) :
    (Free.liftOfUniverse R (F.mapFunctor a c)).map ((post R a h).map η) =
      (F.mapComp f h).hom ≫ (Free.liftOfUniverse R (F.mapFunctor a b)).map η ▷ F.map h ≫
        (F.mapComp g h).inv := by
  refine Free.map_eq_conj_of_embedding R
    (F := post R a h ⋙ Free.liftOfUniverse R (F.mapFunctor a c))
    (G := Free.liftOfUniverse R (F.mapFunctor a b) ⋙ postcomp _ (F.map h))
    (fun f ↦ F.mapComp f h) (fun η ↦ ?_) η
  refine (congrArg (Free.liftOfUniverse R (F.mapFunctor a c)).map (post_emb R η h)).trans ?_
  refine (Free.liftOfUniverse_map_embedding_map R (F.mapFunctor a c) (η ▷ h)).trans ?_
  refine (F.map₂_whisker_right η h).trans ?_
  exact congrArg (fun θ ↦ (F.mapComp _ h).hom ≫ θ ▷ F.map h ≫ (F.mapComp _ h).inv)
    (Free.liftOfUniverse_map_embedding_map R (F.mapFunctor a b) η).symm

variable (R) in
/-- The linear extension of a pseudofunctor from `B` to a locally `R`-linear bicategory. It has the
same values and comparison isomorphisms on objects and `1`-morphisms. -/
-- The object and arrow maps must compute in the types of `2`-morphisms during simplification.
-- The pre/post identifications are the definitional ones documented at bicategory.
@[expose, implicit_reducible]
def lift (F : B ⥤ᵖ C) : Linearization R B ⥤ᵖ C where
  obj x := F.obj x.as
  map {x y} f := F.map (X := x.as) (Y := y.as) f
  map₂ {x y _ _} η := (Free.liftOfUniverse R (F.mapFunctor x.as y.as)).map η
  map₂_id {x y} f := (Free.liftOfUniverse R (F.mapFunctor x.as y.as)).map_id f
  map₂_comp {x y _ _ _} η θ := (Free.liftOfUniverse R (F.mapFunctor x.as y.as)).map_comp η θ
  mapId x := F.mapId x.as
  mapComp {x y z} f g := F.mapComp (a := x.as) (b := y.as) (c := z.as) f g
  map₂_whisker_left {x y z} f _ _ η := by
    exact linearLift_pre F (a := x.as) (b := y.as) (c := z.as) f η
  map₂_whisker_right {x y z} _ _ η h := by
    exact linearLift_post F (a := x.as) (b := y.as) (c := z.as) η h
  map₂_associator {x y z t} f g h := by
    exact (Free.liftOfUniverse_map_embedding_map R (F.mapFunctor x.as t.as) _).trans
      (F.map₂_associator (a := x.as) (b := y.as) (c := z.as) (d := t.as) f g h)
  map₂_left_unitor {x y} f := by
    exact (Free.liftOfUniverse_map_embedding_map R (F.mapFunctor x.as y.as) _).trans
      (F.map₂_left_unitor (a := x.as) (b := y.as) f)
  map₂_right_unitor {x y} f := by
    exact (Free.liftOfUniverse_map_embedding_map R (F.mapFunctor x.as y.as) _).trans
      (F.map₂_right_unitor (a := x.as) (b := y.as) f)

@[simp]
theorem lift_mapId (F : B ⥤ᵖ C) (a : B) :
    (lift R F).mapId ((embedding R).obj a) = F.mapId a := rfl

@[simp]
theorem lift_mapComp (F : B ⥤ᵖ C) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (lift R F).mapComp ((embedding R).map f) ((embedding R).map g) = F.mapComp f g := rfl

@[simp]
theorem lift_obj (F : B ⥤ᵖ C) (a : B) : (lift R F).obj ((embedding R).obj a) = F.obj a := rfl

@[simp]
theorem lift_map_embedding_map (F : B ⥤ᵖ C) {a b : B} (f : a ⟶ b) :
    (lift R F).map ((embedding R).map f) = F.map f := rfl

/-- The linear extension of `F` takes the values of `F` on the `2`-morphisms of `B`. -/
@[simp]
theorem lift_map₂_embedding_map₂ (F : B ⥤ᵖ C) {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    (lift R F).map₂ ((embedding R).map₂ η) = F.map₂ η :=
  Free.liftOfUniverse_map_embedding_map R (F.mapFunctor a b) η

instance lift_locallyLinear (F : B ⥤ᵖ C) : (lift R F).toPrelaxFunctor.LocallyLinear R where
  map₂_add {x y _ _} _ _ := (Free.liftOfUniverse R (F.mapFunctor x.as y.as)).map_add
  map₂_smul {x y _ _} r η := (Free.liftOfUniverse R (F.mapFunctor x.as y.as)).map_smul r η

omit [LocallyPreadditive C] [LocallyLinear R C] in
/-- A locally linear prelax functor on the linearization is determined by its restriction to
`B`. -/
theorem prelaxFunctor_ext {F G : PrelaxFunctor (Linearization R B) C}
    [hF : F.LocallyLinear R] [hG : G.LocallyLinear R]
    (h : (embedding R).toPrelaxFunctor.comp F =
      (embedding R).toPrelaxFunctor.comp G) : F = G := by
  have ho (x : Linearization R B) : F.obj x = G.obj x :=
    congrArg (fun K : PrelaxFunctor B C ↦ K.obj x.as) h
  have hm {x y : Linearization R B} (f : x ⟶ y) : HEq (F.map f) (G.map f) :=
    congr_arg_heq (fun K : PrelaxFunctor B C ↦ K.map (X := x.as) (Y := y.as) f) h
  refine PrelaxFunctor.hext ho hm ?_
  intro x y f g η
  -- The embedding fixes objects and arrows definitionally; normalize its hom types below.
  induction η using hom₂_induction_on (a := x.as) (b := y.as) (f := f) (g := g) with
  | zero =>
    change HEq (F.map₂ (0 : f ⟶ g)) (G.map₂ (0 : f ⟶ g))
    simp only [PrelaxFunctor.LocallyAdditive.map₂_zero]
    have hx := ho x
    have hy := ho y
    have hf := hm f
    have hg := hm g
    grind
  | embedding_map₂ η =>
    exact congr_arg_heq (fun K : PrelaxFunctor B C ↦ K.map₂ η) h
  | add η θ hη hθ =>
    change HEq (F.map₂ η) (G.map₂ η) at hη
    change HEq (F.map₂ θ) (G.map₂ θ) at hθ
    change HEq (F.map₂ (η + θ)) (G.map₂ (η + θ))
    simp only [PrelaxFunctor.LocallyAdditive.map₂_add]
    grind
  | smul r η hη =>
    change HEq (F.map₂ η) (G.map₂ η) at hη
    change HEq (F.map₂ (r • η)) (G.map₂ (r • η))
    simp only [PrelaxFunctor.LocallyLinear.map₂_smul]
    grind

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear R (a ⟶ b)] [LocallyPreadditive C]
  [LocallyLinear R C] in
/-- Restricting a pseudofunctor along the embedding does not change its unit comparisons. -/
theorem embedding_comp_mapId (G : Linearization R B ⥤ᵖ C) (a : B) :
    ((embedding R).toPseudofunctor.comp G).mapId a = G.mapId ⟨a⟩ :=
  Iso.ext ((congrArg (· ≫ (G.mapId ⟨a⟩).hom) (G.map₂_id _)).trans (Category.id_comp _))

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear R (a ⟶ b)] [LocallyPreadditive C]
  [LocallyLinear R C] in
/-- Restricting a pseudofunctor along the embedding does not change its composition
comparisons. -/
theorem embedding_comp_mapComp (G : Linearization R B ⥤ᵖ C) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ((embedding R).toPseudofunctor.comp G).mapComp f g =
      G.mapComp ((embedding R).map f) ((embedding R).map g) :=
  Iso.ext ((congrArg (· ≫ (G.mapComp ((embedding R).map f) ((embedding R).map g)).hom)
    (G.map₂_id _)).trans (Category.id_comp _))

/-- The linear extension of `F` restricts to `F`. -/
@[simp]
theorem embedding_comp_lift (F : B ⥤ᵖ C) :
    (embedding R).toPseudofunctor.comp (lift R F) = F :=
  Pseudofunctor.hext (PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)
      fun η ↦ heq_of_eq (lift_map₂_embedding_map₂ F η))
    (fun a ↦ heq_of_eq (embedding_comp_mapId (lift R F) a))
    fun f g ↦ heq_of_eq (embedding_comp_mapComp (lift R F) f g)

/-- A locally linear pseudofunctor on the linearization is the linear extension of its
restriction to `B`. -/
@[simp]
theorem lift_embedding_comp (G : Linearization R B ⥤ᵖ C) [G.toPrelaxFunctor.LocallyLinear R] :
    lift R ((embedding R).toPseudofunctor.comp G) = G :=
  Pseudofunctor.hext (prelaxFunctor_ext (R := R) (congrArg Pseudofunctor.toPrelaxFunctor
      (embedding_comp_lift ((embedding R).toPseudofunctor.comp G))))
    (fun x ↦ heq_of_eq (embedding_comp_mapId G x.as))
    fun {x y z} f g ↦
      heq_of_eq (embedding_comp_mapComp G (a := x.as) (b := y.as) (c := z.as) f g)

variable (R B C) in
/-- **Universal property of the linearization.** Restriction to `B` is a bijection from locally
`R`-linear pseudofunctors on the linearization to pseudofunctors on `B`; its inverse is linear
extension. -/
def liftEquiv :
    (B ⥤ᵖ C) ≃ {G : Linearization R B ⥤ᵖ C // G.toPrelaxFunctor.LocallyLinear R} where
  toFun F := ⟨lift R F, inferInstance⟩
  invFun G := (embedding R).toPseudofunctor.comp G.val
  left_inv F := embedding_comp_lift F
  right_inv G := by
    have := G.property
    exact Subtype.ext (lift_embedding_comp G.val)

@[simp]
theorem liftEquiv_apply_val (F : B ⥤ᵖ C) : (liftEquiv R B C F).val = lift R F := (rfl)

@[simp]
theorem liftEquiv_symm_apply
    (G : {G : Linearization R B ⥤ᵖ C // G.toPrelaxFunctor.LocallyLinear R}) :
    (liftEquiv R B C).symm G = (embedding R).toPseudofunctor.comp G.val := (rfl)

variable (R) in
/-- The linear extension of a strict pseudofunctor from `B` to a locally `R`-linear bicategory. -/
-- The object and arrow maps must compute in the types of `2`-morphisms during simplification.
-- The pre/post identifications are the definitional ones documented at bicategory.
@[expose, implicit_reducible]
def strictLift (F : StrictPseudofunctor B C) : StrictPseudofunctor (Linearization R B) C where
  toPseudofunctor := lift R F.toPseudofunctor
  map_id x := F.map_id x.as
  mapId_eq_eqToIso x := F.mapId_eq_eqToIso x.as
  map_comp {x y z} f g := F.map_comp (a := x.as) (b := y.as) (c := z.as) f g
  mapComp_eq_eqToIso {x y z} f g := F.mapComp_eq_eqToIso (a := x.as) (b := y.as) (c := z.as) f g

@[simp]
theorem strictLift_toPseudofunctor (F : StrictPseudofunctor B C) :
    (strictLift R F).toPseudofunctor = lift R F.toPseudofunctor := rfl

instance strictLift_locallyLinear (F : StrictPseudofunctor B C) :
    (strictLift R F).toPrelaxFunctor.LocallyLinear R :=
  lift_locallyLinear F.toPseudofunctor

/-- The strict linear extension of `F` restricts to `F`. -/
@[simp]
theorem embedding_comp_strictLift (F : StrictPseudofunctor B C) :
    (embedding R).comp (strictLift R F) = F :=
  StrictPseudofunctor.ext (congrArg Pseudofunctor.toPrelaxFunctor
    (embedding_comp_lift F.toPseudofunctor))

/-- A locally linear strict pseudofunctor on the linearization is the linear extension of its
restriction to `B`. -/
@[simp]
theorem strictLift_embedding_comp (G : StrictPseudofunctor (Linearization R B) C)
    [G.toPrelaxFunctor.LocallyLinear R] : strictLift R ((embedding R).comp G) = G :=
  StrictPseudofunctor.ext (congrArg Pseudofunctor.toPrelaxFunctor
    (lift_embedding_comp G.toPseudofunctor))

variable (R B C) in
/-- **Universal property of the linearization, for strict pseudofunctors.** Restriction to `B` is a
bijection from locally `R`-linear strict pseudofunctors on the linearization to strict
pseudofunctors on `B`; its inverse is linear extension. -/
def strictLiftEquiv : StrictPseudofunctor B C ≃
    {G : StrictPseudofunctor (Linearization R B) C // G.toPrelaxFunctor.LocallyLinear R} where
  toFun F := ⟨strictLift R F, inferInstance⟩
  invFun G := (embedding R).comp G.val
  left_inv F := embedding_comp_strictLift F
  right_inv G := by
    have := G.property
    exact Subtype.ext (strictLift_embedding_comp G.val)

@[simp]
theorem strictLiftEquiv_apply_val (F : StrictPseudofunctor B C) :
    (strictLiftEquiv R B C F).val = strictLift R F := (rfl)

@[simp]
theorem strictLiftEquiv_symm_apply
    (G : {G : StrictPseudofunctor (Linearization R B) C // G.toPrelaxFunctor.LocallyLinear R}) :
    (strictLiftEquiv R B C).symm G = (embedding R).comp G.val := (rfl)

end Lift

end Linearization

end TauCeti.Bicategory
