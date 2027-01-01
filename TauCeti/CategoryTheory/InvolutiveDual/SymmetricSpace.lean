/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import TauCeti.CategoryTheory.InvolutiveDual

/-!
# Symmetric spaces in a category with duality

A *category with duality* is a category `C` with a contravariant functor `F : Cᵒᵖ ⥤ C` and a
natural transformation `η : 𝟭 C ⟶ F.rightOp ⋙ F` to the double dual. A *symmetric space* for
`(F, η)` is an object `X` with an isomorphism `φ : X ≅ F X`, the form, which is symmetric:
`F(φ) ∘ η_X = φ`. For finitely generated projective modules over a commutative ring `R`, with
`F = Hom_R(-, R)` and `η` the evaluation map, these are the modules with a nondegenerate
symmetric bilinear form, and the coefficient `-η` gives the skew-symmetric forms instead.
Symmetric spaces are the objects whose isometry classes generate the Grothendieck–Witt and Witt
groups of a category with duality.

A map `f : X ⟶ Y` of symmetric spaces preserves the forms when `φ_X = F(f) ∘ φ_Y ∘ f`. With these
maps symmetric spaces form a category (`TauCeti.SymmetricSpace.instCategory`), and its
isomorphisms are the isometries: by `TauCeti.SymmetricSpace.isoMk`, a form-preserving map whose
underlying morphism is invertible has a form-preserving inverse, so the forgetful functor reflects
isomorphisms. Isometry classes of symmetric spaces are the objects of
`CategoryTheory.Skeleton (SymmetricSpace F η)`, and `CategoryTheory.toSkeleton_eq_toSkeleton_iff`
says two spaces have the same class exactly when they are isometric.

When `C` is preadditive and `F` is additive, a symmetric space has a negative `-(X, φ) = (X, -φ)`,
and with binary biproducts two spaces have an orthogonal sum on `X ⊞ Y`, whose form is the
diagonal sum of the two forms. The orthogonal sum is functorial in form-preserving maps,
commutative and associative up to isometry, has the space on a zero object as a unit up to
isometry, and commutes with negation. For a strong duality, where `η` is an isomorphism
satisfying the triangle identity `CategoryTheory.Functor.IsInvolutiveDual`, every object `X` has a
hyperbolic space on `X ⊞ F X`, whose form pairs `X` with `F X` by evaluation and on which both
summands are totally isotropic.

## Main definitions

* `TauCeti.SymmetricSpace`: an object with a symmetric isomorphism to its dual.
* `TauCeti.SymmetricSpace.Hom`: form-preserving maps, the morphisms of the category
  `TauCeti.SymmetricSpace.instCategory`; `TauCeti.SymmetricSpace.isoMk` builds isometries.
* `TauCeti.SymmetricSpace.forget`: the underlying object, a faithful functor reflecting
  isomorphisms. By `TauCeti.SymmetricSpace.natIsoMk` two functors to symmetric spaces are isomorphic
  if their underlying functors are, by isometries.
* `TauCeti.SymmetricSpace.map`: the functor on symmetric spaces induced by a functor that commutes
  with the dualities.
* `TauCeti.SymmetricSpace.instNeg`: the negative of a symmetric space, an involution.
* `TauCeti.SymmetricSpace.orthogonalSum`: the orthogonal sum, with the form-preserving inclusions
  `TauCeti.SymmetricSpace.inl` and `TauCeti.SymmetricSpace.inr`, the functoriality
  `TauCeti.SymmetricSpace.orthogonalSumMap` and the isometries
  `TauCeti.SymmetricSpace.orthogonalSumComm`, `TauCeti.SymmetricSpace.orthogonalSumAssoc` and
  `TauCeti.SymmetricSpace.zeroOrthogonalSum`.
* `TauCeti.SymmetricSpace.hyperbolic`: the hyperbolic space of an object for a strong duality.

## References

* M. Schlichting, *Hermitian K-theory of exact categories*, J. K-Theory 5 (2010), 105–165,
  Definitions 2.1 and 2.4 and §2.2.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ C) (η : 𝟭 C ⟶ F.rightOp ⋙ F)

/-- A *symmetric space* for the duality `F` with double-dual map `η`: an object `X` with an
isomorphism `φ : X ≅ F X`, the form, which is symmetric, `F(φ) ∘ η_X = φ`. -/
structure SymmetricSpace where
  /-- The underlying object. -/
  carrier : C
  /-- The form, an isomorphism from the underlying object to its dual. -/
  form : carrier ≅ F.obj (op carrier)
  /-- The form is symmetric: `F(φ) ∘ η_X = φ`. -/
  app_comp_map_form : η.app carrier ≫ F.map form.hom.op = form.hom

namespace SymmetricSpace

attribute [reassoc (attr := simp)] app_comp_map_form

variable {F η}

/-- Two symmetric spaces on the same object are equal exactly when their forms are. -/
theorem mk_eq_mk_iff {X : C} {φ ψ : X ≅ F.obj (op X)} {hφ : η.app X ≫ F.map φ.hom.op = φ.hom}
    {hψ : η.app X ≫ F.map ψ.hom.op = ψ.hom} : mk X φ hφ = mk X ψ hψ ↔ φ.hom = ψ.hom := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases h
    rfl
  · obtain rfl := Iso.ext h
    rfl

/-- A *form-preserving map* `f : X ⟶ Y` of symmetric spaces: `φ_X = F(f) ∘ φ_Y ∘ f`. -/
@[ext]
structure Hom (V W : SymmetricSpace F η) where
  /-- The underlying morphism. -/
  hom : V.carrier ⟶ W.carrier
  /-- The map preserves the forms: `φ_X = F(f) ∘ φ_Y ∘ f`. -/
  hom_comp_form_comp_map : hom ≫ W.form.hom ≫ F.map hom.op = V.form.hom

attribute [reassoc (attr := simp)] Hom.hom_comp_form_comp_map

/-- Symmetric spaces with form-preserving maps. Its isomorphisms are the isometries. -/
instance instCategory : Category (SymmetricSpace F η) where
  Hom := Hom
  id V := ⟨𝟙 V.carrier, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp⟩

@[ext]
theorem hom_ext {V W : SymmetricSpace F η} {f g : V ⟶ W} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
theorem id_hom (V : SymmetricSpace F η) : Hom.hom (𝟙 V) = 𝟙 V.carrier :=
  (rfl)

@[simp, reassoc]
theorem comp_hom {U V W : SymmetricSpace F η} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  (rfl)

/-- Build a form-preserving map from a morphism of the underlying objects that preserves the
forms. -/
abbrev homMk {V W : SymmetricSpace F η} (f : V.carrier ⟶ W.carrier)
    (hf : f ≫ W.form.hom ≫ F.map f.op = V.form.hom) : V ⟶ W :=
  ⟨f, hf⟩

variable (F η) in
/-- The underlying object of a symmetric space. -/
@[expose, simps]
def forget : SymmetricSpace F η ⥤ C where
  obj V := V.carrier
  map f := f.hom

instance : (forget F η).Faithful where
  map_injective h := hom_ext h

/-- An isometry from an isomorphism of the underlying objects that preserves the forms. Its
inverse preserves the forms automatically. -/
@[expose, simps]
def isoMk {V W : SymmetricSpace F η} (e : V.carrier ≅ W.carrier)
    (he : e.hom ≫ W.form.hom ≫ F.map e.hom.op = V.form.hom) : V ≅ W where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, by
    rw [← he]
    simp [← Functor.map_comp, ← op_comp]⟩

/-- A form-preserving map whose underlying morphism is invertible is an isometry. -/
instance : (forget F η).ReflectsIsomorphisms where
  reflects f hf := by
    have : IsIso f.hom := hf
    exact (isoMk (asIso f.hom) f.hom_comp_form_comp_map).isIso_hom

/-- Two functors to symmetric spaces are isomorphic if the underlying functors are, by isomorphisms
that preserve the forms. -/
@[expose, simps!]
def natIsoMk {J : Type*} [Category* J] {H H' : J ⥤ SymmetricSpace F η}
    (e : H ⋙ forget F η ≅ H' ⋙ forget F η)
    (he : ∀ j, e.hom.app j ≫ (H'.obj j).form.hom ≫ F.map (e.hom.app j).op = (H.obj j).form.hom) :
    H ≅ H' :=
  NatIso.ofComponents (fun j ↦ isoMk (e.app j) (he j))
    -- The functor `forget` and the components of `isoMk` are evaluated by definition.
    fun f ↦ hom_ext (e.hom.naturality f)

/-! ### Duality-preserving functors -/

section Map

variable {D : Type*} [Category* D] {F' : Dᵒᵖ ⥤ D} {η' : 𝟭 D ⟶ F'.rightOp ⋙ F'}

/-- A functor `G` between categories with duality, with a comparison `κ : G F X ≅ F' G X` that is
compatible with the double-dual maps, sends a symmetric space `(X, φ)` to `(G X, κ_X ∘ G(φ))`. -/
@[expose, simps]
def map (G : C ⥤ D) (κ : F ⋙ G ≅ G.op ⋙ F')
    (hκ : ∀ X, G.map (η.app X) ≫ κ.hom.app (op (F.obj (op X))) =
      η'.app (G.obj X) ≫ F'.map (κ.hom.app (op X)).op) :
    SymmetricSpace F η ⥤ SymmetricSpace F' η' where
  obj V :=
    { carrier := G.obj V.carrier
      form := G.mapIso V.form ≪≫ κ.app (op V.carrier)
      app_comp_map_form := by
        have h : G.map (F.map V.form.hom.op) ≫ κ.hom.app (op V.carrier) =
            κ.hom.app (op (F.obj (op V.carrier))) ≫ F'.map (G.map V.form.hom).op := by
          simpa only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op] using
            κ.hom.naturality V.form.hom.op
        simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, op_comp]
        rw [F'.map_comp, ← reassoc_of% hκ, ← h, ← G.map_comp_assoc,
          V.app_comp_map_form] }
  map {V W} f := homMk (V := ⟨G.obj V.carrier, _, _⟩) (W := ⟨G.obj W.carrier, _, _⟩)
      (G.map f.hom) (by
    have h : G.map (F.map f.hom.op) ≫ κ.hom.app (op V.carrier) =
        κ.hom.app (op W.carrier) ≫ F'.map (G.map f.hom).op := by
      simpa only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op] using
        κ.hom.naturality f.hom.op
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
    rw [Category.assoc, ← h, ← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc,
      f.hom_comp_form_comp_map])
  map_id V := hom_ext (G.map_id V.carrier)
  map_comp f g := hom_ext (G.map_comp f.hom g.hom)

end Map

/-! ### Negation -/

section Neg

variable [Preadditive C] [F.Additive]

/-- The negative `(X, -φ)` of a symmetric space `(X, φ)`. -/
instance instNeg : Neg (SymmetricSpace F η) where
  neg V :=
    { carrier := V.carrier
      form :=
        { hom := -V.form.hom
          inv := -V.form.inv }
      app_comp_map_form := by simp [op_neg] }

@[simp]
theorem neg_carrier (V : SymmetricSpace F η) : (-V).carrier = V.carrier :=
  (rfl)

@[simp]
theorem neg_form_hom (V : SymmetricSpace F η) : (-V).form.hom = -V.form.hom :=
  (rfl)

@[simp]
theorem neg_form_inv (V : SymmetricSpace F η) : (-V).form.inv = -V.form.inv :=
  (rfl)

/-- Negating twice recovers the symmetric space. -/
instance : InvolutiveNeg (SymmetricSpace F η) where
  neg_neg V := by
    obtain ⟨X, φ, h⟩ := V
    exact mk_eq_mk_iff.2 (neg_neg φ.hom)

/-- Negation of forms as a functor: a form-preserving map also preserves the negated forms. -/
@[expose, simps]
def negFunctor : SymmetricSpace F η ⥤ SymmetricSpace F η where
  obj V := -V
  map f := homMk f.hom (by simp)

end Neg

/-! ### The zero space -/

section Zero

open ZeroObject

variable [HasZeroMorphisms C] [HasZeroObject C] [F.PreservesZeroMorphisms]

/-- The symmetric space on the zero object, whose form is the unique morphism to the dual. -/
noncomputable instance instZero : Zero (SymmetricSpace F η) where
  zero :=
    { carrier := 0
      form := (isZero_zero C).iso (F.map_isZero (isZero_zero C).op)
      app_comp_map_form := (isZero_zero C).eq_of_src _ _ }

@[simp]
theorem zero_carrier : (0 : SymmetricSpace F η).carrier = 0 :=
  (rfl)

/-- Every symmetric space on a zero object is isometric to the zero space: the zero space has a
single isometry class. -/
noncomputable def isoZeroOfIsZero (V : SymmetricSpace F η) (hV : IsZero V.carrier) : V ≅ 0 :=
  isoMk (hV.iso (isZero_zero C)) (hV.eq_of_src _ _)

@[simp]
theorem isoZeroOfIsZero_hom_hom (V : SymmetricSpace F η) (hV : IsZero V.carrier) :
    (isoZeroOfIsZero V hV).hom.hom = 0 :=
  hV.eq_of_src _ _

@[simp]
theorem isoZeroOfIsZero_inv_hom (V : SymmetricSpace F η) (hV : IsZero V.carrier) :
    (isoZeroOfIsZero V hV).inv.hom = 0 :=
  (isZero_zero C).eq_of_src _ _

end Zero

/-! ### Orthogonal sums -/

section OrthogonalSum

variable [Preadditive C] [HasBinaryBiproducts C] [F.Additive]

/-- Restricted to the first summand in the second variable, the diagonal sum of two forms is the
projection to the first summand followed by the first form. -/
private theorem desc_comp_map_inl {X Y : C} (φ : X ⟶ F.obj (op X)) (ψ : Y ⟶ F.obj (op Y)) :
    biprod.desc (φ ≫ F.map biprod.fst.op) (ψ ≫ F.map biprod.snd.op) ≫ F.map biprod.inl.op =
      biprod.fst ≫ φ := by
  ext <;> simp [← Functor.map_comp, ← op_comp]

/-- Restricted to the second summand in the second variable, the diagonal sum of two forms is the
projection to the second summand followed by the second form. -/
private theorem desc_comp_map_inr {X Y : C} (φ : X ⟶ F.obj (op X)) (ψ : Y ⟶ F.obj (op Y)) :
    biprod.desc (φ ≫ F.map biprod.fst.op) (ψ ≫ F.map biprod.snd.op) ≫ F.map biprod.inr.op =
      biprod.snd ≫ ψ := by
  ext <;> simp [← Functor.map_comp, ← op_comp]

/-- The orthogonal sum of two symmetric spaces: the form on `X ⊞ Y` is the diagonal sum of the
forms of `X` and `Y`.

It is reducible so that its underlying object is `X ⊞ Y` when typing the biproduct maps. -/
noncomputable abbrev orthogonalSum (V W : SymmetricSpace F η) : SymmetricSpace F η where
  carrier := V.carrier ⊞ W.carrier
  form :=
    { hom := biprod.desc (V.form.hom ≫ F.map biprod.fst.op) (W.form.hom ≫ F.map biprod.snd.op)
      inv := biprod.lift (F.map biprod.inl.op ≫ V.form.inv) (F.map biprod.inr.op ≫ W.form.inv)
      hom_inv_id := by ext <;> simp [← Functor.map_comp_assoc, ← op_comp]
      inv_hom_id := by
        simp only [biprod.lift_desc, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp,
          ← op_comp, ← Functor.map_add, ← op_add, biprod.total, op_id, F.map_id] }
  app_comp_map_form := by
    -- Restricted to either summand in the second variable, the form is the projection to that
    -- summand followed by its form, so symmetry reduces to the symmetry of the summands.
    refine biprod.hom_ext' _ _ ?_ ?_ <;>
      simp [Functor.comp_app_comp_map, desc_comp_map_inl, desc_comp_map_inr]

variable (V W : SymmetricSpace F η)

@[simp]
theorem orthogonalSum_carrier : (V.orthogonalSum W).carrier = (V.carrier ⊞ W.carrier) :=
  (rfl)

/-- On the first summand, the form of the orthogonal sum is the form of the first space. -/
@[reassoc]
theorem inl_orthogonalSum_form_hom :
    biprod.inl ≫ (V.orthogonalSum W).form.hom = V.form.hom ≫ F.map biprod.fst.op :=
  biprod.inl_desc _ _

/-- On the second summand, the form of the orthogonal sum is the form of the second space. -/
@[reassoc]
theorem inr_orthogonalSum_form_hom :
    biprod.inr ≫ (V.orthogonalSum W).form.hom = W.form.hom ≫ F.map biprod.snd.op :=
  biprod.inr_desc _ _

/-- Pairing with the first summand only sees the first coordinate, through the form of the first
space: the two summands are orthogonal. -/
@[reassoc (attr := simp)]
theorem orthogonalSum_form_hom_map_inl :
    (V.orthogonalSum W).form.hom ≫ F.map biprod.inl.op = biprod.fst ≫ V.form.hom :=
  desc_comp_map_inl _ _

/-- Pairing with the second summand only sees the second coordinate, through the form of the
second space. -/
@[reassoc (attr := simp)]
theorem orthogonalSum_form_hom_map_inr :
    (V.orthogonalSum W).form.hom ≫ F.map biprod.inr.op = biprod.snd ≫ W.form.hom :=
  desc_comp_map_inr _ _

/-- The inclusion of the first summand of an orthogonal sum preserves the forms. -/
noncomputable def inl : V ⟶ V.orthogonalSum W :=
  homMk biprod.inl (by simp [← Functor.map_comp, ← op_comp])

/-- The inclusion of the second summand of an orthogonal sum preserves the forms. -/
noncomputable def inr : W ⟶ V.orthogonalSum W :=
  homMk biprod.inr (by simp [← Functor.map_comp, ← op_comp])

@[simp]
theorem inl_hom : (inl V W).hom = biprod.inl :=
  (rfl)

@[simp]
theorem inr_hom : (inr V W).hom = biprod.inr :=
  (rfl)

variable {V W}

/-- The orthogonal sum of two form-preserving maps preserves the forms. -/
noncomputable def orthogonalSumMap {V' W' : SymmetricSpace F η} (f : V ⟶ V') (g : W ⟶ W') :
    V.orthogonalSum W ⟶ V'.orthogonalSum W' :=
  -- Restricted to each summand, the second `simp` splits `F(fst ≫ f)` so that `f` preserving the
  -- forms applies.
  homMk (biprod.map f.hom g.hom) (by ext <;> simp [← Functor.map_comp, ← op_comp] <;> simp)

@[simp]
theorem orthogonalSumMap_hom {V' W' : SymmetricSpace F η} (f : V ⟶ V') (g : W ⟶ W') :
    (orthogonalSumMap f g).hom = biprod.map f.hom g.hom :=
  (rfl)

@[simp]
theorem orthogonalSumMap_id : orthogonalSumMap (𝟙 V) (𝟙 W) = 𝟙 (V.orthogonalSum W) := by
  ext : 1
  apply biprod.hom_ext <;> simp

@[reassoc, simp]
theorem orthogonalSumMap_comp {V' W' V'' W'' : SymmetricSpace F η} (f : V ⟶ V') (g : W ⟶ W')
    (f' : V' ⟶ V'') (g' : W' ⟶ W'') :
    orthogonalSumMap (f ≫ f') (g ≫ g') = orthogonalSumMap f g ≫ orthogonalSumMap f' g' := by
  ext : 1
  apply biprod.hom_ext <;> simp

/-- The orthogonal sum of two isometries is an isometry. -/
@[expose, simps]
noncomputable def orthogonalSumMapIso {V' W' : SymmetricSpace F η} (e : V ≅ V') (e' : W ≅ W') :
    V.orthogonalSum W ≅ V'.orthogonalSum W' where
  hom := orthogonalSumMap e.hom e'.hom
  inv := orthogonalSumMap e.inv e'.inv
  hom_inv_id := by rw [← orthogonalSumMap_comp, e.hom_inv_id, e'.hom_inv_id, orthogonalSumMap_id]
  inv_hom_id := by rw [← orthogonalSumMap_comp, e.inv_hom_id, e'.inv_hom_id, orthogonalSumMap_id]

variable (V W)

/-- The orthogonal sum is commutative up to isometry: the swap of the two summands is an
isometry. -/
noncomputable def orthogonalSumComm : V.orthogonalSum W ≅ W.orthogonalSum V :=
  isoMk (biprod.braiding V.carrier W.carrier) (by ext <;> simp [← Functor.map_comp, ← op_comp])

@[simp]
theorem orthogonalSumComm_hom_hom :
    (orthogonalSumComm V W).hom.hom = (biprod.braiding V.carrier W.carrier).hom :=
  (rfl)

@[simp]
theorem orthogonalSumComm_inv_hom :
    (orthogonalSumComm V W).inv.hom = (biprod.braiding V.carrier W.carrier).inv :=
  (rfl)

omit V W in
/-- The orthogonal sum is associative up to isometry: the associator of the biproduct is an
isometry. -/
noncomputable def orthogonalSumAssoc (U V W : SymmetricSpace F η) :
    (U.orthogonalSum V).orthogonalSum W ≅ U.orthogonalSum (V.orthogonalSum W) :=
  isoMk (biprod.associator U.carrier V.carrier W.carrier) (by
    refine biprod.hom_ext' _ _ (biprod.hom_ext' _ _ ?_ ?_) ?_ <;>
      simp [← Functor.map_comp, ← op_comp])

omit V W in
@[simp]
theorem orthogonalSumAssoc_hom_hom (U V W : SymmetricSpace F η) :
    (orthogonalSumAssoc U V W).hom.hom = (biprod.associator U.carrier V.carrier W.carrier).hom :=
  (rfl)

omit V W in
@[simp]
theorem orthogonalSumAssoc_inv_hom (U V W : SymmetricSpace F η) :
    (orthogonalSumAssoc U V W).inv.hom = (biprod.associator U.carrier V.carrier W.carrier).inv :=
  (rfl)

/-- The negative of an orthogonal sum is the orthogonal sum of the negatives. -/
theorem neg_orthogonalSum : -(V.orthogonalSum W) = (-V).orthogonalSum (-W) := by
  refine mk_eq_mk_iff.2 ?_
  -- After `simp`, the two sides differ only in whether the biproduct projections are typed by the
  -- objects of `V` and `W` or by those of `-V` and `-W`, which are the same objects.
  ext <;> simp <;> rfl

section Zero

open ZeroObject

variable [HasZeroObject C]

/-- The zero space is a left unit for the orthogonal sum up to isometry. -/
noncomputable def zeroOrthogonalSum : (0 : SymmetricSpace F η).orthogonalSum V ≅ V :=
  isoMk (isoZeroBiprod (X := (0 : SymmetricSpace F η).carrier) (isZero_zero C)).symm (by
    refine biprod.hom_ext' _ _ ((isZero_zero C).eq_of_src _ _) ?_
    simp)

@[simp]
theorem zeroOrthogonalSum_hom_hom : (zeroOrthogonalSum V).hom.hom = biprod.snd :=
  (rfl)

@[simp]
theorem zeroOrthogonalSum_inv_hom : (zeroOrthogonalSum V).inv.hom = biprod.inr :=
  (rfl)

/-- The zero space is a right unit for the orthogonal sum up to isometry. -/
noncomputable def orthogonalSumZero : V.orthogonalSum 0 ≅ V :=
  orthogonalSumComm V 0 ≪≫ zeroOrthogonalSum V

@[simp]
theorem orthogonalSumZero_hom_hom : (orthogonalSumZero V).hom.hom = biprod.fst := by
  simp [orthogonalSumZero]

@[simp]
theorem orthogonalSumZero_inv_hom : (orthogonalSumZero V).inv.hom = biprod.inl := by
  apply biprod.hom_ext <;> simp [orthogonalSumZero]

end Zero

end OrthogonalSum

/-! ### Hyperbolic spaces -/

section Hyperbolic

variable [Preadditive C] [HasBinaryBiproducts C] [F.Additive] {ε : 𝟭 C ≅ F.rightOp ⋙ F}

/-- Restricted to `X` in the second variable, the hyperbolic form on `X ⊞ F X` is the projection
to `F X`. -/
private theorem hyperbolic_desc_comp_map_inl (X : C) :
    biprod.desc (X := X) (Y := F.obj (op X)) (ε.hom.app X ≫ F.map biprod.snd.op)
      (F.map biprod.fst.op) ≫ F.map biprod.inl.op = biprod.snd := by
  ext <;> simp [← Functor.map_comp, ← op_comp]

/-- Restricted to `F X` in the second variable, the hyperbolic form on `X ⊞ F X` is the
projection to `X` followed by the double-dual map. -/
private theorem hyperbolic_desc_comp_map_inr (X : C) :
    biprod.desc (X := X) (Y := F.obj (op X)) (ε.hom.app X ≫ F.map biprod.snd.op)
      (F.map biprod.fst.op) ≫ F.map biprod.inr.op = biprod.fst ≫ ε.hom.app X := by
  ext <;> simp [← Functor.map_comp, ← op_comp]

/-- The hyperbolic space of an object `X` for a strong duality: the object `X ⊞ F X` with the
form pairing `X` with `F X` by evaluation, `(x, ξ) ↦ ((x', ξ') ↦ ξ'(x) + ξ(x'))` for modules.
Both `X` and `F X` are totally isotropic. Symmetry of the form is the triangle identity of the
duality.

It is reducible so that its underlying object is `X ⊞ F X` when typing the biproduct maps. -/
noncomputable abbrev hyperbolic (hε : F.IsInvolutiveDual ε) (X : C) : SymmetricSpace F ε.hom where
  carrier := X ⊞ F.obj (op X)
  form :=
    { hom := biprod.desc (ε.hom.app X ≫ F.map biprod.snd.op) (F.map biprod.fst.op)
      inv := biprod.lift (F.map biprod.inr.op ≫ ε.inv.app X) (F.map biprod.inl.op)
      hom_inv_id := by ext <;> simp [← Functor.map_comp, ← Functor.map_comp_assoc, ← op_comp]
      inv_hom_id := by
        simp [← Functor.map_comp, ← op_comp, ← Functor.map_add, ← op_add,
          add_comm (biprod.snd ≫ biprod.inr), biprod.total] }
  app_comp_map_form := by
    -- Restricted to `X` in the second variable the form is the projection to `F X`; restricted to
    -- `F X` it is the projection to `X` followed by `ε`, and the triangle identity applies.
    refine biprod.hom_ext' _ _ ?_ ?_ <;>
      simp [Functor.comp_app_comp_map, hyperbolic_desc_comp_map_inl, hyperbolic_desc_comp_map_inr,
        hε.hom_app_comp_map_hom_app_assoc]

variable (hε : F.IsInvolutiveDual ε) (X : C)

@[simp]
theorem hyperbolic_carrier : (hyperbolic hε X).carrier = (X ⊞ F.obj (op X)) :=
  (rfl)

/-- On `X`, the hyperbolic form is the double-dual map followed by restriction to `F X`. -/
@[reassoc]
theorem inl_hyperbolic_form_hom :
    biprod.inl ≫ (hyperbolic hε X).form.hom = ε.hom.app X ≫ F.map biprod.snd.op :=
  biprod.inl_desc _ _

/-- On `F X`, the hyperbolic form is restriction to `X`. -/
@[reassoc]
theorem inr_hyperbolic_form_hom :
    biprod.inr ≫ (hyperbolic hε X).form.hom = F.map biprod.fst.op :=
  biprod.inr_desc _ _

/-- Pairing with `X` only sees the `F X` coordinate. In particular `X` is totally isotropic:
the form vanishes on `X × X`. -/
@[reassoc (attr := simp)]
theorem hyperbolic_form_hom_map_inl :
    (hyperbolic hε X).form.hom ≫ F.map biprod.inl.op = biprod.snd :=
  hyperbolic_desc_comp_map_inl X

/-- Pairing with `F X` only sees the `X` coordinate, through the double-dual map. In particular
`F X` is totally isotropic. -/
@[reassoc (attr := simp)]
theorem hyperbolic_form_hom_map_inr :
    (hyperbolic hε X).form.hom ≫ F.map biprod.inr.op = biprod.fst ≫ ε.hom.app X :=
  hyperbolic_desc_comp_map_inr X

variable {X} in
/-- An isomorphism `e : X ≅ Y` induces the isometry `e ⊞ F(e⁻¹)` of hyperbolic spaces. -/
noncomputable def hyperbolicIso {Y : C} (e : X ≅ Y) : hyperbolic hε X ≅ hyperbolic hε Y :=
  isoMk (biprod.mapIso e (F.mapIso e.symm.op)) (by
    -- On `X`, naturality of the double-dual map moves `e` past it, where it cancels against
    -- `F(F(e⁻¹))`.
    ext <;> simp [Functor.comp_app_comp_map, ← Functor.map_comp, ← op_comp])

@[simp]
theorem hyperbolicIso_hom_hom {X Y : C} (e : X ≅ Y) :
    (hyperbolicIso hε e).hom.hom = biprod.map e.hom (F.map e.inv.op) :=
  (rfl)

@[simp]
theorem hyperbolicIso_inv_hom {X Y : C} (e : X ≅ Y) :
    (hyperbolicIso hε e).inv.hom = biprod.map e.inv (F.map e.hom.op) :=
  (rfl)

end Hyperbolic

end SymmetricSpace

end TauCeti
