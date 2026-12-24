/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.CategoryTheory.Grothendieck

/-!
# Canonical transport in a Grothendieck construction

Every morphism factors as canonical transport to the target fiber followed by a morphism
inside that fiber. Successive transports agree with transport along the composite, after
the canonical identification of the fiber objects. These identities allow naturality
conditions on the total category to be checked using fiber inclusions and base arrows.

A base arrow `u` together with an equality `(C.map u) x = y` of fibre objects determines the
transport arrow `Grothendieck.toTransportOfEq u`, and these arrows compose strictly. When
`C.map u` is presented by an equal functor `G`, they form a natural transformation
`Grothendieck.ιNatTransOfEq u G : ι C c ⟶ G ⋙ ι C d`. Unlike for `Grothendieck.ιNatTrans`, whose
target is written with `C.map u` itself, the unit and composition laws of `ιNatTransOfEq` are
equalities of natural transformations between functors written with `𝟭` and `G ⋙ G'`, with no
correction by `eqToHom`.

The results on `fromConstant` and `ιNatTrans` are adapted from
`Mei/CategoryTheory/Grothendieck/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`bac6f02d25746bc1c2ec808601d4e9284911c475` (Apache 2.0).
-/

public section

namespace CategoryTheory.Grothendieck

universe v u w z

variable {D : Type u} [Category.{v} D] {C : D ⥤ Cat.{w, z}}

/-- The projection to the common fibre of a constant Grothendieck construction. -/
abbrev fromConstant {J : Type u} [Category.{v} J] (A : Cat.{w, z}) :
    Grothendieck ((Functor.const J).obj A) ⥤ A where
  obj X := X.fiber
  map f := f.fiber
  map_id _ := rfl
  map_comp _ _ := by
    simp [Grothendieck.comp_fiber]

@[simp]
theorem fromConstant_obj {J : Type u} [Category.{v} J] (A : Cat.{w, z})
    (X : Grothendieck ((Functor.const J).obj A)) :
    (fromConstant A).obj X = X.fiber := by
  unfold fromConstant
  rfl

@[simp]
theorem fromConstant_map {J : Type u} [Category.{v} J] (A : Cat.{w, z})
    {X Y : Grothendieck ((Functor.const J).obj A)} (f : X ⟶ Y) :
    (fromConstant A).map f = f.fiber := by
  unfold fromConstant
  rfl

/-- A morphism is canonical transport followed by its fiber morphism. -/
theorem ιNatTrans_app_comp_ι_map {X Y : Grothendieck C} (h : X ⟶ Y) :
    (ιNatTrans h.base).app X.fiber ≫ (ι C Y.base).map h.fiber = h := by
  cases X with | mk d x =>
  cases Y with | mk e y =>
  dsimp [Grothendieck.ιNatTrans, Grothendieck.ι]
  refine Grothendieck.ext _ _ (by simp [Grothendieck.comp_base]) ?_
  -- Retype the fiber composite after expanding the dependent inclusion maps.
  change (eqToHom _ ≫ eqToHom _ ≫ (C.map (𝟙 e)).toFunctor.map (𝟙 _) ≫
    eqToHom _ ≫ h.fiber : (C.map h.base).toFunctor.obj x ⟶ y) = h.fiber
  simp only [comp_base, Functor.map_id, Category.id_comp, eqToHom_trans_assoc]
  erw [eqToHom_trans_assoc (C := C.obj e)]
  erw [eqToHom_refl (C := C.obj e), Category.id_comp (obj := C.obj e)]

/-- Successive canonical transports agree with transport along the composite after identifying
the iterated image with the image of the composite in the target fiber. -/
theorem ιNatTrans_app_comp {d e b : D} (f : d ⟶ e) (g : e ⟶ b) (x : C.obj d) :
    (ιNatTrans f).app x ≫ (ιNatTrans g).app ((C.map f).toFunctor.obj x) ≫
      (ι C b).map (eqToHom (by simp)) = (ιNatTrans (f ≫ g)).app x := by
  let h : (⟨e, (C.map f).toFunctor.obj x⟩ : Grothendieck C) ⟶
      ⟨b, (C.map (f ≫ g)).toFunctor.obj x⟩ :=
    ⟨g, eqToHom (by simp)⟩
  rw [ιNatTrans_app_comp_ι_map h]
  symm
  refine Grothendieck.ext _ _ (by
    dsimp [Grothendieck.ιNatTrans, Grothendieck.comp, h]
    rfl) ?_
  dsimp [Grothendieck.ιNatTrans, Grothendieck.ι, h]
  erw [(C.map g).toFunctor.map_id]
  erw [Category.comp_id (obj := C.obj b), Category.id_comp (obj := C.obj b),
    eqToHom_trans (C := C.obj b)]
  rfl

/-- The transport arrow of the Grothendieck construction over a base arrow `u`, between objects
whose fibre components correspond under `C.map u`. Its fibre component is an `eqToHom`. -/
-- The body is exposed because the type of the fibre component contains the base component: the
-- statement `(toTransportOfEq u h).fiber = eqToHom h` only typechecks if
-- `(toTransportOfEq u h).base` unfolds to `u`.
@[expose, simps]
def toTransportOfEq {X Y : Grothendieck C} (u : X.base ⟶ Y.base)
    (h : (C.map u).toFunctor.obj X.fiber = Y.fiber) : X ⟶ Y :=
  ⟨u, eqToHom h⟩

/-- For `Y = X.transport u`, the transport arrow `toTransportOfEq u` is Mathlib's
`Grothendieck.toTransport`. -/
theorem toTransportOfEq_rfl (X : Grothendieck C) {d : D} (u : X.base ⟶ d) :
    toTransportOfEq (Y := X.transport u) u rfl = X.toTransport u :=
  -- The fibre component of `toTransportOfEq u rfl` is `eqToHom rfl`.
  rfl

@[simp]
theorem toTransportOfEq_id (X : Grothendieck C) : toTransportOfEq (𝟙 X.base) (by simp) = 𝟙 X :=
  -- Both arrows are the pair of `𝟙 X.base` and an `eqToHom` in the fibre.
  rfl

@[reassoc (attr := simp)]
theorem toTransportOfEq_comp_toTransportOfEq {X Y Z : Grothendieck C} (u : X.base ⟶ Y.base)
    (v : Y.base ⟶ Z.base) (h : (C.map u).toFunctor.obj X.fiber = Y.fiber)
    (h' : (C.map v).toFunctor.obj Y.fiber = Z.fiber) :
    toTransportOfEq u h ≫ toTransportOfEq v h' = toTransportOfEq (u ≫ v) (by simp [h, h']) := by
  refine Grothendieck.ext _ _ rfl ?_
  -- The fibre component is a composite of `eqToHom`s, but its middle objects are written with the
  -- composite in `Grothendieck C`, so the `eqToHom` lemmas are applied as terms.
  refine (congrArg (fun t ↦ eqToHom _ ≫ eqToHom _ ≫ t ≫ eqToHom h')
    (eqToHom_map (C.map v).toFunctor h)).trans ?_
  exact (congrArg (_ ≫ _ ≫ ·) (eqToHom_trans _ _)).trans
    ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _))

/-- A transport arrow followed by an arrow `f` of the target fibre is the arrow whose fibre
component is `f`, preceded by the equality of the endpoints. -/
theorem toTransportOfEq_comp_ι_map {X : Grothendieck C} {d : D} {y z : C.obj d} (u : X.base ⟶ d)
    (h : (C.map u).toFunctor.obj X.fiber = y) (f : y ⟶ z) :
    (toTransportOfEq u h : X ⟶ (ι C d).obj y) ≫ (ι C d).map f = ⟨u, eqToHom h ≫ f⟩ := by
  subst h
  -- For `h = rfl`, the transport arrow is a component of `ιNatTrans u`, by definition.
  exact (ιNatTrans_app_comp_ι_map (Y := (ι C d).obj z) ⟨u, f⟩).trans
    (Grothendieck.ext _ _ rfl rfl)

/-- The canonical transport `ιNatTrans u`, for a base arrow `u` whose action on fibres is presented
by a functor `G` equal to `C.map u`. -/
def ιNatTransOfEq {c d : D} (u : c ⟶ d) (G : C.obj c ⥤ C.obj d) (h : (C.map u).toFunctor = G) :
    ι C c ⟶ G ⋙ ι C d where
  app x := toTransportOfEq u (congrArg (fun K ↦ K.obj x) h)
  naturality x y f := by
    subst h
    exact (ιNatTrans u).naturality f

@[simp]
theorem ιNatTransOfEq_app {c d : D} (u : c ⟶ d) (G : C.obj c ⥤ C.obj d)
    (h : (C.map u).toFunctor = G) (x : C.obj c) :
    (ιNatTransOfEq u G h).app x = toTransportOfEq u (congrArg (fun K ↦ K.obj x) h) :=
  (rfl)

/-- For `G = C.map u`, the transformation `ιNatTransOfEq u G` is `ιNatTrans u`. -/
theorem ιNatTransOfEq_rfl {c d : D} (u : c ⟶ d) :
    ιNatTransOfEq (C := C) u (C.map u).toFunctor rfl = ιNatTrans u :=
  -- The fibre component of `toTransportOfEq u rfl` is `eqToHom rfl`.
  (rfl)

@[simp]
theorem ιNatTransOfEq_id (c : D) (h : (C.map (𝟙 c)).toFunctor = 𝟭 (C.obj c)) :
    ιNatTransOfEq (𝟙 c) (𝟭 (C.obj c)) h = 𝟙 (ι C c) :=
  -- Componentwise this is `toTransportOfEq_id`.
  (rfl)

/-- Transport along `u` and then along `v` is transport along `u ≫ v = w`, presented by the
composite functor. -/
@[reassoc]
theorem ιNatTransOfEq_comp_whiskerLeft {c d e : D} (u : c ⟶ d) (v : d ⟶ e) (w : c ⟶ e)
    (hw : u ≫ v = w) (G : C.obj c ⥤ C.obj d) (G' : C.obj d ⥤ C.obj e)
    (h : (C.map u).toFunctor = G) (h' : (C.map v).toFunctor = G')
    (h'' : (C.map w).toFunctor = G ⋙ G') :
    ιNatTransOfEq u G h ≫ Functor.whiskerLeft G (ιNatTransOfEq v G' h') =
      ιNatTransOfEq w (G ⋙ G') h'' := by
  subst hw
  ext x
  exact toTransportOfEq_comp_toTransportOfEq ..

end CategoryTheory.Grothendieck
