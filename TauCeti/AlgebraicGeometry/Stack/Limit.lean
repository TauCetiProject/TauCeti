/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Sites.Descent.Limit

/-!
# Pseudo-limits of stacks in groupoids

A small diagram of scheme pseudofunctors whose objects are fppf stacks in groupoids has a
pseudo-limit which is again an fppf stack in groupoids (`StackInGroupoids.limit`). Its fibre
over a scheme is the pseudo-limit of the fibre groupoids. The construction is the site-level
`TauCeti.Stack.limit`. The projection cone `StackInGroupoids.limit.cone`, the morphism
`StackInGroupoids.limit.lift`, its comparisons `StackInGroupoids.limit.liftCompπ` with their
coherence `.lift_whiskerLeft_cone_iso_hom`, and `StackInGroupoids.limit.isoLift` and `.hom_ext`
expose its universal property at bundled endpoints. The transport equations
`StackInGroupoids.limit.cone_eq` and `.lift_eq` identify the cone and the lift with the site-level
ones, and the lemmas `.cone_π_app`, `.cone_iso_hom_as_app`, `.lift_app` and
`.liftCompπ_hom_as_app` compute their components on fibres.

Diagrams are expressed in the bicategory of scheme pseudofunctors, with the stack and groupoid
conditions on their objects. This retains the unit and composition modifications of the
diagram. For an index category with objects and arrows in `Type w`, the scheme universe is
`max u w`: scheme objects lie in `Type (max u w + 1)`, and the fibre categories have objects
in `Type (max u w + 1)` and arrows in `Type (max u w)`. Taking `w = 0` includes finite diagrams
over schemes in any universe `u`.
-/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u w

variable {I : Type w} [SmallCategory I]
  (D : Pseudofunctor (LocallyDiscrete I) SchPseudofunctor.{max u w})
  [∀ i, (D.obj (.mk i)).IsStack Scheme.fppfTopology]
  [∀ (i : I) (T : Scheme.{max u w}), IsGroupoid ((D.obj (.mk i)).obj (.mk (op T)))]

/-- The pseudo-limit of a small diagram of fppf stacks in groupoids. Its underlying
pseudofunctor is the fibrewise pseudo-limit of the diagram. -/
noncomputable def limit : StackInGroupoids.{max u w} where
  toSchPseudofunctor := Stack.limit.{w, max u w + 1, u} D
  isGroupoid _ := inferInstance
  isStack := inferInstance

namespace limit

/-- The projections, their comparison modifications and the universal property of the
pseudo-limit are `TauCeti.Stack.limit.π`, `.πCompMap`, `.lift`, `.liftCompπ`, `.isoLift`,
`.homMk`, `.isoMk` and `.hom_ext` on this underlying pseudofunctor. -/
@[simp]
theorem toSchPseudofunctor_eq :
    (limit D).toSchPseudofunctor = Stack.limit.{w, max u w + 1, u} D :=
  (rfl)

/-- The projection cone with apex the underlying pseudofunctor of the bundled limit.
Its `π`, `iso`, `iso_id` and `iso_comp` fields give the projections and their coherence laws. -/
def cone : Stack.limit.Cone.{w, max u w + 1, u} D (limit D).toSchPseudofunctor :=
  (toSchPseudofunctor_eq D).symm ▸ Stack.limit.cone.{w, max u w + 1, u} D

/-- Along `toSchPseudofunctor_eq`, the projection cone of the bundled limit is the site-level
pseudo-cone `TauCeti.Stack.limit.cone D`. -/
lemma cone_eq : toSchPseudofunctor_eq D ▸ cone D = Stack.limit.cone.{w, max u w + 1, u} D :=
  (rfl)

/-- The fibres of the bundled limit are those of the site-level pseudo-limit. -/
lemma toSchPseudofunctor_obj (X : LocallyDiscrete Scheme.{max u w}ᵒᵖ) :
    (limit D).toSchPseudofunctor.obj X = (Stack.limit.{w, max u w + 1, u} D).obj X :=
  congrArg (fun F ↦ F.obj X) (toSchPseudofunctor_eq D)

/-- On fibres, the projections of the bundled limit are the site-level projections. -/
@[simp]
lemma cone_π_app (i : I) (X : LocallyDiscrete Scheme.{max u w}ᵒᵖ) :
    ((cone D).π i).app X =
      eqToHom (toSchPseudofunctor_obj D X) ≫ (Stack.limit.π.{w, max u w + 1, u} D i).app X :=
  (rfl)

/-- On fibres, the transition `2`-cells of the bundled limit are the site-level ones. -/
@[simp]
lemma cone_iso_hom_as_app {i j : I} (g : i ⟶ j) (X : LocallyDiscrete Scheme.{max u w}ᵒᵖ) :
    ((cone D).iso g).hom.as.app X =
      eqToHom (by simp) ≫ eqToHom (toSchPseudofunctor_obj D X) ◁
        (Stack.limit.πCompMap.{w, max u w + 1, u} D g).hom.as.app X ≫
          eqToHom (cone_π_app D j X).symm := by
  ext x
  -- Inside this module both transports are along reflexivity, so their components are identities.
  change _ = 𝟙 _ ≫ ((Stack.limit.πCompMap.{w, max u w + 1, u} D g).hom.as.app X).toNatTrans.app x ≫
    𝟙 _
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- On fibres, the inverse transition `2`-cells of the bundled limit are the site-level ones. -/
@[simp]
lemma cone_iso_inv_as_app {i j : I} (g : i ⟶ j) (X : LocallyDiscrete Scheme.{max u w}ᵒᵖ) :
    ((cone D).iso g).inv.as.app X =
      eqToHom (cone_π_app D j X) ≫ eqToHom (toSchPseudofunctor_obj D X) ◁
        (Stack.limit.πCompMap.{w, max u w + 1, u} D g).inv.as.app X ≫
          eqToHom (by simp) := by
  ext x
  -- Inside this module both transports are along reflexivity, so their components are identities.
  change _ = 𝟙 _ ≫ ((Stack.limit.πCompMap.{w, max u w + 1, u} D g).inv.as.app X).toNatTrans.app x ≫
    𝟙 _
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {D}

/-- The morphism from a bundled stack induced by a pseudo-cone. -/
def lift {K : StackInGroupoids.{max u w}}
    (c : Stack.limit.Cone.{w, max u w + 1, u} D K.toSchPseudofunctor) :
    K.toSchPseudofunctor ⟶ (limit D).toSchPseudofunctor :=
  (toSchPseudofunctor_eq D).symm ▸ Stack.limit.lift.{w, max u w + 1, u} c

/-- Along `toSchPseudofunctor_eq`, the bundled lift is the site-level `TauCeti.Stack.limit.lift`. -/
lemma lift_eq {K : StackInGroupoids.{max u w}}
    (c : Stack.limit.Cone.{w, max u w + 1, u} D K.toSchPseudofunctor) :
    toSchPseudofunctor_eq D ▸ lift c = Stack.limit.lift.{w, max u w + 1, u} c :=
  (rfl)

/-- On fibres, the bundled lift is the site-level lift. -/
@[simp]
lemma lift_app {K : StackInGroupoids.{max u w}}
    (c : Stack.limit.Cone.{w, max u w + 1, u} D K.toSchPseudofunctor)
    (X : LocallyDiscrete Scheme.{max u w}ᵒᵖ) :
    (lift c).app X = (Stack.limit.lift.{w, max u w + 1, u} c).app X ≫
      eqToHom (toSchPseudofunctor_obj D X).symm :=
  (rfl)

/-- Composing the bundled lift with a projection recovers the corresponding cone leg. -/
def liftCompπ {K : StackInGroupoids.{max u w}}
    (c : Stack.limit.Cone.{w, max u w + 1, u} D K.toSchPseudofunctor) (i : I) :
    lift c ≫ (cone D).π i ≅ c.π i := by
  unfold lift cone
  exact Stack.limit.liftCompπ.{w, max u w + 1, u} c i

/-- On fibres, the composite of the bundled lift with a projection is the cone leg. -/
lemma lift_comp_π_app {K : StackInGroupoids.{max u w}}
    (c : Stack.limit.Cone.{w, max u w + 1, u} D K.toSchPseudofunctor) (i : I)
    (X : LocallyDiscrete Scheme.{max u w}ᵒᵖ) :
    (lift c ≫ (cone D).π i).app X = (c.π i).app X :=
  (rfl)

/-- The components of `liftCompπ` are the identifications `lift_comp_π_app`. -/
@[simp]
lemma liftCompπ_hom_as_app {K : StackInGroupoids.{max u w}}
    (c : Stack.limit.Cone.{w, max u w + 1, u} D K.toSchPseudofunctor) (i : I)
    (X : LocallyDiscrete Scheme.{max u w}ᵒᵖ) :
    (liftCompπ c i).hom.as.app X = eqToHom (lift_comp_π_app c i X) :=
  Stack.limit.liftCompπ_hom_as_app.{w, max u w + 1, u} c i X

/-- The components of the inverse of `liftCompπ` are the identifications `lift_comp_π_app`. -/
@[simp]
lemma liftCompπ_inv_as_app {K : StackInGroupoids.{max u w}}
    (c : Stack.limit.Cone.{w, max u w + 1, u} D K.toSchPseudofunctor) (i : I)
    (X : LocallyDiscrete Scheme.{max u w}ᵒᵖ) :
    (liftCompπ c i).inv.as.app X = eqToHom (lift_comp_π_app c i X).symm :=
  Stack.limit.liftCompπ_inv_as_app.{w, max u w + 1, u} c i X

/-- Under the isomorphisms `liftCompπ`, the transition `2`-cells of `cone D` whiskered by
`lift c` are those of the pseudo-cone `c`: the bundled lift is a map of pseudo-cones. -/
lemma lift_whiskerLeft_cone_iso_hom {K : StackInGroupoids.{max u w}}
    (c : Stack.limit.Cone.{w, max u w + 1, u} D K.toSchPseudofunctor) {i j : I} (g : i ⟶ j) :
    lift c ◁ ((cone D).iso g).hom = (α_ _ _ _).inv ≫ (liftCompπ c i).hom ▷ D.map g.toLoc ≫
      (c.iso g).hom ≫ (liftCompπ c j).inv := by
  unfold lift liftCompπ cone
  exact Stack.limit.lift_whiskerLeft_πCompMap_hom.{w, max u w + 1, u} c g

/-- Modifications into the bundled limit are determined by all their projections. -/
lemma hom_ext {K : StackInGroupoids.{max u w}}
    {φ ψ : K.toSchPseudofunctor ⟶ (limit D).toSchPseudofunctor}
    {n n' : φ ⟶ ψ} (h : ∀ i, n ▷ (cone D).π i = n' ▷ (cone D).π i) : n = n' := by
  unfold cone at h
  exact Stack.limit.hom_ext.{w, max u w + 1, u} h

/-- Any bundled morphism whose projections identify it with a cone is isomorphic to its lift. -/
def isoLift {K : StackInGroupoids.{max u w}}
    (c : Stack.limit.Cone.{w, max u w + 1, u} D K.toSchPseudofunctor)
    {φ : K.toSchPseudofunctor ⟶ (limit D).toSchPseudofunctor}
    (e : ∀ i, φ ≫ (cone D).π i ≅ c.π i)
    (he : ∀ ⦃i j : I⦄ (g : i ⟶ j), (e i).hom ▷ D.map g.toLoc ≫ (c.iso g).hom =
      (α_ _ _ _).hom ≫ φ ◁ ((cone D).iso g).hom ≫ (e j).hom) :
    φ ≅ lift c := by
  unfold cone at e he
  unfold lift
  exact Stack.limit.isoLift.{w, max u w + 1, u} c e he

/-- The uniqueness isomorphism has the prescribed projection components. -/
@[simp]
lemma isoLift_hom_whiskerRight_π {K : StackInGroupoids.{max u w}}
    (c : Stack.limit.Cone.{w, max u w + 1, u} D K.toSchPseudofunctor)
    {φ : K.toSchPseudofunctor ⟶ (limit D).toSchPseudofunctor}
    (e : ∀ i, φ ≫ (cone D).π i ≅ c.π i)
    (he : ∀ ⦃i j : I⦄ (g : i ⟶ j), (e i).hom ▷ D.map g.toLoc ≫ (c.iso g).hom =
      (α_ _ _ _).hom ≫ φ ◁ ((cone D).iso g).hom ≫ (e j).hom) (i : I) :
    (isoLift c e he).hom ▷ (cone D).π i = (e i).hom ≫ (liftCompπ c i).inv := by
  unfold isoLift liftCompπ cone
  exact Stack.limit.isoLift_hom_whiskerRight_π.{w, max u w + 1, u} c e he i

/-- The inverse of the uniqueness isomorphism has the prescribed projection components. -/
@[simp]
lemma isoLift_inv_whiskerRight_π {K : StackInGroupoids.{max u w}}
    (c : Stack.limit.Cone.{w, max u w + 1, u} D K.toSchPseudofunctor)
    {φ : K.toSchPseudofunctor ⟶ (limit D).toSchPseudofunctor}
    (e : ∀ i, φ ≫ (cone D).π i ≅ c.π i)
    (he : ∀ ⦃i j : I⦄ (g : i ⟶ j), (e i).hom ▷ D.map g.toLoc ≫ (c.iso g).hom =
      (α_ _ _ _).hom ≫ φ ◁ ((cone D).iso g).hom ≫ (e j).hom) (i : I) :
    (isoLift c e he).inv ▷ (cone D).π i = (liftCompπ c i).hom ≫ (e i).inv := by
  unfold isoLift liftCompπ cone
  exact Stack.limit.isoLift_inv_whiskerRight_π.{w, max u w + 1, u} c e he i

end limit

end TauCeti.AlgebraicGeometry.StackInGroupoids
