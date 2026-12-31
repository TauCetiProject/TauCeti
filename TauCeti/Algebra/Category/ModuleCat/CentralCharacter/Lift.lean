/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Action
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.LeftLinear
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.Descent

/-!
# Linear equivariant lifts of a family of strict central character fibers

Let a monoid `H` act on a topological `R`-algebra `A` by automorphisms with continuous inverses,
and let `χ p : Z(A) → R` be characters of the center preserved by `H`, for `p` in a category `Γ`.
Then `H` acts by twists on the category `C(χ p)` of discrete `A`-modules with central character
`χ p`. This file defines the type `MonoidHom.DiscreteCentralCharacterLift` of coherent systems of
`R`-linear functors `C(χ p) ⥤ C(χ q)`, equivariant for `H`, for the arrows `p ⟶ q` of `Γ`.

An arrow `p ⟶ q` does not relate the characters `χ p` and `χ q`, so such a system need not exist,
and this file does not construct any. For a given one it proves:

* the transport functors are `R`-linear and equivariant, and those along isomorphisms are
  equivalences (`MonoidHom.DiscreteCentralCharacterLift.transportEquivalence`), so that isomorphic
  parameters have equivalent fibers (`MonoidHom.DiscreteCentralCharacterLift.exists_equivalence`);
* the endomorphisms of `p`, and every monoid mapping to them, act on `C(χ p)` by functors commuting
  coherently with `H` (`MonoidHom.DiscreteCentralCharacterLift.actionOfHom`);
* a lift along `Γ` exists exactly when one exists along an equivalent category `Λ` and its fibers
  over the image of `Γ` are equivalent to the categories `C(χ p)`
  (`MonoidHom.nonempty_discreteCentralCharacterLift_iff`).

## References

* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §10.1 and §10.3.
-/

public section

noncomputable section

universe v u v₁ u₁ v₃ u₃

open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear
open scoped Pseudofunctor.StrongTrans
open TauCeti (EquivariantGroupoidLift discreteCentralCharacterModules)
open scoped ModuleCat.Algebra

namespace MonoidHom

variable {H : Type*} [Monoid H] {R : Type*} [CommRing R]
  {A : Type u} [Ring A] [Algebra R A] [TopologicalSpace A]
  (a : H →* (A ≃ₐ[R] A))
  {Γ : Type u₁} [Category.{v₁} Γ] (χ : Γ → (Subalgebra.center R A →ₐ[R] R))
  (ha : ∀ h, Continuous (a h).symm)
  (hχ : ∀ p h, (χ p).comp (Subalgebra.centerCongr (a h).symm).toAlgHom = χ p)

/-- **Linear equivariant lifts of the fibers `C(χ p)`**: the coherent systems of `R`-linear
functors, equivariant for the twists by `H`, between the categories of discrete `A`-modules with
central characters `χ p` and `χ q`, for the arrows `p ⟶ q` of `Γ`. -/
@[ext]
structure DiscreteCentralCharacterLift where
  /-- The underlying equivariant lift. -/
  val : EquivariantGroupoidLift Γ fun p ↦
    a.discreteCentralCharacterPseudofunctor.{v} (χ p) ha (hχ p)
  /-- The transport functors are `R`-linear. -/
  isLinear : val.IsLinear R

namespace DiscreteCentralCharacterLift

attribute [instance] isLinear

variable {a χ ha hχ} (L : a.DiscreteCentralCharacterLift.{v} χ ha hχ)

/-! ### Transport -/

/-- The functor `C(χ p) ⥤ C(χ q)` of a lift along `g : p ⟶ q`. -/
-- Exposed so that the lineators and the coherence isomorphisms of the lift apply to it.
@[expose] def transport {p q : Γ} (g : p ⟶ q) :
    (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory ⥤
      (discreteCentralCharacterModules.{v} (χ q)).FullSubcategory :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.actionTransport g

/-- The transport functors are those of the underlying equivariant lift. -/
lemma transport_eq_val_transport {p q : Γ} (g : p ⟶ q) : L.transport g = L.val.transport g :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.actionTransport_eq_transport g

/-- The transport functors are `R`-linear. -/
instance linear_transport {p q : Γ} (g : p ⟶ q) : (L.transport g).Linear R := by
  rw [transport_eq_val_transport]
  exact L.isLinear.linear_transport g

/-- The transport functors are equivariant for the twists by `H`. -/
instance leftLinearTransport {p q : Γ} (g : p ⟶ q) :
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ q) ha (hχ q)
    (L.transport g).LeftLinear (Discrete H) :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.leftLinearActionTransport g

/-- The oplax lineators of a transport functor are the isomorphisms of the underlying lift commuting
transport with the twists. -/
@[simp]
lemma transport_δₗ {p q : Γ} (g : p ⟶ q) (h : H)
    (M : (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory) :
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ q) ha (hχ q)
    δₗ (L.transport g) (Discrete.mk h) M = (L.val.transportCommIso g h).hom.app M :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.actionTransport_δₗ g h M

/-- The lax lineators of a transport functor are the inverses of the isomorphisms of the underlying
lift commuting transport with the twists. -/
@[simp]
lemma transport_μₗ {p q : Γ} (g : p ⟶ q) (h : H)
    (M : (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory) :
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ q) ha (hχ q)
    μₗ (L.transport g) (Discrete.mk h) M = (L.val.transportCommIso g h).inv.app M :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.actionTransport_μₗ g h M

/-- Transport along an identity is isomorphic to the identity functor. -/
def transportId (p : Γ) : L.transport (𝟙 p) ≅ 𝟭 _ :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.actionTransportId p

/-- The identity isomorphism is that of the underlying equivariant lift. -/
lemma transportId_eq_val_transportId (p : Γ) : L.transportId p = L.val.transportId p :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.actionTransportId_eq_transportId p

/-- The isomorphism of transport along an identity with the identity functor is equivariant. -/
instance isLeftLinear_transportId_hom (p : Γ) :
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
    NatTrans.IsLeftLinear (L.transportId p).hom (Discrete H) :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.isLeftLinear_actionTransportId_hom p

/-- The composite of the transports along `g` and `h` is isomorphic to transport along
`g ≫ h = gh`. -/
def transportComp {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r)
    (hgh : g ≫ h = gh := by cat_disch) :
    L.transport g ⋙ L.transport h ≅ L.transport gh :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.actionTransportComp g h gh hgh

/-- The composition isomorphisms are those of the underlying equivariant lift. -/
lemma transportComp_eq_val_transportComp {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r)
    (hgh : g ≫ h = gh) : L.transportComp g h gh hgh = L.val.transportComp g h gh hgh :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.actionTransportComp_eq_transportComp g h gh hgh

/-- The composition isomorphisms of transport are equivariant. -/
instance isLeftLinear_transportComp_hom {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r)
    (hgh : g ≫ h = gh) :
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ q) ha (hχ q)
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ r) ha (hχ r)
    NatTrans.IsLeftLinear (L.transportComp g h gh hgh).hom (Discrete H) :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.isLeftLinear_actionTransportComp_hom g h gh hgh

/-- **Transport along an isomorphism is an equivalence** `C(χ p) ≌ C(χ q)`. By
`MonoidHom.DiscreteCentralCharacterLift.leftLinearTransport` and
`MonoidHom.DiscreteCentralCharacterLift.linear_transport` it is equivariant and `R`-linear. -/
@[expose] def transportEquivalence {p q : Γ} (g : p ≅ q) :
    (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory ≌
      (discreteCentralCharacterModules.{v} (χ q)).FullSubcategory :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.actionTransportEquivalence g

@[simp]
lemma transportEquivalence_functor {p q : Γ} (g : p ≅ q) :
    (L.transportEquivalence g).functor = L.transport g.hom :=
  rfl

@[simp]
lemma transportEquivalence_inverse {p q : Γ} (g : p ≅ q) :
    (L.transportEquivalence g).inverse = L.transport g.inv :=
  rfl

/-- The equivalence of transport along an isomorphism is that of the underlying equivariant
lift. -/
-- Proved by `rfl`, not `(rfl)`, so that `dsimp` can rewrite with it: the types of the unit and
-- counit depend on the equivalence, which `rw` does not allow.
lemma transportEquivalence_eq_val_transportEquivalence {p q : Γ} (g : p ≅ q) :
    L.transportEquivalence g = L.val.transportEquivalence g :=
  rfl

/-- The unit of transport along an isomorphism is equivariant. -/
instance isLeftLinear_transportEquivalence_unitIso_hom {p q : Γ} (g : p ≅ q) :
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ q) ha (hχ q)
    NatTrans.IsLeftLinear (F₂ := L.transport g.hom ⋙ L.transport g.inv)
      (L.transportEquivalence g).unitIso.hom (Discrete H) :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.isLeftLinear_actionTransportEquivalence_unitIso_hom g

/-- The counit of transport along an isomorphism is equivariant. -/
instance isLeftLinear_transportEquivalence_counitIso_hom {p q : Γ} (g : p ≅ q) :
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ q) ha (hχ q)
    NatTrans.IsLeftLinear (F₁ := L.transport g.inv ⋙ L.transport g.hom)
      (L.transportEquivalence g).counitIso.hom (Discrete H) :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.isLeftLinear_actionTransportEquivalence_counitIso_hom g

include L in
/-- **Isomorphic parameters have equivalent fibers**: if a lift exists and `p ≅ q`, then `C(χ p)`
and `C(χ q)` are equivalent, by an `R`-linear equivalence that is equivariant for `H`. -/
theorem exists_equivalence {p q : Γ} (g : p ≅ q) :
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ q) ha (hχ q)
    ∃ E : (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory ≌
        (discreteCentralCharacterModules.{v} (χ q)).FullSubcategory,
      E.functor.Linear R ∧ Nonempty (E.functor.LeftLinear (Discrete H)) :=
  ⟨L.transportEquivalence g, L.linear_transport _, ⟨L.leftLinearTransport _⟩⟩

/-! ### Actions of monoids of endomorphisms -/

section Action

variable {M : Type*} [Monoid M] {p : Γ} (φ : M →* End p)

/-- **The action of endomorphisms on a fiber.** A homomorphism `φ` from a monoid `M` to the
endomorphisms of `p` makes `M` act on the category `C(χ p)` with its action of `H`: a pseudofunctor
from the one-object category of `M` to the bicategory of categories with an action of `H`,
equivariant functors and equivariant natural transformations. -/
@[expose] def actionOfHom :
    LocallyDiscrete (SingleObj M) ⥤ᵖ (LocallyDiscrete (SingleObj H) ⥤ᵖ Cat) :=
  L.val.normalizedTransport.equivariantActionOfHom φ

@[simp]
lemma actionOfHom_obj (x : LocallyDiscrete (SingleObj M)) :
    (L.actionOfHom φ).obj x = a.discreteCentralCharacterPseudofunctor.{v} (χ p) ha (hχ p) :=
  rfl

/-- The element `m` acts by transport along `φ m`. -/
@[simp]
lemma actionOfHom_map_app_toFunctor {x y : LocallyDiscrete (SingleObj M)} (m : x ⟶ y)
    (b : LocallyDiscrete (SingleObj H)) :
    (((L.actionOfHom φ).map m).app b).toFunctor = L.transport (φ m.as).asHom :=
  rfl

/-- The functor by which `m` acts commutes with the twists by the isomorphisms of transport along
`φ m`. -/
@[simp]
lemma actionOfHom_map_naturality_hom_toNatTrans_app {x y : LocallyDiscrete (SingleObj M)}
    (m : x ⟶ y) {b c : LocallyDiscrete (SingleObj H)} (h : b ⟶ c)
    (X : (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory) :
    (((L.actionOfHom φ).map m).naturality h).hom.toNatTrans.app X =
      (L.val.transportCommIso (φ m.as).asHom h.as).hom.app X :=
  rfl

@[simp]
lemma actionOfHom_map_naturality_inv_toNatTrans_app {x y : LocallyDiscrete (SingleObj M)}
    (m : x ⟶ y) {b c : LocallyDiscrete (SingleObj H)} (h : b ⟶ c)
    (X : (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory) :
    (((L.actionOfHom φ).map m).naturality h).inv.toNatTrans.app X =
      (L.val.transportCommIso (φ m.as).asHom h.as).inv.app X :=
  rfl

/-- The unit comparison of the action of `M` is the identity isomorphism of transport, after
identifying `φ 1` with `𝟙 p`. -/
@[simp]
lemma actionOfHom_mapId_hom_as_app_toNatTrans_app (x : LocallyDiscrete (SingleObj M))
    (b : LocallyDiscrete (SingleObj H))
    (X : (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory) :
    (((L.actionOfHom φ).mapId x).hom.as.app b).toNatTrans.app X =
      eqToHom (congrArg (fun g : End p ↦ (L.transport g.asHom).obj X) φ.map_one) ≫
        (L.transportId p).hom.app X := by
  rw [transportId_eq_val_transportId]
  -- By definition `L.actionOfHom φ` is the action `equivariantActionOfHom φ` of `L.val`, and the
  -- transport functors are those of `L.val`.
  exact L.val.normalizedTransport.equivariantActionOfHom_mapId_hom_as_app_toNatTrans_app φ x b X

/-- The inverse of the unit comparison of the action of `M` is the inverse of the identity
isomorphism of transport, after identifying `𝟙 p` with `φ 1`. -/
@[simp]
lemma actionOfHom_mapId_inv_as_app_toNatTrans_app (x : LocallyDiscrete (SingleObj M))
    (b : LocallyDiscrete (SingleObj H))
    (X : (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory) :
    (((L.actionOfHom φ).mapId x).inv.as.app b).toNatTrans.app X =
      (L.transportId p).inv.app X ≫
        eqToHom (congrArg (fun g : End p ↦ (L.transport g.asHom).obj X) φ.map_one.symm) := by
  rw [transportId_eq_val_transportId]
  -- By definition `L.actionOfHom φ` is the action `equivariantActionOfHom φ` of `L.val`, and the
  -- transport functors are those of `L.val`.
  exact L.val.normalizedTransport.equivariantActionOfHom_mapId_inv_as_app_toNatTrans_app φ x b X

/-- The composition comparison of the action of `M` at `m ≫ n`, which is the product `n * m`, is
the inverse of the composition isomorphism of transport along `φ m` and `φ n`. -/
@[simp]
lemma actionOfHom_mapComp_hom_as_app_toNatTrans_app {x y z : LocallyDiscrete (SingleObj M)}
    (m : x ⟶ y) (n : y ⟶ z) (b : LocallyDiscrete (SingleObj H))
    (X : (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory) :
    (((L.actionOfHom φ).mapComp m n).hom.as.app b).toNatTrans.app X =
      (L.transportComp (φ m.as).asHom (φ n.as).asHom (φ (m ≫ n).as).asHom
        (congrArg End.asHom (φ.map_mul n.as m.as)).symm).inv.app X := by
  rw [transportComp_eq_val_transportComp]
  -- By definition `L.actionOfHom φ` is the action `equivariantActionOfHom φ` of `L.val`, and the
  -- transport functors are those of `L.val`.
  exact L.val.normalizedTransport.equivariantActionOfHom_mapComp_hom_as_app_toNatTrans_app φ m n b X

/-- The inverse of the composition comparison of the action of `M` at `m ≫ n`, which is the
product `n * m`, is the composition isomorphism of transport along `φ m` and `φ n`. -/
@[simp]
lemma actionOfHom_mapComp_inv_as_app_toNatTrans_app {x y z : LocallyDiscrete (SingleObj M)}
    (m : x ⟶ y) (n : y ⟶ z) (b : LocallyDiscrete (SingleObj H))
    (X : (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory) :
    (((L.actionOfHom φ).mapComp m n).inv.as.app b).toNatTrans.app X =
      (L.transportComp (φ m.as).asHom (φ n.as).asHom (φ (m ≫ n).as).asHom
        (congrArg End.asHom (φ.map_mul n.as m.as)).symm).hom.app X := by
  rw [transportComp_eq_val_transportComp]
  -- By definition `L.actionOfHom φ` is the action `equivariantActionOfHom φ` of `L.val`, and the
  -- transport functors are those of `L.val`.
  exact L.val.normalizedTransport.equivariantActionOfHom_mapComp_inv_as_app_toNatTrans_app φ m n b X

end Action

/-! ### Change of parameters -/

variable {Λ : Type u₃} [Category.{v₃} Λ]

/-- The pullback of a lift along a functor `ψ : Λ ⥤ Γ`, a lift of the fibers `C(χ (ψ l))`. -/
-- Exposed so that the transport functors of the pullback are definitionally those of `L`, as the
-- statements of `pullback_transport_δₗ` and `pullback_transport_μₗ` require.
@[expose] def pullback (ψ : Λ ⥤ Γ) :
    a.DiscreteCentralCharacterLift.{v} (fun l ↦ χ (ψ.obj l)) ha fun l ↦ hχ (ψ.obj l) where
  val := L.val.pullback ψ
  isLinear := EquivariantGroupoidLift.isLinear_pullback R L.val ψ

@[simp]
lemma pullback_val (ψ : Λ ⥤ Γ) : (L.pullback ψ).val = L.val.pullback ψ :=
  (rfl)

@[simp]
lemma pullback_transport (ψ : Λ ⥤ Γ) {l l' : Λ} (g : l ⟶ l') :
    (L.pullback ψ).transport g = L.transport (ψ.map g) := by
  rw [transport_eq_val_transport, transport_eq_val_transport, pullback_val]
  exact L.val.pullback_transport ψ g

/-- The oplax lineators of the transport functors of the pullback along `ψ` are those of `L` along
the image of `ψ`. -/
lemma pullback_transport_δₗ (ψ : Λ ⥤ Γ) {l l' : Λ} (g : l ⟶ l') (h : H)
    (M : (discreteCentralCharacterModules.{v} (χ (ψ.obj l))).FullSubcategory) :
    letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
    δₗ ((L.pullback ψ).transport g) (Discrete.mk h) M =
      δₗ (L.transport (ψ.map g)) (Discrete.mk h) M := by
  rw [transport_δₗ, transport_δₗ]
  -- The transport functors of a lift are by definition those of its underlying lift.
  exact congr($(L.val.pullback_transportCommIso ψ g h).hom.app M)

/-- The lax lineators of the transport functors of the pullback along `ψ` are those of `L` along
the image of `ψ`. -/
lemma pullback_transport_μₗ (ψ : Λ ⥤ Γ) {l l' : Λ} (g : l ⟶ l') (h : H)
    (M : (discreteCentralCharacterModules.{v} (χ (ψ.obj l))).FullSubcategory) :
    letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
    μₗ ((L.pullback ψ).transport g) (Discrete.mk h) M =
      μₗ (L.transport (ψ.map g)) (Discrete.mk h) M := by
  rw [transport_μₗ, transport_μₗ]
  -- The transport functors of a lift are by definition those of its underlying lift.
  exact congr($(L.val.pullback_transportCommIso ψ g h).inv.app M)

/-- The composition isomorphisms of the pullback along `ψ` are those of `L` along the image of
`ψ`, after identifying the transport functors of the pullback with those of `L` by
`pullback_transport`. -/
@[simp]
lemma pullback_transportComp (ψ : Λ ⥤ Γ) {l l' l'' : Λ} (g : l ⟶ l') (h : l' ⟶ l'')
    (gh : l ⟶ l'') (hgh : g ≫ h = gh) :
    (L.pullback ψ).transportComp g h gh hgh =
      eqToIso (by rw [pullback_transport, pullback_transport]) ≪≫
        L.transportComp (ψ.map g) (ψ.map h) (ψ.map gh) (by rw [← hgh, ψ.map_comp]) ≪≫
          eqToIso (pullback_transport L ψ gh).symm := by
  rw [transportComp_eq_val_transportComp, transportComp_eq_val_transportComp]
  -- The transport functors of a lift are by definition those of its underlying lift, so that the
  -- two identifications are identity isomorphisms.
  refine (L.val.pullback_transportComp ψ g h gh hgh).trans ?_
  exact ((Iso.refl_trans _).trans (Iso.trans_refl _)).symm

/-- The identity isomorphism of the pullback along `ψ` at `l` is that of `L` at `ψ l`, after
identifying `ψ.map (𝟙 l)` with `𝟙 (ψ l)`. -/
@[simp]
lemma pullback_transportId_hom_app (ψ : Λ ⥤ Γ) (l : Λ)
    (M : (discreteCentralCharacterModules.{v} (χ (ψ.obj l))).FullSubcategory) :
    ((L.pullback ψ).transportId l).hom.app M =
      eqToHom (by rw [pullback_transport, ψ.map_id]) ≫ (L.transportId (ψ.obj l)).hom.app M := by
  rw [transportId_eq_val_transportId, transportId_eq_val_transportId]
  -- The transport functors of a lift are by definition those of its underlying lift.
  exact L.val.pullback_transportId_hom_app ψ l M

end DiscreteCentralCharacterLift

/-- **Lifts along equivalent categories.** For an equivalence `e : Γ ≌ Λ`, the categories `C(χ p)`
have a linear equivariant lift along `Γ` exactly when the categories `C(χ (e.inverse l))` have one
along `Λ`, and for every `p` the category of the latter at the image of `p` is equivalent to
`C(χ p)`, by an `R`-linear equivalence that is equivariant for `H`. -/
theorem nonempty_discreteCentralCharacterLift_iff {Λ : Type u₃} [Category.{v₃} Λ] (e : Γ ≌ Λ) :
    letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
    Nonempty (a.DiscreteCentralCharacterLift.{v} χ ha hχ) ↔
      Nonempty (a.DiscreteCentralCharacterLift.{v} (fun l ↦ χ (e.inverse.obj l)) ha
          fun l ↦ hχ (e.inverse.obj l)) ∧
        ∀ p, ∃ E : (discreteCentralCharacterModules.{v}
            (χ (e.inverse.obj (e.functor.obj p)))).FullSubcategory ≌
              (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory,
          E.functor.Linear R ∧ Nonempty (E.functor.LeftLinear (Discrete H)) := by
  let (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  constructor
  · rintro ⟨L⟩
    exact ⟨⟨L.pullback e.inverse⟩, fun p ↦ L.exists_equivalence (e.unitIso.app p).symm⟩
  · rintro ⟨⟨M⟩, hE⟩
    choose E hlin hE using hE
    have (p : Γ) := (hE p).some
    obtain ⟨L, hL⟩ := (EquivariantGroupoidLift.exists_isLinear_iff_of_equivalence
      (fun p ↦ a.discreteCentralCharacterPseudofunctor.{v} (χ p) ha (hχ p)) e R).2
        ⟨M.val, fun p ↦ strongTrans H (E p).functor, M.isLinear,
          fun p ↦ by
            rw [strongTrans_app, Functor.toCatHom_toFunctor]
            exact ⟨(E p).isEquivalence_functor, hlin p⟩⟩
    exact ⟨⟨L, hL⟩⟩

end MonoidHom
