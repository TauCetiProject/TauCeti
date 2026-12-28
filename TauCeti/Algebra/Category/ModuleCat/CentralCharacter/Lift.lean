/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Action
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.LeftLinear
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.Descent
import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.EquivariantTransport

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
  equivalences (`MonoidHom.DiscreteCentralCharacterLift.transportEquivalence`);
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

open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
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

variable {a χ ha hχ} (L : a.DiscreteCentralCharacterLift.{v} χ ha hχ)

/-! ### Transport -/

/-- The functor `C(χ p) ⥤ C(χ q)` of a lift along `g : p ⟶ q`. -/
-- Exposed so that the lineators and the coherence isomorphisms of the lift apply to it.
@[expose] def transport {p q : Γ} (g : p ⟶ q) :
    (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory ⥤
      (discreteCentralCharacterModules.{v} (χ q)).FullSubcategory :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.leftLinearTransport g

/-- The transport functor is that of the underlying equivariant lift. -/
lemma transport_eq_val_transport {p q : Γ} (g : p ⟶ q) : L.transport g = L.val.transport g :=
  (rfl)

/-- The transport functors are `R`-linear. -/
instance linear_transport {p q : Γ} (g : p ⟶ q) : (L.transport g).Linear R :=
  L.isLinear.linear_transport g

/-- The transport functors are equivariant for the twists by `H`. -/
instance leftLinearTransport {p q : Γ} (g : p ⟶ q) :
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ q) ha (hχ q)
    (L.transport g).LeftLinear (Discrete H) :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.leftLinearLeftLinearTransport g

/-- Transport along an identity is isomorphic to the identity functor. -/
def transportId (p : Γ) : L.transport (𝟙 p) ≅ 𝟭 _ :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.leftLinearTransportId p

/-- The identity isomorphism is that of the underlying equivariant lift. -/
lemma transportId_eq_val_transportId (p : Γ) : L.transportId p = L.val.transportId p :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.leftLinearTransportId_eq_transportId p

/-- The isomorphism of transport along an identity with the identity functor is equivariant. -/
instance isLeftLinear_transportId_hom (p : Γ) :
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
    NatTrans.IsLeftLinear (L.transportId p).hom (Discrete H) :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.isLeftLinear_leftLinearTransportId_hom p

/-- The composite of the transports along `g` and `h` is isomorphic to transport along
`g ≫ h = gh`. -/
def transportComp {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r)
    (hgh : g ≫ h = gh := by cat_disch) :
    L.transport g ⋙ L.transport h ≅ L.transport gh :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.leftLinearTransportComp g h gh hgh

/-- The composition isomorphisms are those of the underlying equivariant lift. -/
lemma transportComp_eq_val_transportComp {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r)
    (hgh : g ≫ h = gh) : L.transportComp g h gh hgh = L.val.transportComp g h gh hgh :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.leftLinearTransportComp_eq_transportComp g h gh hgh

/-- The composition isomorphisms of transport are equivariant. -/
instance isLeftLinear_transportComp_hom {p q r : Γ} (g : p ⟶ q) (h : q ⟶ r) (gh : p ⟶ r)
    (hgh : g ≫ h = gh) :
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ q) ha (hχ q)
    letI := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ r) ha (hχ r)
    NatTrans.IsLeftLinear (L.transportComp g h gh hgh).hom (Discrete H) :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.isLeftLinear_leftLinearTransportComp_hom g h gh hgh

/-- The composition isomorphisms of transport are associative. -/
@[reassoc]
lemma transportComp_associativity {p q r s : Γ} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s)
    (fg : p ⟶ r) (gh : q ⟶ s) (fgh : p ⟶ s) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : fg ≫ h = fgh) (M : (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory) :
    (L.transport h).map ((L.transportComp f g fg hfg).hom.app M) ≫
        (L.transportComp fg h fgh hfgh).hom.app M =
      (L.transportComp g h gh hgh).hom.app ((L.transport f).obj M) ≫
        (L.transportComp f gh fgh (by rw [← hgh, ← hfgh, ← hfg, Category.assoc])).hom.app M :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.leftLinearTransportComp_associativity f g h fg gh fgh hfg hgh hfgh M

/-- Left unitality of the composition isomorphisms of transport. -/
lemma transportComp_left_unitality {p q : Γ} (g : p ⟶ q)
    (M : (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory) :
    (L.transportComp (𝟙 p) g g).hom.app M = (L.transport g).map ((L.transportId p).hom.app M) :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.leftLinearTransportComp_left_unitality g M

/-- Right unitality of the composition isomorphisms of transport. -/
lemma transportComp_right_unitality {p q : Γ} (g : p ⟶ q)
    (M : (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory) :
    (L.transportComp g (𝟙 q) g).hom.app M = (L.transportId q).hom.app ((L.transport g).obj M) :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.leftLinearTransportComp_right_unitality g M

/-- **Transport along an isomorphism is an equivalence** `C(χ p) ≌ C(χ q)`. By
`MonoidHom.DiscreteCentralCharacterLift.leftLinearTransport` and
`MonoidHom.DiscreteCentralCharacterLift.linear_transport` it is equivariant and `R`-linear. -/
@[expose] def transportEquivalence {p q : Γ} (g : p ≅ q) :
    (discreteCentralCharacterModules.{v} (χ p)).FullSubcategory ≌
      (discreteCentralCharacterModules.{v} (χ q)).FullSubcategory :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.leftLinearTransportEquivalence g

@[simp]
lemma transportEquivalence_functor {p q : Γ} (g : p ≅ q) :
    (L.transportEquivalence g).functor = L.transport g.hom :=
  rfl

@[simp]
lemma transportEquivalence_inverse {p q : Γ} (g : p ≅ q) :
    (L.transportEquivalence g).inverse = L.transport g.inv :=
  rfl

lemma transportEquivalence_unitIso {p q : Γ} (g : p ≅ q) :
    (L.transportEquivalence g).unitIso =
      (L.transportId p).symm ≪≫ (L.transportComp g.hom g.inv (𝟙 p)).symm :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.leftLinearTransportEquivalence_unitIso g

lemma transportEquivalence_counitIso {p q : Γ} (g : p ≅ q) :
    (L.transportEquivalence g).counitIso =
      L.transportComp g.inv g.hom (𝟙 q) ≪≫ L.transportId q :=
  letI (p : Γ) := a.discreteCentralCharacterMonoidalLeftAction.{v} (χ p) ha (hχ p)
  L.val.leftLinearTransportEquivalence_counitIso g

/-! ### Actions of monoids of endomorphisms -/

section Action

variable {M : Type*} [Monoid M] {p : Γ} (φ : M →* End p)

/-- **The action of endomorphisms on a fiber.** A homomorphism `φ` from a monoid `M` to the
endomorphisms of `p` makes `M` act on the category `C(χ p)` with its action of `H`: a pseudofunctor
from the one-object category of `M` to the bicategory of categories with an action of `H`,
equivariant functors and equivariant natural transformations. -/
@[expose] def actionOfHom :
    LocallyDiscrete (SingleObj M) ⥤ᵖ (LocallyDiscrete (SingleObj H) ⥤ᵖ Cat) :=
  (SingleObj.mapHom M (End p) φ).toPseudofunctor.comp
    (L.val.normalizedTransport.equivariantEndAction p)

@[simp]
lemma actionOfHom_obj (x : LocallyDiscrete (SingleObj M)) :
    (L.actionOfHom φ).obj x = a.discreteCentralCharacterPseudofunctor.{v} (χ p) ha (hχ p) :=
  rfl

/-- The element `m` acts by transport along `φ m`. -/
lemma actionOfHom_map_app_toFunctor {x y : LocallyDiscrete (SingleObj M)} (m : x ⟶ y)
    (b : LocallyDiscrete (SingleObj H)) :
    (((L.actionOfHom φ).map m).app b).toFunctor = L.transport (φ m.as).asHom :=
  rfl

end Action

/-! ### Change of parameters -/

variable {Λ : Type u₃} [Category.{v₃} Λ]

/-- The pullback of a lift along a functor `ψ : Λ ⥤ Γ`, a lift of the fibers `C(χ (ψ l))`. -/
def pullback (ψ : Λ ⥤ Γ) :
    a.DiscreteCentralCharacterLift.{v} (fun l ↦ χ (ψ.obj l)) ha fun l ↦ hχ (ψ.obj l) where
  val := L.val.pullback ψ
  isLinear := have := L.isLinear; EquivariantGroupoidLift.isLinear_pullback R L.val ψ

@[simp]
lemma pullback_val (ψ : Λ ⥤ Γ) : (L.pullback ψ).val = L.val.pullback ψ :=
  (rfl)

@[simp]
lemma pullback_transport (ψ : Λ ⥤ Γ) {l l' : Λ} (g : l ⟶ l') :
    (L.pullback ψ).transport g = L.transport (ψ.map g) :=
  L.val.pullback_transport ψ g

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
    exact ⟨⟨L.pullback e.inverse⟩, fun p ↦ ⟨L.transportEquivalence (e.unitIso.app p).symm,
      L.linear_transport _, ⟨L.leftLinearTransport _⟩⟩⟩
  · rintro ⟨⟨M⟩, hE⟩
    choose E hlin hE using hE
    have (p : Γ) := (hE p).some
    obtain ⟨L, hL⟩ := (EquivariantGroupoidLift.exists_isLinear_iff_of_equivalence
      (fun p ↦ a.discreteCentralCharacterPseudofunctor.{v} (χ p) ha (hχ p)) e R).2
        ⟨M.val, fun p ↦ strongTrans H (E p).functor, M.isLinear,
          fun p ↦ ⟨(E p).isEquivalence_functor, hlin p⟩⟩
    exact ⟨⟨L, hL⟩⟩

end MonoidHom
