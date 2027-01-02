/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import TauCeti.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Local coefficient systems on topological spaces

A local coefficient system of modules on a space `X` is a functor from the fundamental
groupoid of `X` to `ModuleCat`.  Thus a path class supplies a linear transport map, and the
groupoid laws give all compatibility with concatenation and reversal of paths.

This file provides the categorical operations needed before constructing singular chains with
local coefficients: constant systems, pullback along continuous maps, evaluation at a point,
path transport, compatibility of pullback with tensor products, and the monodromy representation
of the fundamental group. It also proves that these constructions interact in the expected way.
In particular, a morphism of local systems induces an intertwining map on monodromy representations,
and transport along a path identifies
the monodromy at its endpoints.  Homotopic maps have canonically isomorphic pullback functors,
with components given by transport along the pointwise paths of the homotopy; on a system pulled
back along a map which is constant along these paths, the comparison is the identity.
The map `TauCeti.LocalCoefficientSystem.pullbackSquareMap` restricts a morphism of coefficient
systems along a commutative square of spaces.

The functorial definition and the monodromy interpretation follow Hatcher, *Algebraic Topology*,
Section 3.H.
-/

public section

noncomputable section

open CategoryTheory

universe u v w v₁ v₂ v₃

namespace TauCeti

/-- An `R`-module-valued local coefficient system on `X` is a functor from the fundamental
groupoid of `X` to `ModuleCat R`. -/
abbrev LocalCoefficientSystem (R : Type u) [Ring R] (X : TopCat.{v}) :=
  FundamentalGroupoid X ⥤ ModuleCat.{w} R

namespace LocalCoefficientSystem

variable {R : Type u} [Ring R]
variable {X : TopCat.{v}}

/-- The constant local coefficient system with fibre `M`. -/
@[expose] def constantFunctor (X : TopCat.{v}) :
    ModuleCat.{w} R ⥤ LocalCoefficientSystem.{u, v, w} R X :=
  Functor.const (FundamentalGroupoid X)

@[simp]
theorem constantFunctor_obj_obj (X : TopCat.{v}) (M : ModuleCat.{w} R)
    (x : FundamentalGroupoid X) :
    ((constantFunctor (R := R) X).obj M).obj x = M :=
  rfl

@[simp]
theorem constantFunctor_obj_map (X : TopCat.{v}) (M : ModuleCat.{w} R)
    {x y : FundamentalGroupoid X} (p : x ⟶ y) :
    ((constantFunctor (R := R) X).obj M).map p = 𝟙 M := by
  simp [constantFunctor]

@[simp]
theorem constantFunctor_map_app (X : TopCat.{v}) {M N : ModuleCat.{w} R} (f : M ⟶ N)
    (x : FundamentalGroupoid X) :
    ((constantFunctor (R := R) X).map f).app x = f :=
  rfl

/-- Pull back local coefficient systems along a continuous map. -/
@[expose] def pullback {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y)) :
    LocalCoefficientSystem.{u, v₂, w} R Y ⥤ LocalCoefficientSystem.{u, v₁, w} R X :=
  (Functor.whiskeringLeft _ _ _).obj (FundamentalGroupoid.map f)

/-- **A map inducing an equivalence of fundamental groupoids induces an equivalence of categories of
local coefficient systems.** In particular every local system on `X` is then isomorphic to the
pullback of one on `Y`. For a weak homotopy equivalence the hypothesis is
`ContinuousMap.IsWeakHomotopyEquivalence.isEquivalence_fundamentalGroupoidMap`. -/
-- Not an instance: instance search indexes it by the carriers of `X` and `Y`, and so does not find
-- it when one of them is `TopCat.of Z`.
theorem isEquivalence_pullback {X : TopCat.{v₁}} {Y : TopCat.{v₂}} {f : C(X, Y)}
    (hf : (FundamentalGroupoid.map f).IsEquivalence) :
    (pullback.{u, w, v₁, v₂} (R := R) f).IsEquivalence :=
  have := hf
  -- `pullback f` is by definition whiskering with `FundamentalGroupoid.map f`.
  inferInstanceAs ((Functor.whiskeringLeft _ _ _).obj (FundamentalGroupoid.map f)).IsEquivalence

@[simp]
theorem pullback_obj_obj {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w} R Y)
    (x : FundamentalGroupoid X) :
    ((pullback (R := R) f).obj L).obj x = L.obj ((FundamentalGroupoid.map f).obj x) :=
  rfl

/-- The fibres of a pulled-back local coefficient system are fibres of the original system, so
they are projective when those are. -/
instance projective_pullback_obj_obj {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) [∀ y, Projective (L.obj y)]
    (x : FundamentalGroupoid X) :
    Projective (((pullback (R := R) f).obj L).obj x) :=
  inferInstanceAs (Projective (L.obj _))

/-- The fibres of a pulled-back local coefficient system are fibres of the original system, so
they are finitely generated when those are. -/
instance finite_pullback_obj_obj {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) [∀ y, Module.Finite R (L.obj y)]
    (x : FundamentalGroupoid X) :
    Module.Finite R (((pullback (R := R) f).obj L).obj x) :=
  inferInstanceAs (Module.Finite R (L.obj _))

@[simp]
theorem pullback_obj_map {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w} R Y)
    {x y : FundamentalGroupoid X} (p : x ⟶ y) :
    ((pullback (R := R) f).obj L).map p = L.map ((FundamentalGroupoid.map f).map p) :=
  rfl

@[simp]
theorem pullback_map_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    {L K : LocalCoefficientSystem.{u, v₂, w} R Y}
    (η : L ⟶ K) (x : FundamentalGroupoid X) :
    ((pullback (R := R) f).map η).app x =
      η.app ((FundamentalGroupoid.map f).obj x) :=
  rfl

/-- **Transport in a pulled-back local system only sees the image of a path.** Two paths with the
same end points whose images under `f` are homotopic have the same transport in the pullback along
`f` of a local coefficient system. -/
theorem pullback_obj_map_mk_eq_of_homotopic {X : TopCat.{v₁}} {Y : TopCat.{v₂}}
    (f : C(X, Y)) (L : LocalCoefficientSystem.{u, v₂, w} R Y) {x y : X} {P Q : Path x y}
    (h : (P.map f.continuous).Homotopic (Q.map f.continuous)) :
    ((pullback (R := R) f).obj L).map
        (Path.Homotopic.Quotient.mk P : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) =
      ((pullback (R := R) f).obj L).map (Path.Homotopic.Quotient.mk Q) := by
  rw [pullback_obj_map, pullback_obj_map, FundamentalGroupoid.map_map,
    FundamentalGroupoid.map_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_map]
  exact congrArg L.map (Quotient.sound h)

/-- Two paths with the same end points whose images under `f` agree at every time have the same
transport in the pullback along `f` of a local coefficient system. -/
theorem pullback_obj_map_mk_eq_of_forall_apply_eq {X : TopCat.{v₁}} {Y : TopCat.{v₂}}
    (f : C(X, Y)) (L : LocalCoefficientSystem.{u, v₂, w} R Y) {x y : X} {P Q : Path x y}
    (h : ∀ t, f (P t) = f (Q t)) :
    ((pullback (R := R) f).obj L).map
        (Path.Homotopic.Quotient.mk P : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) =
      ((pullback (R := R) f).obj L).map (Path.Homotopic.Quotient.mk Q) :=
  pullback_obj_map_mk_eq_of_homotopic f L <|
    (Path.ext (funext h) : P.map f.continuous = Q.map f.continuous) ▸ .refl _

/-- Transport in a local system along a path whose points all lie at its start is the
identification of the fibres at its two ends. -/
theorem map_mk_eq_eqToHom (L : LocalCoefficientSystem.{u, v, w} R X) {a c : X} (γ : Path a c)
    (hγ : ∀ t, γ t = γ 0) :
    L.map (⟦γ⟧ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk c) =
      eqToHom (congrArg (fun z ↦ L.obj (FundamentalGroupoid.mk z))
        (γ.source.symm.trans ((hγ 1).symm.trans γ.target))) := by
  obtain rfl : a = c := γ.source.symm.trans ((hγ 1).symm.trans γ.target)
  obtain rfl : γ = Path.refl a := Path.ext (funext fun t ↦ (hγ t).trans γ.source)
  exact (L.map_id _).trans (eqToHom_refl _ _).symm

/-- Transport along corresponding morphisms, with propositionally equal targets, gives
corresponding coefficients. -/
theorem map_apply_heq (L : LocalCoefficientSystem.{u, v, w} R X)
    {x y y' : FundamentalGroupoid X} {p : x ⟶ y} {p' : x ⟶ y'} (hy : y = y') (hp : p ≍ p')
    (a : L.obj x) : L.map p a ≍ L.map p' a := by
  subst hy
  rw [eq_of_heq hp]

/-- Transport in a pulled back system, after transport in the original system, is transport
along the composite. -/
theorem pullback_map_map_heq {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) {x : FundamentalGroupoid Y}
    {y z : FundamentalGroupoid X} (p : x ⟶ (FundamentalGroupoid.map f).obj y) (q : y ⟶ z)
    (a : L.obj x) :
    ((pullback f).obj L).map q (L.map p a) ≍ L.map (p ≫ (FundamentalGroupoid.map f).map q) a := by
  rw [Functor.map_comp, ModuleCat.comp_apply]
  rfl

/-- Pullback along the identity map is naturally isomorphic to the identity functor. -/
def pullbackIdIso (X : TopCat.{v}) :
    pullback (R := R) (.id X) ≅ 𝟭 (LocalCoefficientSystem.{u, v, w} R X) :=
  NatIso.ofComponents (fun L ↦
    Functor.isoWhiskerRight (eqToIso FundamentalGroupoid.map_id) L ≪≫ L.leftUnitor)
    (naturality := by
    intro L K η
    ext x a
    simp [pullback])

@[simp]
theorem pullbackIdIso_hom_app_app (X : TopCat.{v}) (L : LocalCoefficientSystem.{u, v, w} R X)
    (x : FundamentalGroupoid X) :
    ((pullbackIdIso (R := R) X).hom.app L).app x = 𝟙 _ := by
  -- The source of the isomorphism, `(pullback (.id X)).obj L`, is only *definitionally* the
  -- whiskered functor `FundamentalGroupoid.map (.id X) ⋙ L`, so `rw`/`simp` cannot reach the
  -- underlying `Iso.trans`: rewriting with `Iso.trans_hom` fails with "the target expression is
  -- not type-correct under the `implicit` transparency level".  `change` crosses that gap once,
  -- after which the remaining steps are ordinary rewrites.
  change L.map ((eqToHom FundamentalGroupoid.map_id).app x) ≫ 𝟙 _ = 𝟙 _
  rw [eqToHom_app, eqToHom_map, Category.comp_id]
  rfl

@[simp]
theorem pullbackIdIso_inv_app_app (X : TopCat.{v}) (L : LocalCoefficientSystem.{u, v, w} R X)
    (x : FundamentalGroupoid X) :
    ((pullbackIdIso (R := R) X).inv.app L).app x = 𝟙 _ := by
  -- As in `pullbackIdIso_hom_app_app`, the target of the isomorphism is only definitionally a
  -- whiskered functor, so the underlying `Iso.trans` is unreachable by rewriting.
  change 𝟙 _ ≫ L.map ((eqToHom FundamentalGroupoid.map_id.symm).app x) = 𝟙 _
  rw [eqToHom_app, eqToHom_map, Category.id_comp]
  rfl

/-- Pullback along a composite is naturally isomorphic to the composite of the two pullback
functors, in contravariant order. -/
def pullbackCompIso {X : TopCat.{v₁}} {Y : TopCat.{v₂}} {Z : TopCat.{v₃}}
    (f : C(X, Y)) (g : C(Y, Z)) :
    pullback (R := R) (g.comp f) ≅ pullback (R := R) g ⋙ pullback (R := R) f :=
  NatIso.ofComponents (fun L ↦
    Functor.isoWhiskerRight (eqToIso (FundamentalGroupoid.map_comp g f)) L ≪≫
      Functor.associator _ _ L)
    (naturality := by
    intro L K η
    ext x a
    simp [pullback])

@[simp]
theorem pullbackCompIso_hom_app_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} {Z : TopCat.{v₃}}
    (f : C(X, Y)) (g : C(Y, Z)) (L : LocalCoefficientSystem.{u, v₃, w} R Z)
    (x : FundamentalGroupoid X) :
    ((pullbackCompIso (R := R) f g).hom.app L).app x = 𝟙 _ := by
  -- As in `pullbackIdIso_hom_app_app`, `(pullback (g.comp f)).obj L` is only definitionally a
  -- whiskered functor, so the underlying `Iso.trans` is unreachable by rewriting.
  change L.map ((eqToHom (FundamentalGroupoid.map_comp g f)).app x) ≫ 𝟙 _ = 𝟙 _
  rw [eqToHom_app, eqToHom_map, Category.comp_id]
  rfl

@[simp]
theorem pullbackCompIso_inv_app_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} {Z : TopCat.{v₃}}
    (f : C(X, Y)) (g : C(Y, Z)) (L : LocalCoefficientSystem.{u, v₃, w} R Z)
    (x : FundamentalGroupoid X) :
    ((pullbackCompIso (R := R) f g).inv.app L).app x = 𝟙 _ := by
  -- As in `pullbackIdIso_hom_app_app`, `(pullback (g.comp f)).obj L` is only definitionally a
  -- whiskered functor, so the underlying `Iso.trans` is unreachable by rewriting.
  change 𝟙 _ ≫ L.map ((eqToHom (FundamentalGroupoid.map_comp g f).symm).app x) = 𝟙 _
  rw [eqToHom_app, eqToHom_map, Category.id_comp]
  rfl

/-- Pulling back along the identity map leaves a local coefficient system unchanged. This is the
equality underlying `TauCeti.LocalCoefficientSystem.pullbackIdIso`. -/
theorem pullback_obj_id (X : TopCat.{v}) (L : LocalCoefficientSystem.{u, v, w} R X) :
    (pullback (R := R) (.id X)).obj L = L :=
  congrArg (· ⋙ L) FundamentalGroupoid.map_id

/-- The component of `TauCeti.LocalCoefficientSystem.pullbackIdIso` at `L` is the identification
along `TauCeti.LocalCoefficientSystem.pullback_obj_id`. -/
theorem pullbackIdIso_inv_app_eq_eqToHom (X : TopCat.{v})
    (L : LocalCoefficientSystem.{u, v, w} R X) :
    (pullbackIdIso (R := R) X).inv.app L = eqToHom (pullback_obj_id X L).symm := by
  ext x : 2
  rw [pullbackIdIso_inv_app_app, eqToHom_app]
  -- The two ends of `eqToHom` are `L.obj x` only up to unfolding the pullback, so
  -- `eqToHom_refl` applies by unification rather than by rewriting.
  exact (eqToHom_refl _ rfl).symm

/-- Pulling back along a composite is pulling back twice. This is the equality underlying
`TauCeti.LocalCoefficientSystem.pullbackCompIso`. -/
theorem pullback_obj_comp {X : TopCat.{v₁}} {Y : TopCat.{v₂}} {Z : TopCat.{v₃}}
    (f : C(X, Y)) (g : C(Y, Z)) (L : LocalCoefficientSystem.{u, v₃, w} R Z) :
    (pullback (R := R) (g.comp f)).obj L = (pullback f).obj ((pullback g).obj L) :=
  congrArg (· ⋙ L) (FundamentalGroupoid.map_comp g f)

/-- The component of `TauCeti.LocalCoefficientSystem.pullbackCompIso` at `L` is the identification
along `TauCeti.LocalCoefficientSystem.pullback_obj_comp`. -/
theorem pullbackCompIso_hom_app_eq_eqToHom {X : TopCat.{v₁}} {Y : TopCat.{v₂}} {Z : TopCat.{v₃}}
    (f : C(X, Y)) (g : C(Y, Z)) (L : LocalCoefficientSystem.{u, v₃, w} R Z) :
    (pullbackCompIso (R := R) f g).hom.app L = eqToHom (pullback_obj_comp f g L) := by
  ext x : 2
  rw [pullbackCompIso_hom_app_app, eqToHom_app]
  -- The two ends of `eqToHom` are fibres of `L` at the same point only up to unfolding the
  -- pullbacks, so `eqToHom_refl` applies by unification rather than by rewriting.
  exact (eqToHom_refl _ rfl).symm

/-- Pulling back a constant local coefficient system leaves it constant. -/
def pullbackConstantIso {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (M : ModuleCat.{w} R) :
    (pullback (R := R) f).obj ((constantFunctor (R := R) Y).obj M) ≅
      (constantFunctor (R := R) X).obj M :=
  Iso.refl _

@[simp]
theorem pullbackConstantIso_hom_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (M : ModuleCat.{w} R) (x : FundamentalGroupoid X) :
    (pullbackConstantIso (R := R) f M).hom.app x = 𝟙 M :=
  (rfl)

@[simp]
theorem pullbackConstantIso_inv_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (M : ModuleCat.{w} R) (x : FundamentalGroupoid X) :
    (pullbackConstantIso (R := R) f M).inv.app x = 𝟙 M :=
  (rfl)

/-- Pulling back along a constant map gives the constant system at the value: a constant map
sends every path to a constant path. -/
def pullbackConstIso (X : TopCat.{v₁}) {Y : TopCat.{v₂}} (y : Y)
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) :
    (pullback (R := R) (ContinuousMap.const X y)).obj L ≅
      (constantFunctor (R := R) X).obj (L.obj (FundamentalGroupoid.mk y)) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {x x'} p ↦ by
    have h : (FundamentalGroupoid.map (ContinuousMap.const X y)).map p = 𝟙 _ := by
      induction p using Quotient.ind
      exact congrArg (Quotient.mk _) (Path.ext rfl)
    simp only [pullback_obj_map, constantFunctor_obj_map, Iso.refl_hom]
    rw [h]
    exact L.map_id _

@[simp]
theorem pullbackConstIso_hom_app (X : TopCat.{v₁}) {Y : TopCat.{v₂}} (y : Y)
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) (x : FundamentalGroupoid X) :
    (pullbackConstIso (R := R) X y L).hom.app x = 𝟙 _ :=
  (rfl)

@[simp]
theorem pullbackConstIso_inv_app (X : TopCat.{v₁}) {Y : TopCat.{v₂}} (y : Y)
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) (x : FundamentalGroupoid X) :
    (pullbackConstIso (R := R) X y L).inv.app x = 𝟙 _ :=
  (rfl)

section Tensor

open MonoidalCategory

variable {S : Type w} [CommRing S]

/-- Pullback commutes with the pointwise tensor product of local coefficient systems.
This is the inverse tensorator of Mathlib's monoidal precomposition functor; on each fibre
both directions are the identity. The ring and module fibres share a universe, as required
by the monoidal structure on `ModuleCat`. -/
def pullbackTensorIso {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L K : LocalCoefficientSystem.{w, v₂, w} S Y) :
    (pullback f).obj (L ⊗ K) ≅ (pullback f).obj L ⊗ (pullback f).obj K :=
  (Functor.Monoidal.μIso
    ((Functor.whiskeringLeft _ _ (ModuleCat.{w} S)).obj (FundamentalGroupoid.map f))
      L K).symm

/-- The pullback tensor comparison is the identity on each coefficient fibre. -/
@[simp]
theorem pullbackTensorIso_hom_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L K : LocalCoefficientSystem.{w, v₂, w} S Y) (x : FundamentalGroupoid X) :
    (pullbackTensorIso f L K).hom.app x = 𝟙 _ := by
  rfl

/-- The inverse pullback tensor comparison is the identity on each coefficient fibre. -/
@[simp]
theorem pullbackTensorIso_inv_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L K : LocalCoefficientSystem.{w, v₂, w} S Y) (x : FundamentalGroupoid X) :
    (pullbackTensorIso f L K).inv.app x = 𝟙 _ := by
  rfl

/-- The pullback `f^* L ⊗ f^* K ⟶ f^* P` of a pairing `μ : L ⊗ K ⟶ P` along `f`, through the
identification `f^* L ⊗ f^* K ≅ f^* (L ⊗ K)`. -/
def pullbackPairing {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    {L K P : LocalCoefficientSystem.{w, v₂, w} S Y} (μ : L ⊗ K ⟶ P) :
    (pullback f).obj L ⊗ (pullback f).obj K ⟶ (pullback f).obj P :=
  (pullbackTensorIso f L K).inv ≫ (pullback f).map μ

/-- The pulled-back pairing is the pairing at the image point. -/
@[simp]
theorem pullbackPairing_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    {L K P : LocalCoefficientSystem.{w, v₂, w} S Y} (μ : L ⊗ K ⟶ P) (x : FundamentalGroupoid X) :
    (pullbackPairing f μ).app x = μ.app ((FundamentalGroupoid.map f).obj x) := by
  rw [pullbackPairing, NatTrans.comp_app, pullbackTensorIso_inv_app, pullback_map_app]
  exact Category.id_comp _

/-- The tensor product of the constant system `M` with the pullback of `K` along `f` is the
pullback of the tensor product of the constant system `M` with `K`. -/
def pullbackConstantTensorIso {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (M : ModuleCat.{w} S) (K : LocalCoefficientSystem.{w, v₂, w} S Y) :
    (constantFunctor X).obj M ⊗ (pullback f).obj K ≅
      (pullback f).obj ((constantFunctor Y).obj M ⊗ K) :=
  whiskerRightIso (pullbackConstantIso f M).symm _ ≪≫
    (pullbackTensorIso f ((constantFunctor Y).obj M) K).symm

/-- The comparison `M ⊗ f^*K ≅ f^*(M ⊗ K)` is the identity on each coefficient fibre. -/
@[simp]
theorem pullbackConstantTensorIso_hom_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (M : ModuleCat.{w} S) (K : LocalCoefficientSystem.{w, v₂, w} S Y)
    (x : FundamentalGroupoid X) :
    (pullbackConstantTensorIso f M K).hom.app x = 𝟙 _ := by
  simp [pullbackConstantTensorIso]

/-- The inverse comparison `f^*(M ⊗ K) ≅ M ⊗ f^*K` is the identity on each coefficient fibre. -/
@[simp]
theorem pullbackConstantTensorIso_inv_app {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (M : ModuleCat.{w} S) (K : LocalCoefficientSystem.{w, v₂, w} S Y)
    (x : FundamentalGroupoid X) :
    (pullbackConstantTensorIso f M K).inv.app x = 𝟙 _ := by
  simp [pullbackConstantTensorIso]

/-- The constant system with fibre `S` is the unit of the tensor product of local systems: the left
unitor, with the unit written as the constant system, as it appears in the target of a cap
product with values in `S`. -/
def constantTensorIso {X : TopCat.{v₁}} (K : LocalCoefficientSystem.{w, v₁, w} S X) :
    (constantFunctor X).obj (ModuleCat.of S S) ⊗ K ≅ K :=
  λ_ K

@[simp]
theorem constantTensorIso_hom_app {X : TopCat.{v₁}} (K : LocalCoefficientSystem.{w, v₁, w} S X)
    (x : FundamentalGroupoid X) :
    (constantTensorIso K).hom.app x = (λ_ (K.obj x)).hom :=
  (rfl)

@[simp]
theorem constantTensorIso_inv_app {X : TopCat.{v₁}} (K : LocalCoefficientSystem.{w, v₁, w} S X)
    (x : FundamentalGroupoid X) :
    (constantTensorIso K).inv.app x = (λ_ (K.obj x)).inv :=
  (rfl)

/-- The identification `S ⊗ K ≅ K` is natural in `K`. This is `leftUnitor_naturality` with the
unit written as the constant system, so that it rewrites against `constantTensorIso`. -/
@[reassoc]
theorem constantTensorIso_hom_naturality {X : TopCat.{v₁}}
    {K K' : LocalCoefficientSystem.{w, v₁, w} S X} (η : K ⟶ K') :
    (constantFunctor X).obj (ModuleCat.of S S) ◁ η ≫ (constantTensorIso K').hom =
      (constantTensorIso K).hom ≫ η :=
  leftUnitor_naturality η

/-- Pulling back the identification `S ⊗ K ≅ K` along `f` gives the identification
`S ⊗ f^*K ≅ f^*K`, after the comparison `S ⊗ f^*K ≅ f^*(S ⊗ K)`. -/
@[reassoc]
theorem pullbackConstantTensorIso_hom_map_constantTensorIso_hom {X : TopCat.{v₁}}
    {Y : TopCat.{v₂}} (f : C(X, Y)) (K : LocalCoefficientSystem.{w, v₂, w} S Y) :
    (pullbackConstantTensorIso f (ModuleCat.of S S) K).hom ≫
        (pullback f).map (constantTensorIso K).hom =
      (constantTensorIso ((pullback f).obj K)).hom := by
  ext x : 2
  simp only [NatTrans.comp_app, pullbackConstantTensorIso_hom_app, pullback_map_app,
    constantTensorIso_hom_app]
  -- Both sides are the left unitor of the fibre `K.obj (f x)`, read on `(f^*K).obj x`.
  rfl

/-- The pullback tensor comparison along a composite `g ∘ f` is the comparison along `g` pulled
back along `f`, followed by the comparison along `f`, after the identifications
`(g ∘ f)^* ≅ f^* g^*`. -/
@[reassoc]
theorem pullbackTensorIso_pullbackCompIso {X : TopCat.{v₁}} {Y : TopCat.{v₂}} {Z : TopCat.{v₃}}
    (f : C(X, Y)) (g : C(Y, Z)) (L K : LocalCoefficientSystem.{w, v₃, w} S Z) :
    (pullbackCompIso f g).inv.app (L ⊗ K) ≫ (pullbackTensorIso (g.comp f) L K).hom ≫
        ((pullbackCompIso f g).hom.app L ⊗ₘ (pullbackCompIso f g).hom.app K) =
      (pullback f).map (pullbackTensorIso g L K).hom ≫
        (pullbackTensorIso f ((pullback g).obj L) ((pullback g).obj K)).hom := by
  ext x : 2
  simp only [NatTrans.comp_app, pullbackCompIso_inv_app_app, pullbackTensorIso_hom_app,
    Monoidal.tensorHom_app, pullbackCompIso_hom_app_app, pullback_map_app]
  -- Every component is an identity, but on fibres at `(g ∘ f) x` and `g (f x)`, which agree only
  -- by unfolding `FundamentalGroupoid.map`; so `rw` cannot remove the identity composites (its
  -- motive is ill-typed), and `exact` closes the goal up to that unfolding.
  exact MonoidalCategory.id_tensorHom_id (C := ModuleCat S) _ _

/-- The pullback tensor comparison is natural in both local systems: pulling back `a ⊗ b` and
then splitting the pullback of the tensor product is splitting first and then pulling back `a` and
`b` separately. This is Mathlib's `Functor.OplaxMonoidal.δ_natural` for the precomposition functor,
stated with `pullback` and `pullbackTensorIso` so that it rewrites against them. -/
@[reassoc]
theorem pullbackTensorIso_hom_naturality {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    {L L' K K' : LocalCoefficientSystem.{w, v₂, w} S Y} (a : L ⟶ L') (b : K ⟶ K') :
    (pullback f).map (a ⊗ₘ b) ≫ (pullbackTensorIso f L' K').hom =
      (pullbackTensorIso f L K).hom ≫ ((pullback f).map a ⊗ₘ (pullback f).map b) := by
  -- `pullback f` is precomposition with `FundamentalGroupoid.map f` and `pullbackTensorIso` is the
  -- inverse tensorator `δ` of that monoidal functor, so this is the naturality of `δ`.
  exact (Functor.OplaxMonoidal.δ_natural
    ((Functor.whiskeringLeft _ _ (ModuleCat.{w} S)).obj (FundamentalGroupoid.map f)) a b).symm

/-- Pulling back a change of coefficients `ε : K ⟶ L ⊗ N` along `g` and then along `f`, followed by
the two pullback tensor comparisons, is pulling it back along `g ∘ f` and splitting there, after
the identifications `(g ∘ f)^* ≅ f^* g^*`. -/
@[reassoc]
theorem pullbackCompIso_hom_app_pullback_map_comp_pullbackTensorIso_hom {X : TopCat.{v₁}}
    {Y : TopCat.{v₂}} {Z : TopCat.{v₃}} (f : C(X, Y)) (g : C(Y, Z))
    {K L N : LocalCoefficientSystem.{w, v₃, w} S Z} (ε : K ⟶ L ⊗ N) :
    (pullbackCompIso f g).hom.app K ≫
        (pullback f).map ((pullback g).map ε ≫ (pullbackTensorIso g L N).hom) ≫
        (pullbackTensorIso f ((pullback g).obj L) ((pullback g).obj N)).hom =
      (pullback (g.comp f)).map ε ≫ (pullbackTensorIso (g.comp f) L N).hom ≫
        ((pullbackCompIso f g).hom.app L ⊗ₘ (pullbackCompIso f g).hom.app N) := by
  rw [Functor.map_comp, Category.assoc, ← pullbackTensorIso_pullbackCompIso, ← Functor.comp_map,
    ← NatTrans.naturality_assoc, Iso.hom_inv_id_app_assoc]

end Tensor

section Homotopy

variable {X : TopCat.{v₁}} {Y : TopCat.{v₂}} {f g : C(X, Y)}

/-- Pullback of local coefficient systems along homotopic maps gives naturally isomorphic
systems.  At a point `x`, the comparison is transport by the path `t ↦ H (t, x)` traced by
the homotopy. -/
def pullbackHomotopyIso (H : f.Homotopy g) :
    pullback (R := R) f ≅ pullback (R := R) g :=
  NatIso.ofComponents
    (fun L ↦ Functor.isoWhiskerRight
      (asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso H)) L)
    (fun η ↦ by
      ext x a
      exact (η.naturality_apply
        ((FundamentalGroupoidFunctor.homotopicMapsNatIso H).app x) a).symm)

/-- At a point, the pullback comparison acts by the local system on the path traced by the
homotopy. -/
@[simp]
theorem pullbackHomotopyIso_hom_app_app (H : f.Homotopy g)
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) (x : FundamentalGroupoid X) :
    ((pullbackHomotopyIso (R := R) H).hom.app L).app x =
      L.map ⟦H.evalAt x.as⟧ := by
  -- As in `pullbackCompIso_hom_app_app`, `(pullback f).obj L` is only definitionally a
  -- whiskered functor, so the whiskered component is matched up to definitional unfolding.
  exact congrArg L.map (FundamentalGroupoidFunctor.homotopicMapsNatIso_app H x)

/-- At a point, the inverse pullback comparison acts by the local system on the reversed path
traced by the homotopy. -/
@[simp]
theorem pullbackHomotopyIso_inv_app_app (H : f.Homotopy g)
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) (x : FundamentalGroupoid X) :
    ((pullbackHomotopyIso (R := R) H).inv.app L).app x =
      L.map ⟦(H.evalAt x.as).symm⟧ := by
  refine Iso.inv_ext (f := ((pullbackHomotopyIso (R := R) H).app L).app x) ?_
  have h : (⟦H.evalAt x.as⟧ ≫ ⟦(H.evalAt x.as).symm⟧ :
      FundamentalGroupoid.mk (f x.as) ⟶ FundamentalGroupoid.mk (f x.as)) = 𝟙 _ :=
    Quotient.sound (Path.Homotopic.trans_symm _)
  rw [Iso.app_hom, Iso.app_hom, pullbackHomotopyIso_hom_app_app]
  exact (L.map_comp _ _).symm.trans ((congrArg L.map h).trans (L.map_id _))

/-- The pullback comparison along a homotopy `H` is the identity on a system pulled back along
`q` when `q` is constant along each path traced by `H`: transport along the image of such a path
is the identification of the fibres at its ends. -/
theorem pullbackHomotopyIso_hom_app_eq_eqToHom {Z : TopCat.{v₃}} (H : f.Homotopy g)
    {M : LocalCoefficientSystem.{u, v₂, w} R Y} (q : C(Y, Z))
    (L : LocalCoefficientSystem.{u, v₃, w} R Z) (hM : M = (pullback q).obj L)
    (hq : ∀ t x, q (H (t, x)) = q (f x)) (h : (pullback f).obj M = (pullback g).obj M) :
    (pullbackHomotopyIso (R := R) H).hom.app M = eqToHom h := by
  subst hM
  ext x : 2
  rw [pullbackHomotopyIso_hom_app_app, eqToHom_app]
  -- Transport in `q*L` along the path traced by `H` is transport in `L` along its image under `q`.
  exact map_mk_eq_eqToHom L ((H.evalAt x.as).map q.continuous) fun t ↦ by simp [hq]

end Homotopy

/-- Evaluation of a local coefficient system at a point of the space. -/
@[expose] def fiberFunctor (R : Type u) [Ring R] (X : TopCat.{v}) (x : X) :
    LocalCoefficientSystem.{u, v, w} R X ⥤ ModuleCat.{w} R :=
  (evaluation _ _).obj (FundamentalGroupoid.mk x)

@[simp]
theorem fiberFunctor_obj (x : X) (L : LocalCoefficientSystem.{u, v, w} R X) :
    (fiberFunctor R X x).obj L = L.obj (FundamentalGroupoid.mk x) :=
  rfl

@[simp]
theorem fiberFunctor_map (x : X) {L K : LocalCoefficientSystem.{u, v, w} R X}
    (η : L ⟶ K) :
    (fiberFunctor R X x).map η = η.app (FundamentalGroupoid.mk x) :=
  rfl

/-- Parallel transport along a path class, as a linear equivalence between the endpoint fibres. -/
def transport {x y : X} (L : LocalCoefficientSystem.{u, v, w} R X)
    (p : Path.Homotopic.Quotient x y) :
    L.obj (FundamentalGroupoid.mk x) ≃ₗ[R] L.obj (FundamentalGroupoid.mk y) :=
  (L.mapIso ((Groupoid.isoEquivHom _ _).symm p)).toLinearEquiv

@[simp]
theorem transport_apply {x y : X} (L : LocalCoefficientSystem.{u, v, w} R X)
    (p : Path.Homotopic.Quotient x y) (a : L.obj (FundamentalGroupoid.mk x)) :
    transport L p a = L.map p a :=
  by simp [transport]

/-- Transport along the constant path is the identity. -/
@[simp]
theorem transport_refl (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    transport L (Path.Homotopic.Quotient.refl x) = LinearEquiv.refl R _ := by
  ext a
  rw [transport_apply, LinearEquiv.refl_apply]
  have h : Path.Homotopic.Quotient.refl x = 𝟙 (FundamentalGroupoid.mk x) :=
    (FundamentalGroupoid.id_eq_path_refl _).symm
  rw [h]
  exact L.map_id_apply _ a

/-- Transport in a constant system is the identity of its fibre, along any path class. -/
@[simp]
theorem transport_constantFunctor (M : ModuleCat.{w} R) {x y : X}
    (p : Path.Homotopic.Quotient x y) :
    transport ((constantFunctor X).obj M) p = LinearEquiv.refl R M := by
  ext a
  rw [transport_apply, constantFunctor_obj_map]
  exact ModuleCat.id_apply M a

/-- Transport along a concatenation of paths is the composite of the two transports. -/
@[simp]
theorem transport_trans {x y z : X} (L : LocalCoefficientSystem.{u, v, w} R X)
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    transport L (p.trans q) = (transport L p).trans (transport L q) := by
  ext a
  exact L.map_comp_apply p q a

/-- Transport along the reversed path is the inverse of transport along the path. -/
@[simp]
theorem transport_symm {x y : X} (L : LocalCoefficientSystem.{u, v, w} R X)
    (p : Path.Homotopic.Quotient x y) :
    transport L p.symm = (transport L p).symm := by
  ext a
  apply (transport L p).injective
  rw [LinearEquiv.apply_symm_apply]
  simp only [transport_apply, ← L.map_comp_apply]
  rw [FundamentalGroupoid.comp_eq, Path.Homotopic.Quotient.symm_trans]
  have h : Path.Homotopic.Quotient.refl y = 𝟙 (FundamentalGroupoid.mk y) :=
    (FundamentalGroupoid.id_eq_path_refl _).symm
  rw [h]
  exact L.map_id_apply _ a

/-- Transport along a path class whose ends are moved by equalities is the transport along the
class, conjugated by the transports along the constant classes that move the ends. -/
theorem transport_cast {a b a' b' : X} (L : LocalCoefficientSystem.{u, v, w} R X)
    (p : Path.Homotopic.Quotient a b) (ha : a' = a) (hb : b' = b) :
    transport L (p.cast ha hb) =
      ((transport L ((Path.Homotopic.Quotient.refl a').cast rfl ha.symm)).trans
        (transport L p)).trans
          (transport L ((Path.Homotopic.Quotient.refl b').cast rfl hb.symm)).symm := by
  subst ha hb
  ext v
  simp

/-- Transport commutes with a morphism of local coefficient systems. -/
theorem transport_naturality {x y : X} {L K : LocalCoefficientSystem.{u, v, w} R X}
    (η : L ⟶ K) (p : Path.Homotopic.Quotient x y)
    (a : L.obj (FundamentalGroupoid.mk x)) :
    η.app (FundamentalGroupoid.mk y) (transport L p a) =
      transport K p (η.app (FundamentalGroupoid.mk x) a) := by
  exact η.naturality_apply p a

open MonoidalCategory in
open scoped TensorProduct in
/-- **Transport in a tensor product** of local coefficient systems is the tensor product of the
transports: on the fibre `L(x) ⊗ K(x)` of the pointwise tensor product, a path class acts on
`a ⊗ b` by acting on `a` and on `b`. -/
theorem transport_tensor_tmul {S : Type w} [CommRing S] {x y : X}
    (L K : LocalCoefficientSystem.{w, v, w} S X) (p : Path.Homotopic.Quotient x y)
    (a : L.obj (FundamentalGroupoid.mk x)) (b : K.obj (FundamentalGroupoid.mk x)) :
    transport (L ⊗ K) p (a ⊗ₜ[S] b) = transport L p a ⊗ₜ[S] transport K p b := by
  -- The pointwise tensor product acts on a path class by the tensor product of the actions.
  exact (transport_apply (L ⊗ K) p (a ⊗ₜ[S] b)).trans
    (ModuleCat.MonoidalCategory.tensorHom_tmul (L.map p) (K.map p) a b)

/-- Pullback transport is transport along the image path. -/
@[simp]
theorem pullback_transport {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w} R Y)
    {x y : X} (p : Path.Homotopic.Quotient x y) :
    transport ((pullback (R := R) f).obj L) p = transport L (p.map f) := by
  ext a
  simp only [transport_apply, pullback_obj_map, FundamentalGroupoid.map_map]
  exact (transport_apply L (p.map f) a).symm

/-- The monodromy representation of a local coefficient system at a basepoint. -/
@[expose] def monodromyRepresentation (L : LocalCoefficientSystem.{u, v, w} R X) (x : X) :
    Representation R (FundamentalGroup X x) (L.obj (FundamentalGroupoid.mk x)) where
  toFun g := (L.map g.asHom).hom
  map_one' := by
    ext a
    simp
  map_mul' g h := by
    ext a
    exact L.map_comp_apply h.asHom g.asHom a

@[simp]
theorem monodromyRepresentation_apply
    (L : LocalCoefficientSystem.{u, v, w} R X) (x : X)
    (g : FundamentalGroup X x) (a : L.obj (FundamentalGroupoid.mk x)) :
    monodromyRepresentation L x g a = L.map g.asHom a :=
  rfl

/-- The monodromy representation of a constant local coefficient system is trivial. -/
@[simp]
theorem constant_monodromyRepresentation (X : TopCat.{v}) (M : ModuleCat.{w} R) (x : X) :
    monodromyRepresentation ((constantFunctor (R := R) X).obj M) x =
      Representation.trivial R (FundamentalGroup X x) M := by
  ext g a
  rfl

/-- Every loop acts by the identity on the fibre of a constant local system. -/
instance isTrivial_monodromyRepresentation_constantFunctor {X : TopCat.{v}} (x : X)
    (M : ModuleCat.{w} R) :
    (monodromyRepresentation ((constantFunctor X).obj M) x).IsTrivial := by
  rw [constant_monodromyRepresentation]
  -- Each group element acts by the identity by definition of Representation.trivial.
  exact ⟨fun _ ↦ rfl⟩

/-- The monodromy representation of a pullback is the monodromy representation at the image
point, restricted along the induced map of fundamental groups. -/
@[simp]
theorem pullback_monodromyRepresentation {X : TopCat.{v₁}} {Y : TopCat.{v₂}}
    (f : C(X, Y)) (L : LocalCoefficientSystem.{u, v₂, w} R Y) (x : X) :
    monodromyRepresentation ((pullback (R := R) f).obj L) x =
      (monodromyRepresentation L (f x)).comp (FundamentalGroup.map f x) :=
  rfl

/-- Transport in a pulled-back system along a loop at `x` is transport in the original system
along the image loop at `y`, after identifying the fibres at `f x = y`. -/
@[reassoc]
theorem pullback_obj_map_comp_eqToHom {X : TopCat.{v₁}} {Y : TopCat.{v₂}} (f : C(X, Y))
    {x : X} {y : Y} (h : f x = y) (L : LocalCoefficientSystem.{u, v₂, w} R Y)
    (γ : FundamentalGroup X x) :
    ((pullback (R := R) f).obj L).map γ.asHom ≫
        eqToHom (show ((pullback (R := R) f).obj L).obj (.mk x) = L.obj (.mk y) from
          congrArg L.obj (congrArg FundamentalGroupoid.mk h)) =
      eqToHom (show ((pullback (R := R) f).obj L).obj (.mk x) = L.obj (.mk y) from
          congrArg L.obj (congrArg FundamentalGroupoid.mk h)) ≫
        L.map (FundamentalGroup.mapOfEq f h γ).asHom := by
  subst h
  simp only [pullback_obj_map, FundamentalGroupoid.map_map, FundamentalGroup.mapOfEq,
    eqToIso_refl, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_ofClass,
    Function.comp_apply, Iso.refl_conj, FundamentalGroup.map_apply_asHom]
  -- Both `eqToHom`s identify the fibre `L.obj ((FundamentalGroupoid.map f).obj x)` with the
  -- definitionally equal `L.obj (FundamentalGroupoid.mk (f x))`, so they are identities.
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A morphism of local coefficient systems induces an intertwining map between the monodromy
representations on each fibre. -/
@[expose] def monodromyMap {L K : LocalCoefficientSystem.{u, v, w} R X}
    (η : L ⟶ K) (x : X) :
    (monodromyRepresentation L x).IntertwiningMap (monodromyRepresentation K x) where
  toLinearMap := (η.app (FundamentalGroupoid.mk x)).hom
  isIntertwining' g := by
    ext a
    exact η.naturality_apply g.asHom a

@[simp]
theorem monodromyMap_apply {L K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K)
    (x : X) (a : L.obj (FundamentalGroupoid.mk x)) :
    monodromyMap η x a = η.app (FundamentalGroupoid.mk x) a :=
  rfl

/-- Evaluation at a basepoint, equipped with monodromy, is a functor from local coefficient
systems to representations of the fundamental group. -/
@[expose] def monodromyFunctor (R : Type u) [Ring R] (X : TopCat.{v}) (x : X) :
    LocalCoefficientSystem.{u, v, w} R X ⥤ Rep.{w} R (FundamentalGroup X x) where
  obj L := Rep.of (monodromyRepresentation L x)
  map η := Rep.ofHom (monodromyMap η x)
  map_id L := by
    ext a
    rfl
  map_comp η θ := by
    ext a
    rfl

@[simp]
theorem monodromyFunctor_obj_V (x : X) (L : LocalCoefficientSystem.{u, v, w} R X) :
    ((monodromyFunctor R X x).obj L).V =
      L.obj (FundamentalGroupoid.mk x) :=
  rfl

@[simp]
theorem monodromyFunctor_obj_ρ (x : X) (L : LocalCoefficientSystem.{u, v, w} R X) :
    ((monodromyFunctor R X x).obj L).ρ = monodromyRepresentation L x :=
  rfl

@[simp]
theorem monodromyFunctor_map_hom (x : X) {L K : LocalCoefficientSystem.{u, v, w} R X}
    (η : L ⟶ K) :
    ((monodromyFunctor R X x).map η).hom = monodromyMap η x :=
  rfl

/-- The underlying linear map of the monodromy of a morphism of local systems is its component
at the basepoint. -/
theorem forget₂_map_monodromyFunctor_map (x : X) {L K : LocalCoefficientSystem.{u, v, w} R X}
    (η : L ⟶ K) :
    (forget₂ (Rep R (FundamentalGroup X x)) (ModuleCat R)).map ((monodromyFunctor R X x).map η) =
      η.app (FundamentalGroupoid.mk x) := by
  ext a
  rw [Rep.forget₂_moduleCat_map, ModuleCat.hom_ofHom,
    Representation.IntertwiningMap.toLinearMap_apply, monodromyFunctor_map_hom]
  -- `rw` cannot use `monodromyMap_apply` here: the coercion is typed by the fibres of
  -- `monodromyFunctor`, which are those of `L` only up to `monodromyFunctor_obj_V`.
  exact monodromyMap_apply η x a

/-- Transport along a path intertwines monodromy after changing the basepoint along that path. -/
@[expose] def basepointChangeEquiv (L : LocalCoefficientSystem.{u, v, w} R X) {x y : X}
    (p : Path x y) :
    (monodromyRepresentation L x).Equiv
      ((monodromyRepresentation L y).comp
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom) :=
  Representation.Equiv.mk (transport L ⟦p⟧) fun g => by
    ext a
    let α := (Groupoid.isoEquivHom (FundamentalGroupoid.mk x)
      (FundamentalGroupoid.mk y)).symm (⟦p⟧ : Path.Homotopic.Quotient x y)
    -- Transport is `L.mapIso α` read as a linear equivalence and the monodromy action is
    -- `L.map`, so the goal is the image under `L` of `α`-conjugation.  Neither `rw` nor `simp`
    -- can bridge those coercions here: once the `Representation.Equiv` and `LinearEquiv`
    -- coercions are peeled off, rewriting with `transport_apply` fails with "the target
    -- expression is not type-correct under the `implicit` transparency level".  This single
    -- `change` states the same goal purely in terms of `L.map`, after which `Functor.map_conj`
    -- and ordinary rewriting finish it.
    change L.map α.hom (L.map g.asHom a) = L.map (α.conj g).asHom (L.map α.hom a)
    rw [L.map_conj]
    simp only [Iso.conj_apply_asHom, ModuleCat.comp_apply, Functor.mapIso_hom, Functor.mapIso_inv,
      Functor.mapEnd_apply_asHom]
    have h : L.map α.inv (L.map α.hom a) = a := by
      rw [← L.map_comp_apply, α.hom_inv_id]
      exact L.map_id_apply _ a
    rw [h]

@[simp]
theorem basepointChangeEquiv_apply (L : LocalCoefficientSystem.{u, v, w} R X) {x y : X}
    (p : Path x y) (a : L.obj (FundamentalGroupoid.mk x)) :
    basepointChangeEquiv L p a = transport L ⟦p⟧ a :=
  rfl

section FiberRightAction

open MulOpposite

variable {X : TopCat.{v}} {x : X}

/-- The right action of the fundamental group on the fiber of a local system: a class acts by the
monodromy of its inverse, so that this is a homomorphism into the opposite endomorphism monoid. -/
def fiberRightAction (L : LocalCoefficientSystem.{u, v, w} R X) :
    FundamentalGroup X x →* (Module.End R (L.obj (FundamentalGroupoid.mk x)))ᵐᵒᵖ where
  toFun g := op (monodromyRepresentation L x g⁻¹)
  map_one' := by rw [inv_one, map_one, op_one]
  map_mul' g h := by rw [mul_inv_rev, map_mul, op_mul]

@[simp]
theorem fiberRightAction_apply (L : LocalCoefficientSystem.{u, v, w} R X)
    (g : FundamentalGroup X x) :
    fiberRightAction L g = op (monodromyRepresentation L x g⁻¹) :=
  (rfl)

/-- **The right action on the fiber of a pullback**: the right action of `π₁(X, x)` on the fiber
`(f^* L)_x = L_{f x}` is that of `π₁(Y, f x)` on the fiber of `L`, along `π₁(f)`. -/
theorem fiberRightAction_pullback {Y : TopCat.{v₂}} (f : C(X, Y))
    (L : LocalCoefficientSystem.{u, v₂, w} R Y) :
    fiberRightAction (x := x) ((pullback (R := R) f).obj L) =
      (fiberRightAction (x := f x) L).comp (FundamentalGroup.map f x) :=
  -- The fibers `(f^* L)_x` and `L_{f x}` agree by definition, which `rw` cannot see through, so
  -- this is the one place where the two right actions are compared up to unfolding.
  MonoidHom.ext fun g ↦ congrArg (fun h ↦ op (monodromyRepresentation L (f x) h))
    (map_inv (FundamentalGroup.map f x) g)

variable {R : Type u} [CommRing R]

/-- The right action of group algebra elements on fibers is natural in the local system. -/
theorem fiberRightAction_lift_naturality {L L' : LocalCoefficientSystem.{u, v, w} R X}
    (φ : L ⟶ L')
    (y : MonoidAlgebra R (FundamentalGroup X x)) (m : L.obj (FundamentalGroupoid.mk x)) :
    (φ.app (FundamentalGroupoid.mk x)).hom
        ((MonoidAlgebra.lift R (Module.End R (L.obj (FundamentalGroupoid.mk x)))ᵐᵒᵖ
          (FundamentalGroup X x) (fiberRightAction L) y).unop m) =
      (MonoidAlgebra.lift R (Module.End R (L'.obj (FundamentalGroupoid.mk x)))ᵐᵒᵖ
        (FundamentalGroup X x) (fiberRightAction L') y).unop
        ((φ.app (FundamentalGroupoid.mk x)).hom m) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp [hy, hz]
  | single g r =>
    simp [MonoidAlgebra.lift_single]

end FiberRightAction

end LocalCoefficientSystem

end TauCeti

open CategoryTheory


namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {Y Y' Y'' : TopCat.{v}} (g : Y ⟶ Y') (g' : Y' ⟶ Y'')
  {K J : LocalCoefficientSystem.{u, v, w} R Y} {L N : LocalCoefficientSystem.{u, v, w} R Y'}
  {P : LocalCoefficientSystem.{u, v, w} R Y''}

section Square

variable {g} {A A' : TopCat.{v}} {i : A ⟶ Y} {i' : A' ⟶ Y'} {r : A ⟶ A'}

/-- The two iterated pullbacks around a commuting square are canonically isomorphic. -/
def pullbackSquareIso (w : r ≫ i' = i ≫ g) (L : LocalCoefficientSystem.{u, v, w} R Y') :
    (pullback i.hom).obj ((pullback g.hom).obj L) ≅
      (pullback r.hom).obj ((pullback i'.hom).obj L) :=
  ((pullbackCompIso i.hom g.hom).app L).symm ≪≫
    eqToIso (congrArg (fun g : A ⟶ Y' ↦
      (pullback g.hom).obj L) w.symm) ≪≫
    (pullbackCompIso r.hom i'.hom).app L

lemma pullbackSquareIso_def (w : r ≫ i' = i ≫ g) (L : LocalCoefficientSystem.{u, v, w} R Y') :
    pullbackSquareIso w L =
      ((pullbackCompIso i.hom g.hom).app L).symm ≪≫
        eqToIso (congrArg (fun g : A ⟶ Y' ↦
          (pullback g.hom).obj L) w.symm) ≪≫
        (pullbackCompIso r.hom i'.hom).app L := (rfl)

/-- For a commutative square `r ≫ i' = i ≫ g` of spaces, a map of coefficients `η : g*L ⟶ K`
restricts to a map `r*(i'*L) ⟶ i*K` of the pulled back systems. -/
def pullbackSquareMap (w : r ≫ i' = i ≫ g) (η : (pullback g.hom).obj L ⟶ K) :
    (pullback r.hom).obj ((pullback i'.hom).obj L) ⟶ (pullback i.hom).obj K :=
  (pullbackSquareIso w L).inv ≫ (pullback i.hom).map η

@[simp]
lemma pullbackSquareMap_id (w : r ≫ i' = i ≫ g) (L : LocalCoefficientSystem.{u, v, w} R Y') :
    pullbackSquareMap w (𝟙 ((pullback g.hom).obj L)) = (pullbackSquareIso w L).inv := by
  rw [pullbackSquareMap, CategoryTheory.Functor.map_id, Category.comp_id]

/-- The restriction of `η` along a square is its pullback along `i`, after the identification of the
two iterated pullbacks of `L` given by the square. -/
lemma pullbackSquareMap_eq_eqToHom_comp (w : r ≫ i' = i ≫ g) (η : (pullback g.hom).obj L ⟶ K) :
    pullbackSquareMap w η =
      eqToHom ((pullback_obj_comp r.hom i'.hom L).symm.trans
          (congrArg (fun h : A ⟶ Y' ↦ (pullback h.hom).obj L) w)) ≫
        (pullbackCompIso i.hom g.hom).hom.app L ≫ (pullback i.hom).map η := by
  simp only [pullbackSquareMap, pullbackSquareIso_def, Iso.trans_inv, Iso.symm_inv,
    eqToIso.inv, Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [← cancel_epi ((pullbackCompIso r.hom i'.hom).hom.app L), Iso.hom_inv_id_app_assoc,
    pullbackCompIso_hom_app_eq_eqToHom r.hom i'.hom L, eqToHom_trans_assoc]

/-- On a fibre, restriction transports along the square and then applies the coefficient map. -/
@[simp]
lemma pullbackSquareMap_app (w : r ≫ i' = i ≫ g) (η : (pullback g.hom).obj L ⟶ K)
    (a : FundamentalGroupoid A) :
    (pullbackSquareMap w η).app a =
      eqToHom (congrArg (fun F ↦ F.obj a)
        ((pullback_obj_comp r.hom i'.hom L).symm.trans
          (congrArg (fun h : A ⟶ Y' ↦ (pullback h.hom).obj L) w))) ≫
        η.app ((FundamentalGroupoid.map i.hom).obj a) := by
  simp only [pullbackSquareMap_eq_eqToHom_comp, NatTrans.comp_app, eqToHom_app,
    pullbackCompIso_hom_app_app,
    pullback_map_app]
  -- The two iterated pullbacks have definitionally equal fibres at a.
  exact congrArg (_ ≫ ·) (Category.id_comp _)

@[simp]
lemma pullbackSquareIso_hom_app (w : r ≫ i' = i ≫ g) (L : LocalCoefficientSystem.{u, v, w} R Y')
    (a : FundamentalGroupoid A) :
    (pullbackSquareIso w L).hom.app a =
      eqToHom (Functor.congr_obj (congrArg (fun h : A ⟶ Y' ↦
        (pullback h.hom).obj L) w.symm) a) := by
  simp only [pullbackSquareIso_def,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    eqToIso.hom, eqToHom_app, Iso.app_hom, Iso.app_inv,
    pullbackCompIso_hom_app_app,
    pullbackCompIso_inv_app_app]
  -- The identities are stated on composites of whiskered functors, which match the `eqToHom`
  -- only up to unfolding.
  exact (Category.id_comp _).trans (Category.comp_id _)

@[simp]
lemma pullbackSquareIso_inv_app (w : r ≫ i' = i ≫ g) (L : LocalCoefficientSystem.{u, v, w} R Y')
    (a : FundamentalGroupoid A) :
    (pullbackSquareIso w L).inv.app a =
      eqToHom (Functor.congr_obj (congrArg (fun h : A ⟶ Y' ↦
        (pullback h.hom).obj L) w) a) := by
  simp only [pullbackSquareIso_def,
    Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    eqToIso.inv, eqToHom_app, Iso.app_hom, Iso.app_inv,
    pullbackCompIso_hom_app_app,
    pullbackCompIso_inv_app_app]
  -- The identities are stated on composites of whiskered functors, which match the `eqToHom`
  -- only up to unfolding.
  exact (Category.comp_id _).trans (Category.id_comp _)


@[reassoc]
lemma pullbackSquareMap_comp (w : r ≫ i' = i ≫ g) (η : (pullback g.hom).obj L ⟶ K)
    (θ : K ⟶ J) :
    pullbackSquareMap w η ≫ (pullback i.hom).map θ = pullbackSquareMap w (η ≫ θ) := by
  rw [pullbackSquareMap, pullbackSquareMap, Functor.map_comp, Category.assoc]

@[reassoc]
lemma comp_pullbackSquareMap (w : r ≫ i' = i ≫ g) (θ : N ⟶ L)
    (η : (pullback g.hom).obj L ⟶ K) :
    (pullback r.hom).map ((pullback i'.hom).map θ) ≫ pullbackSquareMap w η =
      pullbackSquareMap w ((pullback g.hom).map θ ≫ η) := by
  ext a : 2
  simp only [NatTrans.comp_app, pullbackSquareMap, pullbackSquareIso_inv_app, pullback_map_app,
    ← Category.assoc]
  have h := θ.naturality (eqToHom
    (congrArg (fun h : A ⟶ Y' ↦ (FundamentalGroupoid.map h.hom).obj a) w))
  rw [eqToHom_map, eqToHom_map] at h
  -- The iterated pullback fibres at a are definitionally the fibres of N and L
  -- at the image of a under the composite.
  exact congrArg (· ≫ η.app ((FundamentalGroupoid.map i.hom).obj a)) h.symm

/-- The restriction of an isomorphism `g*L ⟶ K` along a square is an isomorphism. -/
instance (w : r ≫ i' = i ≫ g) (η : (pullback g.hom).obj L ⟶ K) [IsIso η] :
    IsIso (pullbackSquareMap w η) := by
  rw [pullbackSquareMap]
  infer_instance


end Square

end TauCeti.LocalCoefficientSystem
