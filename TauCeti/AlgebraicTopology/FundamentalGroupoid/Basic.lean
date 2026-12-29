/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.CategoryTheory.IsConnected

/-!
# Basic results on fundamental groupoids

This file records basic facts about fundamental groupoids: over a path-connected space every pair
of objects is joined by a morphism so the fundamental groupoid is connected as a category, and
when comparing the fundamental groupoid of a space with those of its subspaces, the functor
induced by a continuous map is injective on objects exactly when the map is injective (as
`CategoryTheory.Subgroupoid.im` requires), membership of a path class in a subgroupoid is
unchanged by transporting its endpoints along equalities, a path that stays at its start has the
class of an identity, paths that agree at every time have the same class, and the induced functor
of a composite acts on a single morphism as the composite of the induced functors, and the
functor induced by a map into a product acts on path classes componentwise, in particular along a
slice inclusion. The inverse of the class of a path is the class of the reversed path, and
following the class of a path by an `eqToHom` is the class of the cast path.

## Main declarations

* `FundamentalGroupoid.nonempty_hom`, `FundamentalGroupoid.instIsConnected`: the fundamental
  groupoid of a path-connected space has nonempty hom-sets and is connected as a category.
* `ContinuousMap.fundamentalGroupoid_map_obj_injective_iff`: the functor of fundamental groupoids
  induced by a continuous map is injective on objects if and only if the map is injective.
* `Path.Homotopic.Quotient.cast_mem_arrows_iff`: membership of a path class in a
  subgroupoid of the fundamental groupoid is unchanged by casting its endpoints along equalities.
* `Path.Homotopic.Quotient.mk_eq_eqToHom_of_forall_apply_eq`: a path that stays at its start has
  the class of an identity, read along the equality of its endpoints.
* `Path.Homotopic.Quotient.eqToHom_comp_mk_eq_mk_of_forall_apply_eq`: two paths that agree at
  every time have the same class, read along the equality of their starting points.
* `FundamentalGroupoid.map_comp_map`: the morphism-level form of `FundamentalGroupoid.map_comp`.
* `FundamentalGroupoid.map_prodMk_map_mk`: the functor induced by a map into a product carries
  the class of a path to the class of the product of its two component paths.
* `FundamentalGroupoid.map_const_prodMk_id_map_mk`: the slice inclusion `y ↦ (x, y)` carries the
  class of a path `γ` to the class of the path `t ↦ (x, γ t)`.
* `FundamentalGroupoid.fromPath_naturality_eqToHom`: naturality of `fromPath` up to `eqToHom`
  along a continuous map carrying one path to another.
* `Path.fromPath_mk_trans` identifies path concatenation with composition of arrows.
* `FundamentalGroupoid.inv_fromPath_mk`, `FundamentalGroupoid.fromPath_mk_comp_eqToHom`: the
  inverse of the class of a path, and the class of a path followed by an `eqToHom`, are classes
  of the reversed and of the cast path.
* `FundamentalGroupoidFunctor.homotopicMapsNatIso_app`: the component at `x` of the natural
  isomorphism induced by a homotopy is the class of its trace at `x`.
-/

public section

open CategoryTheory

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The component at `x` of the natural isomorphism `homotopicMapsNatIso H` induced by a homotopy
`H` is the class of the trace `H.evalAt x.as` of the homotopy at `x`. -/
@[simp]
lemma FundamentalGroupoidFunctor.homotopicMapsNatIso_app {f₀ f₁ : C(X, Y)}
    (H : f₀.Homotopy f₁) (x : FundamentalGroupoid X) :
    (FundamentalGroupoidFunctor.homotopicMapsNatIso H).app x = ⟦H.evalAt x.as⟧ :=
  rfl

namespace Path.Homotopic.Quotient

/-- Membership of a path class in a subgroupoid of the fundamental groupoid is unchanged by
casting its endpoints along equalities. -/
@[simp]
theorem cast_mem_arrows_iff {S : Subgroupoid (FundamentalGroupoid X)} {a b a' b' : X}
    (q : Path.Homotopic.Quotient a b) (ha : a' = a) (hb : b' = b) :
    (q.cast (x' := a') (y' := b') ha hb : FundamentalGroupoid.mk a' ⟶ FundamentalGroupoid.mk b') ∈
        S.arrows (FundamentalGroupoid.mk a') (FundamentalGroupoid.mk b') ↔
      (q : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) ∈
        S.arrows (FundamentalGroupoid.mk a) (FundamentalGroupoid.mk b) := by
  subst ha hb
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- A path whose points all equal its start has the class of an identity, read along the
equality of its endpoints. -/
theorem mk_eq_eqToHom_of_forall_apply_eq {X : Type*} [TopologicalSpace X] {a b : X}
    (p : Path a b) (h : ∀ r, p r = a) :
    (Path.Homotopic.Quotient.mk p : _root_.FundamentalGroupoid.mk a ⟶
        _root_.FundamentalGroupoid.mk b) =
      eqToHom (congrArg _root_.FundamentalGroupoid.mk ((h 1).symm.trans p.target)) := by
  obtain rfl : b = a := p.target.symm.trans (h 1)
  obtain rfl : p = Path.refl _ := Path.ext (funext h)
  rw [eqToHom_refl]
  exact (_root_.FundamentalGroupoid.id_eq_path_refl _).symm

/-- Two paths to the same point which start at equal points and agree at every time have the same
class, read along the equality of their starting points. -/
theorem eqToHom_comp_mk_eq_mk_of_forall_apply_eq {X : Type*} [TopologicalSpace X] {a a' b : X}
    (h : a = a') (γ : Path a' b) (γ' : Path a b) (hγ : ∀ t, γ t = γ' t) :
    eqToHom (congrArg _root_.FundamentalGroupoid.mk h) ≫
        (Path.Homotopic.Quotient.mk γ : _root_.FundamentalGroupoid.mk a' ⟶
          _root_.FundamentalGroupoid.mk b) =
      (Path.Homotopic.Quotient.mk γ' : _root_.FundamentalGroupoid.mk a ⟶
        _root_.FundamentalGroupoid.mk b) := by
  subst h
  rw [eqToHom_refl, Category.id_comp, Path.ext (funext hγ)]

end Path.Homotopic.Quotient

/-- The arrow of the fundamental groupoid represented by the concatenation of two paths is
the composite of the arrows they represent. -/
theorem Path.fromPath_mk_trans {a b c : X} (p : Path a b) (q : Path b c) :
    FundamentalGroupoid.fromPath (.mk (p.trans q)) =
      FundamentalGroupoid.fromPath (.mk p) ≫ FundamentalGroupoid.fromPath (.mk q) := by
  rw [FundamentalGroupoid.comp_eq]
  exact Path.Homotopic.Quotient.mk_trans p q

namespace FundamentalGroupoid

/-- In the fundamental groupoid of a path-connected space every object receives a morphism from
every other one, so the groupoid is connected. -/
theorem nonempty_hom [PathConnectedSpace X] (x y : FundamentalGroupoid X) : Nonempty (x ⟶ y) :=
  ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x.as y.as)⟩

/-- The fundamental groupoid of a path-connected space is connected as a category. -/
instance instIsConnected [PathConnectedSpace X] :
    CategoryTheory.IsConnected (FundamentalGroupoid X) :=
  zigzag_isConnected fun x y ↦ .of_hom (nonempty_hom x y).some

/-- The morphism-level form of `FundamentalGroupoid.map_comp`. The source and target of the two
sides agree definitionally, so unlike the equality of functors this form needs no `eqToHom`. -/
theorem map_comp_map (g : C(Y, Z)) (f : C(X, Y)) {a b : FundamentalGroupoid X} (p : a ⟶ b) :
    (map (g.comp f)).map p = (map g).map ((map f).map p) := by
  simp only [map_map]
  exact Path.Homotopic.Quotient.map_comp

/-- The functor induced by a map `x ↦ (f x, g x)` into a product carries the class of a path `γ`
to the class of the product of the paths `f ∘ γ` and `g ∘ γ`. -/
theorem map_prodMk_map_mk (f : C(X, Y)) (g : C(X, Z)) {a b : X} (γ : Path a b) :
    (map (f.prodMk g)).map (Path.Homotopic.Quotient.mk γ : mk a ⟶ mk b) =
      (Path.Homotopic.Quotient.mk ((γ.map f.continuous).prod (γ.map g.continuous)) :
        mk (f a, g a) ⟶ mk (f b, g b)) := by
  -- Pointwise, both paths are `t ↦ (f (γ t), g (γ t))`. `simp` does not rewrite with
  -- `Path.map_coe` at the map `f.prodMk g`, so that step is done by hand.
  have h : ⇑(γ.map (f.prodMk g).continuous) =
      ⇑((γ.map f.continuous).prod (γ.map g.continuous)) := by
    rw [Path.map_coe]
    funext t
    simp
  rw [map_map, ← Path.Homotopic.Quotient.mk_map]
  exact congrArg _ (Path.ext h)

/-- The slice inclusion `y ↦ (x, y)` carries the class of a path `γ` to the class of the path
`t ↦ (x, γ t)`. -/
theorem map_const_prodMk_id_map_mk (x : X) {a b : Y} (γ : Path a b) :
    (map ((ContinuousMap.const Y x).prodMk (ContinuousMap.id Y))).map
        (Path.Homotopic.Quotient.mk γ : mk a ⟶ mk b) =
      (Path.Homotopic.Quotient.mk ((Path.refl x).prod γ) : mk (x, a) ⟶ mk (x, b)) := by
  -- The first component path is the constant path at `x` and the second is `γ` itself. As in
  -- `map_prodMk_map_mk`, `simp` does not rewrite with `Path.map_coe` at the constant map.
  have h : ⇑(γ.map (ContinuousMap.const Y x).continuous) = ⇑(Path.refl x) := by
    rw [Path.map_coe]
    funext t
    simp
  rw [map_prodMk_map_mk]
  exact congrArg _ (congrArg₂ Path.prod (Path.ext h) (Path.map_id γ))

/-- Naturality of `FundamentalGroupoid.fromPath` up to `eqToHom` when a continuous map `φ` pushes
a path `p` forward to `q` up to `Path.cast`. -/
lemma fromPath_naturality_eqToHom {A : Type*} [TopologicalSpace A] {B : Type*}
    [TopologicalSpace B] {φ : C(A, B)} {a₁ a₂ : A} {b₁ b₂ : B} (h₁ : φ a₁ = b₁)
    (h₂ : φ a₂ = b₂) (p : Path a₁ a₂) (q : Path b₁ b₂)
    (hpq : q = (p.map φ.continuous).cast h₁.symm h₂.symm) :
    fromPath (.mk q) ≫ eqToHom (_root_.FundamentalGroupoid.ext h₂.symm) =
      eqToHom (_root_.FundamentalGroupoid.ext h₁.symm) ≫ (map φ).map (fromPath (.mk p)) := by
  rw [hpq, Path.Homotopic.Quotient.mk_cast]
  exact (comp_eqToHom_iff _ _ _).2 <|
    ((Category.assoc _ _ _).trans
      (conj_eqToHom (p := .mk (p.map φ.continuous)) h₁.symm h₂.symm)).symm

/-- The inverse of the class of a path in the fundamental groupoid is the class of the reversed
path. -/
theorem inv_fromPath_mk {a b : X} (p : Path a b) :
    inv (fromPath (Path.Homotopic.Quotient.mk p)) =
      fromPath (Path.Homotopic.Quotient.mk p.symm) :=
  -- The groupoid inverse of the fundamental groupoid is reversal of paths by definition.
  (Groupoid.inv_eq_inv _).symm

/-- Following the class of a path by the `eqToHom` of an equality of its end gives the class of
the path cast along that equality. -/
theorem fromPath_mk_comp_eqToHom {a b b' : X} (p : Path a b) (h : b = b') :
    fromPath (Path.Homotopic.Quotient.mk p) ≫ eqToHom (congrArg _root_.FundamentalGroupoid.mk h) =
      fromPath (Path.Homotopic.Quotient.mk (p.cast rfl h.symm)) := by
  subst h
  simp

end FundamentalGroupoid

namespace ContinuousMap

/-- The functor between fundamental groupoids induced by a continuous map is injective on objects
if and only if the map is injective. -/
@[simp]
theorem fundamentalGroupoid_map_obj_injective_iff (f : C(X, Y)) :
    Function.Injective (FundamentalGroupoid.map f).obj ↔ Function.Injective f := by
  -- On objects, `map f` is `f` conjugated by the equivalence `FundamentalGroupoid.equiv`.
  have h : (FundamentalGroupoid.map f).obj =
      (FundamentalGroupoid.equiv Y).symm ∘ f ∘ FundamentalGroupoid.equiv X := by
    ext x
    simp
  rw [h, EquivLike.comp_injective, EquivLike.injective_comp]

end ContinuousMap
