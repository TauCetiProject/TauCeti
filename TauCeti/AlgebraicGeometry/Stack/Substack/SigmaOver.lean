/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.SigmaOver
public import TauCeti.AlgebraicGeometry.Stack.Substack
public import TauCeti.CategoryTheory.Bicategory.Functor.SigmaOver.Map
import TauCeti.AlgebraicGeometry.Stack.Substack.Subscheme

/-!
# Substacks of a stack over a scheme

Let `F` be a groupoid-valued fppf stack on the schemes over `S`, and `sigmaOver F` the stack on all
schemes of pairs of a morphism `T ⟶ S` and an object of `F` over it. A property `P` of the objects
of `F` which is stable under pullback, invariant under isomorphism and local for the fppf topology
defines a substack of `sigmaOver F`. This file shows that this substack is closed if and only if `P`
is a closed condition on families over affine schemes over `S`.

## Main declarations

* `TauCeti.AlgebraicGeometry.Substack.ofObjectProperty`: the substack of `sigmaOver F` of the
  objects with `P`;
* `TauCeti.AlgebraicGeometry.Substack.isClosed_ofObjectProperty_iff`: the criterion for it to be
  closed;
* `TauCeti.AlgebraicGeometry.Substack.comap_ofObjectProperty`: compatibility with inverse images.

## References

* [Stacks Project, Chapter 100, Section 100.9](https://stacks.math.columbia.edu/tag/04YK)
-/

public section

universe u

open CategoryTheory Opposite Bicategory
open _root_.AlgebraicGeometry (Scheme IsAffine)

namespace TauCeti.AlgebraicGeometry.Substack

open StackInGroupoids (sigmaOver)
open Pseudofunctor.sigmaOver (Obj mapStrongTrans pullId vert_rfl)

noncomputable section

variable {S : Scheme.{u}} {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  [∀ T, IsGroupoid (F.obj T)] [F.IsStack (Scheme.fppfTopology.over S)]
  [∀ T, IsGroupoid (G.obj T)] [G.IsStack (Scheme.fppfTopology.over S)]

omit [∀ T, IsGroupoid (F.obj T)] [F.IsStack (Scheme.fppfTopology.over S)] in
/-- A morphism `r : T' ⟶ T` over `S` and the morphism `sigmaOver.lift r.left T.hom`, whose source is
`T'` with the structure morphism `r.left ≫ T.hom`, define pullbacks with the same properties. -/
private lemma prop_map_lift_iff (P : F.ObjectProperty) [P.IsClosedUnderMapObj]
    [P.IsClosedUnderIsomorphisms] {T T' : Over S} (r : T' ⟶ T) (x : F.obj (.mk (op T))) :
    P.prop _ ((F.map (Pseudofunctor.sigmaOver.lift r.left T.hom).op.toLoc).toFunctor.obj x) ↔
      P.prop _ ((F.map r.op.toLoc).toFunctor.obj x) := by
  let e : Over.mk (r.left ≫ T.hom) ⟶ T' := Over.homMk (𝟙 _)
  let e' : T' ⟶ Over.mk (r.left ≫ T.hom) := Over.homMk (𝟙 _)
  have he : e ≫ r = Pseudofunctor.sigmaOver.lift r.left T.hom := by ext; exact Category.id_comp _
  have he' : e' ≫ Pseudofunctor.sigmaOver.lift r.left T.hom = r := by ext; exact Category.id_comp _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := (P.prop_map_comp_iff (Pseudofunctor.sigmaOver.lift r.left T.hom) e' x).mpr
      (P.map_obj h _)
    rwa [he'] at this
  · have := (P.prop_map_comp_iff r e x).mpr (P.map_obj h _)
    rwa [he] at this

/-- The substack of `sigmaOver F` of the pairs of a morphism `T ⟶ S` and an object of `F` over it
with the property `P`. -/
def ofObjectProperty (P : F.ObjectProperty) [P.IsClosedUnderMapObj] [P.IsClosedUnderIsomorphisms]
    [P.IsLocal (Scheme.fppfTopology.over S)] : Substack (sigmaOver F) where
  -- The fibre of `(sigmaOver F).toSchPseudofunctor` over `T` is `Obj F T` by definition
  -- (`sigmaOver_toSchPseudofunctor`), and the object of `F` in the pullback of `x` along `g` is the
  -- pullback of `x.fiber` along `lift g x.base` (`map_obj_fiber`). The fields below use both.
  prop T := fun x : Obj F T.as.unop ↦ P.prop _ x.fiber
  isClosedUnderMapObj := ⟨fun {_ _ x} hx g ↦
    P.map_obj hx (Pseudofunctor.sigmaOver.lift g.as.unop (Obj.base x)).op.toLoc⟩
  isClosedUnderIsomorphisms := ⟨fun T ↦ ⟨fun {x y} (e : (x : Obj F T.as.unop) ≅ y) hx ↦ by
    obtain ⟨a, x⟩ := x
    obtain ⟨b, y⟩ := y
    obtain rfl : a = b := Pseudofunctor.sigmaOver.Hom.base_eq e.hom
    exact (P.prop _).prop_of_iso
      (asIso (Pseudofunctor.sigmaOver.Hom.fiber e.hom) ≪≫ pullId F _ (vert_rfl a) y) hx⟩⟩
  isLocal := ⟨fun {T x R} hR h ↦ by
    refine Pseudofunctor.ObjectProperty.IsLocal.prop_of_covering (P := P)
      (J := Scheme.fppfTopology.over S) (R := (Sieve.overEquiv (Over.mk (Obj.base x))).symm R)
      ((GrothendieckTopology.mem_over_iff _ _).mpr
        (((Sieve.overEquiv (Over.mk (Obj.base x))).apply_symm_apply R).symm ▸ hR)) fun V f hf ↦ ?_
    exact (prop_map_lift_iff P f _).mp (h f.left ((Sieve.overEquiv_symm_iff _ _).1 hf))⟩

variable (P : F.ObjectProperty) [P.IsClosedUnderMapObj] [P.IsClosedUnderIsomorphisms]
  [P.IsLocal (Scheme.fppfTopology.over S)]

/-- A pair belongs to the substack given by `P` if and only if its object of `F` has `P`. -/
@[simp]
lemma ofObjectProperty_prop_iff {T : Scheme.{u}}
    (x : (sigmaOver F).toSchPseudofunctor.obj (.mk (op T))) :
    (ofObjectProperty P).prop _ x ↔ P.prop _ (Obj.fiber x) := Iff.rfl

/-- The pullback of a pair along `r` belongs to the substack given by `P` if and only if the
pullback of its object of `F` along `sigmaOver.lift r _` has `P`. -/
private lemma ofObjectProperty_prop_map_iff {T T' : Scheme.{u}} (r : T' ⟶ T)
    (x : (sigmaOver F).toSchPseudofunctor.obj (.mk (op T))) :
    (ofObjectProperty P).prop _
        (((sigmaOver F).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj x) ↔
      P.prop _ ((F.map (Pseudofunctor.sigmaOver.lift r (Obj.base x)).op.toLoc).toFunctor.obj
        (Obj.fiber x)) :=
  -- The object of `F` in the pullback is the pullback on the right by definition (`map_obj_fiber`).
  ofObjectProperty_prop_iff P _

/-- The substack given by `P` is contained in the one given by `Q` if `P` implies `Q`. -/
lemma ofObjectProperty_le_iff {Q : F.ObjectProperty} [Q.IsClosedUnderMapObj]
    [Q.IsClosedUnderIsomorphisms] [Q.IsLocal (Scheme.fppfTopology.over S)] :
    ofObjectProperty P ≤ ofObjectProperty Q ↔ ∀ T, P.prop T ≤ Q.prop T :=
  ⟨fun h T x hx ↦ le_iff.1 h (T := T.as.unop.left) ⟨T.as.unop.hom, x⟩ hx, fun h ↦
    le_iff.2 fun _ _ hx ↦ h _ _ hx⟩

/-- **Closed substacks of a stack over `S`.** The substack given by `P` is closed if and only if,
for every object `x` of `F` over an affine scheme `T` over `S`, there is a closed subscheme of `T`
through which a morphism `T' ⟶ T` factors exactly when the pullback of `x` to `T'` has `P`. -/
theorem isClosed_ofObjectProperty_iff : (ofObjectProperty P).IsClosed ↔
    ∀ ⦃T : Over S⦄ [IsAffine T.left] (x : F.obj (.mk (op T))), ∃ K : T.left.IdealSheafData,
      ∀ ⦃T' : Over S⦄ (r : T' ⟶ T),
        P.prop _ ((F.map r.op.toLoc).toFunctor.obj x) ↔ K ≤ r.left.ker := by
  rw [isClosed_iff_forall_exists_le_ker]
  refine ⟨fun h T _ x ↦ ?_, fun h T (_ : IsAffine T) x ↦ ?_⟩
  · -- The pair `(T.hom, x)` is an object of `sigmaOver F` over `T.left` by definition of its fibres.
    let z : Obj F T.left := ⟨T.hom, x⟩
    obtain ⟨K, hK⟩ := h (T := T.left) z
    exact ⟨K, fun T' r ↦ (prop_map_lift_iff P r x).symm.trans
      ((ofObjectProperty_prop_map_iff P r.left z).symm.trans (hK r.left))⟩
  · have : IsAffine (Over.mk (Obj.base x)).left := ‹IsAffine T›
    obtain ⟨K, hK⟩ := h (T := Over.mk (Obj.base x)) (Obj.fiber x)
    exact ⟨K, fun T' r ↦ (ofObjectProperty_prop_map_iff P r x).trans
      (hK (Pseudofunctor.sigmaOver.lift r (Obj.base x)))⟩

/-- Taking the substack given by a property is compatible with inverse images along morphisms of
stacks over `S`. -/
lemma comap_ofObjectProperty (η : Pseudofunctor.StrongTrans G F) :
    (ofObjectProperty P).comap (X := sigmaOver F) (Y := sigmaOver G) (mapStrongTrans η) =
      ofObjectProperty (P.inverseImage η) :=
  -- By `mapFiber_obj_fiber`, the object of `F` in the image of `(a, x)` under `mapStrongTrans η` is
  -- `η x`. Both sides are propositions on this object, whose type depends on `a`.
  Substack.ext fun _ x ↦ (comap_prop_iff (X := sigmaOver F) (Y := sigmaOver G) _ _ _).trans <|
    (ofObjectProperty_prop_iff P _).trans <| (P.inverseImage_prop_iff η (Obj.fiber x)).symm.trans
      (ofObjectProperty_prop_iff (P.inverseImage η) x).symm

end

end TauCeti.AlgebraicGeometry.Substack
