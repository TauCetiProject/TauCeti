/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
public import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.EqualizerCarrier

/-!
# The open locus of agreement of two level structures

Suppose the fibre of a moduli problem over an elliptic curve `E/S` is represented by an
unramified `S`-scheme. Two level structures on `E/S` that agree at a geometric point of `S`
then agree on an open neighbourhood of its image.

For example, if a change of basis carries one marking to another at a geometric point,
the same change of basis works throughout such a neighbourhood. This lets one compare
local markings on overlaps when gluing invariants that are independent of the chosen basis.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {P : ModuliProblem B} (X : EllObj B)

/-- Suppose the fibre of `P` over `X = (E/S)` is represented by a scheme `Z` that is formally
unramified and locally of finite type over `S`. For any two level structures `a` and `c` on `X`,
there is an open subset `U` of `S` such that `a` and `c` agree after base change along
`f : T ⟶ S` if and only if the image of `f` lies in `U`. -/
theorem exists_open_map_eq_iff {Z : Over X.base} (R : (P.fibre X).RepresentableBy Z)
    [FormallyUnramified Z.hom] [LocallyOfFiniteType Z.hom] (a c : P.obj (op X)) :
    ∃ U : X.base.Opens, ∀ {T : Scheme.{u}} (f : T ⟶ X.base),
      P.map (X.baseChangeFunctorHom (Over.mk f)).op a =
        P.map (X.baseChangeFunctorHom (Over.mk f)).op c ↔ Set.range f ⊆ U := by
  let S := Over.mk (𝟙 X.base)
  let s (a : P.obj (op X)) : S ⟶ Z :=
    R.homEquiv.symm (P.map (X.baseChangeFunctorHom S).op a)
  let t {T : Scheme.{u}} (f : T ⟶ X.base) : Over.mk f ⟶ S := Over.homMk f (by simp [S])
  have hequiv {T : Scheme.{u}} (f : T ⟶ X.base) (a : P.obj (op X)) :
      t f ≫ s a = R.homEquiv.symm (P.map (X.baseChangeFunctorHom (Over.mk f)).op a) := by
    refine (R.comp_homEquiv_symm (P.map (X.baseChangeFunctorHom S).op a) (t f)).trans ?_
    apply congrArg R.homEquiv.symm
    simp only [fibre_map, Quiver.Hom.unop_op]
    -- After fibre_map the argument still has a fibre object as its type. Expose the
    -- definitionally equal P-object so that map_comp_apply can match both maps.
    change P.map (X.baseChangeFunctor.map (t f)).op (P.map (X.baseChangeFunctorHom S).op a) = _
    rw [← Functor.map_comp_apply, ← op_comp,
      EllObj.baseChangeFunctor_map_baseChangeFunctorHom]
  refine ⟨(equalizer.ι (s a) (s c)).left.opensRange, fun {T} f ↦ ?_⟩
  refine Iff.trans ?_ (comp_left_eq_iff_range_subset_equalizer (s a) (s c) f)
  have h : t f ≫ s a = t f ≫ s c ↔ f ≫ (s a).left = f ≫ (s c).left :=
    ⟨fun h ↦ congrArg Over.Hom.left h, fun h ↦ Over.OverMorphism.ext h⟩
  refine Iff.trans ?_ h
  rw [hequiv, hequiv]
  exact R.homEquiv.symm.injective.eq_iff.symm

end TauCeti.AlgebraicGeometry.ModuliProblem
