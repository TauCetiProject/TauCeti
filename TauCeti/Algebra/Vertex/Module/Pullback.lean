/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.Hom
public import TauCeti.Algebra.Vertex.Hom

/-!
# Restriction of weak modules along vertex-algebra morphisms

A morphism of formal vertex algebras pulls back a full weak module by composing its
state–field correspondence with the morphism. The vacuum and module Jacobi identities
are transported through preservation of the vacuum and every state product. The underlying
module and its fields are unchanged. Weak-module morphisms restrict by the same linear map,
and this operation preserves their identities and compositions.

The full weak-module identity and all-mode morphisms follow Fedor K. Popov's formalization
of Leonardo Rastelli's VOA mathematics, `VOA/Modules/WeakModule.lean` at revision
faedf8eb9e3fe275d3ac09e645aac694e496e965. Change of vertex algebra is a derived extension
using the destination's canonical morphisms; no conformal or grading data is required.
-/

public section

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {R V W U M N P : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  {A : FormalVertexAxioms R V} {C : FormalVertexAxioms R W}
  {D : FormalVertexAxioms R U}

/-- Restrict a full weak module along a morphism of formal vertex algebras. -/
def pullback (B : C.WeakModule M) (f : A.Hom C) : A.WeakModule M where
  field := B.field.comp f.toLinearMap
  field_vacuum := by
    simp only [LinearMap.comp_apply, FormalVertexAxioms.Hom.coe_toLinearMap,
      FormalVertexAxioms.Hom.map_vacuum, B.field_vacuum]
  jacobi a b x m n r := by
    simpa only [LinearMap.comp_apply, FormalVertexAxioms.Hom.coe_toLinearMap,
      FormalVertexAxioms.Hom.map_ncoeff_field_apply] using
      B.jacobi (f a) (f b) x m n r

/-- The restricted state–field correspondence is the original one composed with the morphism. -/
@[simp]
theorem pullback_field (B : C.WeakModule M) (f : A.Hom C) :
    (B.pullback f).field = B.field.comp f.toLinearMap := by rfl

/-- Restriction along the identity leaves a weak module unchanged. -/
@[simp]
theorem pullback_id (B : C.WeakModule M) :
    B.pullback (FormalVertexAxioms.Hom.id C) = B := by
  ext a
  simp

/-- Successive restrictions are restriction along the composite vertex morphism. -/
@[simp]
theorem pullback_comp (B : D.WeakModule M) (g : C.Hom D) (f : A.Hom C) :
    (B.pullback g).pullback f = B.pullback (g.comp f) := by
  ext a
  simp

namespace Hom

variable {B : C.WeakModule M} {E : C.WeakModule N} {F : C.WeakModule P}

/-- Restriction of a weak-module morphism uses its original underlying linear map. -/
def pullback (g : Hom B E) (f : A.Hom C) : Hom (B.pullback f) (E.pullback f) where
  toLinearMap := g.toLinearMap
  map_ncoeff_field_apply' a n x := g.map_ncoeff_field_apply (f a) n x

/-- The underlying linear map of a restricted morphism is unchanged. -/
@[simp]
theorem toLinearMap_pullback (g : Hom B E) (f : A.Hom C) :
    (g.pullback f).toLinearMap = g.toLinearMap := (rfl)

/-- A restricted morphism acts on vectors by the original morphism. -/
@[simp]
theorem coe_pullback (g : Hom B E) (f : A.Hom C) : ⇑(g.pullback f) = g := by rfl

/-- Restriction preserves identity weak-module morphisms. -/
@[simp]
theorem pullback_id (B : C.WeakModule M) (f : A.Hom C) :
    (Hom.id B).pullback f = Hom.id (B.pullback f) := by
  ext x
  simp

/-- Restriction preserves composition of weak-module morphisms. -/
@[simp]
theorem pullback_comp (h : Hom E F) (g : Hom B E) (f : A.Hom C) :
    (h.comp g).pullback f = (h.pullback f).comp (g.pullback f) := by
  ext x
  simp

end Hom
end TauCeti.FormalVertexAxioms.WeakModule
