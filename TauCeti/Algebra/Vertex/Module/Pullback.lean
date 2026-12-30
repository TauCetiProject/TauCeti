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
scalar module is unchanged. Weak-module morphisms restrict by the same linear map,
and this operation preserves their identities and compositions. For a surjective vertex
morphism, every restricted all-mode intertwiner recovers uniquely to an original intertwiner;
restriction is therefore an equivalence of the two morphism types. When `V` and `W` have no
additive torsion, so that their adjoint modules are defined, a morphism `V → W` is itself a morphism
of weak modules from the adjoint module of `V` to the restriction of the adjoint module of `W`.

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

/-- Restriction along a surjective vertex morphism recovers every all-mode module morphism. -/
def ofPullback (f : A.Hom C) (hf : Function.Surjective f)
    (g : Hom (B.pullback f) (E.pullback f)) : Hom B E where
  toLinearMap := g.toLinearMap
  map_ncoeff_field_apply' a n x := by
    obtain ⟨b, rfl⟩ := hf a
    simpa only [pullback_field, LinearMap.comp_apply, LinearMap.toFun_eq_coe,
      FormalVertexAxioms.Hom.coe_toLinearMap, coe_toLinearMap]
      using g.map_ncoeff_field_apply b n x

/-- Recovering a restricted morphism keeps its underlying linear map. -/
@[simp]
theorem toLinearMap_ofPullback (f : A.Hom C) (hf : Function.Surjective f)
    (g : Hom (B.pullback f) (E.pullback f)) :
    (ofPullback f hf g).toLinearMap = g.toLinearMap := (rfl)

/-- Restriction is an equivalence of all-mode morphism types for a surjective state map. -/
def pullbackEquiv (f : A.Hom C) (hf : Function.Surjective f) :
    Hom B E ≃ Hom (B.pullback f) (E.pullback f) where
  toFun g := g.pullback f
  invFun g := ofPullback f hf g
  left_inv g := by
    apply toLinearMap_injective
    rfl
  right_inv g := by
    apply toLinearMap_injective
    rfl

/-- The forward equivalence restricts a morphism along the state map. -/
@[simp]
theorem pullbackEquiv_apply (f : A.Hom C) (hf : Function.Surjective f) (g : Hom B E) :
    pullbackEquiv f hf g = g.pullback f := (rfl)

/-- The inverse equivalence recovers the all-state intertwiner. -/
@[simp]
theorem pullbackEquiv_symm_apply (f : A.Hom C) (hf : Function.Surjective f)
    (g : Hom (B.pullback f) (E.pullback f)) :
    (pullbackEquiv f hf).symm g = ofPullback f hf g := (rfl)

end Hom
end TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.FormalVertexAxioms.Hom

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [HasUniqueDiv V] [HasUniqueDiv W] {A : FormalVertexAxioms R V} {C : FormalVertexAxioms R W}

/-- A morphism of formal vertex algebras `V → W`, as a morphism of weak modules from the adjoint
module of `V` to the restriction to `V` of the adjoint module of `W`. -/
def toAdjointPullback (f : A.Hom C) :
    WeakModule.Hom A.adjointWeakModule (C.adjointWeakModule.pullback f) where
  toLinearMap := f.toLinearMap
  map_ncoeff_field_apply' a n x := by simp

/-- The morphism of weak modules given by a morphism of vertex algebras has the same underlying
linear map. -/
@[simp]
theorem toLinearMap_toAdjointPullback (f : A.Hom C) :
    f.toAdjointPullback.toLinearMap = f.toLinearMap := (rfl)

/-- The morphism of weak modules given by a morphism of vertex algebras acts by the original
morphism. -/
@[simp]
theorem coe_toAdjointPullback (f : A.Hom C) : ⇑f.toAdjointPullback = f := (rfl)

end TauCeti.FormalVertexAxioms.Hom
