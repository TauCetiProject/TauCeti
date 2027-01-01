/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.TopRep
import TauCeti.RepresentationTheory.Continuous.Basic

/-!
# Restriction of continuous representations

This file records basic compatibility results between continuous representations and restriction
along monoid homomorphisms, among them the inclusions of the factors of a product.

## Main results

* `ContRepresentation.toRepresentation_restrict`: restriction commutes with forgetting continuity.
* `ContRepresentation.restrict_trivial`: restriction of a trivial representation is trivial on
  the nose.
* `ContRepresentation.inrIntertwiner` and `ContRepresentation.inlIntertwiner`: for a representation
  of `G × H`, the operators of each factor are intertwining maps of the restriction to the other
  factor.
* `TopRep.full_res`: restriction along a surjective monoid homomorphism is full; it is always
  faithful and additive.
-/

public section

open scoped ContRepresentation

universe u v w t

namespace ContRepresentation

variable (R : Type u) [Ring R] (G : Type v) [Monoid G] (V : Type w) [AddCommGroup V] [Module R V]
  [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- Restriction of a trivial continuous representation along a monoid homomorphism is the trivial
continuous representation of the source monoid, on the nose.

Since `TopRep.res φ (TopRep.of ρ)` is reducibly `TopRep.of (ρ.restrict φ)`, applying `TopRep.of`
to this equality gives the corresponding equality of objects of `TopRep`. -/
@[simp]
lemma restrict_trivial {H : Type*} [Monoid H] (f : H →* G) :
    (trivial R G V).restrict f = trivial R H V := (rfl)

variable {R G V} in
/-- The representation underlying a restriction is the composite with the homomorphism. -/
@[simp]
theorem toRepresentation_restrict {H : Type*} [Monoid H] (π : ContRepresentation R G V)
    (f : H →* G) : (π.restrict f).toRepresentation = π.toRepresentation.comp f := by
  ext h v
  rw [toRepresentation_apply, restrict_apply_apply, MonoidHom.comp_apply, toRepresentation_apply]

section Prod

variable {R G V} {H : Type*} [Monoid H] (π : ContRepresentation R (G × H) V)

/-- The operator `π (g, h)` is the composite of `π (g, 1)` and `π (1, h)`. -/
@[simp]
theorem apply_mk_one_apply_one_mk (g : G) (h : H) (v : V) :
    π (g, 1) (π (1, h) v) = π (g, h) v := by
  rw [apply_apply, Prod.mk_mul_mk, mul_one, one_mul]

/-- The operator `π (g, h)` is the composite of `π (1, h)` and `π (g, 1)`. -/
@[simp]
theorem apply_one_mk_apply_mk_one (g : G) (h : H) (v : V) :
    π (1, h) (π (g, 1) v) = π (g, h) v := by
  rw [apply_apply, Prod.mk_mul_mk, mul_one, one_mul]

/-- For a representation `π` of a product `G × H`, the operator `π (1, h)` commutes with the
operators `π (g, 1)`, so it is an intertwining map of the restriction of `π` to `G`. -/
def inrIntertwiner (h : H) : π.restrict (.inl G H) →ⁱL π.restrict (.inl G H) where
  toContinuousLinearMap := π (1, h)
  isIntertwining' g := by
    simp only [restrict_apply, MonoidHom.inl_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Prod.mk_mul_mk, one_mul, mul_one]

@[simp]
theorem inrIntertwiner_apply (h : H) (v : V) : π.inrIntertwiner h v = π (1, h) v :=
  (rfl)

@[simp]
theorem toContinuousLinearMap_inrIntertwiner (h : H) :
    (π.inrIntertwiner h).toContinuousLinearMap = π (1, h) :=
  (rfl)

/-- For a representation `π` of a product `G × H`, the operator `π (g, 1)` commutes with the
operators `π (1, h)`, so it is an intertwining map of the restriction of `π` to `H`. -/
def inlIntertwiner (g : G) : π.restrict (.inr G H) →ⁱL π.restrict (.inr G H) where
  toContinuousLinearMap := π (g, 1)
  isIntertwining' h := by
    simp only [restrict_apply, MonoidHom.inr_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Prod.mk_mul_mk, one_mul, mul_one]

@[simp]
theorem inlIntertwiner_apply (g : G) (v : V) : π.inlIntertwiner g v = π (g, 1) v :=
  (rfl)

@[simp]
theorem toContinuousLinearMap_inlIntertwiner (g : G) :
    (π.inlIntertwiner g).toContinuousLinearMap = π (g, 1) :=
  (rfl)

end Prod

end ContRepresentation

namespace ContIntertwiningMap

/-- An intertwining map `A` from `σ` into the restriction to `G` of a representation `π` of `G × H`
satisfies `π (g, h) (A w) = π (1, h) (A (σ g w))`. -/
theorem apply_prod_apply_eq {R G H V W : Type*} [Monoid G] [Monoid H] [Ring R]
    [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [AddCommGroup W] [Module R W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    {σ : ContRepresentation R G W} {π : ContRepresentation R (G × H) V}
    (A : σ →ⁱL π.restrict (.inl G H)) (p : G × H) (w : W) :
    π p (A w) = π (1, p.2) (A (σ p.1 w)) := by
  rw [A.isIntertwining, ContRepresentation.restrict_apply_apply, MonoidHom.inl_apply,
    ← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]

end ContIntertwiningMap

namespace TopRep

open CategoryTheory

variable {k : Type u} [Ring k] [TopologicalSpace k] {G : Type v} [Group G] {H : Type t} [Monoid H]

/-- Restriction along a monoid homomorphism is faithful: it leaves the underlying continuous
linear maps unchanged. -/
instance (φ : H →* G) : (resFunctor.{u, v, t, w} (k := k) φ).Faithful where
  map_injective {_ _} f g h := by
    ext a
    exact congr(($h).hom a)

/-- Restriction along a monoid homomorphism is additive: it leaves the underlying continuous
linear maps unchanged. In particular it maps cochain complexes to cochain complexes. -/
instance (φ : H →* G) : (resFunctor.{u, v, t, w} (k := k) φ).Additive where
  map_add {_ _} _ _ := rfl

/-- Restriction along a surjective monoid homomorphism is full: a continuous linear map
intertwining the restricted actions intertwines the original ones. This is the continuous form of
`Rep.full_res`. -/
lemma full_res {φ : H →* G} (hφ : Function.Surjective φ) :
    (resFunctor.{u, v, t, w} (k := k) φ).Full where
  map_surjective {A B} f := by
    refine ⟨ConcreteCategory.ofHom (C := TopRep k G) ⟨f.hom.toContinuousLinearMap, fun g ↦ ?_⟩,
      by ext a; rfl⟩
    obtain ⟨h, rfl⟩ := hφ g
    exact f.hom.isIntertwining' h

end TopRep
