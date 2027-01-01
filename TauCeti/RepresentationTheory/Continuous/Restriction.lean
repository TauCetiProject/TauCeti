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
* `ContRepresentation.restrictInlIntertwiner` and `ContRepresentation.restrictInrIntertwiner`: in a
  representation of `G × Gf`, the operators of each factor are intertwining maps of the restriction
  to the other factor.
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

section RestrictProd

variable {R G Gf V : Type*} [Ring R] [Monoid G] [Monoid Gf] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V] (π : ContRepresentation R (G × Gf) V)

/-- The operator `π (g, x)` is the composite of `π (g, 1)` and `π (1, x)`. -/
@[simp]
theorem apply_mk_one_apply_one_mk (g : G) (x : Gf) (v : V) :
    π (g, 1) (π (1, x) v) = π (g, x) v := by
  rw [apply_apply, Prod.mk_mul_mk, mul_one, one_mul]

/-- The operator `π (g, x)` is the composite of `π (1, x)` and `π (g, 1)`. -/
@[simp]
theorem apply_one_mk_apply_mk_one (g : G) (x : Gf) (v : V) :
    π (1, x) (π (g, 1) v) = π (g, x) v := by
  rw [apply_apply, Prod.mk_mul_mk, mul_one, one_mul]

/-- The operators `π (g, 1)` and `π (1, x)` of a representation of a product commute. -/
theorem commute_apply_mk_one_apply_one_mk (g : G) (x : Gf) : Commute (π (g, 1)) (π (1, x)) :=
  ContinuousLinearMap.ext fun v ↦ by simp

/-- The operator `π (1, x)`, as an intertwining map of the restriction of `π` to the first factor
with itself. -/
def restrictInlIntertwiner (x : Gf) : π.restrict (.inl G Gf) →ⁱL π.restrict (.inl G Gf) :=
  ⟨π (1, x), fun g ↦ (π.commute_apply_mk_one_apply_one_mk g x).symm⟩

@[simp]
theorem toContinuousLinearMap_restrictInlIntertwiner (x : Gf) :
    (π.restrictInlIntertwiner x).toContinuousLinearMap = π (1, x) :=
  (rfl)

@[simp]
theorem restrictInlIntertwiner_apply (x : Gf) (v : V) :
    π.restrictInlIntertwiner x v = π (1, x) v :=
  (rfl)

/-- The operator `π (g, 1)`, as an intertwining map of the restriction of `π` to the second factor
with itself. -/
def restrictInrIntertwiner (g : G) : π.restrict (.inr G Gf) →ⁱL π.restrict (.inr G Gf) :=
  ⟨π (g, 1), fun x ↦ π.commute_apply_mk_one_apply_one_mk g x⟩

@[simp]
theorem toContinuousLinearMap_restrictInrIntertwiner (g : G) :
    (π.restrictInrIntertwiner g).toContinuousLinearMap = π (g, 1) :=
  (rfl)

@[simp]
theorem restrictInrIntertwiner_apply (g : G) (v : V) :
    π.restrictInrIntertwiner g v = π (g, 1) v :=
  (rfl)

end RestrictProd

end ContRepresentation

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
