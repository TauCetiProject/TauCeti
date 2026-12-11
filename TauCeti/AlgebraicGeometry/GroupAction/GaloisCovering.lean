/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Galois coverings of schemes over a base

A morphism `c : W ⟶ Z` of schemes over `Spec R`, with a finite group `Δ` acting on `W` through
`a : Δ →* End W`, is a *Galois covering* if every element of `Δ` acts over `Z`, the underlying
morphism of schemes of `c` is surjective, and on points with values in fields of characteristic
zero, `Δ` acts simply transitively on the fibres of `c`. This is a pointwise condition, made for
coverings whose geometry is only controlled through such points; it does not ask `c` to be finite
or etale.

## Main definitions and results

* `TauCeti.AlgebraicGeometry.IsGaloisCovering`: Galois coverings with a finite group.
* `TauCeti.AlgebraicGeometry.IsGaloisCovering.comp_left_eq`: the action preserves the fibres of
  `c` on points.
* `TauCeti.AlgebraicGeometry.IsGaloisCovering.eq_one_of_comp_eq`: the action is free on points
  with values in fields of characteristic zero.
* `TauCeti.AlgebraicGeometry.IsGaloisCovering.of_isIso`: an isomorphism is a Galois covering
  with a trivial group.

## Attribution

Adapted from `New.Variety.IsGaloisCovering` in `grh-lean` (commit 72fead1), file
`grh/src/Lib/Cohomology/Etale/Basic.lean`,
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean;
Apache 2.0, Copyright 2026 Anthropic, PBC. Here the finite group is a type with `Group` and
`Finite` instances, and the test fields live in the universe of the base ring.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : CommRingCat.{u}} {W Z : Over (Spec R)} (c : W ⟶ Z) {Δ : Type*} [Group Δ]
  (a : Δ →* End W)

/-- `c : W ⟶ Z` is a Galois covering with the finite group `Δ`, which acts on `W` through `a`:
every `a δ` is an endomorphism of `W` over `Z`, the morphism of schemes underlying `c` is
surjective, and two points of `W` with values in a field of characteristic zero and with the same
image under `c` differ by a unique element of `Δ`. -/
structure IsGaloisCovering [Finite Δ] : Prop where
  /-- Every `δ ∈ Δ` acts over `Z`: `a δ` followed by `c` is `c`. -/
  comp_eq (δ : Δ) : (a δ).asHom ≫ c = c
  /-- The morphism of schemes underlying `c` is surjective. -/
  surjective : Surjective c.left
  /-- Two points with values in a field of characteristic zero with the same image under `c`
  differ by a unique element of `Δ`. -/
  torsor (k : Type u) [Field k] [CharZero k] (x y : Spec (CommRingCat.of k) ⟶ W.left) :
    x ≫ c.left = y ≫ c.left → ∃! δ : Δ, x ≫ (a δ).asHom.left = y

namespace IsGaloisCovering

variable {c a} [Finite Δ]

/-- The action of `Δ` preserves the fibres of `c` on points with values in any scheme. -/
theorem comp_left_eq (h : IsGaloisCovering c a) {T : Scheme.{u}} (x : T ⟶ W.left) (δ : Δ) :
    x ≫ (a δ).asHom.left ≫ c.left = x ≫ c.left := by
  rw [← Over.comp_left, h.comp_eq]

/-- The action of `Δ` is free on points with values in fields of characteristic zero: an element
fixing such a point is the identity. -/
theorem eq_one_of_comp_eq (h : IsGaloisCovering c a) {k : Type u} [Field k] [CharZero k]
    {x : Spec (CommRingCat.of k) ⟶ W.left} {δ : Δ} (hδ : x ≫ (a δ).asHom.left = x) : δ = 1 :=
  (h.torsor k x x rfl).unique hδ (by simp)

/-- An isomorphism over `Spec R` is a Galois covering with a trivial group. -/
theorem of_isIso [IsIso c] [Subsingleton Δ] : IsGaloisCovering c a where
  comp_eq δ := by simp [Subsingleton.elim δ 1]
  surjective := inferInstanceAs (Surjective ((Over.forget _).map c))
  torsor k _ _ x y hxy := by
    have : IsIso ((Over.forget _).map c) := inferInstance
    refine ⟨1, ?_, fun δ _ ↦ Subsingleton.elim δ 1⟩
    simpa using (cancel_mono ((Over.forget _).map c)).1 hxy

end IsGaloisCovering

end TauCeti.AlgebraicGeometry
