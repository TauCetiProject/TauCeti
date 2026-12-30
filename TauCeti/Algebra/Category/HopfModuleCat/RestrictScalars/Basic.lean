/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.HopfModuleCat.Basic

/-!
# Restriction of scalars for modules over a `k`-algebra

Let `g : H → H'` be a map of algebras over a commutative semiring `k`. Mathlib's restriction of
scalars along `g` is a functor from all `H'`-modules to all `H`-modules. This file states it for
`HopfModuleCat`, the category of left modules with carriers in the universe of `k`.
The functor is `k`-linear. If `H` is a bialgebra over a field `k`, then `HopfModuleCat k H` has a
tensor product over `k`, for which see `TauCeti.Algebra.Category.HopfModuleCat.Monoidal`.

## Main definitions

* `TauCeti.HopfModuleCat.restrictScalars`: the functor.
* `TauCeti.HopfModuleCat.restrictScalarsEquiv`: when `k` is a field, the `k`-linear identification
  of the restriction of `M` with `M`.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti

universe u v v'

namespace HopfModuleCat

section CommSemiring

variable {k : Type u} [CommSemiring k] {H : Type v} [Ring H] [Algebra k H] {H' : Type v'}
  [Ring H'] [Algebra k H'] (g : H →ₐ[k] H')

/-- Restriction of scalars along a map `g : H → H'` of `k`-algebras. The body is exposed, so that
this functor agrees by definition with `ModuleCat.restrictScalars`, for which adjoints are
defined. The twisting action on modules also uses this identification to obtain its functors
by restriction along the inverse bialgebra automorphisms. -/
@[expose]
def restrictScalars : HopfModuleCat k H' ⥤ HopfModuleCat k H :=
  ModuleCat.restrictScalars g.toRingHom

/-- The restriction of `M` has the carrier of `M`. -/
theorem restrictScalars_obj_carrier (M : HopfModuleCat k H') :
    ((restrictScalars g).obj M : Type u) = M := (rfl)

/-- An element `x` of `H` acts on the restriction of `M` as `g x`, on the common carrier. Over a
field the `simp` lemma is `restrictScalarsEquiv_smul`. -/
theorem cast_restrictScalars_smul (M : HopfModuleCat k H') (x : H)
    (m : (restrictScalars g).obj M) :
    cast (restrictScalars_obj_carrier g M) (x • m) =
      g x • cast (restrictScalars_obj_carrier g M) m :=
  -- The cast is the identity by definition.
  ModuleCat.restrictScalars.smul_def g.toRingHom x m

/-- Restriction of scalars keeps the underlying function of a morphism, on the common carriers. Over
a field the `simp` lemma is `restrictScalarsEquiv_map`. -/
theorem cast_restrictScalars_map {M N : HopfModuleCat k H'} (f : M ⟶ N)
    (m : (restrictScalars g).obj M) :
    cast (restrictScalars_obj_carrier g N) (((restrictScalars g).map f).hom m) =
      f.hom (cast (restrictScalars_obj_carrier g M) m) :=
  -- The cast is the identity by definition.
  ModuleCat.restrictScalars.map_apply g.toRingHom f m

instance : (restrictScalars g).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars g.toRingHom).Additive

instance : (restrictScalars g).Faithful :=
  inferInstanceAs (ModuleCat.restrictScalars g.toRingHom).Faithful

open scoped ModuleCat.Algebra in
instance : (restrictScalars g).Linear k :=
  inferInstanceAs ((ModuleCat.restrictScalars g.toRingHom).Linear k)

end CommSemiring

section Field

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Algebra k H] {H' : Type v'} [Ring H']
  [Algebra k H'] (g : H →ₐ[k] H')

/-- The `k`-linear identification of the restriction of `M` with `M`. -/
def restrictScalarsEquiv (M : HopfModuleCat k H') : (restrictScalars g).obj M ≃ₗ[k] M :=
  (ModuleCat.restrictScalarsComp'App (algebraMap k H) g.toRingHom (algebraMap k H')
    g.comp_algebraMap.symm M).symm.toLinearEquiv

/-- `restrictScalarsEquiv` is the identity on the common carrier. This is not a `simp` lemma: `simp`
keeps `restrictScalarsEquiv`, for which `restrictScalarsEquiv_smul` and `restrictScalarsEquiv_map`
are stated. -/
theorem restrictScalarsEquiv_apply (M : HopfModuleCat k H') (m : (restrictScalars g).obj M) :
    restrictScalarsEquiv g M m = cast (restrictScalars_obj_carrier g M) m := (rfl)

/-- The inverse of `restrictScalarsEquiv` is the identity on the common carrier. -/
theorem restrictScalarsEquiv_symm_apply (M : HopfModuleCat k H') (m : M) :
    (restrictScalarsEquiv g M).symm m = cast (restrictScalars_obj_carrier g M).symm m := (rfl)

/-- An element `x` of `H` acts on the restriction of `M` as `g x`. -/
@[simp]
theorem restrictScalarsEquiv_smul (M : HopfModuleCat k H') (x : H)
    (m : (restrictScalars g).obj M) :
    restrictScalarsEquiv g M (x • m) = g x • restrictScalarsEquiv g M m := by
  simp only [restrictScalarsEquiv_apply, cast_restrictScalars_smul]

/-- Restriction of scalars keeps the underlying function of a morphism. -/
@[simp]
theorem restrictScalarsEquiv_map {M N : HopfModuleCat k H'} (f : M ⟶ N)
    (m : (restrictScalars g).obj M) :
    restrictScalarsEquiv g N (((restrictScalars g).map f).hom m) =
      f.hom (restrictScalarsEquiv g M m) := by
  simp only [restrictScalarsEquiv_apply, cast_restrictScalars_map]

end Field

end HopfModuleCat

end TauCeti
