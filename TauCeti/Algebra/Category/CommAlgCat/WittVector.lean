/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Witt vectors as a functor on commutative algebras

For a prime `p` and a commutative ring `k`, the Witt vectors `W(A)` of a commutative `k`-algebra
`A` form a `W(k)`-algebra through `WittVector.map (algebraMap k A)`, and a map of `k`-algebras
`f` induces the `W(k)`-algebra map `WittVector.map f`. This is the functor
`CommAlgCat.wittVector p k : CommAlgCat k ⥤ CommAlgCat (WittVector p k)`.

This enriches Tau Ceti's `CommRingCat.wittVector p` with the `W(k)`-algebra structure of `W(A)`.

## Main definitions and results

* `CommAlgCat.wittVectorObj`, `CommAlgCat.wittVectorMap`, `CommAlgCat.wittVector`: the Witt
  vector functor from `k`-algebras to `W(k)`-algebras, on objects and on maps.
* `CommAlgCat.algebraMap_wittVectorObj`, `CommAlgCat.wittVectorMap_hom_apply`: the structure map
  of `W(A)` is `WittVector.map (algebraMap k A)`, and `W(f)` is `WittVector.map f`.
-/

public section

open CategoryTheory

universe u v

namespace CommAlgCat

variable (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k]

-- The body is exposed so that `wittVectorObj p k A` is seen to be `W(A)` with this structure map.
/-- The Witt vectors `W(A)` of a `k`-algebra `A`, as a `W(k)`-algebra through
`WittVector.map (algebraMap k A)`. -/
@[expose] noncomputable def wittVectorObj (A : CommAlgCat.{v} k) :
    CommAlgCat.{v} (WittVector p k) :=
  letI := (WittVector.map (p := p) (algebraMap k A)).toAlgebra
  of (WittVector p k) (WittVector p A)

/-- The structure map of `W(A)` as a `W(k)`-algebra is `WittVector.map (algebraMap k A)`. -/
@[simp]
theorem algebraMap_wittVectorObj (A : CommAlgCat.{v} k) :
    algebraMap (WittVector p k) (wittVectorObj p k A) = WittVector.map (algebraMap k A) :=
  (rfl)

-- The body is exposed so that `wittVectorMap p k f` is seen to act by `WittVector.map f`.
/-- The `W(k)`-algebra map `W(f) : W(A) → W(B)` induced by a map `f` of `k`-algebras. -/
@[expose] noncomputable def wittVectorMap {A B : CommAlgCat.{v} k} (f : A ⟶ B) :
    wittVectorObj p k A ⟶ wittVectorObj p k B :=
  ConcreteCategory.ofHom (C := CommAlgCat.{v} (WittVector p k))
    { toRingHom := WittVector.map (p := p) f.hom.toRingHom
      commutes' := fun r ↦ by
        simp only [algebraMap_wittVectorObj]
        exact WittVector.map_map_algebraMap f.hom r }

/-- `W(f)` acts by `WittVector.map f`. -/
@[simp]
theorem wittVectorMap_hom_apply {A B : CommAlgCat.{v} k} (f : A ⟶ B) (x : wittVectorObj p k A) :
    (wittVectorMap p k f).hom x = WittVector.map (p := p) f.hom.toRingHom x :=
  (rfl)

-- The body is exposed so that the objects and maps of the functor unfold to `wittVectorObj` and
-- `wittVectorMap`, as the period algebras of `p`-adic tests require.
/-- The Witt vector functor `A ↦ W(A)` from `k`-algebras to `W(k)`-algebras: `W(A)` is a
`W(k)`-algebra through `WittVector.map (algebraMap k A)`, and a map `f` of `k`-algebras acts by
`WittVector.map f`. -/
@[expose] noncomputable def wittVector : CommAlgCat.{v} k ⥤ CommAlgCat.{v} (WittVector p k) where
  obj := wittVectorObj p k
  map := wittVectorMap p k
  map_id A := by
    ext x
    exact DFunLike.congr_fun (WittVector.map_id (p := p) (R := A)) x
  map_comp f g := by
    ext x
    exact DFunLike.congr_fun (WittVector.map_comp f.hom.toRingHom g.hom.toRingHom) x

end CommAlgCat
