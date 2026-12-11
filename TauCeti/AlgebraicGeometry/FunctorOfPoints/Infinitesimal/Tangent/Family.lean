/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.TrivSqZeroExt

/-!
# The tangent family of a point of `W(k ⊕ T*)`

For a functor `W` on commutative `k`-algebras and `v ∈ W(k ⊕ T*)`, evaluation `T* → k` at `x ∈ T`
gives `W.tangentFamily v x ∈ W(k[ε])`. All lie over the image of `v` in `W(k)`
(`tangentFamily_fst`); the one at `x = 0` comes from that image (`tangentFamily_zero`).

## Attribution

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
`grh/src/Lib/Cohomology/Etale/Basic.lean` (`New.Variety.IsTangentPoly`):
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean
-/

public section

open CategoryTheory CommAlgCat Module

universe u v

namespace CategoryTheory.Functor

variable {k : Type u} [CommRing k] {W : CommAlgCat.{u} k ⥤ Type v}

/-- For a point `v ∈ W(k ⊕ T*)`, the point `f x ∈ W(k[ε])` obtained from `x ∈ T` along the
evaluation `T* → k` at `x`. -/
noncomputable def tangentFamily (W : CommAlgCat.{u} k ⥤ Type v) {T : Type u}
    [AddCommGroup T] [Module k T] (v : W.obj (sqZeroExt (.of k k) (Dual k T))) (x : T) :
    W.obj (sqZeroExt (.of k k) k) :=
  W.map (sqZeroExtMap (Dual.eval k T x)) v

variable {T : Type u} [AddCommGroup T] [Module k T] (v : W.obj (sqZeroExt (.of k k) (Dual k T)))

/-- The tangent vector `f x` is the image of `v` along `k ⊕ T* → k[ε]`, evaluation at `x`. -/
theorem tangentFamily_def (x : T) :
    W.tangentFamily v x = W.map (sqZeroExtMap (Dual.eval k T x)) v :=
  -- the definition of `tangentFamily`
  (rfl)

/-- The tangent vectors `f x` of a point `v` lie over the image of `v` in `W(k)`. -/
@[simp]
theorem tangentFamily_fst (x : T) :
    W.map (sqZeroExtFst _ _) (W.tangentFamily v x) = W.map (sqZeroExtFst _ _) v := by
  rw [tangentFamily_def, ← Functor.map_comp_apply, sqZeroExtMap_fst]

/-- The tangent vector `f 0` is the image of `v` in `W(k)`, included back into `W(k[ε])`. -/
@[simp]
theorem tangentFamily_zero :
    W.tangentFamily v 0 = W.map (sqZeroExtInl _ _) (W.map (sqZeroExtFst _ _) v) := by
  rw [tangentFamily_def, map_zero, sqZeroExtMap_zero, Functor.map_comp_apply]

/-- Under `W`, the `k`-algebra map `k[ε] → k[ε]`, `ε ↦ t ε`, sends `f x` to `f (t • x)`. -/
@[simp] theorem map_sqZeroExtMap_smul_tangentFamily (t : k) (x : T) :
    W.map (sqZeroExtMap (t • .id)) (W.tangentFamily v x) = W.tangentFamily v (t • x) := by
  rw [tangentFamily_def, tangentFamily_def, ← Functor.map_comp_apply]; simp

/-- A natural transformation `c : W ⟶ Z` sends the tangent vectors of `v` to those of `c v`. -/
@[simp] theorem _root_.CategoryTheory.NatTrans.app_tangentFamily {Z : CommAlgCat.{u} k ⥤ Type v}
    (c : W ⟶ Z) (x : T) : c.app _ (W.tangentFamily v x) = Z.tangentFamily (c.app _ v) x := by
  rw [tangentFamily_def, tangentFamily_def, NatTrans.naturality_apply]

end CategoryTheory.Functor
