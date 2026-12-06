/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Reduction of integral pointwise stabilizers

If a matrix over a subring fixes a set of integral vectors after extending scalars,
it already fixes those vectors over the subring. Reduction then sends it to an element
fixing the reduced vectors, even if vectors coalesce or become zero on reduction.
-/

public section

open MulAction

namespace Matrix.GeneralLinearGroup

/-- Applying a ring homomorphism entrywise commutes with the coordinate-vector action. -/
theorem map_smul_vector {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    (g : GL n R) (f : R →+* S) (v : n → R) : f ∘ (g • v) = map f g • (f ∘ v) := by
  simp only [Units.smul_def, Matrix.smul_eq_mulVec]
  have h : (map f g : Matrix n n S) = (g : Matrix n n R).map f := by
    ext i j
    exact GeneralLinearGroup.map_apply f i j g
  rw [h]
  exact funext (f.map_mulVec _ _)

/-- Restrict the fixer of a set of integral vectors to matrices over the subring and
then reduce. The resulting subgroup fixes every reduced vector in the set. -/
theorem map_comap_fixingSubgroup_le {n R K S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing K] [CommRing S] (i : R →+* K) (hi : Function.Injective i)
    (f : R →+* S) (V : Set (n → R)) :
    ((fixingSubgroup (GL n K) ((fun v ↦ i ∘ v) '' V)).comap (map i)).map (map f) ≤
      fixingSubgroup (GL n S) ((fun v ↦ f ∘ v) '' V) := by
  rintro _ ⟨g, hg, rfl⟩
  rw [mem_fixingSubgroup_iff]
  rintro _ ⟨v, hv, rfl⟩
  have hg' := (mem_fixingSubgroup_iff (GL n K)).mp (Subgroup.mem_comap.mp hg) _ ⟨v, hv, rfl⟩
  have hgv : g • v = v := by
    rw [← g.map_smul_vector] at hg'
    exact funext fun a ↦ hi (congrFun hg' a)
  rw [← g.map_smul_vector, hgv]

end Matrix.GeneralLinearGroup
