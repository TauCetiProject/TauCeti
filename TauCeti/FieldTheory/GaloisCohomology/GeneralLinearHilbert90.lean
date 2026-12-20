/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Hilbert 90 for the general linear group

Let a finite group `G` act faithfully on a field `L` by ring automorphisms. Every cocycle of `G`
with values in `GL n L`, for the entrywise action, is a coboundary. A cocycle twists the entrywise
action on `n → L` into a semilinear action. The invariant vectors of that action span `n → L`, and
a basis of invariant vectors gives the columns of the matrix that splits the cocycle.

## Main results

* `TauCeti.GaloisDescent.exists_mul_map_eq_of_generalLinearGroup_cocycle`: Hilbert 90 for `GL n L`.

## References

* J.-P. Serre, *Local Fields*, Chapter X, §1, Proposition 3.
-/

public section

namespace TauCeti.GaloisDescent

open Matrix

/-- **Hilbert 90** for the general linear group. Let a finite group act faithfully on a field.
Every cocycle for the entrywise action on `GL n L` is a coboundary. -/
theorem exists_mul_map_eq_of_generalLinearGroup_cocycle {G L n : Type*} [Group G] [Finite G]
    [Field L] [MulSemiringAction G L] [FaithfulSMul G L] [Fintype n] [DecidableEq n]
    (c : G → GL n L)
    (hc : ∀ g h, c (g * h) =
      c g * GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) (c h)) :
    ∃ X : GL n L, ∀ g,
      c g * GeneralLinearGroup.map (MulSemiringAction.toRingHom G L g) X = X := by
  have hmul (g h : G) : (c (g * h) : Matrix n n L) =
      c g * (c h : Matrix n n L).map (MulSemiringAction.toRingHom G L g) := by
    rw [hc, Units.val_mul]
    ext i j
    simp
  have hone : (c 1 : Matrix n n L) = 1 := by
    have h : c 1 = c 1 * c 1 := by
      ext i j
      simpa [Matrix.mul_apply] using congrFun₂ (hmul 1 1) i j
    rw [left_eq_mul.mp h, Units.val_one]
  -- The semilinear action on `n → L` twisted by the cocycle.
  let ρ : Representation ℤ G (n → L) :=
    { toFun g := (AddMonoidHom.mk' (fun v ↦ (c g : Matrix n n L) *ᵥ (g • v)) fun v w ↦ by
        rw [smul_add, mulVec_add]).toIntLinearMap
      map_one' := by ext; simp [hone]
      map_mul' g h := by
        refine LinearMap.ext fun v ↦ ?_
        have hmap : g • ((c h : Matrix n n L) *ᵥ (h • v)) =
            (c h : Matrix n n L).map (MulSemiringAction.toRingHom G L g) *ᵥ ((g * h) • v) := by
          ext i
          simp [mulVec, dotProduct, Finset.smul_sum, mul_smul]
        simp [hmul, hmap, mulVec_mulVec] }
  have hρ (g : G) (v : n → L) : ρ g v = (c g : Matrix n n L) *ᵥ (g • v) := rfl
  have hspan := span_invariants_eq_top (ρ := ρ) (L := L) fun g a v ↦ by
    rw [hρ, hρ, ← mulVec_smul]
    congr 1
    ext i
    simp
  -- A basis of invariant vectors gives the columns of the required matrix.
  let b := Module.Basis.ofSpan hspan.ge
  let e := Pi.basisFun L n
  let b' := b.reindex (b.indexEquiv e)
  have hb (g : G) (j : n) : (c g : Matrix n n L) *ᵥ (g • b' j) = b' j := by
    rw [← hρ]
    apply (ρ.mem_invariants _).mp
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset hspan.ge ⟨_, rfl⟩
  refine ⟨⟨e.toMatrix b', b'.toMatrix e, e.toMatrix_mul_toMatrix_flip b',
    b'.toMatrix_mul_toMatrix_flip e⟩, fun g ↦ ?_⟩
  ext i j
  simpa [e, Module.Basis.toMatrix_apply, Matrix.mul_apply, mulVec, dotProduct] using
    congrFun (hb g j) i

end TauCeti.GaloisDescent
