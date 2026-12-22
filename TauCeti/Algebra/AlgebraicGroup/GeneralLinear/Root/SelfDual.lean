/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.LinearAlgebra.RootSystem.Flip

/-!
# `GL_n` is self-dual

The root datum of `GL_n` for its diagonal torus has characters `ℤ^n` and cocharacters `ℤ^n`, paired
by the dot product, and its roots and coroots are the same vectors `e_i - e_j`. It is therefore
isomorphic to its dual, by an isomorphism which is the identity on root indices and on the
coordinates of `ℤ^n`, and which carries the standard base to its dual base. This is the statement on
root data that `GL_n` is its own Langlands dual group.

The same root datum shows that the inversion in `RootPairing.Equiv.autFlip` cannot be omitted: for
`3 ≤ n`, flipping automorphisms, which acts on cocharacters by the transpose, is not multiplicative,
since two reflections in adjacent roots do not commute.

## Main declarations

* `TauCeti.GeneralLinear.diagonalRootDatumEquivFlip`: the isomorphism of the diagonal root datum of
  `GL_n` with its dual.
* `TauCeti.GeneralLinear.diagonalRootBase_map_diagonalRootDatumEquivFlip`: it carries the standard
  base to the dual of the standard base.
* `TauCeti.GeneralLinear.exists_flip_mul_ne_flip_mul_flip`: flipping automorphisms of the diagonal
  root datum of `GL_n`, for `3 ≤ n`, is not multiplicative.
-/

public section

namespace TauCeti.GeneralLinear

universe u

/-- **`GL_n` is self-dual**: the diagonal root datum of `GL_n` is isomorphic to its dual by the map
which is the identity on root indices and on coordinates. -/
noncomputable def diagonalRootDatumEquivFlip (n : ℕ) :
    (diagonalRootDatum.{u} n).Equiv (diagonalRootDatum.{u} n).flip where
  weightMap := (Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift.{u} (Fin n))).toLinearMap
  coweightMap := (Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift.{u} (Fin n))).toLinearMap
  indexEquiv := Equiv.refl _
  weight_coweight_transpose := by
    refine LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ ?_
    simp [SplitTorus.dotPairing_apply, Finsupp.sum_fintype, mul_comm]
  root_weightMap := by
    funext p
    ext a
    simp [Finsupp.linearEquivFunOnFinite_apply]
  coroot_coweightMap := by
    funext p
    ext a
    simp [Finsupp.linearEquivFunOnFinite_apply]
  bijective_weightMap := (Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift.{u} (Fin n))).bijective
  bijective_coweightMap := (Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift.{u} (Fin n))).bijective

/-- The self-duality of `GL_n` is the identity on root indices. -/
@[simp]
theorem indexEquiv_diagonalRootDatumEquivFlip (n : ℕ) :
    (diagonalRootDatumEquivFlip.{u} n).indexEquiv = Equiv.refl _ :=
  (rfl)

/-- The self-duality of `GL_n` is the identity on the coordinates of characters. -/
@[simp]
theorem diagonalRootDatumEquivFlip_weightMap_apply {n : ℕ} (x : ULift.{u} (Fin n) →₀ ℤ) :
    (diagonalRootDatumEquivFlip.{u} n).weightMap x = ⇑x :=
  (rfl)

/-- The coweight-space map of the self-duality of `GL_n`, a map between the characters of `GL_n`
and the cocharacters, is the identity on coordinates. -/
@[simp]
theorem diagonalRootDatumEquivFlip_coweightMap_apply {n : ℕ} (x : ULift.{u} (Fin n) →₀ ℤ) :
    (diagonalRootDatumEquivFlip.{u} n).coweightMap x = ⇑x :=
  (rfl)

/-- The self-duality of `GL_(n+1)` carries the standard base to its dual base. -/
@[simp]
theorem diagonalRootBase_map_diagonalRootDatumEquivFlip (n : ℕ) :
    (diagonalRootBase.{u} n).map (diagonalRootDatumEquivFlip.{u} (n + 1)) =
      (diagonalRootBase.{u} n).flip := by
  classical
  rw [RootPairing.Base.ext_iff, RootPairing.Base.support_map_eq,
    indexEquiv_diagonalRootDatumEquivFlip, RootPairing.Base.flip_support]
  simp

/-- **The inverse in `RootPairing.Equiv.autFlip` is needed**: for `3 ≤ n`, the flip
`f ↦ f.flip`, which acts on cocharacters by the transpose, is not multiplicative on the
automorphisms of the diagonal root datum of `GL_n`. -/
theorem exists_flip_mul_ne_flip_mul_flip {n : ℕ} (hn : 3 ≤ n) :
    ∃ f g : (diagonalRootDatum.{u} n).Aut, (f * g).flip ≠ f.flip * g.flip := by
  let a : ULift.{u} (Fin n) := ⟨⟨0, by omega⟩⟩
  let b : ULift.{u} (Fin n) := ⟨⟨1, by omega⟩⟩
  let c : ULift.{u} (Fin n) := ⟨⟨2, by omega⟩⟩
  have hab : a ≠ b := by simp [a, b]
  have hbc : b ≠ c := by simp [b, c]
  have hac : a ≠ c := by simp [a, c]
  let p : DiagonalRootIndex.{u} n := ⟨(a, b), hab⟩
  let q : DiagonalRootIndex.{u} n := ⟨(b, c), hbc⟩
  refine ⟨.reflection _ p, .reflection _ q, fun h ↦ ?_⟩
  rw [RootPairing.Equiv.flip_mul_eq_flip_mul_flip_iff] at h
  -- Compare the two composites on the character `e_a`, at the coordinate `c`.
  have := congrArg (fun f : (diagonalRootDatum.{u} n).Aut ↦
    (f • (Finsupp.single a 1 : ULift.{u} (Fin n) →₀ ℤ)) c) h.eq
  simp only [mul_smul, RootPairing.Equiv.reflection_smul, diagonalRootDatum_reflection_apply,
    p, q] at this
  simp [Equiv.swap_apply_def, hab.symm, hbc.symm, hac.symm] at this

end TauCeti.GeneralLinear
