/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.Basic
public import TauCeti.LinearAlgebra.RootSystem.Flip

/-!
# The coordinate root datum is self-dual

For a finite coordinate type `σ`, the coordinate root datum
`TauCeti.SplitTorus.coordinateRootDatum σ` has characters `σ →₀ ℤ` and cocharacters `σ → ℤ`,
paired by the dot product, and its roots and coroots are the same vectors `e_i - e_j`. It is
therefore isomorphic to its dual, by an isomorphism which is the identity on root indices and on
coordinates. For `σ = Fin n` this is the root datum of `GL_n` for its diagonal torus, so this is the
statement on root data that `GL_n` is its own Langlands dual group.

## Main declarations

* `TauCeti.SplitTorus.coordinateRootDatumEquivFlip`: the isomorphism of the coordinate root datum
  with its dual.
-/

public section

namespace TauCeti.SplitTorus

variable {σ : Type*} [Finite σ]

variable (σ) in
/-- **The coordinate root datum is self-dual**: it is isomorphic to its dual by the map which is
the identity on root indices and on coordinates. -/
noncomputable def coordinateRootDatumEquivFlip :
    (coordinateRootDatum σ).Equiv (coordinateRootDatum σ).flip where
  weightMap := (Finsupp.linearEquivFunOnFinite ℤ ℤ σ).toLinearMap
  coweightMap := (Finsupp.linearEquivFunOnFinite ℤ ℤ σ).toLinearMap
  indexEquiv := Equiv.refl _
  weight_coweight_transpose := by
    have := Fintype.ofFinite σ
    refine LinearMap.ext fun y ↦ LinearMap.ext fun x ↦ ?_
    simp [dotPairing_apply, Finsupp.sum_fintype, mul_comm]
  root_weightMap := by
    funext p
    ext a
    simp [Finsupp.linearEquivFunOnFinite_apply]
  coroot_coweightMap := by
    funext p
    ext a
    simp [Finsupp.linearEquivFunOnFinite_apply]
  bijective_weightMap := (Finsupp.linearEquivFunOnFinite ℤ ℤ σ).bijective
  bijective_coweightMap := (Finsupp.linearEquivFunOnFinite ℤ ℤ σ).bijective

/-- The self-duality of the coordinate root datum is the identity on root indices. -/
@[simp]
theorem indexEquiv_coordinateRootDatumEquivFlip :
    (coordinateRootDatumEquivFlip σ).indexEquiv = Equiv.refl _ :=
  (rfl)

/-- The self-duality of the coordinate root datum is the identity on the coordinates of
characters. -/
@[simp]
theorem coordinateRootDatumEquivFlip_weightMap_apply (x : σ →₀ ℤ) :
    (coordinateRootDatumEquivFlip σ).weightMap x = ⇑x :=
  (rfl)

/-- The coweight-space map of the self-duality of the coordinate root datum, a map between the
characters and the cocharacters, is the identity on coordinates. -/
@[simp]
theorem coordinateRootDatumEquivFlip_coweightMap_apply (x : σ →₀ ℤ) :
    (coordinateRootDatumEquivFlip σ).coweightMap x = ⇑x :=
  (rfl)

end TauCeti.SplitTorus
