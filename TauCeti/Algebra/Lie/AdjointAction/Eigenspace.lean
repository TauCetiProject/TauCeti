/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# Eigenspaces of the adjoint action of an element

Let `x` be an element of a Lie algebra `L`. An isomorphism of Lie algebras carries `x` to an element
whose adjoint action is diagonalizable exactly when that of `x` is.

## Main results

* `LieEquiv.iSup_eigenspace_ad_apply_eq_top_iff`: an isomorphism of Lie algebras preserves
  diagonalizability of `ad x`.
-/

public section

open LieAlgebra Module

/-- An isomorphism `e` of Lie algebras preserves and reflects the property that `ad x` is
diagonalizable, in the sense that its eigenspaces span. -/
@[simp]
theorem LieEquiv.iSup_eigenspace_ad_apply_eq_top_iff {R L L' : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') {x : L} :
    ⨆ μ : R, (ad R L' (e x)).eigenspace μ = ⊤ ↔ ⨆ μ : R, (ad R L x).eigenspace μ = ⊤ := by
  simp only [TauCeti.eigenspace_eq_comap_of_intertwine (e := e.toLinearEquiv) (f := ad R L x)
    (g := ad R L' (e x)) (fun y ↦ by simp [e.map_lie]), Submodule.comap_equiv_eq_map_symm,
    ← Submodule.map_iSup, Submodule.map_eq_top_iff]
