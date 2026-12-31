/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.TwistedChevalley
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.WeylGroup

/-!
# Test for the surjectivity of the twisted Chevalley restriction map

For the identity endomorphism all hypotheses of the surjectivity theorem for `GL_{n+1}` hold, over
every field.
-/

open TauCeti.GeneralLinear

universe u

/-- *identity*: for `σ = 1` the twisted Chevalley restriction map of `GL_{n+1}` is surjective over
every field, since each permutation is induced by a permutation matrix. -/
example (k : Type u) [Field k] (n : ℕ) : Function.Surjective
    (BialgHom.twistedClassFunctionsRestrict (σ := .id k (coordinateHopfAlgebra k (n + 1)))
      (f := .id _) (diagonalTorusCoordinateMap (R := k) (N := n + 1)).hom (by simp)) := by
  refine twistedClassFunctionsRestrict_diagonalTorusCoordinateMap_surjective _
    (one_mem _) (fun m ↦ by simp) fun w _ ↦ ?_
  rw [BialgHom.weylGroupOfFixedPoints_id _ (diagonalTorusCoordinateMap_surjective k (n + 1))]
  obtain ⟨v, rfl⟩ := (diagonalTorusWeylGroupMulEquivWeylGroup.{u} (R := k)).surjective w
  convert v.property
  refine MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective ?_
  rw [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
    Multiplicative.toAdd_smul, ← Subgroup.smul_def, diagonalTorusWeylGroupMulEquivWeylGroup_smul,
    ofAdd_toAdd]
