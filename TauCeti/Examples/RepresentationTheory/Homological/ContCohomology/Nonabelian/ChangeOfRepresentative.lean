/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.ChangeOfRepresentative
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Trivial
public import TauCeti.Topology.Algebra.Group.Perm

/-!
# Changing a transposition cocycle in the symmetric group

For the trivial action of `S₂` on `S₃`, the inclusion fixing the last letter represents a
nonneutral class. Conjugation by the cycle `(0 1 2)` transports its transposition to `(1 2)`.
This distinguishes gauge transport from conjugation by the inverse cycle. It also illustrates
the distinction between the neutral class of a twist and the preimage of the original
neutral class under translation.
-/

public section

open Equiv

namespace TauCeti.NonabelianH1.Transposition

attribute [local instance] trivialMulDistribMulAction

local instance : ContinuousSMul (Perm (Fin 2)) (Perm (Fin 3)) :=
  ⟨continuous_of_discreteTopology⟩

/-- The cocycle for the trivial action given by the inclusion of `S₂` fixing the last letter. -/
noncomputable def inclusion : Cocycle (Perm (Fin 2)) (Perm (Fin 3)) :=
  (Cocycle.equivOfTrivial trivialMulDistribMulAction_smul).symm
    ⟨Perm.viaEmbeddingHom Fin.castSuccEmb, continuous_of_discreteTopology⟩

@[simp]
theorem inclusion_apply (σ : Perm (Fin 2)) :
    inclusion σ = σ.viaEmbedding Fin.castSuccEmb := by
  rw [inclusion, Cocycle.equivOfTrivial_symm_apply]
  exact Perm.viaEmbeddingHom_apply _ _

/-- The nonidentity element maps to the transposition of the first two letters. -/
theorem inclusion_swap : inclusion (swap 0 1) = swap 0 1 := by
  rw [inclusion_apply]
  apply Equiv.ext
  intro i
  obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
  · rw [← Fin.castSuccEmb_apply j, Perm.viaEmbedding_apply]
    decide +revert
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ (by simp)]
    decide

/-- The inclusion `S₂ → S₃` gives a nonneutral class in `H¹(S₂, S₃)` for the trivial action. -/
theorem mk_inclusion_ne_one : mk inclusion ≠ 1 := by
  rw [Ne, mk_eq_one_iff]
  rintro ⟨a, ha⟩
  have h := ha (swap 0 1)
  rw [inclusion_swap, trivialMulDistribMulAction_smul, inv_mul_cancel] at h
  exact absurd h (by decide)

/-- Transport by `(0 1 2)` sends the generator's image to `(1 2)`, whereas conjugation by
the inverse cycle does not. -/
theorem gaugeEquiv_swap :
    let b : Perm (Fin 3) := swap 0 1 * swap 1 2
    let x := inclusion (swap 0 1)
    (Twist.gaugeEquiv inclusion b (.ofOriginal x)).toOriginal = swap 1 2 ∧
      b⁻¹ * x * b ≠ swap 1 2 := by
  dsimp only
  rw [Twist.toOriginal_gaugeEquiv, Twist.toOriginal_ofOriginal, inclusion_swap]
  decide

/-- Changing the representative leaves the class above the original neutral element
nonneutral in the new twist. -/
theorem twistCongr_ofTwistEquiv_symm_one_ne_one (b : Perm (Fin 3)) :
    twistCongr (mk_smul b inclusion).symm ((ofTwistEquiv inclusion).symm 1) ≠ 1 := by
  rw [Ne, twistCongr_eq_one_iff, Equiv.symm_apply_eq, ofTwistEquiv_one]
  exact mk_inclusion_ne_one.symm

/-- Translating to the twist by the trivial cocycle fails to preserve the base point. -/
theorem ofTwistEquiv_symm_apply_ofTwistEquiv_one_ne_one :
    (ofTwistEquiv (1 : Cocycle (Perm (Fin 2)) (Perm (Fin 3)))).symm
      (ofTwistEquiv inclusion 1) ≠ 1 := by
  rw [Ne, ofTwistEquiv_symm_apply_ofTwistEquiv_one_eq_one_iff, mk_one]
  exact mk_inclusion_ne_one

end TauCeti.NonabelianH1.Transposition
