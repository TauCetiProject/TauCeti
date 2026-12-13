/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import TauCeti.GroupTheory.Perm.MultipleTransitivity
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.GroupTheory.Perm.PermCongr

/-!
# Transitivity from cyclic rotation

A permutation subgroup containing cyclic rotation acts transitively on the finite ordinal.
This gives a transitivity criterion for groups specified by generators, including the empty
and singleton ordinals. Conversely, a permutation generating a transitive group is conjugate to
cyclic rotation (`TauCeti.isPretransitive_zpowers_iff_isConj_finRotate`).

For prime `l`, rotation acts freely on the nonempty proper subsets of `Fin l`, so
`j ↦ finRotate l ^ j • S` enumerates the orbit of such a subset `S` exactly once
(`TauCeti.finRotateOrbitEquiv`).
-/

public section

namespace TauCeti

open Equiv Equiv.Perm _root_.MulAction

/-- A permutation subgroup containing cyclic rotation acts transitively. -/
theorem isPretransitive_of_finRotate_mem {n : ℕ}
    {G : Subgroup (Perm (Fin n))} (hg : finRotate n ∈ G) : IsPretransitive G (Fin n) := by
  rcases n with _ | _ | n
  · infer_instance
  · refine ⟨fun x y ↦ ⟨1, ?_⟩⟩
    exact Fin.ext (by omega)
  · exact isPretransitive_of_isCycle_mem_of_support_eq_univ isCycle_finRotate hg
      supportFinset_finRotate

/-- **A permutation generates a transitive group exactly when it is conjugate to cyclic
rotation**, that is, when it is a single cycle through every point of the finite ordinal. -/
theorem isPretransitive_zpowers_iff_isConj_finRotate {n : ℕ} {σ : Perm (Fin n)} :
    IsPretransitive (Subgroup.zpowers σ) (Fin n) ↔ IsConj σ (finRotate n) := by
  refine ⟨fun hσ => ?_, fun h => ?_⟩
  · rcases lt_or_ge n 2 with hn | hn
    · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
      rw [Subsingleton.elim σ (finRotate n)]
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    have hc : σ.IsCycleOn Set.univ := ⟨σ.bijective.bijOn_univ, fun x _ y _ => by
      obtain ⟨⟨g, hg⟩, hxy⟩ := hσ.exists_smul_eq x y
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
      exact ⟨k, by simpa [Subgroup.smul_def] using hxy⟩⟩
    have hsupp : σ.supportFinset = Finset.univ := Finset.eq_univ_of_forall fun x =>
      mem_supportFinset_iff.2 (hc.apply_ne Set.nontrivial_univ (Set.mem_univ x))
    exact (isCycle_iff_exists_isCycleOn.2 ⟨_, Set.nontrivial_univ, hc, fun _ _ => Set.mem_univ _⟩
      ).isConj (isCycle_finRotate_of_le hn) (by rw [hsupp, supportFinset_finRotate_of_le hn])
  · -- Transport the transitivity of the powers of rotation along the conjugation.
    obtain ⟨c, rfl⟩ := isConj_iff.1 h.symm
    rw [← MulAut.conj_apply, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers,
      conj_eq_permCongrHom, isPretransitive_map_permCongrHom_iff]
    exact isPretransitive_of_finRotate_mem (Subgroup.mem_zpowers _)

section Orbit

open scoped Pointwise

/-- **Rotation enumerates the orbit of a nonempty proper subset.** For prime `l` and a nonempty
finset `S ≠ univ` of `Fin l`, `j ↦ finRotate l ^ j • S` is a bijection from `Fin l` onto the orbit
of `S` under the powers of `finRotate l` (`TauCeti.finRotateOrbitEquiv_apply`). -/
noncomputable def finRotateOrbitEquiv {l : ℕ} (hl : l.Prime) {S : Finset (Fin l)}
    (hne : S.Nonempty) (hS : S ≠ Finset.univ) :
    Fin l ≃ orbit (Subgroup.zpowers (finRotate l)) S :=
  have hord : orderOf (finRotate l) = l := orderOf_finRotate hl.ne_zero
  have := isPretransitive_of_finRotate_mem (Subgroup.mem_zpowers (finRotate l))
  -- The powers of `finRotate l` form a group of prime order, which acts freely on `S`.
  have hbot : stabilizer (Subgroup.zpowers (finRotate l)) S = ⊥ :=
    stabilizer_finset_eq_bot_of_prime_card_of_isPretransitive
      (by rwa [Nat.card_zpowers, hord]) hne hS
  (finCongr hord.symm).trans <|
    (finEquivZPowers (orderOf_pos_iff.mp (hord.symm ▸ hl.pos))).trans <|
      QuotientGroup.quotientBot.symm.toEquiv.trans <|
        (Subgroup.quotientEquivOfEq hbot.symm).trans (orbitEquivQuotientStabilizer _ S).symm

@[simp]
theorem finRotateOrbitEquiv_apply {l : ℕ} (hl : l.Prime) {S : Finset (Fin l)}
    (hne : S.Nonempty) (hS : S ≠ Finset.univ) (j : Fin l) :
    (finRotateOrbitEquiv hl hne hS j : Finset (Fin l)) = (finRotate l ^ (j : ℕ)) • S := by
  rw [finRotateOrbitEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.trans_apply, finEquivZPowers_apply]
  exact (orbitEquivQuotientStabilizer_symm_apply _ S _).symm

end Orbit

end TauCeti
