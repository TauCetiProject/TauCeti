/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Units

import TauCeti.Data.ZMod.ExactDivisor

/-!
# Lifting units with prescribed prime-to-`p` reduction

A unit at a divisor of a level and a unit on the prime-to-`p` part of the full level
lift simultaneously exactly when they agree on the prime-to-`p` part of the divisor.
This compares congruence fibers through a change of level.
-/

public section

namespace ZMod

open TauCeti

/-- For `M ∣ N`, a unit `u` modulo `M` and a unit `v` modulo the prime-to-`p` part of `N`
admit a common lift to a unit modulo `N` exactly when their reductions agree on the
prime-to-`p` part of `M`. For nonprime `p`, `ordCompl[p]` leaves the modulus unchanged. -/
theorem exists_unitsMap_eq_and_eq_ordCompl_iff {M N : ℕ} [NeZero N] (hMN : M ∣ N)
    (p : ℕ) (u : (ZMod M)ˣ) (v : (ZMod (ordCompl[p] N))ˣ) :
    (∃ w : (ZMod N)ˣ, unitsMap hMN w = u ∧ unitsMap (Nat.ordCompl_dvd N p) w = v) ↔
      unitsMap (Nat.ordCompl_dvd M p) u =
        unitsMap (Nat.ordCompl_dvd_ordCompl_of_dvd hMN p) v := by
  constructor
  · rintro ⟨w, rfl, rfl⟩
    simp only [← MonoidHom.comp_apply, unitsMap_comp]
  · intro h
    have hproj := Nat.ordProj_dvd_ordProj_of_dvd (NeZero.ne N) hMN p
    have hcompl := Nat.ordCompl_dvd_ordCompl_of_dvd hMN p
    let : NeZero (ordProj[p] N) := ⟨(Nat.ordProj_pos N p).ne'⟩
    obtain ⟨a, ha⟩ := unitsMap_surjective hproj (unitsMap (Nat.ordProj_dvd M p) u)
    let eM := Nat.isExactDivisor_primePow (N := M) (p := p)
    let eN := Nat.isExactDivisor_primePow (N := N) (p := p)
    refine ⟨eN.unitsEquivProd.symm (a, v), ?_, ?_⟩
    · rw [eN.unitsMap_unitsEquivProd_symm eM hproj hcompl, ha, ← h, MulEquiv.symm_apply_eq]
      exact Prod.ext (eM.unitsEquivProd_apply_fst u).symm (eM.unitsEquivProd_apply_snd u).symm
    · simpa only [unitsMap_self, MonoidHom.id_apply] using
        eN.unitsMap_unitsEquivProd_symm_of_dvd_div dvd_rfl a v

end ZMod
