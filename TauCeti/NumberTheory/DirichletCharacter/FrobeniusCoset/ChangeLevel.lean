/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.FrobeniusCoset

import TauCeti.Data.ZMod.ExactDivisor.Reduction
import TauCeti.Data.ZMod.Units

/-!
# Changing the level of cyclotomic Frobenius cosets

Precomposing a map from cyclotomic units with reduction from a larger level preserves both
its inertia subgroups and its Frobenius cosets, even at primes dividing the larger level.
Consequently cyclotomic Artin maps that agree after passage to a common level prescribe the
same Frobenius data.
-/

public section

namespace MonoidHom

variable {M N : ℕ} [NeZero N] {G : Type*} [Group G]

/-- Pulling a cyclotomic unit map back along reduction does not change its inertia image. -/
@[simp] theorem cyclotomicInertia_comp_unitsMap (f : (ZMod M)ˣ →* G) (hMN : M ∣ N) (p : ℕ) :
    (f.comp (ZMod.unitsMap hMN)).cyclotomicInertia p = f.cyclotomicInertia p := by
  ext g
  simp only [mem_cyclotomicInertia_iff, MonoidHom.comp_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h := (ZMod.exists_unitsMap_eq_and_eq_ordCompl_iff hMN p _ 1).mp ⟨w, rfl, hw⟩
    exact ⟨_, h.trans (map_one _), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨w, hw, hw'⟩ := (ZMod.exists_unitsMap_eq_and_eq_ordCompl_iff hMN p u 1).mpr
      (hu.trans (map_one _).symm)
    exact ⟨w, hw', congrArg f hw⟩

variable [NeZero M]

/-- Pulling back along reduction preserves the whole Frobenius coset at each prime power. -/
@[simp] theorem frobeniusCoset_comp_unitsMap (f : (ZMod M)ˣ →* G) (hMN : M ∣ N)
    {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (f.comp (ZMod.unitsMap hMN)).frobeniusCoset hp i = f.frobeniusCoset hp i := by
  ext g
  simp only [mem_frobeniusCoset_iff, MonoidHom.comp_apply]
  let v := ZMod.unitOfCoprime p (Nat.coprime_ordCompl hp (NeZero.ne N)) ^ i
  have hv : ZMod.unitsMap (Nat.ordCompl_dvd_ordCompl_of_dvd hMN p) v =
      ZMod.unitOfCoprime p (Nat.coprime_ordCompl hp (NeZero.ne M)) ^ i := by
    simp only [v, map_pow, ZMod.unitsMap_unitOfCoprime]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h := (ZMod.exists_unitsMap_eq_and_eq_ordCompl_iff hMN p _ v).mp ⟨w, rfl, hw⟩
    exact ⟨_, h.trans hv, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨w, hw, hw'⟩ := (ZMod.exists_unitsMap_eq_and_eq_ordCompl_iff hMN p u v).mpr
      (hu.trans hv.symm)
    exact ⟨w, hw', congrArg f hw⟩

/-- Pullback along reduction preserves the natural-number-indexed Frobenius cosets. -/
@[simp] theorem primePowerFrobeniusCoset_comp_unitsMap (f : (ZMod M)ˣ →* G) (hMN : M ∣ N)
    (n : ℕ) : (f.comp (ZMod.unitsMap hMN)).primePowerFrobeniusCoset n =
      f.primePowerFrobeniusCoset n := by
  classical
  simp only [primePowerFrobeniusCoset_def, frobeniusCoset_comp_unitsMap]

end MonoidHom
