/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Cycle.Enumeration
public import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Root-of-unity weights on a periodic permutation cycle

The weights advance by a nonidentity root of unity at each step around the cycle.
-/

public section

namespace Equiv.Perm

open Function TauCeti

/-- Along a nontrivial periodic cycle of length dividing `m`, there are unit weights
that advance by multiplication by one fixed nonidentity `m`-th root of unity. -/
theorem exists_cycleWeight_rootsOfUnity
    {k α : Type*} [CommMonoid k] (p : Equiv.Perm α) {m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity k m] {a : α} (hper : IsPeriodicPt p m a) (ha : p a ≠ a) :
    ∃ (u : rootsOfUnity m k) (w : {x : α // p.SameCycle a x} → kˣ),
      u ≠ 1 ∧ ∀ (x : α) (hx : p.SameCycle a x),
        w ⟨p x, hx.apply_right⟩ = (u : kˣ) * w ⟨x, hx⟩ := by
  classical
  let d := minimalPeriod p a
  have hd : 0 < d := hper.minimalPeriod_pos (NeZero.pos m)
  have hdiv : d ∣ m := hper.minimalPeriod_dvd
  have hone : 1 < d := by
    apply lt_of_le_of_ne hd
    exact fun h ↦ ha ((minimalPeriod_eq_one_iff_isFixedPt.mp h.symm).eq)
  have : NeZero d := ⟨hd.ne'⟩
  have := HasEnoughRootsOfUnity.of_dvd k hdiv
  obtain ⟨U, hU⟩ := exists_rootsOfUnity_isPrimitiveRoot_of_dvd (M := k) hdiv
  have hUne : U ≠ 1 := fun h ↦ hU.ne_one hone (by simp [h])
  have hup : (U : kˣ) ^ d = 1 := hU.pow_eq_one
  let e := p.cycleIterateEquiv a hd
  let j (x : {x : α // p.SameCycle a x}) := (e.symm x).val
  let w (x : {x : α // p.SameCycle a x}) := (U : kˣ) ^ j x
  refine ⟨U, w, hUne, ?_⟩
  intro x hx
  have heq (y : {x : α // p.SameCycle a x}) : p^[j y] a = y.val := by
    rw [← p.cycleIterateEquiv_apply_val a hd, e.apply_symm_apply]
  have hj : j ⟨p x, hx.apply_right⟩ = (j ⟨x, hx⟩ + 1) % d := by
    apply (iterate_eq_iterate_iff_of_lt_minimalPeriod (e.symm _).isLt (Nat.mod_lt _ hd)).mp
    rw [heq, iterate_mod_minimalPeriod_eq, iterate_succ_apply', heq]
  dsimp only [w]
  rw [hj]
  have hpow := congrArg (fun n : ℕ ↦ (U : kˣ) ^ n) (Nat.mod_add_div (j ⟨x, hx⟩ + 1) d)
  simpa only [pow_add, pow_mul, hup, one_pow, mul_one, pow_succ'] using hpow

end Equiv.Perm
