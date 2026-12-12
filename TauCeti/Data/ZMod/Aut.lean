/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Aut
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Automorphisms of cyclic groups modulo `m`

`ZMod.natCard_addEquiv` counts the additive automorphisms of `ZMod m` for nonzero `m`
by `m.totient`. `Nat.Prime.natCard_addEquiv_zmod_prime_pow_succ` evaluates this count
as `p ^ (n + 1) - p ^ n`, giving the cyclic case of automorphism counts for finite
abelian `p`-groups used in Cohen–Lenstra mass calculations.

`TauCeti.zmodUnitsMulEquivMulAut` identifies the units modulo `N` with the automorphisms of the
cyclic group `Multiplicative (ZMod N)`, a unit `u` acting by `i ↦ u * i`. It is Mathlib's
`ZMod.AddAutEquivUnits` read through `MulAutMultiplicative`.
-/

public section

namespace ZMod

/-- For nonzero `m`, the number of additive automorphisms of `ZMod m` is `m.totient`. -/
theorem natCard_addEquiv (m : ℕ) [NeZero m] : Nat.card (ZMod m ≃+ ZMod m) = m.totient := by
  calc
    Nat.card (ZMod m ≃+ ZMod m) = Nat.card (MulAut (Multiplicative (ZMod m))) :=
      Nat.card_congr ((MulAutMultiplicative (ZMod m)).toEquiv.trans Multiplicative.toAdd).symm
    _ = Nat.totient (Nat.card (Multiplicative (ZMod m))) := IsCyclic.card_mulAut _
    _ = m.totient := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end ZMod

namespace Nat.Prime

/-- For a prime `p`, the additive automorphisms of `ZMod (p ^ (n + 1))` number
`p ^ (n + 1) - p ^ n`. -/
theorem natCard_addEquiv_zmod_prime_pow_succ {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Nat.card (ZMod (p ^ (n + 1)) ≃+ ZMod (p ^ (n + 1))) = p ^ (n + 1) - p ^ n := by
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [ZMod.natCard_addEquiv, Nat.totient_prime_pow_succ hp n,
    Nat.mul_sub_left_distrib, mul_one, pow_succ]

end Nat.Prime

namespace TauCeti

/-- The units modulo `N` are the automorphisms of the cyclic group `Multiplicative (ZMod N)`: a unit
`u` acts by `i ↦ u * i`. This is Mathlib's `ZMod.AddAutEquivUnits` read through
`MulAutMultiplicative`. -/
noncomputable def zmodUnitsMulEquivMulAut (N : ℕ) :
    (ZMod N)ˣ ≃* MulAut (Multiplicative (ZMod N)) :=
  ((MulAutMultiplicative (ZMod N)).trans
    (AddEquiv.toMultiplicativeLeft (ZMod.AddAutEquivUnits N))).symm

/-- A unit operates on indices by multiplication modulo `N`. -/
@[simp]
theorem zmodUnitsMulEquivMulAut_apply {N : ℕ} (u : (ZMod N)ˣ) (i : ZMod N) :
    zmodUnitsMulEquivMulAut N u (.ofAdd i) = .ofAdd ((u : ZMod N) * i) := by
  rw [zmodUnitsMulEquivMulAut, MulEquiv.symm_trans_apply,
    AddEquiv.toMultiplicativeLeft_apply_symm_apply, ZMod.AddAutEquivUnits_symm_apply, toMul_ofMul]
  -- `MulAutMultiplicative_symm_apply_apply` takes an additive automorphism `a`, where the inverse
  -- of `MulAutMultiplicative` is applied to `Multiplicative.ofAdd a`; `Multiplicative.ofAdd` is
  -- the identity of the underlying type, so the lemma applies as stated
  exact (MulAutMultiplicative_symm_apply_apply (ZMod N) (AddAut.mulLeft u) (.ofAdd i)).trans
    (by simp [Units.smul_def])

end TauCeti
