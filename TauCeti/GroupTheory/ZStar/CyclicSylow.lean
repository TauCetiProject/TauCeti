/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Transfer
public import TauCeti.GroupTheory.ZStar.Basic

/-!
# `Z*_p(G)` for groups with a normal `p`-complement

If a Sylow `p`-subgroup `P` of a finite group `G` is commutative and has a normal complement `K`,
then `K` is the `p'`-core `O_{p'}(G)` (`Subgroup.IsComplement'.piCore_compl_singleton_eq`) and
`G ⧸ O_{p'}(G) ≅ P` is commutative, so every element of `G` is central modulo `O_{p'}(G)`:
`Z*_p(G) = G` (`Subgroup.IsComplement'.zStar_eq_top`).

By Burnside's transfer theorem a cyclic Sylow `p`-subgroup for the smallest prime divisor `p` of
`|G|` has a normal complement (Mathlib's `IsCyclic.isComplement'`). Hence, when `p` is at most
every prime divisor of `|G|` and a Sylow `p`-subgroup is cyclic, `Z*_p(G) = G`
(`IsCyclic.zStar_eq_top`). For `p = 2` the condition on `p` is automatic: if a Sylow
`2`-subgroup of a finite group is cyclic, then `Z*(G) = Z*_2(G) = G`
(`IsCyclic.zStar_two_eq_top`), and in particular the involution of a cyclic Sylow
`2`-subgroup is central modulo the largest normal subgroup of odd order. This is the cyclic case
of the Brauer–Suzuki theorem; the other case of a Sylow `2`-subgroup with a unique involution is
the generalized quaternion one.

The condition on `p` cannot be dropped: in the symmetric group `S₃` the Sylow `3`-subgroup is
cyclic, but `O_{3'}(S₃) = 1` and the centre of `S₃` is trivial, so `Z*_3(S₃) = 1`.

## References

* R. Waldecker, *Isolated Involutions in Finite Groups*, Mem. Amer. Math. Soc. 226 (2013),
  Theorem 2.19.
* M. Suzuki, *Group Theory II*, Springer, 1986, Chapter VI, §2.
-/

public section

open Subgroup TauCeti

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- If a Sylow `p`-subgroup of a finite group is commutative and has a normal complement, then
`Z*_p(G) = G`. -/
theorem Subgroup.IsComplement'.zStar_eq_top {P : Sylow p G} [IsMulCommutative P] {K : Subgroup G}
    [K.Normal] (h : K.IsComplement' P) : zStar p G = ⊤ := by
  refine eq_top_iff.mpr fun t _ ↦ mem_zStar_iff.mpr fun g ↦ ?_
  rw [h.piCore_compl_singleton_eq, ← QuotientGroup.eq_one_iff]
  -- `G ⧸ K` is isomorphic to the commutative group `P`.
  have hc : (g : G ⧸ K) * t = t * g := h.symm.QuotientMulEquiv.injective <| by
    simp only [map_mul]
    exact Std.Commutative.comm _ _
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hc, mul_inv_cancel_right, mul_inv_cancel]

/-- **Cyclic Sylow subgroups.** If `p` is at most every prime divisor of `|G|` and a Sylow
`p`-subgroup of the finite group `G` is cyclic, then `Z*_p(G) = G`. -/
theorem IsCyclic.zStar_eq_top {P : Sylow p G} (hP : IsCyclic P)
    (hp : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) : zStar p G = ⊤ := by
  have hpp : p.Prime := Fact.out
  by_cases hpG : p ∣ Nat.card G
  · -- `p` is the smallest prime divisor of `|G|`, so Burnside's transfer theorem applies.
    have hG1 : Nat.card G ≠ 1 := fun h ↦ hpp.one_lt.ne' (Nat.dvd_one.mp (h ▸ hpG))
    have hmin : (Nat.card G).minFac = p :=
      le_antisymm (Nat.minFac_le_of_dvd hpp.two_le hpG)
        (hp _ (Nat.minFac_prime hG1) (Nat.minFac_dvd _))
    -- Make `IsCyclic P` available to instance search, which then provides `IsMulCommutative P`.
    have := hP
    exact (IsCyclic.isComplement' hmin hP).zStar_eq_top
  · -- Otherwise `G` is its own `p'`-core.
    refine eq_top_iff.mpr (le_trans ?_ piCore_le_zStar)
    exact (piCore_eq_top_iff.mpr ((isPiGroup_compl_singleton_iff hpp).mpr hpG)).ge

/-- **The cyclic case of the Brauer–Suzuki theorem.** If a Sylow `2`-subgroup of a finite group
`G` is cyclic, then `Z*(G) = G`: every element of `G`, in particular the involution of the Sylow
subgroup, is central modulo the largest normal subgroup of odd order. -/
theorem IsCyclic.zStar_two_eq_top {P : Sylow 2 G} (hP : IsCyclic P) : zStar 2 G = ⊤ :=
  hP.zStar_eq_top fun _ hq _ ↦ hq.two_le
