/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Commutator
import Mathlib.GroupTheory.GroupAction.Ring

/-!
# Ring identities for G₂ root strings

The short pair and the full string share the three brackets linking `x, z, w, v, s`.
For the full string one also has `[x,y] = z`. The Jacobi identity relates the two
descriptions of the highest root via `[y,v]` and `[w,z]`. The commutation arguments
work without a unit and use only injectivity of the indicated scalar actions.

## Main results

* `TauCeti.Associative.commute_of_g2_short_pair` gives the commutations of a short pair.
* `TauCeti.Associative.commutator_eq_three_nsmul_of_commute` relates the highest-root brackets.
* `TauCeti.Associative.commute_of_g2_root_string` gives the commutations of the full string.
* `TauCeti.Associative.pow_eq_zero_of_g2_short_pair` bounds the three correction powers.
* `TauCeti.Associative.pow_eq_zero_of_g2_root_string` bounds all four powers in the full string.

## References

* R. W. Carter, *Simple Groups of Lie Type*, §4.2 and Theorem 5.2.2.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§25--26.
-/

public section

namespace TauCeti.Associative

variable {B : Type*} [NonUnitalRing B]

/-- In the G₂ short-pair relations the three correction terms commute pairwise.
The second input also commutes with the first cubic correction. Both normalizations
`(m, n, k) = (2, 3, 3)` and `(1, 2, 2)` work whenever the first two multipliers act injectively. -/
theorem commute_of_g2_short_pair {x y z w s : B} {m n k : ℕ}
    (hxy : x * y = y * x + m • z)
    (hxz : x * z = z * x + n • w) (hzy : z * y = y * z + k • s)
    (hxw : Commute x w) (hxs : Commute x s) (hys : Commute y s)
    (hm : IsSMulRegular B m) (hn : IsSMulRegular B n) :
    Commute y w ∧ Commute z w ∧ Commute z s ∧ Commute w s := by
  have hyw : Commute y w := by
    refine Commute.symm (.of_commutator_eq_smul_of_commute_lie ?_ ?_ hxz hn)
    · rw [lie_eq_iff_mul_eq_mul_add.mpr hzy]
      exact hxs.smul_right k
    · rw [lie_eq_iff_mul_eq_mul_add.mpr hxy]
      exact (Commute.refl z).smul_right m
  have hzs := hxs.of_commutator_eq_smul hys hxy hm
  exact ⟨hyw, hxw.of_commutator_eq_smul hyw hxy hm, hzs,
    hxs.of_commutator_eq_smul hzs hxz hn⟩

-- The two possible brackets defining the highest root agree up to the factor three.
private theorem lie_three_nsmul_eq_lie {x y z w v : B}
    (hxy : x * y = y * x + z) (hxw : x * w = w * x + 3 • v) (hyw : Commute y w) :
    ⁅y, 3 • v⁆ = ⁅w, z⁆ := by
  have h : ⁅z, w⁆ = -⁅y, 3 • v⁆ := by
    simpa only [lie_eq_iff_mul_eq_mul_add.mpr hxy, lie_eq_iff_mul_eq_mul_add.mpr hxw,
      commute_iff_lie_eq.mp hyw, commute_iff_lie_eq.mp (Commute.zero_right x), zero_sub]
      using lie_lie_eq_sub x y w
  have hskew : -⁅z, w⁆ = ⁅w, z⁆ := by rw [Ring.lie_def, Ring.lie_def, neg_sub]
  simpa only [h, neg_neg] using hskew

/-- In a G₂ string the bracket `[y,v] = s` forces `[w,z] = 3s` by Jacobi. -/
theorem commutator_eq_three_nsmul_of_commute {x y z w v s : B}
    (hxy : x * y = y * x + z) (hxw : x * w = w * x + 3 • v) (hyw : Commute y w)
    (hyv : y * v = v * y + s) :
    w * z = z * w + 3 • s := by
  rw [← lie_eq_iff_mul_eq_mul_add, ← lie_three_nsmul_eq_lie hxy hxw hyw,
    Ring.lie_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, hyv, add_sub_cancel_left]

section RootString

variable {x y z w v s : B}
  (hxy : x * y = y * x + z) (hxz : x * z = z * x + 2 • w)
  (hxw : x * w = w * x + 3 • v) (hwz : w * z = z * w + 3 • s)
  (hxv : Commute x v) (hyz : Commute y z)
  (h2 : IsSMulRegular B (2 : ℕ)) (h3 : IsSMulRegular B (3 : ℕ))

include hxy hxz hxw hwz hxv hyz h2 h3

-- Both the commutations and the power bounds reduce to the short pair x, z
-- once the highest root commutes with both of them.
private theorem commute_highest_root :
    Commute x s ∧ Commute y w ∧ Commute y s ∧ Commute z s := by
  have hyw := hyz.of_commutator_eq_of_commutator_eq_smul_left hxy hxz h2
  have hys := (hyw.symm.of_commutator_eq_smul hyz.symm hwz h3).symm
  have hxy' := lie_eq_iff_mul_eq_mul_add.mpr hxy
  have hxz' := lie_eq_iff_mul_eq_mul_add.mpr hxz
  have hxw' := lie_eq_iff_mul_eq_mul_add.mpr hxw
  have hwz' := lie_eq_iff_mul_eq_mul_add.mpr hwz
  have hyv : ⁅y, 3 • v⁆ = 3 • s :=
    (lie_three_nsmul_eq_lie hxy hxw hyw).trans hwz'
  -- Two applications of Jacobi identify opposite brackets with the same element.
  have hzv : ⁅z, 3 • v⁆ = ⁅x, 3 • s⁆ := by
    rw [← hxy', lie_lie_eq_sub, hyv, commute_iff_lie_eq.mp (hxv.smul_right (3 : ℕ))]
    rw [commute_iff_lie_eq.mp (Commute.zero_right y), sub_zero]
  have hvz : ⁅3 • v, z⁆ = ⁅x, 3 • s⁆ := by
    simpa only [hxw', hwz', hxz', commute_iff_lie_eq.mp ((Commute.refl w).smul_right (2 : ℕ)),
      sub_zero] using lie_lie_eq_sub x w z
  have hxs : Commute x s := by
    have h : Commute x (3 • s) := by
      rw [commute_iff_lie_eq]
      apply h2
      have hsum : ⁅z, 3 • v⁆ + ⁅3 • v, z⁆ = 0 := by
        simp only [Ring.lie_def, sub_add_sub_cancel, sub_self]
      simpa only [hzv, hvz, two_smul, smul_zero] using hsum
    exact (h.symm.of_smul_left h3).symm
  have hzs := hxs.of_commutator_eq hys hxy
  exact ⟨hxs, hyw, hys, hzs⟩

/-- The four G₂ root-string brackets `[x,y] = z`, `[x,z] = 2w`, `[x,w] = 3v`, `[w,z] = 3s`
and the end commutations `[x,v] = [y,z] = 0` force the remaining commutations when
multiplication by two and three is injective. -/
theorem commute_of_g2_root_string :
    Commute x s ∧ Commute y w ∧ Commute y s ∧ Commute z v ∧ Commute z s ∧
      Commute w v ∧ Commute w s ∧ Commute v s := by
  obtain ⟨hxs, hyw, hys, hzs⟩ := commute_highest_root hxy hxz hxw hwz hxv hyz h2 h3
  obtain ⟨hzv', hwv, hws, hvs⟩ := commute_of_g2_short_pair hxz hxw hwz hxv hxs hzs h2 h3
  exact ⟨hxs, hyw, hys, hzv', hzs, hwv, hws, hvs⟩

end RootString

/-- For a G₂ short pair with `x ^ k = y ^ i = 0`, the cubic corrections `w` and `s`
are killed by the same respective powers. The quadratic correction `z` is killed by
the power `i * (k + 1)` when two, three and both factorials act injectively. -/
theorem pow_eq_zero_of_g2_short_pair {A : Type*} [Ring A] {x y z w s : A}
    (hxy : x * y = y * x + 2 • z) (hxz : x * z = z * x + 3 • w)
    (hzy : z * y = y * z + 3 • s) (hxw : Commute x w) (hxs : Commute x s)
    (hys : Commute y s) {k i : ℕ} (hk : x ^ k = 0) (hi : y ^ i = 0)
    (h2 : IsSMulRegular A (2 : ℕ)) (h3 : IsSMulRegular A (3 : ℕ))
    (hk' : IsSMulRegular A k.factorial) (hi' : IsSMulRegular A i.factorial) :
    z ^ (i * (k + 1)) = 0 ∧ w ^ k = 0 ∧ s ^ i = 0 := by
  obtain ⟨_, hzw, hzs, _⟩ := commute_of_g2_short_pair hxy hxz hzy hxw hxs hys h2 h3
  have hw : w ^ k = 0 := by
    apply h3.pow k
    simp only [smul_zero, ← smul_pow]
    exact pow_eq_zero_of_commutator_eq hxz (hzw.smul_right _) hk hk'
  have hs : s ^ i = 0 := by
    have hyz : y * z = z * y + -(3 • s) := by rw [hzy, add_neg_cancel_right]
    have h := pow_eq_zero_of_commutator_eq hyz (hzs.smul_right _).neg_right hi hi'
    apply h3.pow i
    simp only [smul_zero, ← smul_pow]
    rw [neg_pow, neg_one_pow_mul_eq_zero_iff] at h
    exact h
  refine ⟨?_, hw, hs⟩
  have h : 2 • z * y = y * (2 • z) + 2 • (3 • s) := by
    rw [smul_mul_assoc, hzy, smul_add, mul_smul_comm]
  apply h2.pow (i * (k + 1))
  simp only [smul_zero, ← smul_pow]
  exact pow_eq_zero_of_commutator_eq_of_commutator_eq hxy h
    ((hxs.smul_right 3).smul_right 2) ((hys.smul_right 3).smul_right 2) hk
    (by rw [smul_pow, smul_pow, hs, smul_zero, smul_zero]) hk'

/-- In the full G₂ string, if `x ^ k = 0`, then the same power kills `z`, `v` and `s`,
and the power `k * (k + 1)` kills `w`, provided two, three and `k!` act injectively. -/
theorem pow_eq_zero_of_g2_root_string {A : Type*} [Ring A] {x y z w v s : A}
    (hxy : x * y = y * x + z) (hxz : x * z = z * x + 2 • w)
    (hxw : x * w = w * x + 3 • v) (hwz : w * z = z * w + 3 • s)
    (hxv : Commute x v) (hyz : Commute y z) {k : ℕ} (hk : x ^ k = 0)
    (h2 : IsSMulRegular A (2 : ℕ)) (h3 : IsSMulRegular A (3 : ℕ))
    (hreg : IsSMulRegular A k.factorial) :
    z ^ k = 0 ∧ w ^ (k * (k + 1)) = 0 ∧ v ^ k = 0 ∧ s ^ k = 0 := by
  have hz := pow_eq_zero_of_commutator_eq hxy hyz hk hreg
  obtain ⟨hxs, _, _, hzs⟩ := commute_highest_root hxy hxz hxw hwz hxv hyz h2 h3
  exact ⟨hz, pow_eq_zero_of_g2_short_pair hxz hxw hwz hxv hxs hzs hk hz h2 h3 hreg hreg⟩

end TauCeti.Associative
