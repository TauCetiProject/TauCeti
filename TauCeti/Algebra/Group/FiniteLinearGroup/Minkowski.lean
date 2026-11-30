/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Nat.Factors
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CongruenceKernel
import TauCeti.RingTheory.RootsOfUnity.Congruence

/-!
# Minkowski’s torsion congruence lemma

`Matrix.GeneralLinearGroup.eq_one_of_isOfFinOrder_of_map_intCast_eq_one` proves that reduction
from `GL n ℤ` to `GL n (ZMod m)` has torsion-free kernel for `3 ≤ m`, including even moduli.
`Matrix.GeneralLinearGroup.map_intCast_eq_one_iff_natCast_dvd_sub_one` expresses the congruence
condition as divisibility in the integer matrix ring.
For the underlying prime-power result over general rings, see
`TauCeti.eq_one_of_isOfFinOrder_of_pow_dvd_sub_one`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Reduction of `g : GL n ℤ` modulo `m` is the identity exactly when `g - 1` is divisible by
the scalar matrix `m` in the ring of integer matrices. -/
theorem map_intCast_eq_one_iff_natCast_dvd_sub_one (g : GL n ℤ) (m : ℕ) :
    map (Int.castRingHom (ZMod m)) g = 1 ↔ (m : Matrix n n ℤ) ∣ (g : Matrix n n ℤ) - 1 := by
  have hmatrix : map (Int.castRingHom (ZMod m)) g = 1 ↔
      (Int.castRingHom (ZMod m)).mapMatrix ((g : Matrix n n ℤ) - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact Units.ext_iff
  rw [hmatrix]
  constructor
  · intro hzero
    have hentry (i j : n) : (m : ℤ) ∣ ((g : Matrix n n ℤ) - 1) i j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (congrFun hzero i) j)
    choose Y hY using hentry
    refine ⟨Matrix.of Y, ?_⟩
    rw [← nsmul_eq_mul]
    ext i j
    simpa only [Matrix.smul_apply, Matrix.of_apply, nsmul_eq_mul] using hY i j
  · rintro ⟨Y, hY⟩
    have hcast : (m : Matrix n n (ZMod m)) = 0 := by
      rw [← Matrix.diagonal_natCast, ZMod.natCast_self, Matrix.diagonal_zero]
    rw [hY, map_mul, map_natCast, hcast, zero_mul]

/-- **Minkowski’s lemma.** An element of finite order in `GL n ℤ` that reduces to the identity
in `GL n (ZMod m)` for `3 ≤ m` is the identity. See H. Minkowski,
*Zur Theorie der positiven quadratischen Formen*, J. Reine Angew. Math. 101 (1887), 196–202. -/
theorem eq_one_of_isOfFinOrder_of_map_intCast_eq_one (g : GL n ℤ) {m : ℕ} (hm : 3 ≤ m)
    (hg : IsOfFinOrder g)
    (hmap : map (Int.castRingHom (ZMod m)) g = 1) : g = 1 := by
  obtain ⟨p, k, hp, hk, hpm⟩ : ∃ p k : ℕ, p.Prime ∧ 3 ≤ p ^ k ∧ p ^ k ∣ m := by
    rcases m.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨k, rfl⟩ | ⟨p, hp, hd, ho⟩
    · exact ⟨2, k, Nat.prime_two, hm, dvd_rfl⟩
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        obtain ⟨a, ha⟩ := ho
        omega
      exact ⟨p, 1, hp, by simpa only [pow_one] using hp3, by simpa only [pow_one] using hd⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hreg : IsLeftRegular (p : Matrix n n ℤ) := by
    simpa only [Matrix.scalar_apply, Matrix.diagonal_natCast] using
      Matrix.isLeftRegular_scalar (n := n) (IsSMulRegular.of_ne_zero hp0)
  have hsep : IsHausdorff (Ideal.span {(p : ℤ)}) ℤ := by
    apply IsHausdorff.of_isDomain
    rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
    have := hp.two_le
    omega
  have hsepM (x : Matrix n n ℤ) (hx : ∀ j : ℕ, (p : Matrix n n ℤ) ^ j ∣ x) : x = 0 :=
    Matrix.eq_zero_of_forall_scalar_pow_dvd hsep
      (by simpa only [Matrix.scalar_apply, Matrix.diagonal_natCast] using hx)
  have hdvd : (p : Matrix n n ℤ) ^ k ∣ (g : Matrix n n ℤ) - 1 := by
    rw [← Nat.cast_pow]
    exact (Nat.cast_dvd_cast hpm).trans ((map_intCast_eq_one_iff_natCast_dvd_sub_one g m).mp hmap)
  exact Units.ext (TauCeti.eq_one_of_isOfFinOrder_of_pow_dvd_sub_one hp hreg hsepM hk
    (Units.isOfFinOrder_val.mpr hg) hdvd)

end Matrix.GeneralLinearGroup
