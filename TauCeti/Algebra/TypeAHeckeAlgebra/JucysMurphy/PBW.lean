/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Finite

/-!
# PBW expansions of the Jucys–Murphy elements

The additive Jucys–Murphy element on strand `k`, with strands counted from zero, is
`q⁻¹ • ∑ j < k, T_(j,k)`. Here `T_(j,k)` is the PBW element of the transposition, not
conjugation of a generator by a Hecke unit. The normalized element is consequently
`1 + (q - q⁻¹) • ∑ j < k, T_(j,k)`.

These identities express the recursively defined commuting elements in the permutation basis,
so their action on tableau modules can be computed by the PBW multiplication rules. They hold
over every commutative ring and every unit parameter, including repeated-root fibers and
`q² = 1`; no quantum integer is inverted. The coordinate formula specifies the coefficient
at every permutation, including the empty sum on strand zero.

## References

* G. E. Murphy, *On the representation theory of the symmetric groups and associated Hecke
  algebras*, J. Algebra 152 (1992), 492–513.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open BraidGroup

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

/-- The two length-increasing multiplications extending a transposition to the next strand.
The hypothesis places the other endpoint strictly before both strands of the generator. -/
theorem T_mul_Tw_swap_mul_T (i : Fin (n - 1)) (j : Fin n) (hj : j < strand i) :
    T q i * Tw q (permCoxeterSystem n) (Equiv.swap j (strand i)) * T q i =
      (Tw q (permCoxeterSystem n) (Equiv.swap j (strandSucc i)) : TypeAHeckeAlgebra R q n) := by
  have his : strand i < strandSucc i := by simp [Fin.lt_def, val_strand, val_strandSucc]
  have hji : j ≠ strand i := ne_of_lt hj
  have hjs : j ≠ strandSucc i := ne_of_lt (hj.trans his)
  have hl : ¬ (permCoxeterSystem n).IsLeftDescent (Equiv.swap j (strand i)) i := by
    rw [isLeftDescent_permCoxeterSystem_iff]
    simp only [Equiv.swap_inv, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hjs.symm (strand_ne_strandSucc i).symm]
    exact not_lt_of_ge (hj.trans his).le
  have hr : ¬ (permCoxeterSystem n).IsRightDescent
      (transposition i * Equiv.swap j (strand i)) i := by
    rw [isRightDescent_permCoxeterSystem_iff]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hjs.symm (strand_ne_strandSucc i).symm,
      transposition_eq_swap,
      Equiv.swap_apply_of_ne_of_ne hji hjs]
    exact not_lt_of_ge hj.le
  rw [T_mul_Tw_of_not_isLeftDescent _ hl, permCoxeterSystem_simple,
    Tw_mul_T_of_not_isRightDescent _ hr]
  congr 1
  rw [permCoxeterSystem_simple, Equiv.mul_swap_eq_swap_mul, mul_assoc,
    transposition_mul_self, mul_one]
  simp only [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hji hjs,
    Equiv.swap_apply_left]

/-- The additive Jucys–Murphy element has constant coefficient `q⁻¹` on the PBW
transpositions joining its strand to an earlier strand, and no other terms. -/
theorem additiveJucysMurphy_eq_smul_sum_Tw_swap (k : Fin n) :
    additiveJucysMurphy q k =
      (↑q⁻¹ : R) • ∑ j : Fin k.val,
        Tw q (permCoxeterSystem n) (Equiv.swap (j.castLE (Nat.le_of_lt k.isLt)) k) := by
  classical
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    induction k using Fin.induction with
    | zero =>
      rw [additiveJucysMurphy_zero]
      have hsum : (∑ j : Fin (0 : Fin (n + 1)).val,
          Tw q (permCoxeterSystem (n + 1))
            (Equiv.swap (j.castLE (Nat.le_of_lt (0 : Fin (n + 1)).isLt)) 0)) = 0 :=
        Finset.sum_eq_zero fun j _ => Fin.elim0 j
      rw [hsum, smul_zero]
    | succ i ih =>
      have hrec : additiveJucysMurphy q i.succ =
          T (n := n + 1) q i * additiveJucysMurphy q i.castSucc * T (n := n + 1) q i +
            (↑q⁻¹ : R) • T (n := n + 1) q i := additiveJucysMurphy_succ i.val i.succ.isLt
      rw [hrec, ih, mul_smul_comm,
        smul_mul_assoc, ← smul_add]
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [Fin.sum_univ_castSucc, Finset.mul_sum, Finset.sum_mul]
      congr 2
      · apply Finset.sum_congr rfl
        intro j _
        have hs : strand (n := n + 1) i = i.castSucc := Fin.ext (by simp)
        have ht : strandSucc (n := n + 1) i = i.succ := Fin.ext (by simp)
        have hjcast : j.castLE (Nat.le_of_lt i.castSucc.isLt) =
            j.castSucc.castLE (Nat.le_of_lt i.succ.isLt) := Fin.ext (by simp)
        simpa only [hs, ht, hjcast] using
          T_mul_Tw_swap_mul_T (q := q) (n := n + 1) i
            (j.castLE (Nat.le_of_lt i.castSucc.isLt))
            (by simpa only [Fin.lt_def, val_strand, Fin.val_castLE] using j.isLt)
      · have hlast : (Fin.last i.val).castLE (Nat.le_of_lt i.succ.isLt) = i.castSucc :=
          Fin.ext (by simp)
        rw [← Tw_simple (permCoxeterSystem (n + 1)) i, permCoxeterSystem_simple,
          transposition_eq_swap_castSucc_succ, hlast]

/-- The normalized Jucys–Murphy element has identity term `1` and coefficient
`q - q⁻¹` on each transposition joining its strand to an earlier strand. -/
theorem jucysMurphy_eq_one_add_smul_sum_Tw_swap (k : Fin n) :
    jucysMurphy q k = 1 + ((q : R) - ↑q⁻¹) • ∑ j : Fin k.val,
      Tw q (permCoxeterSystem n) (Equiv.swap (j.castLE (Nat.le_of_lt k.isLt)) k) := by
  rw [jucysMurphy_eq_one_add_smul_additiveJucysMurphy,
    additiveJucysMurphy_eq_smul_sum_Tw_swap, smul_smul]
  congr 2
  calc
    ((q : R) ^ 2 - 1) * ↑q⁻¹ = (q : R) * ((q : R) * ↑q⁻¹) - ↑q⁻¹ := by ring
    _ = (q : R) - ↑q⁻¹ := by rw [Units.mul_inv, mul_one]

open Classical in
/-- The PBW coordinates of an additive Jucys–Murphy element. Only transpositions with
an earlier strand occur, each exactly once and with coefficient `q⁻¹`. -/
@[simp]
theorem basisTw_repr_additiveJucysMurphy (k : Fin n) (w : Equiv.Perm (Fin n)) :
    (basisTw q (permCoxeterSystem n)).repr (additiveJucysMurphy q k) w =
      if ∃ j : Fin k.val, Equiv.swap (j.castLE (Nat.le_of_lt k.isLt)) k = w
        then (↑q⁻¹ : R) else 0 := by
  classical
  rw [additiveJucysMurphy_eq_smul_sum_Tw_swap, map_smul, map_sum]
  simp only [Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply, smul_eq_mul,
    ← coe_basisTw, Module.Basis.repr_self_apply]
  split_ifs with hw
  · obtain ⟨j, rfl⟩ := hw
    have hinj : Function.Injective
        (fun j : Fin k.val => Equiv.swap (j.castLE (Nat.le_of_lt k.isLt)) k) := by
      intro a b hab
      apply Fin.ext
      simpa only [Fin.val_castLE] using
        congrArg (fun x : Fin n => x.val) ((Equiv.swap_injective_of_right k) hab)
    simp only [hinj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one]
  · have hne (j : Fin k.val) : Equiv.swap (j.castLE (Nat.le_of_lt k.isLt)) k ≠ w := by
      exact fun h => hw ⟨j, h⟩
    simp [hne]

open Classical in
/-- The PBW coordinates of the normalized Jucys–Murphy element, including its identity term.
The transposition coefficients vanish at `q = q⁻¹`, while the additive coordinates need not. -/
@[simp]
theorem basisTw_repr_jucysMurphy (k : Fin n) (w : Equiv.Perm (Fin n)) :
    (basisTw q (permCoxeterSystem n)).repr (jucysMurphy q k) w =
      (if w = 1 then 1 else 0) +
        if ∃ j : Fin k.val, Equiv.swap (j.castLE (Nat.le_of_lt k.isLt)) k = w
          then (q : R) - ↑q⁻¹ else 0 := by
  classical
  rw [jucysMurphy_eq_one_add_smul_additiveJucysMurphy, map_add, map_smul]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, basisTw_repr_additiveJucysMurphy,
    smul_eq_mul]
  have hcoeff : (basisTw q (permCoxeterSystem n)).repr 1 w = if w = 1 then 1 else 0 := by
    rw [← Tw_one (permCoxeterSystem n), ← coe_basisTw, Module.Basis.repr_self_apply]
    simp only [eq_comm]
  rw [hcoeff]
  split_ifs <;> simp [sub_mul, pow_two, mul_assoc]

end TauCeti.TypeAHeckeAlgebra
