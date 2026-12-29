/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Closure
public import TauCeti.Geometry.Group.WordMetric.Quasiconvex.Basic
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.LinearAlgebra.Basis.Fin
import TauCeti.Geometry.Group.WordMetric.Quasiconvex.Basis

/-!
# Quasiconvexity of subgroups of `ℤ` and `ℤ²`

Outside hyperbolic groups, quasiconvexity of a subgroup depends on the generating family. The
diagonal of `ℤ²` is not quasiconvex for the generators `(1, 0)` and `(0, 1)`, and it is
`0`-quasiconvex once the generator `(1, 1)` is added.

The even integers show the constants for the generators of a quasiconvex subgroup. For the generator
`1` of `ℤ` they are `1`-quasiconvex and not `0`-quasiconvex. The even integers of length at most
`2 * 1 + 1 = 3` are `0` and `±2`, and the length of `2 * m` in these generators is `|m|`, while its
length in `ℤ` is `2 * |m|`.
-/

public section

open AddGroup.Generators

namespace TauCeti

private theorem norm_int_eq_natAbs (n : ℤ) : ‖n‖ = n.natAbs := by
  rw [Int.norm_eq_abs, ← Int.cast_abs, Nat.cast_natAbs]

/-! ### Multiples of an integer -/

private theorem range_addGenerators_singleton :
    Set.range (Module.Basis.singleton Unit ℤ).addGenerators.val =
      Set.range (ofSet Int.addSubgroupClosure_one).val := by
  simp

/-- The multiples of `n` form a `K`-quasiconvex subgroup of `ℤ` with the generator `1` exactly when
`⌊|n| / 2⌋ ≤ K`. -/
theorem isQuasiconvex_int_zmultiples_iff (n : ℤ) {K : ℝ} :
    (ofSet Int.addSubgroupClosure_one).IsQuasiconvex (AddSubgroup.zmultiples n) K ↔
      ((n.natAbs / 2 : ℕ) : ℝ) ≤ K := by
  rw [← isQuasiconvex_iff_of_range_eq _ range_addGenerators_singleton]
  simpa using (Module.Basis.singleton Unit ℤ).isQuasiconvex_zmultiples_smul_iff () n (K := K)

/-- The even integers are `K`-quasiconvex in `ℤ` with the generator `1` exactly when `1 ≤ K`. So
they are `1`-quasiconvex and not `0`-quasiconvex. -/
theorem isQuasiconvex_int_zmultiples_two_iff {K : ℝ} :
    (ofSet Int.addSubgroupClosure_one).IsQuasiconvex (AddSubgroup.zmultiples 2) K ↔ 1 ≤ K := by
  simpa using isQuasiconvex_int_zmultiples_iff 2 (K := K)

/-- The word length on `ℤ` for the generator `1` is the absolute value. -/
theorem wordLength_ofSet_int_singleton_one (n : ℤ) :
    (ofSet Int.addSubgroupClosure_one).wordLength n = n.natAbs := by
  rw [← wordLength_eq_of_range_eq _ _ range_addGenerators_singleton]
  simpa using (Module.Basis.singleton Unit ℤ).wordLength_addGenerators_of_subsingleton () n

/-- For the even integers with their elements of length at most `2 * 1 + 1 = 3` as generators, the
length of `2 * m` is `|m|`. -/
theorem wordLength_generators_int_zmultiples_two (m : ℤ) :
    (isQuasiconvex_int_zmultiples_two_iff.2 le_rfl).generators.wordLength
      ⟨2 * m, Int.mem_zmultiples_iff.2 ⟨m, rfl⟩⟩ = m.natAbs := by
  set P := (isQuasiconvex_int_zmultiples_two_iff.2 le_rfl).generators with hP
  let two : AddSubgroup.zmultiples (2 : ℤ) := ⟨2, AddSubgroup.mem_zmultiples 2⟩
  have hm : (⟨2 * m, Int.mem_zmultiples_iff.2 ⟨m, rfl⟩⟩ : AddSubgroup.zmultiples (2 : ℤ)) =
      m • two := Subtype.ext (by simp [two, mul_comm])
  apply le_antisymm
  · have h : P.wordLength two ≤ 1 := by
      simpa [hP] using P.wordLength_val_le_one
        ⟨two, by norm_num [two, wordLength_ofSet_int_singleton_one]⟩
    rw [hm]
    exact (P.wordLength_zsmul_le two m).trans (mul_le_of_le_one_right' h)
  · -- The generators are even of absolute value at most three, hence at most two.
    have h := P.norm_map_le_mul_wordLength (AddSubgroup.zmultiples (2 : ℤ)).subtype (M := 2) (by
      rintro ⟨⟨x, hx⟩, hx'⟩
      obtain ⟨k, rfl⟩ := Int.mem_zmultiples_iff.1 hx
      rw [Set.mem_ofPred_eq, wordLength_ofSet_int_singleton_one] at hx'
      have hk : (2 * k).natAbs ≤ 3 := (Nat.cast_le (α := ℝ)).1 (hx'.trans_eq (by norm_num))
      rw [hP, IsQuasiconvex.generators_val, AddSubgroup.coe_subtype, norm_int_eq_natAbs]
      exact_mod_cast (show (2 * k).natAbs ≤ 2 by omega)) (m • two)
    rw [← hm, AddSubgroup.coe_subtype, norm_int_eq_natAbs] at h
    have : (2 * m).natAbs ≤ 2 * P.wordLength ⟨2 * m, Int.mem_zmultiples_iff.2 ⟨m, rfl⟩⟩ := by
      exact_mod_cast h
    omega

/-! ### The diagonal of `ℤ²` -/

/-- The diagonal of `ℤ²` is not quasiconvex for the generators `(1, 0)` and `(0, 1)`. -/
theorem not_isQuasiconvex_int_prod_int_diagonal (K : ℝ) :
    ¬(ofSet Int.addSubgroupClosure_one_zero_zero_one).IsQuasiconvex
      (AddSubgroup.zmultiples (1, 1)) K := by
  rw [← isQuasiconvex_iff_of_range_eq (P := (Module.Basis.finTwoProd ℤ).addGenerators) _
    (by ext; simp [Fin.exists_fin_two, eq_comm])]
  exact (Module.Basis.finTwoProd ℤ).not_isQuasiconvex_zmultiples zero_ne_one (by simp) (by simp) K

/-- The elements `(1, 0)`, `(0, 1)` and `(1, 1)` generate `ℤ²`. -/
theorem addSubgroupClosure_one_zero_zero_one_one_one :
    AddSubgroup.closure ({(1, 0), (0, 1), (1, 1)} : Set (ℤ × ℤ)) = ⊤ :=
  top_unique <| Int.addSubgroupClosure_one_zero_zero_one.ge.trans <|
    AddSubgroup.closure_mono (by grind)

/-- The diagonal of `ℤ²` is `0`-quasiconvex for the generators `(1, 0)`, `(0, 1)` and `(1, 1)`. -/
theorem isQuasiconvex_int_prod_int_diagonal :
    (ofSet addSubgroupClosure_one_zero_zero_one_one_one).IsQuasiconvex
      (AddSubgroup.zmultiples (1, 1)) 0 := by
  set P := ofSet addSubgroupClosure_one_zero_zero_one_one_one with hP
  -- Both coordinates are bounded by the word length, and the word length of `(n, n)` is `|n|`.
  have hfst (x : ℤ × ℤ) : x.1.natAbs ≤ P.wordLength x := by
    have := P.norm_map_le_mul_wordLength (AddMonoidHom.fst ℤ ℤ) (M := 1) (by simp [hP]) x
    rw [one_mul, AddMonoidHom.coe_fst, norm_int_eq_natAbs] at this
    exact_mod_cast this
  have hsnd (x : ℤ × ℤ) : x.2.natAbs ≤ P.wordLength x := by
    have := P.norm_map_le_mul_wordLength (AddMonoidHom.snd ℤ ℤ) (M := 1) (by simp [hP]) x
    rw [one_mul, AddMonoidHom.coe_snd, norm_int_eq_natAbs] at this
    exact_mod_cast this
  have hdiag (n : ℤ) : P.wordLength (n, n) ≤ n.natAbs := by
    have h : P.wordLength (1, 1) ≤ 1 := by
      simpa [hP] using P.wordLength_val_le_one ⟨(1, 1), by simp⟩
    simpa using (P.wordLength_zsmul_le (1, 1) n).trans (mul_le_of_le_one_right' h)
  rw [isQuasiconvex_iff_forall_wordLength_add_eq]
  rintro ⟨p, q⟩ h ⟨n, hn⟩ hpq
  obtain rfl : (n, n) = h := by simpa using hn
  -- So a point `(p, q)` on a geodesic from `0` to `(n, n)` has `p = q`.
  have h₁ := hfst (p, q)
  have h₂ := hsnd (p, q)
  have h₃ := hfst (-(p, q) + (n, n))
  have h₄ := hsnd (-(p, q) + (n, n))
  have h₅ := hdiag n
  simp only [Prod.neg_mk, Prod.mk_add_mk] at h₁ h₂ h₃ h₄ hpq
  obtain rfl : p = q := by omega
  exact ⟨(p, p), ⟨p, by simp⟩, by simp⟩

end TauCeti
