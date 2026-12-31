/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.One
public import TauCeti.LinearAlgebra.Matrix.PackedMatrix
import TauCeti.Data.ZMod.IntCast
import TauCeti.LinearAlgebra.IntegralLattice.Isometry.CoordinateMatrix
import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Frame

/-!
# Relations in `Co₀` checked on packed integer matrices

An isometry of the Leech lattice is determined by its rational matrix in the standard coordinates
of `ℚ²⁴`. For the isometries that occur in practice, products of sign changes, coordinate
permutations and Conway's sextet isometries, four times the matrix is integral. This file gives
the criterion by which a relation `g₁ ⋯ g_L = ε` with `ε = ±1` between such isometries is checked
by a computation with machine integers.

The relation is equivalent to the identity `A₁ ⋯ A_L = ε 4 ^ L` between the integer matrices
`Aᵢ = 4 gᵢ`. This identity is checked modulo a number `m`, on the packed matrices of
`TauCeti.PackedMatrix`, whose products the kernel evaluates. The check modulo `m` is conclusive when
`2 * gcd (8 m) (4 ^ L) < m`:

* The vectors `4 eⱼ` lie in the Leech lattice, and the form of the lattice takes the value `8 g i j`
  at `g (4 eⱼ)` and `4 eᵢ`. So eight times the matrix of an isometry `g` is integral.
* The image of a coordinate vector under an isometry has the norm of that vector, so the entries of
  the matrix of `g` have absolute value at most `1`.
* For `g = g₁ ⋯ g_L`, the identity modulo `m` says that `8 m` divides `4 ^ L (8 g - 8 ε)`. So
  `8 m / gcd (8 m) (4 ^ L)` divides the entries of `8 g - 8 ε`, which have absolute value at most
  `16`. If this divisor is greater than `16`, they are zero.

For an odd `m` the greatest common divisor is at most `8`, and `m > 16` suffices for relations of
every length. For every `m`, it is at most `4 ^ L`, and `2 * 4 ^ L < m` suffices.

## Main results

* `TauCeti.Sporadic.Co0.abs_apply_single_le_one`: the entries of the matrix of an isometry of the
  Leech lattice have absolute value at most `1`.
* `TauCeti.Sporadic.Co0.exists_intCast_eq_eight_mul_apply_single`: eight times the matrix of an
  isometry of the Leech lattice is integral.
* `TauCeti.Sporadic.Co0.list_prod_eq_unitsSMul_of_gcd_lt`: a product of isometries of the Leech
  lattice is `ε = ±1` as soon as the product of the packed matrices of four times their matrices is
  the scalar `ε * 4 ^ L` modulo `m`, for `2 * gcd (8 m) (4 ^ L) < m`.
* `TauCeti.Sporadic.Co0.list_prod_eq_unitsSMul`: the same for `2 * 4 ^ L < m`.
-/

public section

namespace TauCeti.Sporadic.Co0

open IntegralLattice

/-- **The entries of the matrix of an isometry of the Leech lattice** in the standard coordinates
have absolute value at most `1`: the image of the coordinate vector `eⱼ` has the same norm as
`eⱼ`, so the squares of its coordinates add up to `1`. -/
theorem abs_apply_single_le_one (g : Co0) (j i : Fin 24) : |g (Pi.single j 1) i| ≤ 1 := by
  have h := g.map_app (Pi.single j 1) (Pi.single j 1)
  rw [leechLattice_form, ConstructionA.form_apply, ConstructionA.form_apply,
    single_one_dotProduct, Pi.single_eq_same,
    div_left_inj₀ (Nat.cast_ne_zero.mpr two_ne_zero)] at h
  rw [abs_le_one_iff_mul_self_le_one]
  exact (Finset.single_le_sum (f := fun k ↦ g (Pi.single j 1) k * g (Pi.single j 1) k)
    (fun k _ ↦ mul_self_nonneg _) (Finset.mem_univ i)).trans_eq h

/-- **Eight times the matrix of an isometry of the Leech lattice** in the standard coordinates is
integral: `8 * g eⱼ i` is the value of the form of the lattice at the lattice vectors `4 eᵢ` and
`g (4 eⱼ)`. -/
theorem exists_intCast_eq_eight_mul_apply_single (g : Co0) (j i : Fin 24) :
    ∃ a : ℤ, (a : ℚ) = 8 * g (Pi.single j 1) i := by
  refine ⟨leechLattice.integralForm (leechFrameVector i) (g.carrierEquiv (leechFrameVector j)), ?_⟩
  have h4 : (Pi.single j 4 : Fin 24 → ℚ) = (4 : ℚ) • Pi.single j 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [intCast_integralForm_leechFrameVector, Isometry.coe_carrierEquiv_apply, coe_leechFrameVector,
    h4, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

variable {α : Type*} {φ : α → Co0} {M : α → ℕ → ℕ → ℤ}

/-- The product of the integer matrices `4 gᵢ` of a word in isometries is `4 ^ L` times the
matrix of the product of the word. -/
private theorem mapMatrix_list_prod_eq_smul
    (hM : ∀ a (j i : Fin 24), φ a (Pi.single j 1) i = (M a j i : ℚ) / 4) (l : List α) :
    (Int.castRingHom ℚ).mapMatrix (l.map fun a ↦ Matrix.of fun i j : Fin 24 ↦ M a j i).prod =
      (4 : ℚ) ^ l.length • Isometry.toMatrix' leechLattice (l.map φ).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : (Int.castRingHom ℚ).mapMatrix (Matrix.of fun i j : Fin 24 ↦ M a j i) =
        (4 : ℚ) • Isometry.toMatrix' leechLattice (φ a) := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast,
        Matrix.smul_apply, Isometry.toMatrix'_apply, hM, smul_eq_mul,
        mul_div_cancel₀ _ four_ne_zero]
    rw [List.map_cons, List.prod_cons, map_mul, ih, ha, List.map_cons, List.prod_cons, map_mul,
      List.length_cons, pow_succ, smul_mul_smul_comm, mul_comm]

/-- The matrix modulo `m` of the product of the packed matrices of a word is the reduction of the
product of the integer matrices. -/
private theorem toMatrixHom_list_prod (M : α → ℕ → ℕ → ℤ) (m : ℕ) [NeZero m] (l : List α) :
    PackedMatrix.toMatrixHom (ZMod m)
        (l.map fun a ↦ PackedMatrix.ofFn m 24 fun i j ↦ (M a j i % m).toNat).prod =
      (Int.castRingHom (ZMod m)).mapMatrix
        (l.map fun a ↦ Matrix.of fun i j : Fin 24 ↦ M a j i).prod := by
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a _ ↦ ?_)
  ext i j
  rw [Function.comp_apply, Function.comp_apply, PackedMatrix.coe_toMatrixHom,
    PackedMatrix.toMatrix_ofFn_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    eq_intCast, ZMod.natCast_toNat_emod]

/-- Two integers of absolute value at most `8` are equal if `8 * m` divides `k` times their
difference, for `2 * Nat.gcd (8 * m) k < m`. -/
private theorem eq_of_eight_mul_dvd_mul_sub {m k : ℕ} (hm : 2 * Nat.gcd (8 * m) k < m) {a b : ℤ}
    (ha : |a| ≤ 8) (hb : |b| ≤ 8) (h : 8 * (m : ℤ) ∣ k * (a - b)) : a = b := by
  rw [abs_le] at ha hb
  by_contra hab
  have hd : 8 * m ∣ Nat.gcd (8 * m) k * (a - b).natAbs := by
    rw [Nat.dvd_gcd_mul_iff_dvd_mul]
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr h
  have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left k (by omega))
    (Int.natAbs_pos.mpr (sub_ne_zero.mpr hab))) hd
  have h16 := Nat.mul_le_mul_left (Nat.gcd (8 * m) k) (show (a - b).natAbs ≤ 16 by omega)
  omega

/-- If the product of the packed matrices of a word is the packed scalar matrix `ε * 4 ^ L`, then
the product of the integer matrices is this scalar matrix modulo `m`. -/
private theorem intCast_list_prod_apply_eq {m : ℕ} [NeZero m] {l : List α} {ε : ℤˣ}
    (h : (l.map fun a ↦ PackedMatrix.ofFn m 24 fun i j ↦ (M a j i % m).toNat).prod =
      PackedMatrix.ofFn m 24 fun i j ↦ if i = j then ((ε : ℤ) * 4 ^ l.length % m).toNat else 0)
    (i j : Fin 24) :
    ((l.map fun a ↦ Matrix.of fun i j : Fin 24 ↦ M a j i).prod i j : ZMod m) =
      ((4 ^ l.length * if i = j then (ε : ℤ) else 0 : ℤ) : ZMod m) := by
  have hz := congrFun (congrFun (toMatrixHom_list_prod M m l) i) j
  rw [h, PackedMatrix.coe_toMatrixHom, PackedMatrix.toMatrix_ofFn_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at hz
  rw [← hz]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left (congrArg Fin.val hij), ZMod.natCast_toNat_emod, mul_comm]
  · rw [ite_eq_right hij, ite_eq_right (Fin.val_ne_of_ne hij), mul_zero, Int.cast_zero,
      Nat.cast_zero]

/-- The criterion of `list_prod_eq_unitsSMul_of_gcd_lt` for the integer matrices: a product of
isometries is `ε` if the product of four times their matrices is `ε * 4 ^ L` modulo `m`. -/
private theorem list_prod_eq_unitsSMul_of_intCast_eq
    (hM : ∀ a (j i : Fin 24), φ a (Pi.single j 1) i = (M a j i : ℚ) / 4)
    {m : ℕ} {l : List α} (hm : 2 * Nat.gcd (8 * m) (4 ^ l.length) < m) {ε : ℤˣ}
    (h : ∀ i j : Fin 24, ((l.map fun a ↦ Matrix.of fun i j : Fin 24 ↦ M a j i).prod i j : ZMod m) =
      ((4 ^ l.length * if i = j then (ε : ℤ) else 0 : ℤ) : ZMod m)) :
    (l.map φ).prod = Isometry.unitsSMul ε leechLattice := by
  refine Isometry.toMatrix'_injective leechLattice (Matrix.ext fun i j ↦ ?_)
  set P : ℤ := (l.map fun a ↦ Matrix.of fun i j : Fin 24 ↦ M a j i).prod i j with hP
  set e : ℤ := if i = j then (ε : ℤ) else 0 with he
  obtain ⟨a, ha⟩ := exists_intCast_eq_eight_mul_apply_single (l.map φ).prod j i
  -- The entry `P` of the product of the integer matrices is `4 ^ L` times the
  -- entry `a / 8` of the matrix of the product of the isometries.
  have hPa : 8 * P = 4 ^ l.length * a := by
    have hq := congrFun (congrFun (mapMatrix_list_prod_eq_smul hM l) i) j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Matrix.smul_apply,
      Isometry.toMatrix'_apply, smul_eq_mul, ← hP] at hq
    exact_mod_cast (by rw [hq, ha, mul_left_comm] : (8 * P : ℚ) = 4 ^ l.length * a)
  -- Hence `a` and `8 * e` are equal: `8 * m` divides `4 ^ L` times their difference.
  have hae : 8 * e = a := by
    refine eq_of_eight_mul_dvd_mul_sub hm ?_ ?_ ?_
    · rw [he]
      rcases Int.units_eq_one_or ε with rfl | rfl <;> split_ifs <;> simp
    · have h8 : |(a : ℚ)| ≤ 8 := by
        rw [ha, abs_mul, Nat.abs_ofNat]
        linarith [abs_apply_single_le_one (l.map φ).prod j i]
      exact_mod_cast h8
    · have hd := mul_dvd_mul_left 8 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h i j))
      rw [mul_sub, hPa, mul_left_comm, ← mul_sub] at hd
      exact_mod_cast hd
  rw [← hae, Int.cast_mul, Int.cast_ofNat] at ha
  rw [Isometry.toMatrix'_apply, Isometry.toMatrix'_apply, Isometry.unitsSMul_apply, Pi.smul_apply,
    Pi.single_apply, ← mul_left_cancel₀ (OfNat.ofNat_ne_zero 8) ha, he]
  split_ifs <;> simp

/-- **A relation in `Co₀` from a computation with packed matrices.** Let `φ a` be isometries
of the Leech lattice for which four times the matrix is the integer matrix `M a`, with
`M a j i` the coordinate `i` of the image of `4 eⱼ`. If the packed matrices of the `M a` modulo
`m`, multiplied along a word `l`, give the scalar matrix `ε * 4 ^ l.length` modulo `m`, and
`2 * Nat.gcd (8 * m) (4 ^ l.length) < m`, then the product of the isometries along `l` is `ε`. For
an odd `m` the last condition holds as soon as `16 < m`, whatever the length of `l`. -/
theorem list_prod_eq_unitsSMul_of_gcd_lt
    (hM : ∀ a (j i : Fin 24), φ a (Pi.single j 1) i = (M a j i : ℚ) / 4)
    {m : ℕ} {l : List α} (hm : 2 * Nat.gcd (8 * m) (4 ^ l.length) < m) {ε : ℤˣ}
    (h : (l.map fun a ↦ PackedMatrix.ofFn m 24 fun i j ↦ (M a j i % m).toNat).prod =
      PackedMatrix.ofFn m 24 fun i j ↦ if i = j then ((ε : ℤ) * 4 ^ l.length % m).toNat else 0) :
    (l.map φ).prod = Isometry.unitsSMul ε leechLattice := by
  have : NeZero m := ⟨by omega⟩
  exact list_prod_eq_unitsSMul_of_intCast_eq hM hm (intCast_list_prod_apply_eq h)

/-- **A relation in `Co₀` from a computation with packed matrices modulo a large number.** Let
`φ a` be isometries of the Leech lattice for which four times the matrix is the integer matrix
`M a`, with `M a j i` the coordinate `i` of the image of `4 eⱼ`. If the packed matrices of the `M a`
modulo `m`, multiplied along a word `l`, give the scalar matrix `ε * 4 ^ l.length` modulo `m`, and
`2 * 4 ^ l.length < m`, then the product of the isometries along `l` is `ε`. This is a special case
of `list_prod_eq_unitsSMul_of_gcd_lt`. -/
theorem list_prod_eq_unitsSMul
    (hM : ∀ a (j i : Fin 24), φ a (Pi.single j 1) i = (M a j i : ℚ) / 4)
    {m : ℕ} [NeZero m] {l : List α} (hm : 2 * 4 ^ l.length < m) {ε : ℤˣ}
    (h : (l.map fun a ↦ PackedMatrix.ofFn m 24 fun i j ↦ (M a j i % m).toNat).prod =
      PackedMatrix.ofFn m 24 fun i j ↦ if i = j then ((ε : ℤ) * 4 ^ l.length % m).toNat else 0) :
    (l.map φ).prod = Isometry.unitsSMul ε leechLattice :=
  list_prod_eq_unitsSMul_of_intCast_eq hM
    ((Nat.mul_le_mul_left 2 (Nat.gcd_le_right _ (by positivity))).trans_lt hm)
    (intCast_list_prod_apply_eq h)

end TauCeti.Sporadic.Co0
