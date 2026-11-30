/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Power commutator identities from abelian normal subgroups

If a group `G` has an abelian normal subgroup `A` whose index divides `m`, then every `m`-th power
lies in `A`, so any two `m`-th powers commute: `G` satisfies the identity `[x^m, y^m] = 1`. In
particular, if the index is at most `J`, then `G` satisfies `[x^{J!}, y^{J!}] = 1`. Combined with
Jordan's theorem, which bounds the index of an abelian normal subgroup of a finite subgroup of
`GL_r(K)` in characteristic zero by a constant `J(r)`, this gives a single identity satisfied by
all finite subgroups of `GL_r(K)`.

The identity fails in `GL₂(𝔽_p)` for every exponent `m` prime to `p`: the `m`-th powers of the
elementary unipotent matrices `u = [[1, 1], [0, 1]]` and `l = [[1, 0], [1, 1]]` commute exactly
when `p ∣ m`.

## Main results

* `TauCeti.commute_pow_of_index_dvd`: an abelian normal subgroup of index dividing `m` forces
  `m`-th powers to commute.
* `TauCeti.commute_pow_factorial_of_index_le`: the same with exponent `J!` for an abelian subgroup
  of index at most `J`, normal or not.
* `TauCeti.unipotent_pow_mul_comm_iff`: in `M₂(𝔽_p)`, `u^m l^m = l^m u^m` exactly when `p ∣ m`.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), where the identity `[x^m, y^m] = 1` for finite linear groups is used.
-/

public section

namespace TauCeti

section Group

variable {G : Type*} [Group G] {A : Subgroup G}

/-- If the normal subgroup `A` has index dividing `m`, every `m`-th power lies in `A`. -/
theorem pow_mem_of_index_dvd [A.Normal] {m : ℕ} (hm : A.index ∣ m) (x : G) : x ^ m ∈ A := by
  obtain ⟨c, rfl⟩ := hm
  rw [pow_mul]
  exact pow_mem (A.pow_index_mem x) c

/-- **Power commutators vanish.** If `G` has an abelian normal subgroup of index dividing `m`,
then any two `m`-th powers commute. -/
theorem commute_pow_of_index_dvd [A.Normal] (hA : ∀ a ∈ A, ∀ b ∈ A, Commute a b) {m : ℕ}
    (hm : A.index ∣ m) (x y : G) : Commute (x ^ m) (y ^ m) :=
  hA _ (pow_mem_of_index_dvd hm x) _ (pow_mem_of_index_dvd hm y)

/-- If `G` has an abelian subgroup of finite index at most `J`, then any two `J!`-th powers
commute. Normality is not needed: the normal core has index dividing `A.index !`. -/
theorem commute_pow_factorial_of_index_le (hA : ∀ a ∈ A, ∀ b ∈ A, Commute a b) {J : ℕ}
    (h0 : A.index ≠ 0) (hJ : A.index ≤ J) (x y : G) :
    Commute (x ^ J.factorial) (y ^ J.factorial) := by
  have : A.FiniteIndex := ⟨h0⟩
  have hdvd : A.normalCore.index ∣ J.factorial :=
    A.index_normalCore_dvd_factorial_index.trans (Nat.factorial_dvd_factorial hJ)
  exact commute_pow_of_index_dvd (A := A.normalCore)
    (fun a ha b hb ↦ hA a (A.normalCore_le ha) b (A.normalCore_le hb)) hdvd x y

end Group

section Unipotent

variable {R : Type*} [CommRing R]

/-- Powers of the upper unipotent matrix: `[[1, 1], [0, 1]]^m = [[1, m], [0, 1]]`. -/
theorem upperUnipotent_pow (m : ℕ) :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) R) ^ m = !![1, (m : R); 0, 1] := by
  induction m with
  | zero => simp [Matrix.one_fin_two]
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Powers of the lower unipotent matrix: `[[1, 0], [1, 1]]^m = [[1, 0], [m, 1]]`. -/
theorem lowerUnipotent_pow (m : ℕ) :
    (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) R) ^ m = !![1, 0; (m : R), 1] := by
  induction m with
  | zero => simp [Matrix.one_fin_two]
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The `m`-th powers of the two elementary unipotent matrices commute exactly when `m² = 0`. -/
theorem unipotent_pow_mul_comm_iff_sq (m : ℕ) :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) R) ^ m * !![1, 0; 1, 1] ^ m =
        !![1, 0; 1, 1] ^ m * !![1, 1; 0, 1] ^ m ↔ (m : R) * m = 0 := by
  rw [upperUnipotent_pow, lowerUnipotent_pow]
  constructor
  · intro h
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]

/-- **The power commutator identity fails in `GL₂(𝔽_p)` for exponents prime to `p`**: the
`m`-th powers of `[[1, 1], [0, 1]]` and `[[1, 0], [1, 1]]` commute exactly when `p ∣ m`. -/
theorem unipotent_pow_mul_comm_iff (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ m * !![1, 0; 1, 1] ^ m =
        !![1, 0; 1, 1] ^ m * !![1, 1; 0, 1] ^ m ↔ p ∣ m := by
  rw [unipotent_pow_mul_comm_iff_sq, mul_self_eq_zero, ZMod.natCast_eq_zero_iff]

end Unipotent

end TauCeti
