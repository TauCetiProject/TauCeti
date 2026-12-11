/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis

import TauCeti.LinearAlgebra.Matrix.ImprimitiveReps
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.LevelOneCosets

/-!
# The single double coset `SL(2, ℤ) diag(1, n) SL(2, ℤ)`

At level one the Hecke operator `Tₙ` on `S_k(SL(2, ℤ))` (`TauCeti.heckeTCuspLevelOne`) is the
slash sum over all integral matrices of determinant `n` modulo `SL(2, ℤ)`, represented by the
upper-triangular matrices of `FixedDetMatrices.reps n`. The operator `HeckeRing.GL2.heckeTCuspNat`
of level `Γ₁(1) = SL(2, ℤ)` is the slash sum over the single double coset
`SL(2, ℤ) diag(1, n) SL(2, ℤ)`. That double coset consists of the primitive matrices of
determinant `n`, so its right cosets are represented by `FixedDetMatrices.primitiveReps n`
(`HeckeRing.GL2.doubleCoset_natDiagGL_Gamma1_one_eq_iUnion`).

Write `T(1, n)` for the single-coset operator. When `n` is squarefree every integral matrix of
determinant `n` is primitive, so `Tₙ = T(1, n)`. At `n = p²` the only imprimitive representative is
the scalar matrix `p` (`FixedDetMatrices.toFinset_reps_eq_insert_scalarRep_primitiveReps`), which
slashes by `p^(k-2)`, so `T_{p²} = T(1, p²) + p^(k-2)`. Taking traces,
`tr T(1, p²) = tr T_{p²} - p^(k-2) dim S_k(SL(2, ℤ))`.

## Main results

* `HeckeRing.GL2.heckeSlashSum_diagCosetGamma1_one`: the single-coset slash sum of a level-one
  form is its slash sum over `primitiveReps n`, and `TauCeti.coe_conj_heckeTCuspNat_one`: so is
  `T(1, n)` carried to `S_k(SL(2, ℤ))`.
* `TauCeti.heckeSlashLevelOne_of_squarefree` and `TauCeti.heckeSlashLevelOne_prime_sq`: the
  level-one slash sum at squarefree `n` is the slash sum over `primitiveReps n`, and at `p²` it is
  the slash sum over `primitiveReps (p²)` plus `p^(k-2)` times the function.
* `TauCeti.heckeTCuspLevelOne_of_squarefree`: `Tₙ = T(1, n)` on `S_k(SL(2, ℤ))` for squarefree `n`.
* `TauCeti.heckeTCuspLevelOne_prime_sq`: `T_{p²} = T(1, p²) + p^(k-2)` on `S_k(SL(2, ℤ))`.
* `TauCeti.trace_heckeTCuspNat_one_prime_sq`: the trace of `T(1, p²)`.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.3: Proposition 3.32, the description of a double coset by its elementary divisors, which at
  level one makes `SL(2, ℤ) diag(1, n) SL(2, ℤ)` the set of primitive integral matrices of
  determinant `n`.
* [T. Miyake, *Modular forms*][miyake1989], §4.5: the double cosets `T(l, m)` of `diag(l, m)` and
  the Hecke operator `T(n)`, the sum of the `T(l, m)` over `lm = n` with `l ∣ m`, in which the
  scalar double cosets `T(l, l)` act by scalars.
-/

public section

open Matrix UpperHalfPlane CongruenceSubgroup DoubleCoset FixedDetMatrices HeckeRing.GLn
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups ModularForm Pointwise

namespace HeckeRing.GL2

variable (n : ℕ) [NeZero n]

variable (k : ℤ) {F : Type*} [FunLike F ℍ ℂ]
  [SlashInvariantFormClass F ((Gamma1 1).map (mapGL ℝ)) k]

/-- **The single-coset slash sum of a level-one form is its slash sum over the primitive
representatives of determinant `n`.** -/
theorem heckeSlashSum_diagCosetGamma1_one (f : F) :
    heckeSlashSum k (diagCosetGamma1 1 n) ⇑f =
      ∑ A ∈ primitiveReps (n : ℤ), ⇑f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A := by
  rw [← Finset.sum_coe_sort]
  exact heckeSlashSum_coe_eq_sum_of_rightCosets k (diagCosetGamma1 1 n) _
    (by rw [doubleCoset_out_diagCosetGamma1_eq_doubleCoset_natDiagGL,
      doubleCoset_natDiagGL_Gamma1_one_eq_iUnion]) (op_toGL_smul_Gamma1_one_injective n) f

end HeckeRing.GL2

namespace TauCeti

open HeckeRing.GL2

variable (k : ℤ)

/-- **The single-coset operator of level `Γ₁(1)`, carried to `S_k(SL(2, ℤ))`**: under
`cuspFormGamma1OneEquiv`, `heckeTCuspNat k n` is the slash sum over the primitive representatives
of determinant `n`. -/
theorem coe_conj_heckeTCuspNat_one (n : ℕ) [NeZero n] (f : CuspForm 𝒮ℒ k) :
    ⇑((cuspFormGamma1OneEquiv k).conj (heckeTCuspNat (N := 1) k n) f) =
      ∑ A ∈ primitiveReps (n : ℤ), ⇑f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A := by
  have h := heckeSlashSum_diagCosetGamma1_one n k ((cuspFormGamma1OneEquiv k).symm f)
  rw [CuspForm.coe_cuspFormGamma1OneEquiv_symm_apply] at h
  simp [LinearEquiv.conj_apply, h]

/-- **The level-one slash sum at squarefree `n`** is the slash sum over `primitiveReps n`: an
integral matrix of squarefree determinant is primitive
(`FixedDetMatrices.isPrimitive_of_squarefree`). -/
theorem heckeSlashLevelOne_of_squarefree (n : ℕ) [NeZero n] (hn : Squarefree n) (f : ℍ → ℂ) :
    heckeSlashLevelOne k n f =
      ∑ A ∈ primitiveReps (n : ℤ), f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A := by
  rw [heckeSlashLevelOne_def,
    primitiveReps_eq_toFinset_reps_of_squarefree (Int.squarefree_natCast.mpr hn),
    Finset.sum_set_coe (f := fun A ↦ f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne n)) A)]

/-- **`Tₙ = T(1, n)` on `S_k(SL(2, ℤ))` for squarefree `n`**, where `T(1, n)` is the single-coset
operator `heckeTCuspNat k n` of level `Γ₁(1)`, carried to `S_k(SL(2, ℤ))` by
`cuspFormGamma1OneEquiv`. -/
theorem heckeTCuspLevelOne_of_squarefree (n : ℕ) [NeZero n] (hn : Squarefree n) :
    heckeTCuspLevelOne k n = (cuspFormGamma1OneEquiv k).conj (heckeTCuspNat (N := 1) k n) := by
  ext f : 1
  refine DFunLike.coe_injective ?_
  rw [coe_heckeTCuspLevelOne, coe_conj_heckeTCuspNat_one, heckeSlashLevelOne_of_squarefree k n hn]

variable (p : ℕ)

/-- The scalar matrix `p` is `diag(p, p)` in `GL(2, ℚ)`. -/
private theorem toGL_scalarRep [NeZero p] :
    toGL (Int.natCast_ne_zero.2 (NeZero.ne (p ^ 2))) (scalarRep p) = natDiagGL 2 ![p, p] := by
  ext i j
  rw [coe_toGL, natDiagGL_coe 2 ![p, p] fun i ↦ by fin_cases i <;> simp [NeZero.pos p]]
  fin_cases i <;> fin_cases j <;> simp

variable [Fact p.Prime]

/-- **The level-one slash sum at `p²`**: the representatives of determinant `p²` are the primitive
ones and the scalar matrix `p`, which slashes by `p^(k-2)`. -/
theorem heckeSlashLevelOne_prime_sq (f : ℍ → ℂ) :
    heckeSlashLevelOne k (p ^ 2) f =
      ∑ A ∈ primitiveReps ((p ^ 2 : ℕ) : ℤ),
          f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne (p ^ 2))) A +
        (p : ℂ) ^ (k - 2) • f := by
  classical
  have hp : p.Prime := Fact.out
  rw [heckeSlashLevelOne_def,
    Finset.sum_set_coe (f := fun A ↦ f ∣[k] toGL (Int.natCast_ne_zero.2 (NeZero.ne (p ^ 2))) A),
    toFinset_reps_eq_insert_scalarRep_primitiveReps hp, Finset.sum_insert fun h ↦
      not_isPrimitive_scalarRep hp.ne_one (mem_primitiveReps.mp h).right,
    toGL_scalarRep, ModularForm.rat_slash_natDiagGL_const, add_comm]

/-- **`T_{p²} = T(1, p²) + p^(k-2)` on `S_k(SL(2, ℤ))`**, where `T(1, p²)` is the single-coset
operator `heckeTCuspNat k (p²)` of level `Γ₁(1)`, carried to `S_k(SL(2, ℤ))` by
`cuspFormGamma1OneEquiv`. The scalar matrix `p` is the only representative of determinant `p²`
outside the double coset of `diag(1, p²)`. -/
theorem heckeTCuspLevelOne_prime_sq :
    heckeTCuspLevelOne k (p ^ 2) =
      (cuspFormGamma1OneEquiv k).conj (heckeTCuspNat (N := 1) k (p ^ 2)) +
        (p : ℂ) ^ (k - 2) • 1 := by
  ext f : 1
  refine DFunLike.coe_injective ?_
  rw [coe_heckeTCuspLevelOne, heckeSlashLevelOne_prime_sq, LinearMap.add_apply, FunLike.coe_add,
    coe_conj_heckeTCuspNat_one, LinearMap.smul_apply, one_apply_eq_self, FunLike.coe_smul]

/-- **The trace of the single-coset operator `T(1, p²)` at level one** is
`tr T_{p²} - p^(k-2) dim S_k(SL(2, ℤ))`. -/
theorem trace_heckeTCuspNat_one_prime_sq :
    LinearMap.trace ℂ _ (heckeTCuspNat (N := 1) k (p ^ 2)) =
      LinearMap.trace ℂ _ (heckeTCuspLevelOne k (p ^ 2)) -
        (p : ℂ) ^ (k - 2) * Module.finrank ℂ (CuspForm 𝒮ℒ k) := by
  rw [heckeTCuspLevelOne_prime_sq, map_add, LinearMap.trace_conj', map_smul, LinearMap.trace_one,
    smul_eq_mul, add_sub_cancel_right]

/-- **The scalar-coset correction at `n = 4`, `k = 12` is `2¹⁰ = 1024`**: on `S₁₂(SL(2, ℤ))` the
composite `T₄` is the single-coset operator `T(1, 4)` plus `1024`. -/
example : heckeTCuspLevelOne 12 4 =
    (cuspFormGamma1OneEquiv 12).conj (heckeTCuspNat (N := 1) 12 4) + (1024 : ℂ) • 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := heckeTCuspLevelOne_prime_sq 12 2
  norm_num at h
  exact h

end TauCeti

end
