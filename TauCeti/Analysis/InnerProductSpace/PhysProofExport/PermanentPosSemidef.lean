/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.Order.Star.Basic

/-! # Non-negativity of the permanent of a positive semidefinite matrix

Proves every finite positive-semidefinite matrix over an RCLike field has non-negative permanent.

## Implementation Notes

Over RCLike ComplexOrder, proving non-negative permanent A requires verifying both non-negative
real part and vanishing imaginary part.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder
open Equiv Finset Fintype

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Establishes `inner_sum_eq_permanent`. -/
theorem inner_sum_eq_permanent (A : Matrix n n 𝕜) (τ : Perm n) :
    (∑ σ : Perm n, ∏ i : n, A (σ i) (τ i)) = permanent A := by
  rw [← Equiv.sum_comp (Equiv.mulRight τ)
        (g := fun σ : Perm n => ∏ i, A (σ i) (τ i))]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  change (∏ i : n, A (((Equiv.mulRight τ) ρ) i) (τ i)) = ∏ i : n, A (ρ i) i
  simp only [Equiv.coe_mulRight, Perm.mul_apply]
  exact Equiv.prod_comp τ (fun j => A (ρ j) j)

/-- Establishes `card_perm_smul_permanent_eq_double_sum`. -/
theorem card_perm_smul_permanent_eq_double_sum (A : Matrix n n 𝕜) :
    (Fintype.card (Perm n)) • permanent A =
      ∑ σ : Perm n, ∑ τ : Perm n, ∏ i : n, A (σ i) (τ i) := by
  rw [Finset.sum_comm]
  rw [show (Fintype.card (Perm n)) • permanent A = ∑ _τ : Perm n, permanent A by
        rw [Finset.sum_const, Finset.card_univ]]
  exact Finset.sum_congr rfl fun τ _ => (inner_sum_eq_permanent A τ).symm
omit [DecidableEq n] in
/-- Establishes `PosSemidef.exists_conjTranspose_mul_self_eq`. -/
theorem PosSemidef.exists_conjTranspose_mul_self_eq
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    ∃ B : Matrix n n 𝕜, A = Bᴴ * B := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  exact ⟨B, by simpa [star_eq_conjTranspose] using hB⟩

/-- Establishes `doubleSum_conjTranspose_mul_self_eq_sum_norm_sq`. -/
theorem doubleSum_conjTranspose_mul_self_eq_sum_norm_sq
    (B : Matrix n n 𝕜) :
    (∑ σ : Perm n, ∑ τ : Perm n, ∏ i : n, (Bᴴ * B) (σ i) (τ i))
      = ∑ φ : n → n,
          star (∑ σ : Perm n, ∏ i : n, B (φ i) (σ i))
            * (∑ σ : Perm n, ∏ i : n, B (φ i) (σ i)) := by
  classical
  have hentry : ∀ i j, (Bᴴ * B) i j = ∑ k : n, star (B k i) * B k j := by
    intro i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
  simp_rw [hentry]
  have hps :
      ∀ σ τ : Perm n,
        (∏ i : n, ∑ k : n, star (B k (σ i)) * B k (τ i))
          = ∑ φ : n → n, ∏ i : n, star (B (φ i) (σ i)) * B (φ i) (τ i) := by
    intro σ τ
    simpa using
      (Fintype.prod_sum (κ := fun _ : n => n)
        (fun i k => star (B k (σ i)) * B k (τ i)))
  simp_rw [hps]
  have hpd :
      ∀ (σ τ : Perm n) (φ : n → n),
        (∏ i : n, star (B (φ i) (σ i)) * B (φ i) (τ i))
          = (∏ i : n, star (B (φ i) (σ i))) * (∏ i : n, B (φ i) (τ i)) :=
    fun σ τ φ => Finset.prod_mul_distrib
  simp_rw [hpd]
  have hsp :
      ∀ (σ : Perm n) (φ : n → n),
        (∏ i : n, star (B (φ i) (σ i))) = star (∏ i : n, B (φ i) (σ i)) :=
    fun σ φ => (star_prod _ _).symm
  simp_rw [hsp]
  conv_lhs => rw [Finset.sum_congr rfl (fun σ _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  set f : Perm n → 𝕜 := fun σ => ∏ i : n, B (φ i) (σ i)
  have hAB : (∑ σ : Perm n, ∑ τ : Perm n, star (f σ) * f τ)
      = (∑ σ : Perm n, star (f σ)) * (∑ τ : Perm n, f τ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
  rw [hAB]
  rw [show (∑ σ : Perm n, star (f σ)) = star (∑ σ : Perm n, f σ) from
        (star_sum (Finset.univ) f).symm]

/-- Establishes `permanent_nonneg_of_posSemidef`. -/
theorem permanent_nonneg_of_posSemidef
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    0 ≤ Matrix.permanent A := by
  classical
  obtain ⟨B, hB⟩ := hA.exists_conjTranspose_mul_self_eq
  set N : ℕ := Fintype.card (Perm n)
  have hNpos : 0 < N := Fintype.card_pos
  have hkey : N • permanent A
      = ∑ φ : n → n,
          star (∑ σ : Perm n, ∏ i : n, B (φ i) (σ i))
            * (∑ σ : Perm n, ∏ i : n, B (φ i) (σ i)) := by
    rw [card_perm_smul_permanent_eq_double_sum]
    rw [hB]
    exact doubleSum_conjTranspose_mul_self_eq_sum_norm_sq B
  have hRHS : (0 : 𝕜) ≤
      ∑ φ : n → n,
        star (∑ σ : Perm n, ∏ i : n, B (φ i) (σ i))
          * (∑ σ : Perm n, ∏ i : n, B (φ i) (σ i)) :=
    Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _
  have hsmul_nn : (0 : 𝕜) ≤ N • permanent A := hkey ▸ hRHS
  rw [nsmul_eq_mul] at hsmul_nn
  have hNcastpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  rw [RCLike.le_iff_re_im] at hsmul_nn ⊢
  obtain ⟨hre, him⟩ := hsmul_nn
  refine ⟨?_, ?_⟩
  · have hN_re : RCLike.re ((N : 𝕜) * permanent A) = (N : ℝ) * RCLike.re (permanent A) := by
      simp [RCLike.mul_re, RCLike.natCast_im]
    rw [RCLike.zero_re, hN_re] at hre
    rw [RCLike.zero_re]
    exact nonneg_of_mul_nonneg_right hre hNcastpos
  · have hN_im : RCLike.im ((N : 𝕜) * permanent A) = (N : ℝ) * RCLike.im (permanent A) := by
      simp [RCLike.mul_im, RCLike.natCast_im]
    rw [RCLike.zero_im, hN_im] at him
    rw [RCLike.zero_im]
    exact ((mul_eq_zero.mp him.symm).resolve_left hNcastpos.ne').symm

end Matrix

end
