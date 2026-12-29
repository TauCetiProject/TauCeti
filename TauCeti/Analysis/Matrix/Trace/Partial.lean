/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.CStarAlgebra.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic
import TauCeti.LinearAlgebra.Matrix.TensorProduct

/-!
# Operator-norm bounds and commutator localization for partial traces

For a matrix `Y` indexed by `m × n` over `ℂ`, endowed with the Euclidean (`ℓ²`) operator norm,
the discrete Weyl (clock-and-shift) unitaries `W_{a,b}` on `n` satisfy the averaging identity

  `∑ a b, (1 ⊗ₖ W_{a,b}) * Y * (1 ⊗ₖ W_{a,b}ᴴ) = |n| • (Tr₂ Y ⊗ₖ 1)`.

From this identity we deduce:

* Contractivity of the normalized partial traces `|n|⁻¹ • Tr₂ Y` and `|m|⁻¹ • Tr₁ Y`, and the
  unnormalized bounds `‖Tr₂ Y‖ ≤ |n| ‖Y‖` and `‖Tr₁ Y‖ ≤ |m| ‖Y‖`.
* Unitary-commutator localization: if `‖[Y, 1 ⊗ₖ U]‖ ≤ ε` for every unitary `U` on `n`, then
  `‖Y - (|n|⁻¹ • Tr₂ Y) ⊗ₖ 1‖ ≤ ε`, and symmetrically for `Tr₁`.

## Main results

* `Matrix.l2_opNorm_inv_card_smul_partialTraceRight_le` and
  `Matrix.l2_opNorm_inv_card_smul_partialTraceLeft_le`: contractivity of the normalized partial
  traces.
* `Matrix.l2_opNorm_partialTraceRight_le` and `Matrix.l2_opNorm_partialTraceLeft_le`: operator
  norm bounds for the unnormalized partial traces.
* `Matrix.l2_opNorm_sub_inv_card_smul_partialTraceRight_kronecker_one_le` and
  `Matrix.l2_opNorm_sub_inv_card_smul_one_kronecker_partialTraceLeft_le`: localization bounds
  from commutator bounds against unitaries on the traced factor.
-/

public section

open scoped Kronecker Matrix.Norms.L2Operator

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

section Weyl

private noncomputable def weylPhase (d : ℕ) (a j : ZMod d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val * j.val : ℕ) : ℂ) / (d : ℂ))

private theorem star_weylPhase (d : ℕ) (a j : ZMod d) :
    star (weylPhase d a j) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((a.val * j.val : ℕ) : ℂ) / (d : ℂ))) := by
  unfold weylPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

private theorem weylPhase_mul_star (d : ℕ) (a j k : ZMod d) :
    weylPhase d a j * star (weylPhase d a k) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((j.val : ℤ) - (k.val : ℤ) : ℂ) / (d : ℂ)) ^ a.val := by
  rw [star_weylPhase, weylPhase, ← Complex.exp_add, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem weylPhase_ne_one {d : ℕ} [NeZero d] {j k : ZMod d} (hjk : j ≠ k) :
    Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℤ) - (k.val : ℤ) : ℂ) / (d : ℂ)) ≠ 1 := by
  intro hζ
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 hζ
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (2 * Real.pi * Complex.I) * ((j.val : ℤ) - (k.val : ℤ) : ℂ) =
      (2 * Real.pi * Complex.I) * ((z : ℂ) * (d : ℂ)) := by
    have := congrArg (· * (d : ℂ)) hz
    field_simp [hd_ne] at this ⊢
    exact this.trans (by ring)
  have hcast : (((j.val : ℤ) - (k.val : ℤ)) : ℂ) = ((z * (d : ℤ)) : ℂ) := by
    have := mul_left_cancel₀ h2pi_ne hmul; push_cast; exact this
  have hint : (j.val : ℤ) - (k.val : ℤ) = z * (d : ℤ) := by exact_mod_cast hcast
  have hj : (j.val : ℤ) < d := Nat.cast_lt.2 (ZMod.val_lt j)
  have hk : (k.val : ℤ) < d := Nat.cast_lt.2 (ZMod.val_lt k)
  have hzero : z = 0 := by
    by_contra hz0
    rcases lt_or_gt_of_ne hz0 with _ | _ <;> nlinarith
  have : j.val = k.val := by
    rw [hzero, zero_mul, sub_eq_zero] at hint
    exact_mod_cast hint
  exact hjk (ZMod.val_injective d this)

private theorem sum_weylPhase_mul_star (d : ℕ) [NeZero d] (j k : ZMod d) :
    ∑ a : ZMod d, weylPhase d a j * star (weylPhase d a k) = if j = k then (d : ℂ) else 0 := by
  set ζ : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℤ) - (k.val : ℤ) : ℂ) / (d : ℂ))
  have hsum : ∑ a : ZMod d, weylPhase d a j * star (weylPhase d a k) =
      ∑ r ∈ Finset.range d, ζ ^ r := by
    simp_rw [weylPhase_mul_star]
    rw [← (ZMod.finEquiv d).sum_comp, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : ((ZMod.finEquiv d).toEquiv r).val = r.val := by
      cases d with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ k => exact rfl
    rw [this]
  rw [hsum]
  split_ifs with hjk
  · subst hjk; simp [ζ]
  · have hpow : ζ ^ d = 1 := by
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
      change Complex.exp _ ^ d = 1
      rw [← Complex.exp_natCast_mul, show (d : ℂ) *
          (2 * Real.pi * Complex.I * ((j.val : ℤ) - (k.val : ℤ) : ℂ) / (d : ℂ)) =
          (((j.val : ℤ) - (k.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [hd_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I ((j.val : ℤ) - (k.val : ℤ))
    rw [geom_sum_eq (weylPhase_ne_one hjk), hpow, sub_self, zero_div]

private noncomputable def weylMatrix (e : n ≃ ZMod (Fintype.card n))
    (a b : ZMod (Fintype.card n)) : Matrix n n ℂ :=
  fun i j => if e j = e i + b then weylPhase (Fintype.card n) a (e i) else 0

private theorem weylMatrix_mem_unitary [DecidableEq n] (e : n ≃ ZMod (Fintype.card n))
    (a b : ZMod (Fintype.card n)) : weylMatrix e a b ∈ unitary (Matrix n n ℂ) := by
  have hmul_self : (weylMatrix e a b)ᴴ * weylMatrix e a b = 1 := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, weylMatrix, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm (e i - b))]
    · by_cases hij : i = j
      · subst hij
        simp only [Equiv.apply_symm_apply, sub_add_cancel, ↓reduceIte]
        rw [mul_comm, star_weylPhase, weylPhase, ← Complex.exp_add, add_neg_cancel,
          Complex.exp_zero]
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      have hne : e i ≠ e k + b := fun h => hk (e.injective (by rw [h, add_sub_cancel_right]; simp))
      simp [hne]
    · simp
  have hself_mul : weylMatrix e a b * (weylMatrix e a b)ᴴ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, weylMatrix, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm (e i + b))]
    · by_cases hij : i = j
      · subst hij
        simp only [Equiv.apply_symm_apply, ↓reduceIte]
        rw [star_weylPhase, weylPhase, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      · have hne : e i + b ≠ e j + b := fun h => hij (e.injective (add_right_cancel h))
        simp [hne, hij]
    · intro k _ hk
      have hne : e k ≠ e i + b := fun h => hk (e.injective (by rw [h]; simp))
      simp [hne]
    · simp
  rw [Unitary.mem_iff]
  exact ⟨by simpa [star_eq_conjTranspose] using hmul_self,
    by simpa [star_eq_conjTranspose] using hself_mul⟩

private theorem one_kronecker_mem_unitary [DecidableEq m] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) :
    (1 : Matrix m m ℂ) ⊗ₖ U ∈ unitary (Matrix (m × n) (m × n) ℂ) := by
  rw [Unitary.mem_iff] at hU ⊢
  simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one] at hU ⊢
  constructor
  · rw [← mul_kronecker_mul, mul_one, hU.1, one_kronecker_one]
  · rw [← mul_kronecker_mul, mul_one, hU.2, one_kronecker_one]

private theorem weylMatrix_conj_apply [DecidableEq m]
    (e : n ≃ ZMod (Fintype.card n)) (Y : Matrix (m × n) (m × n) ℂ)
    (a b : ZMod (Fintype.card n)) (i₁ i₂ : m) (j₁ j₂ : n) :
    (((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e a b) * Y *
      ((1 : Matrix m m ℂ) ⊗ₖ (weylMatrix e a b)ᴴ)) (i₁, j₁) (i₂, j₂) =
    (weylPhase (Fintype.card n) a (e j₁) * star (weylPhase (Fintype.card n) a (e j₂))) *
      Y (i₁, e.symm (e j₁ + b)) (i₂, e.symm (e j₂ + b)) := by
  classical
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    conjTranspose_apply, weylMatrix]
  rw [Finset.sum_eq_single i₂]
  · rw [Finset.sum_eq_single (e.symm (e j₂ + b))]
    · rw [Finset.sum_eq_single i₁]
      · rw [Finset.sum_eq_single (e.symm (e j₁ + b))]
        · simp; ring
        · intro k₁ _ hk₁
          have : e k₁ ≠ e j₁ + b := fun h => hk₁ (e.injective (by rw [h]; simp))
          simp [this]
        · simp
      · intro k₁ _ hk₁; simp [hk₁.symm]
      · simp
    · intro k₂ _ hk₂
      have : e k₂ ≠ e j₂ + b := fun h => hk₂ (e.injective (by rw [h]; simp))
      simp [this]
    · simp
  · intro k₂ _ hk₂; simp [hk₂]
  · simp

private theorem sum_weylMatrix_conj_eq [DecidableEq m] [DecidableEq n] [Nonempty n]
    (Y : Matrix (m × n) (m × n) ℂ) :
    let d := Fintype.card n
    letI : NeZero d := ⟨Fintype.card_ne_zero⟩
    let e : n ≃ ZMod d := (Fintype.equivFin n).trans (ZMod.finEquiv d).toEquiv
    ∑ p : ZMod d × ZMod d,
      ((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2) * Y *
        ((1 : Matrix m m ℂ) ⊗ₖ (weylMatrix e p.1 p.2)ᴴ) =
      (d : ℂ) • (partialTraceRight Y ⊗ₖ (1 : Matrix n n ℂ)) := by
  set d := Fintype.card n
  have : NeZero d := ⟨Fintype.card_ne_zero⟩
  set e : n ≃ ZMod d := (Fintype.equivFin n).trans (ZMod.finEquiv d).toEquiv
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.sum_apply, Fintype.sum_prod_type]
  trans ∑ b : ZMod d, (∑ a : ZMod d, weylPhase d a (e j₁) * star (weylPhase d a (e j₂))) *
      Y (i₁, e.symm (e j₁ + b)) (i₂, e.symm (e j₂ + b))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => weylMatrix_conj_apply e Y a b i₁ i₂ j₁ j₂
  simp_rw [sum_weylPhase_mul_star]
  simp only [Matrix.smul_apply, kronecker_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, mul_one, partialTraceRight_apply, Finset.mul_sum]
    have hbij : ∑ b : ZMod d, Y (i₁, e.symm (e j₁ + b)) (i₂, e.symm (e j₁ + b)) =
        ∑ k : n, Y (i₁, k) (i₂, k) :=
      Equiv.sum_comp ((Equiv.addLeft (e j₁)).trans e.symm) fun k => Y (i₁, k) (i₂, k)
    rw [← Finset.mul_sum, hbij, Finset.mul_sum]
  · simp [e.injective.ne hj, hj]

end Weyl

section Bounds

/-- The normalized partial trace over the second factor is contractive in the Euclidean (`ℓ²`)
operator norm: `‖|n|⁻¹ • Tr₂ Y‖ ≤ ‖Y‖`. -/
theorem l2_opNorm_inv_card_smul_partialTraceRight_le [DecidableEq m] [DecidableEq n]
    (Y : Matrix (m × n) (m × n) ℂ) :
    ‖(Fintype.card n : ℂ)⁻¹ • partialTraceRight Y‖ ≤ ‖Y‖ := by
  by_cases hn : Nonempty n
  · set d := Fintype.card n
    have : NeZero d := ⟨Fintype.card_ne_zero⟩
    let e : n ≃ ZMod d := (Fintype.equivFin n).trans (ZMod.finEquiv d).toEquiv
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    let U (p : ZMod d × ZMod d) : unitary (Matrix (m × n) (m × n) ℂ) :=
      ⟨(1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2,
        one_kronecker_mem_unitary (m := m) (weylMatrix_mem_unitary e p.1 p.2)⟩
    have hnorm_eq :
        ‖(d : ℂ)⁻¹ • partialTraceRight Y‖ =
          ‖((d : ℂ)⁻¹ • partialTraceRight Y) ⊗ₖ (1 : Matrix n n ℂ)‖ := by
      have := NonUnitalStarAlgHom.norm_map
        (kroneckerOneStarAlgHom ℂ n (α := ℂ) (m := m)).toNonUnitalStarAlgHom
        (kroneckerOneStarAlgHom_injective (R := ℂ) (α := ℂ) (m := m) (n := n))
        ((d : ℂ)⁻¹ • partialTraceRight Y)
      rw [show (kroneckerOneStarAlgHom ℂ n (α := ℂ) (m := m)).toNonUnitalStarAlgHom
          ((d : ℂ)⁻¹ • partialTraceRight Y) =
          ((d : ℂ)⁻¹ • partialTraceRight Y) ⊗ₖ (1 : Matrix n n ℂ) from
        kroneckerOneStarAlgHom_apply _] at this
      exact this.symm
    have havg : ((d : ℂ)⁻¹ • partialTraceRight Y) ⊗ₖ (1 : Matrix n n ℂ) =
        ((Finset.univ : Finset (ZMod d × ZMod d)).card : ℂ)⁻¹ •
          ∑ p : ZMod d × ZMod d, (U p : Matrix _ _ ℂ) * Y * star (U p : Matrix _ _ ℂ) := by
      simp only [U, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]
      rw [sum_weylMatrix_conj_eq Y, smul_smul, smul_kronecker]
      congr 1
      simp only [Finset.card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul]
      change (d : ℂ)⁻¹ = ((d : ℂ) * (d : ℂ))⁻¹ * (d : ℂ)
      field_simp [hd_ne]
    rw [hnorm_eq, havg]
    exact CStarRing.norm_average_unitary_conj_le (𝕜 := ℂ) Y U Finset.univ
  · have : IsEmpty n := not_nonempty_iff.1 hn
    simp [Fintype.card_eq_zero]

/-- The partial trace over the second factor satisfies `‖Tr₂ Y‖ ≤ |n| ‖Y‖` in the Euclidean (`ℓ²`)
operator norm. -/
theorem l2_opNorm_partialTraceRight_le [DecidableEq m] [DecidableEq n]
    (Y : Matrix (m × n) (m × n) ℂ) :
    ‖partialTraceRight Y‖ ≤ Fintype.card n * ‖Y‖ := by
  by_cases hn : Nonempty n
  · have hd_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
    have h := l2_opNorm_inv_card_smul_partialTraceRight_le Y
    rw [norm_smul, norm_inv, Complex.norm_natCast] at h
    have := mul_le_mul_of_nonneg_left h hd_pos.le
    simpa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne'] using this
  · have : IsEmpty n := not_nonempty_iff.1 hn
    have h0 : partialTraceRight Y = 0 := by ext; simp
    simp [h0]

private theorem sub_inv_card_smul_partialTraceRight_eq_weyl_avg
    [DecidableEq m] [DecidableEq n] [Nonempty n] (Y : Matrix (m × n) (m × n) ℂ) :
    let d := Fintype.card n
    letI : NeZero d := ⟨Fintype.card_ne_zero⟩
    let e : n ≃ ZMod d := (Fintype.equivFin n).trans (ZMod.finEquiv d).toEquiv
    Y - ((d : ℂ)⁻¹ • partialTraceRight Y) ⊗ₖ (1 : Matrix n n ℂ) =
      ((d : ℂ) ^ 2)⁻¹ • ∑ p : ZMod d × ZMod d,
        (Y * ((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2) -
          ((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2) * Y) *
          ((1 : Matrix m m ℂ) ⊗ₖ (weylMatrix e p.1 p.2)ᴴ) := by
  set d := Fintype.card n
  have : NeZero d := ⟨Fintype.card_ne_zero⟩
  set e : n ≃ ZMod d := (Fintype.equivFin n).trans (ZMod.finEquiv d).toEquiv
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hterm (p : ZMod d × ZMod d) :
      (Y * ((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2) -
        ((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2) * Y) *
        ((1 : Matrix m m ℂ) ⊗ₖ (weylMatrix e p.1 p.2)ᴴ) =
      Y - ((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2) * Y *
        ((1 : Matrix m m ℂ) ⊗ₖ (weylMatrix e p.1 p.2)ᴴ) := by
    have hU := one_kronecker_mem_unitary (m := m) (weylMatrix_mem_unitary e p.1 p.2)
    have hmul1 : ((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2) *
        ((1 : Matrix m m ℂ) ⊗ₖ (weylMatrix e p.1 p.2)ᴴ) = 1 := by
      rw [show (1 : Matrix m m ℂ) ⊗ₖ (weylMatrix e p.1 p.2)ᴴ =
          star ((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2) by
          simp [star_eq_conjTranspose, conjTranspose_kronecker]]
      exact (Unitary.mem_iff.1 hU).2
    rw [sub_mul, Matrix.mul_assoc, hmul1, Matrix.mul_one]
  refine Eq.symm <| (congrArg (fun M : Matrix (m × n) (m × n) ℂ => ((d : ℂ) ^ 2)⁻¹ • M)
    (Finset.sum_congr rfl fun p _ => hterm p)).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card, sum_weylMatrix_conj_eq Y, smul_sub, smul_kronecker]
  have h1 : ((d : ℂ) ^ 2)⁻¹ • ((d * d) • Y) = Y := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_mul,
      show ((d : ℂ) ^ 2)⁻¹ * ((d : ℂ) * (d : ℂ)) = 1 by field_simp [hd_ne], one_smul]
  have h2 : ((d : ℂ) ^ 2)⁻¹ •
      ((Fintype.card n : ℂ) • (partialTraceRight Y ⊗ₖ (1 : Matrix n n ℂ))) =
      (d : ℂ)⁻¹ • (partialTraceRight Y ⊗ₖ (1 : Matrix n n ℂ)) := by
    rw [smul_smul]; congr 1
    change ((d : ℂ) ^ 2)⁻¹ * (d : ℂ) = (d : ℂ)⁻¹
    field_simp [hd_ne]
  rw [h1, h2]

/-- **Unitary-commutator localization (right partial trace).** If `‖[Y, 1 ⊗ₖ U]‖ ≤ ε` for every
unitary `U` on `n`, then `Y` is within `ε` of `(|n|⁻¹ • Tr₂ Y) ⊗ₖ 1` in the Euclidean (`ℓ²`)
operator norm. -/
theorem l2_opNorm_sub_inv_card_smul_partialTraceRight_kronecker_one_le
    [DecidableEq m] [DecidableEq n] (Y : Matrix (m × n) (m × n) ℂ) {ε : ℝ}
    (h : ∀ U : unitary (Matrix n n ℂ),
      ‖Y * ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ)) -
        ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ)) * Y‖ ≤ ε) :
    ‖Y - ((Fintype.card n : ℂ)⁻¹ • partialTraceRight Y) ⊗ₖ (1 : Matrix n n ℂ)‖ ≤ ε := by
  by_cases hn : Nonempty n
  · set d := Fintype.card n
    have : NeZero d := ⟨Fintype.card_ne_zero⟩
    let e : n ≃ ZMod d := (Fintype.equivFin n).trans (ZMod.finEquiv d).toEquiv
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 Fintype.card_pos
    rw [sub_inv_card_smul_partialTraceRight_eq_weyl_avg Y, norm_smul, norm_inv, norm_pow,
      Complex.norm_natCast]
    calc
      ((d : ℝ) ^ 2)⁻¹ * ‖∑ p : ZMod d × ZMod d,
          (Y * ((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2) -
            ((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2) * Y) *
            ((1 : Matrix m m ℂ) ⊗ₖ (weylMatrix e p.1 p.2)ᴴ)‖
          ≤ ((d : ℝ) ^ 2)⁻¹ * ∑ p : ZMod d × ZMod d,
              ‖(Y * ((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2) -
                ((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2) * Y) *
                ((1 : Matrix m m ℂ) ⊗ₖ (weylMatrix e p.1 p.2)ᴴ)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ((d : ℝ) ^ 2)⁻¹ * ∑ _p : ZMod d × ZMod d, ε := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by positivity)
            have hU := one_kronecker_mem_unitary (m := m) (weylMatrix_mem_unitary e p.1 p.2)
            rw [show (1 : Matrix m m ℂ) ⊗ₖ (weylMatrix e p.1 p.2)ᴴ =
                star ((1 : Matrix m m ℂ) ⊗ₖ weylMatrix e p.1 p.2) by
                simp [star_eq_conjTranspose, conjTranspose_kronecker],
              CStarRing.norm_mul_coe_unitary _ ⟨_, Unitary.star_mem hU⟩]
            exact h ⟨weylMatrix e p.1 p.2, weylMatrix_mem_unitary e p.1 p.2⟩
      _ = ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
              nsmul_eq_mul, Nat.cast_mul]
            field_simp [hd_pos.ne']
  · have : IsEmpty n := not_nonempty_iff.1 hn
    have h0 : Y - ((Fintype.card n : ℂ)⁻¹ • partialTraceRight Y) ⊗ₖ (1 : Matrix n n ℂ) = 0 :=
      Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact (norm_nonneg _).trans (h 1)

/-- The normalized partial trace over the first factor is contractive in the Euclidean (`ℓ²`)
operator norm: `‖|m|⁻¹ • Tr₁ Y‖ ≤ ‖Y‖`. -/
theorem l2_opNorm_inv_card_smul_partialTraceLeft_le [DecidableEq m] [DecidableEq n]
    (Y : Matrix (m × n) (m × n) ℂ) :
    ‖(Fintype.card m : ℂ)⁻¹ • partialTraceLeft Y‖ ≤ ‖Y‖ := by
  rw [← partialTraceRight_reindex_prodComm Y]
  exact (l2_opNorm_inv_card_smul_partialTraceRight_le _).trans_eq <| by
    rw [reindex_apply]; exact l2_opNorm_submatrix_equiv Y _ _

/-- The partial trace over the first factor satisfies `‖Tr₁ Y‖ ≤ |m| ‖Y‖` in the Euclidean (`ℓ²`)
operator norm. -/
theorem l2_opNorm_partialTraceLeft_le [DecidableEq m] [DecidableEq n]
    (Y : Matrix (m × n) (m × n) ℂ) :
    ‖partialTraceLeft Y‖ ≤ Fintype.card m * ‖Y‖ := by
  rw [← partialTraceRight_reindex_prodComm Y]
  exact (l2_opNorm_partialTraceRight_le _).trans_eq <| by
    rw [reindex_apply, l2_opNorm_submatrix_equiv Y _ _]

/-- **Unitary-commutator localization (left partial trace).** If `‖[Y, U ⊗ₖ 1]‖ ≤ ε` for every
unitary `U` on `m`, then `Y` is within `ε` of `1 ⊗ₖ (|m|⁻¹ • Tr₁ Y)` in the Euclidean (`ℓ²`)
operator norm. -/
theorem l2_opNorm_sub_inv_card_smul_one_kronecker_partialTraceLeft_le
    [DecidableEq m] [DecidableEq n] (Y : Matrix (m × n) (m × n) ℂ) {ε : ℝ}
    (h : ∀ U : unitary (Matrix m m ℂ),
      ‖Y * ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) -
        ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * Y‖ ≤ ε) :
    ‖Y - (1 : Matrix m m ℂ) ⊗ₖ ((Fintype.card m : ℂ)⁻¹ • partialTraceLeft Y)‖ ≤ ε := by
  set e := Equiv.prodComm m n
  have hswap :
      reindex e e (Y - (1 : Matrix m m ℂ) ⊗ₖ ((Fintype.card m : ℂ)⁻¹ • partialTraceLeft Y)) =
      reindex e e Y - ((Fintype.card m : ℂ)⁻¹ • partialTraceRight (reindex e e Y)) ⊗ₖ
        (1 : Matrix m m ℂ) := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp [e, mul_comm]
  rw [← l2_opNorm_submatrix_equiv _ e.symm e.symm, ← reindex_apply, hswap]
  refine l2_opNorm_sub_inv_card_smul_partialTraceRight_kronecker_one_le (reindex e e Y) fun U => ?_
  have hU : reindex e e (Y * ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) -
      ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * Y) =
      reindex e e Y * ((1 : Matrix n n ℂ) ⊗ₖ (U : Matrix m m ℂ)) -
        ((1 : Matrix n n ℂ) ⊗ₖ (U : Matrix m m ℂ)) * reindex e e Y := by
    have hk : reindex e e ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) =
        (1 : Matrix n n ℂ) ⊗ₖ (U : Matrix m m ℂ) := by
      ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩; simp [e, mul_comm]
    change (reindexStarAlgEquiv ℂ ℂ e) _ = _
    simp only [map_sub, map_mul]
    rw [show reindexStarAlgEquiv ℂ ℂ e ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) =
        (1 : Matrix n n ℂ) ⊗ₖ (U : Matrix m m ℂ) from hk]
    rfl
  rw [← hU, reindex_apply, l2_opNorm_submatrix_equiv _ e.symm e.symm]
  exact h U

end Bounds

end Matrix
