/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Trace bounds from a compact set of matrix powers

Suppose that arbitrarily large powers of a real square matrix lie in a fixed compact set.
Every eigenvalue then has modulus at most one. Hence the absolute trace is at most the
dimension. If the trace equals the dimension, the matrix is the identity.
For every matrix `B` with `(M - 1) ^ 2 * B = 0`, we also obtain `(M - 1) * B = 0`.
-/

public section

open Module Polynomial Set Filter

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
  (h : ∃ K : Set (Matrix ι ι ℝ), IsCompact K ∧ ∃ᶠ n : ℕ in atTop, M ^ n ∈ K)

include h in
/-- Arbitrarily late returns to a compact set put every complex root of the
characteristic polynomial in the closed unit disc. -/
theorem norm_le_one_of_frequently_pow_mem_isCompact_of_mem_roots_charpoly {z : ℂ}
    (hz : z ∈ (M.map ((↑) : ℝ → ℂ)).charpoly.roots) : ‖z‖ ≤ 1 := by
  obtain ⟨K, hk, hx⟩ := h
  obtain ⟨v, hv, he⟩ := Matrix.isRoot_charpoly_iff_exists_mulVec_eq_smul.mp
    ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hz)
  have hc : Continuous (fun a : Matrix ι ι ℝ ↦ a.map ((↑) : ℝ → ℂ)) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  obtain ⟨C, hb⟩ := hk.exists_bound_of_continuousOn
    (hc.matrix_mulVec (continuous_const (y := v))).continuousOn
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖v‖) h
  obtain ⟨m, hm, hmn⟩ := (hx.and_eventually (eventually_ge_atTop n)).exists
  have ht := hb _ hm
  have heq : (M ^ m).map ((↑) : ℝ → ℂ) *ᵥ v = z ^ m • v := by
    have hm : (M ^ m).map ((↑) : ℝ → ℂ) = M.map ((↑) : ℝ → ℂ) ^ m := by
      simpa only [RingHom.mapMatrix_apply, funext Complex.ofRealHom_eq_coe] using
        map_pow Complex.ofRealHom.mapMatrix M m
    rw [hm]
    exact Matrix.pow_mulVec_eq_pow_smul he m
  rw [heq, norm_smul, norm_pow] at ht
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hv)).mp
    (hn.trans_le (pow_le_pow_right₀ h.le hmn))).not_ge ht

include h

/-- If arbitrarily large powers of a real matrix belong to a fixed compact set,
its absolute trace is at most its dimension. -/
theorem abs_trace_le_card_of_frequently_pow_mem_isCompact :
    |M.trace| ≤ (Fintype.card ι : ℝ) := by
  rw [trace_eq_re_sum_roots_charpoly_map_ofReal,
    ← card_roots_charpoly_of_isAlgClosed (M.map ((↑) : ℝ → ℂ))]
  exact Multiset.abs_re_sum_le_card_of_norm_le_one _ fun _ hz ↦
    norm_le_one_of_frequently_pow_mem_isCompact_of_mem_roots_charpoly h hz

private theorem unipotent_of_trace (ht : M.trace = (Fintype.card ι : ℝ)) :
    IsNilpotent (M - 1) := by
  have htr := trace_eq_re_sum_roots_charpoly_map_ofReal M
  have hc := card_roots_charpoly_of_isAlgClosed (M.map ((↑) : ℝ → ℂ))
  let A := M.map ((↑) : ℝ → ℂ)
  have he : A.charpoly.roots = Multiset.replicate (Fintype.card ι) 1 := by
    have hsum : A.charpoly.roots.sum.re = A.charpoly.roots.card := by
      exact htr.symm.trans (ht.trans (congrArg Nat.cast hc.symm))
    have heq := Multiset.eq_replicate_of_mem
      (Multiset.eq_one_of_re_sum_eq_card_of_norm_le_one _ hsum
        (fun _ hz ↦ norm_le_one_of_frequently_pow_mem_isCompact_of_mem_roots_charpoly h hz))
    simpa only [A, hc] using heq
  have hp : A.charpoly = (X - 1) ^ Fintype.card ι := by
    conv_lhs => rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _), he]
    simp
  have hinj : Function.Injective (Complex.ofRealHom.mapMatrix (m := ι)) :=
    fun _ _ h ↦ Matrix.map_injective Complex.ofReal_injective
      (by simpa only [RingHom.mapMatrix_apply, funext Complex.ofRealHom_eq_coe] using h)
  refine ⟨Fintype.card ι, hinj ?_⟩
  rw [map_pow, map_sub, map_one, map_zero, RingHom.mapMatrix_apply,
    funext Complex.ofRealHom_eq_coe]
  have h := Matrix.aeval_self_charpoly A
  rw [hp, map_pow, map_sub, aeval_X, map_one] at h
  simpa only [A] using h

/-- Compact returns rule out generalized eigenvectors of rank two at one. -/
theorem sub_one_mul_eq_zero_of_frequently_pow_mem_isCompact_of_sq_mul_eq_zero
    {B : Matrix ι ι ℝ}
    (hb : (M - 1) ^ 2 * B = 0) : (M - 1) * B = 0 := by
  obtain ⟨K, hk, hx⟩ := h
  let D := (M - 1) * B
  have hd : M * D = D := by
    rwa [sq, Matrix.mul_assoc, sub_mul, one_mul, sub_eq_zero] at hb
  have hB : M * B = D + B := by simp [D, sub_mul]
  have he (n : ℕ) : M ^ n * B = n • D + B := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', Matrix.mul_assoc, ih, mul_add, mul_smul_comm, hd, hB, succ_nsmul,
        add_assoc]
  suffices D = 0 by simpa only [D] using this
  ext i j
  rw [Matrix.zero_apply]
  by_contra hne
  have hc : Continuous (fun A : Matrix ι ι ℝ ↦ (A * B - B) i j) :=
    ((continuous_id.matrix_mul continuous_const).sub continuous_const).matrix_elem i j
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨k, hk⟩ := exists_nat_gt (C / |D i j|)
  obtain ⟨n, hn, hkn⟩ := (hx.and_eventually (eventually_ge_atTop k)).exists
  have hlt := (div_lt_iff₀ (abs_pos.mpr hne)).mp (hk.trans_le (Nat.cast_le.mpr hkn))
  apply hlt.not_ge
  have hbound : ‖(M ^ n * B - B) i j‖ ≤ C := hC _ hn
  rw [he, add_sub_cancel_right, Matrix.smul_apply] at hbound
  simpa only [nsmul_eq_mul, Real.norm_eq_abs, abs_mul, Nat.abs_cast] using hbound

/-- A real matrix of maximal trace is the identity if arbitrarily large powers
belong to a fixed compact set. -/
theorem eq_one_of_frequently_pow_mem_isCompact_of_trace_eq_card
    (ht : M.trace = (Fintype.card ι : ℝ)) : M = 1 := by
  obtain ⟨d, hd⟩ := unipotent_of_trace h ht
  apply sub_eq_zero.mp
  have hz : (M - 1) ^ (d + 1) = 0 := by rw [pow_succ, hd, zero_mul]
  clear hd
  induction d with
  | zero => simpa using hz
  | succ d ih =>
    apply ih
    rw [pow_succ', pow_succ', ← Matrix.mul_assoc, ← sq] at hz
    rw [pow_succ']
    exact sub_one_mul_eq_zero_of_frequently_pow_mem_isCompact_of_sq_mul_eq_zero h hz

end Matrix
