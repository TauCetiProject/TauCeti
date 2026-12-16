/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-!
# Trace bounds from a compact set of matrix powers

Suppose that arbitrarily large powers of a real square matrix lie in a fixed compact set.
Every eigenvalue then has modulus at most one. Hence the absolute trace is at most the
dimension. Equality of the trace with the dimension forces all eigenvalues to be one.
A nontrivial unipotent matrix would have a vector whose images grow linearly.
-/

public section

open Module Polynomial Set Filter

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
  (h : ∃ K : Set (Matrix ι ι ℝ), IsCompact K ∧ ∃ᶠ n : ℕ in atTop, M ^ n ∈ K)

include h in
private theorem norm_root_le_one {z : ℂ}
    (hz : z ∈ (Complex.ofRealHom.mapMatrix M).charpoly.roots) : ‖z‖ ≤ 1 := by
  obtain ⟨K, hk, hx⟩ := h
  have he : Module.End.HasEigenvalue (Complex.ofRealHom.mapMatrix M).mulVecLin z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hz
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have hc : Continuous (fun a : Matrix ι ι ℝ ↦ Complex.ofRealHom.mapMatrix a) :=
    continuous_matrix fun i j ↦ Complex.continuous_ofReal.comp
      (continuous_id.matrix_elem i j)
  obtain ⟨C, hb⟩ := hk.exists_bound_of_continuousOn
    (hc.matrix_mulVec (continuous_const (y := v))).continuousOn
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖v‖) h
  obtain ⟨m, hm, hmn⟩ := (hx.and_eventually (eventually_ge_atTop n)).exists
  have ht := hb _ hm
  have heq : Complex.ofRealHom.mapMatrix (M ^ m) *ᵥ v = z ^ m • v := by
    rw [map_pow]
    change (Matrix.toLinAlgEquiv' (Complex.ofRealHom.mapMatrix M ^ m)) v = _
    rw [map_pow]
    exact hv.pow_apply m
  rw [heq, norm_smul, norm_pow] at ht
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hv.2)).mp
    (hn.trans_le (pow_le_pow_right₀ h.le hmn))).not_ge ht

private theorem sum_bound (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 1) :
    |s.sum.re| ≤ (s.card : ℝ) := by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_multiset_sum_le s).trans
  have h := (s.map (fun z ↦ ‖z‖)).sum_le_card_nsmul 1 (by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
    exact hs z hz)
  simpa using h

private theorem eq_one_of_sum_eq {s : Multiset ℂ} (hs : ∀ z ∈ s, ‖z‖ ≤ 1)
    (he : s.sum.re = (s.card : ℝ)) (z : ℂ) (hz : z ∈ s) : z = 1 := by
  have hb := hs z hz
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hz
  have h := sum_bound s (fun a ha ↦ hs _ (Multiset.mem_cons_of_mem ha))
  rw [Multiset.sum_cons, Complex.add_re, Multiset.card_cons, Nat.cast_add, Nat.cast_one] at he
  have hr : z.re = 1 := by linarith [(le_abs_self _).trans h, z.re_le_norm]
  have hsq : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hb
  exact Complex.ext hr (by rw [Complex.one_im]; nlinarith [sq_nonneg z.im])

private theorem trace_and_card_roots (A : Matrix ι ι ℝ) :
    A.trace = (Complex.ofRealHom.mapMatrix A).charpoly.roots.sum.re ∧
    (Complex.ofRealHom.mapMatrix A).charpoly.roots.card = Fintype.card ι := by
  constructor
  · rw [← Matrix.trace_eq_sum_roots_charpoly]
    simp [Matrix.trace, RingHom.mapMatrix_apply]
  · rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]

include h

/-- If arbitrarily large powers of a real matrix belong to a fixed compact set,
its absolute trace is at most its dimension. -/
theorem abs_trace_le_card_of_frequently_pow_mem_isCompact :
    |M.trace| ≤ (Fintype.card ι : ℝ) := by
  obtain ⟨ht, hc⟩ := trace_and_card_roots M
  rw [ht, ← hc]
  exact sum_bound _ fun _ hz ↦ norm_root_le_one h hz

private theorem unipotent_of_trace (ht : M.trace = (Fintype.card ι : ℝ)) :
    IsNilpotent (M - 1) := by
  obtain ⟨htr, hc⟩ := trace_and_card_roots M
  let A := Complex.ofRealHom.mapMatrix M
  have he : A.charpoly.roots = Multiset.replicate (Fintype.card ι) 1 := by
    have hsum : A.charpoly.roots.sum.re = A.charpoly.roots.card := by
      exact htr.symm.trans (ht.trans (congrArg Nat.cast hc.symm))
    have heq := Multiset.eq_replicate_of_mem
      (eq_one_of_sum_eq (fun _ hz ↦ norm_root_le_one h hz) hsum)
    rwa [show A.charpoly.roots.card = Fintype.card ι from hc] at heq
  have hp : A.charpoly = (X - 1) ^ Fintype.card ι := by
    conv_lhs => rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _), he]
    simp
  have hinj : Function.Injective (Complex.ofRealHom.mapMatrix (m := ι)) :=
    Matrix.map_injective Complex.ofReal_injective
  refine ⟨Fintype.card ι, hinj ?_⟩
  rw [map_pow, map_sub, map_one, map_zero]
  have h := Matrix.aeval_self_charpoly A
  rw [hp, map_pow, map_sub, aeval_X, map_one] at h
  exact h

private theorem sub_one_mul_eq_zero_of_sq {B : Matrix ι ι ℝ}
    (hb : (M - 1) * ((M - 1) * B) = 0) : (M - 1) * B = 0 := by
  obtain ⟨K, hk, hx⟩ := h
  let D := (M - 1) * B
  have hd : M * D = D := by
    rwa [sub_mul, one_mul, sub_eq_zero] at hb
  have he (n : ℕ) : M ^ n * B = n • D + B := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, mul_add, mul_smul_comm, hd, succ_nsmul, add_assoc]
      simp [D, sub_mul]
  ext i j
  change D i j = 0
  by_contra hne
  have hc : Continuous (fun A : Matrix ι ι ℝ ↦ (A * B - B) i j) :=
    ((continuous_id.matrix_mul continuous_const).sub continuous_const).matrix_elem i j
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨k, hk⟩ := exists_nat_gt (C / |D i j|)
  obtain ⟨n, hn, hkn⟩ := (hx.and_eventually (eventually_ge_atTop k)).exists
  have hlt := (div_lt_iff₀ (abs_pos.mpr hne)).mp (hk.trans_le (Nat.cast_le.mpr hkn))
  have hle := hC _ hn
  rw [he, add_sub_cancel_right, Matrix.smul_apply, nsmul_eq_mul, Real.norm_eq_abs,
    abs_mul, Nat.abs_cast] at hle
  exact hlt.not_ge hle

/-- A real matrix of maximal trace is the identity if arbitrarily large powers
belong to a fixed compact set. -/
theorem eq_one_of_trace_eq_card_of_frequently_pow_mem_isCompact
    (ht : M.trace = (Fintype.card ι : ℝ)) : M = 1 := by
  obtain ⟨d, hd⟩ := unipotent_of_trace h ht
  apply sub_eq_zero.mp
  have hz : (M - 1) ^ (d + 1) = 0 := by rw [pow_succ, hd, zero_mul]
  clear hd
  induction d with
  | zero => simpa using hz
  | succ d ih =>
    apply ih
    rw [pow_succ', pow_succ'] at hz
    rw [pow_succ']
    exact sub_one_mul_eq_zero_of_sq h hz

end Matrix
