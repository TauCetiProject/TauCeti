/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.InteriorPoleAlgebra

public section

/-!
# Triangular cusp transport for interior-pole reconstruction

This file constructs the exact finite transport between descending polynomial coefficients and
native cusp coefficients, including its explicit forward-substitution inverse.
-/

open scoped Polynomial UpperHalfPlane

namespace TauCeti
namespace ModularForm

noncomputable section

open Finset Polynomial
open _root_.UpperHalfPlane (I)

/-! ### The triangular cusp transport -/

private theorem laurentQExpansion_j_pow_coeff (k : ℕ) (n : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1 j ^ k).coeff n =
      if n + k < 0 then 0
      else ((UpperHalfPlane.qExpansion 1 fun z : ℍ ↦ Function.Periodic.qParam 1 z * j z) ^ k).coeff
        (n + k).natAbs := by
  simp [laurentQExpansion_j, mul_pow, HahnSeries.single_pow, HahnSeries.coeff_single_mul,
    ← map_pow, PowerSeries.coeff_coe, sub_eq_add_neg]

theorem laurentQExpansion_j_pow_coeff_of_lt (k : ℕ) {n : ℤ} (hn : n < -k) :
    (UpperHalfPlane.laurentQExpansion 1 j ^ k).coeff n = 0 := by
  simp [laurentQExpansion_j_pow_coeff, show n + k < 0 by omega]

private theorem laurentQExpansion_j_pow_coeff_neg (k : ℕ) :
    (UpperHalfPlane.laurentQExpansion 1 j ^ k).coeff (-k) = 1 := by
  have h := qExpansion_qParam_mul_j_coeff_zero
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  simp [laurentQExpansion_j_pow_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, h]

/-- A polynomial of degree at most `N` in `j` has no Laurent coefficients below `q⁻ᴺ`. -/
theorem Polynomial.laurentQExpansion_aeval_j_coeff_eq_zero_of_natDegree_le
    (P : ℂ[X]) {N : ℕ} (hP : P.natDegree ≤ N) {n : ℤ} (hn : n < -N) :
    (UpperHalfPlane.laurentQExpansion 1 fun z : ℍ ↦ P.eval (j z)).coeff n = 0 := by
  classical
  rw [show (fun z : ℍ ↦ P.eval (j z)) = (fun z : ℍ ↦ aeval (j z) P) by
    funext z
    simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]]
  rw [Polynomial.laurentQExpansion_aeval_j, eval₂_eq_sum_range]
  have hterm (k : ℕ) (hk : k ∈ Finset.range (P.natDegree + 1)) :
      (HahnSeries.C (P.coeff k) * UpperHalfPlane.laurentQExpansion 1 j ^ k).coeff n = 0 := by
    have hkN : k ≤ N := le_trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hP
    have hnk : n < -k := by omega
    have hj := laurentQExpansion_j_pow_coeff_of_lt k hnk
    simp [hj]
  have hsum (s : Finset ℕ)
      (hs : ∀ k ∈ s,
        (HahnSeries.C (P.coeff k) * UpperHalfPlane.laurentQExpansion 1 j ^ k).coeff n = 0) :
      (∑ k ∈ s,
        HahnSeries.C (P.coeff k) * UpperHalfPlane.laurentQExpansion 1 j ^ k).coeff n = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
        rw [Finset.sum_insert hks, HahnSeries.coeff_add, hs k (Finset.mem_insert_self k s),
          ih (fun l hl ↦ hs l (Finset.mem_insert_of_mem hl))]
        simp
  exact hsum (Finset.range (P.natDegree + 1)) hterm

/-- The matrix taking coefficients of `jᴺ, jᴺ⁻¹, …, 1` to Laurent coefficients at
`q⁻ᴺ, q⁻ᴺ⁺¹, …, q⁰`.  Both axes are ordered from the leading term downwards. -/
def cuspTransportMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  fun i k ↦ (UpperHalfPlane.laurentQExpansion 1 j ^ (N - k)).coeff
    (CompletePacket.cuspExponent N i)

/-- The polynomial whose coefficient vector is ordered as `Xᴺ, Xᴺ⁻¹, …, 1`, matching
the column order of `cuspTransportMatrix`. -/
def descendingPolynomial (N : ℕ) (u : Fin (N + 1) → ℂ) : ℂ[X] :=
  ∑ k, C (u k) * X ^ (N - k)

/-- The standard ascending coefficient realization of all polynomials of degree at most `d`.
It is used only for the finite-dimensional numerator codomain; cusp transport continues to use
the descending order above. -/
def ascendingPolynomial (d : ℕ) (u : Fin (d + 1) → ℂ) : ℂ[X] :=
  ∑ k, C (u k) * X ^ (k : ℕ)

private theorem coeff_finset_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih => simp [Finset.sum_insert his]

@[simp]
theorem ascendingPolynomial_coeff (d : ℕ) (u : Fin (d + 1) → ℂ)
    (k : Fin (d + 1)) :
    (ascendingPolynomial d u).coeff k = u k := by
  classical
  unfold ascendingPolynomial
  rw [coeff_finset_sum]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b hb hbk
    simp [show (k : ℕ) ≠ b by
      intro h
      exact hbk (Fin.ext h.symm)]
  · simp

/-- The ascending realization has the expected degree bound. -/
theorem ascendingPolynomial_natDegree_le (d : ℕ) (u : Fin (d + 1) → ℂ) :
    (ascendingPolynomial d u).natDegree ≤ d := by
  classical
  unfold ascendingPolynomial
  induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
      rw [Finset.sum_insert hks]
      apply le_trans (natDegree_add_le _ _)
      apply max_le
      · calc
          (C (u k) * X ^ (k : ℕ)).natDegree ≤
              (C (u k)).natDegree + (X ^ (k : ℕ)).natDegree := natDegree_mul_le
          _ ≤ 0 + (k : ℕ) := by simp
          _ ≤ d := by omega
      · exact ih

/-- Coefficients through degree `d` reconstruct every polynomial already bounded by `d`. -/
theorem ascendingPolynomial_coeff_reconstruct {d : ℕ} (P : ℂ[X])
    (hP : P.natDegree ≤ d) :
    ascendingPolynomial d (fun k ↦ P.coeff k) = P := by
  ext n
  by_cases hn : n < d + 1
  · let k : Fin (d + 1) := ⟨n, hn⟩
    simpa [k] using ascendingPolynomial_coeff d (fun k ↦ P.coeff k) k
  · have hdn : d < n := by omega
    have hzero : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hdn)
    have hne : ∀ k : Fin (d + 1), (k : ℕ) ≠ n := by omega
    unfold ascendingPolynomial
    rw [coeff_finset_sum]
    rw [hzero]
    apply Finset.sum_eq_zero
    intro k hk
    simp [Ne.symm (hne k)]

/-- The descending coefficient construction lands in polynomials of degree at most `N`. -/
theorem descendingPolynomial_natDegree_le (N : ℕ) (u : Fin (N + 1) → ℂ) :
    (descendingPolynomial N u).natDegree ≤ N := by
  classical
  unfold descendingPolynomial
  induction (Finset.univ : Finset (Fin (N + 1))) using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
      rw [Finset.sum_insert hks]
      apply le_trans (natDegree_add_le _ _)
      apply max_le
      · calc
          (C (u k) * X ^ (N - k)).natDegree ≤
              (C (u k)).natDegree + (X ^ (N - k)).natDegree := natDegree_mul_le
          _ ≤ 0 + (N - k) := by simp
          _ ≤ N := by omega
      · exact ih

@[simp]
theorem descendingPolynomial_add (N : ℕ) (u v : Fin (N + 1) → ℂ) :
    descendingPolynomial N (u + v) =
      descendingPolynomial N u + descendingPolynomial N v := by
  simp [descendingPolynomial, add_mul, Finset.sum_add_distrib]

@[simp]
theorem descendingPolynomial_smul (N : ℕ) (c : ℂ) (u : Fin (N + 1) → ℂ) :
    descendingPolynomial N (c • u) = c • descendingPolynomial N u := by
  simp [descendingPolynomial, Finset.smul_sum, smul_eq_C_mul, mul_assoc]

/-- Evaluation of the descending coefficient polynomial after substituting the actual modular
invariant. -/
theorem descendingPolynomial_eval_j (N : ℕ) (u : Fin (N + 1) → ℂ) (z : ℍ) :
    (descendingPolynomial N u).eval (j z) =
      ∑ k, u k * j z ^ (N - k) := by
  classical
  unfold descendingPolynomial
  induction (Finset.univ : Finset (Fin (N + 1))) using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih => simp [Finset.sum_insert hks, ih]

/-- The native Laurent coefficients of the actual polynomial in `j` are exactly matrix-vector
multiplication by `cuspTransportMatrix`.  This is the analytic bridge between the finite
unit-triangular algebra and the cusp germ. -/
theorem laurentQExpansion_descendingPolynomial_eval_j_coeff
    (N : ℕ) (u : Fin (N + 1) → ℂ) (i : Fin (N + 1)) :
    (UpperHalfPlane.laurentQExpansion 1
      (fun z : ℍ ↦ (descendingPolynomial N u).eval (j z))).coeff
        (CompletePacket.cuspExponent N i) =
      Matrix.mulVec (cuspTransportMatrix N) u i := by
  let n := CompletePacket.cuspExponent N i
  have hterm (k : Fin (N + 1)) :
      MeromorphicAt (UpperHalfPlane.cuspFunction 1
        (fun z : ℍ ↦ u k * j z ^ (N - k))) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_mul
      (UpperHalfPlane.meromorphicAt_cuspFunction_const (u k))
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow meromorphicAt_cuspFunction_j (N - k))
  have hfinite (s : Finset (Fin (N + 1))) :
      MeromorphicAt (UpperHalfPlane.cuspFunction 1
        (fun z : ℍ ↦ ∑ k ∈ s, u k * j z ^ (N - k))) 0 ∧
      (UpperHalfPlane.laurentQExpansion 1
        (fun z : ℍ ↦ ∑ k ∈ s, u k * j z ^ (N - k))).coeff n =
          ∑ k ∈ s, u k *
            (UpperHalfPlane.laurentQExpansion 1 j ^ (N - k)).coeff n := by
    classical
    induction s using Finset.induction_on with
    | empty =>
        constructor
        · simp
        · simp [UpperHalfPlane.laurentQExpansion_const]
    | @insert k s hks ih =>
        have hkcoeff :
            (UpperHalfPlane.laurentQExpansion 1
              (fun z : ℍ ↦ u k * j z ^ (N - k))).coeff n =
              u k * (UpperHalfPlane.laurentQExpansion 1 j ^ (N - k)).coeff n := by
          rw [show (fun z : ℍ ↦ u k * j z ^ (N - k)) =
              (fun _ : ℍ ↦ u k) * j ^ (N - k) by rfl,
            UpperHalfPlane.laurentQExpansion_mul
              (UpperHalfPlane.meromorphicAt_cuspFunction_const (u k))
              (UpperHalfPlane.meromorphicAt_cuspFunction_pow
                meromorphicAt_cuspFunction_j (N - k)),
            UpperHalfPlane.laurentQExpansion_const,
            UpperHalfPlane.laurentQExpansion_pow meromorphicAt_cuspFunction_j]
          simp
        constructor
        · simp only [Finset.sum_insert hks]
          exact UpperHalfPlane.meromorphicAt_cuspFunction_add (hterm k) ih.1
        · rw [show (fun z : ℍ ↦ ∑ l ∈ insert k s, u l * j z ^ (N - l)) =
              (fun z : ℍ ↦ u k * j z ^ (N - k)) +
                fun z : ℍ ↦ ∑ l ∈ s, u l * j z ^ (N - l) by
                funext z
                simp [hks], Finset.sum_insert hks,
            UpperHalfPlane.laurentQExpansion_add (hterm k) ih.1,
            HahnSeries.coeff_add, ih.2, hkcoeff]
  rw [show (fun z : ℍ ↦ (descendingPolynomial N u).eval (j z)) =
      fun z : ℍ ↦ ∑ k, u k * j z ^ (N - k) by
        funext z
        exact descendingPolynomial_eval_j N u z]
  have hcoeff := (hfinite Finset.univ).2
  simpa [n, Matrix.mulVec, dotProduct, cuspTransportMatrix, mul_comm] using hcoeff

/-- The actual cusp transport has unit diagonal. -/
@[simp]
theorem cuspTransportMatrix_apply_self (N : ℕ) (i : Fin (N + 1)) :
    cuspTransportMatrix N i i = 1 := by
  rw [cuspTransportMatrix, show CompletePacket.cuspExponent N i = -(N - (i : ℕ) : ℕ) by
    simp only [CompletePacket.cuspExponent]
    omega]
  exact laurentQExpansion_j_pow_coeff_neg _

/-- Entries strictly below the diagonal vanish: a lower power of `j` cannot contribute to a
more negative Laurent coefficient. -/
theorem cuspTransportMatrix_apply_eq_zero {N : ℕ} {i k : Fin (N + 1)} (hik : i < k) :
    cuspTransportMatrix N i k = 0 := by
  apply laurentQExpansion_j_pow_coeff_of_lt
  simp only [CompletePacket.cuspExponent]
  omega

/-- The native cusp transport is unit lower-triangular, hence has determinant one. -/
@[simp]
theorem cuspTransportMatrix_det (N : ℕ) : Matrix.det (cuspTransportMatrix N) = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i k hik
    exact cuspTransportMatrix_apply_eq_zero hik

/-- In particular, the finite cusp transport is nonsingular. -/
theorem cuspTransportMatrix_det_ne_zero (N : ℕ) :
    Matrix.det (cuspTransportMatrix N) ≠ 0 := by simp

/-- The explicit forward-substitution recursion for the inverse cusp transport.  The value at
row `n` only uses already reconstructed coefficients at rows `k < n`. -/
noncomputable def cuspTransportInverseNat (N : ℕ) (c : Fin (N + 1) → ℂ) (n : ℕ) : ℂ :=
  if hn : n < N + 1 then
    c ⟨n, hn⟩ - ∑ k : Fin n,
      cuspTransportMatrix N ⟨n, hn⟩ ⟨k.1, lt_trans k.2 hn⟩ *
        cuspTransportInverseNat N c k.1
  else 0
termination_by n
decreasing_by exact k.2

/-- The polynomial coefficients recovered from prescribed cusp coefficients by explicit
unit-triangular forward substitution. -/
@[expose] noncomputable def inverseCuspTransport (N : ℕ) (c : Fin (N + 1) → ℂ) :
    Fin (N + 1) → ℂ := fun i ↦ cuspTransportInverseNat N c i.1

/-- The defining recursive formula for the exact inverse cusp transport. -/
theorem inverseCuspTransport_apply (N : ℕ) (c : Fin (N + 1) → ℂ)
    (i : Fin (N + 1)) :
    inverseCuspTransport N c i = c i - ∑ k : Fin i.1,
      cuspTransportMatrix N i ⟨k.1, lt_trans k.2 i.2⟩ *
        inverseCuspTransport N c ⟨k.1, lt_trans k.2 i.2⟩ := by
  rw [inverseCuspTransport, cuspTransportInverseNat]
  simp [i.2, inverseCuspTransport]

private theorem sum_fin_lt_eq_filter {N : ℕ} (i : Fin (N + 1))
    (f : Fin (N + 1) → ℂ) :
    (∑ k : Fin i.1, f ⟨k.1, lt_trans k.2 i.2⟩) =
      ∑ k ∈ (Finset.univ.filter fun k : Fin (N + 1) ↦ k < i), f k := by
  classical
  symm
  apply Finset.sum_bij (fun k hk ↦
    ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
  · intro k hk
    simp
  · intro a ha b hb hab
    apply Fin.ext
    exact congrArg (fun x : Fin i.1 ↦ x.1) hab
  · intro k hk
    refine ⟨⟨k.1, lt_trans k.2 i.2⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
    · apply Fin.ext
      rfl
  · intro k hk
    congr 1

/-- The unit-triangular forward transport, written as its strict-lower row sum plus the unit
diagonal term. -/
@[expose] def triangularCuspTransport (N : ℕ) (u : Fin (N + 1) → ℂ) : Fin (N + 1) → ℂ :=
  fun i ↦ (∑ k : Fin i.1,
    cuspTransportMatrix N i ⟨k.1, lt_trans k.2 i.2⟩ *
      u ⟨k.1, lt_trans k.2 i.2⟩) + u i

/-- The strict-lower-row formula is exactly ordinary multiplication by the native cusp
transport matrix; entries above the diagonal vanish and the diagonal entry is one. -/
theorem cuspTransportMatrix_mulVec_eq_triangularCuspTransport (N : ℕ)
    (u : Fin (N + 1) → ℂ) :
    Matrix.mulVec (cuspTransportMatrix N) u = triangularCuspTransport N u := by
  funext i
  let f : Fin (N + 1) → ℂ := fun k ↦ cuspTransportMatrix N i k * u k
  have hrestrict : (∑ k, f k) =
      ∑ k ∈ (Finset.univ.filter fun k : Fin (N + 1) ↦ k ≤ i), f k := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k hk hki
    have hik : i < k := by
      apply lt_of_not_ge
      intro hle
      exact hki (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    simp [f, cuspTransportMatrix_apply_eq_zero hik]
  have hfilter :
      (Finset.univ.filter fun k : Fin (N + 1) ↦ k ≤ i) =
        insert i (Finset.univ.filter fun k : Fin (N + 1) ↦ k < i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    omega
  rw [Matrix.mulVec, dotProduct, triangularCuspTransport, hrestrict, hfilter,
    Finset.sum_insert]
  · rw [show f i = u i by simp [f]]
    rw [← sum_fin_lt_eq_filter i f]
    simp [f, add_comm]
  · simp

/-- Forward substitution followed by the explicit inverse recovers the prescribed cusp data. -/
theorem triangularCuspTransport_inverseCuspTransport (N : ℕ)
    (c : Fin (N + 1) → ℂ) :
    triangularCuspTransport N (inverseCuspTransport N c) = c := by
  funext i
  rw [triangularCuspTransport, inverseCuspTransport_apply]
  ring

/-- The explicit inverse followed by unit-triangular transport recovers every polynomial
coefficient vector. -/
theorem inverseCuspTransport_triangularCuspTransport (N : ℕ)
    (u : Fin (N + 1) → ℂ) :
    inverseCuspTransport N (triangularCuspTransport N u) = u := by
  have h : ∀ n (hn : n < N + 1),
      inverseCuspTransport N (triangularCuspTransport N u) ⟨n, hn⟩ = u ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro hn
        rw [inverseCuspTransport_apply, triangularCuspTransport]
        have hsum :
            (∑ k : Fin n,
              cuspTransportMatrix N ⟨n, hn⟩ ⟨k.1, lt_trans k.2 hn⟩ *
                inverseCuspTransport N (triangularCuspTransport N u)
                  ⟨k.1, lt_trans k.2 hn⟩) =
            ∑ k : Fin n,
              cuspTransportMatrix N ⟨n, hn⟩ ⟨k.1, lt_trans k.2 hn⟩ *
                u ⟨k.1, lt_trans k.2 hn⟩ := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [ih k.1 k.2 (lt_trans k.2 hn)]
        rw [hsum]
        ring
  funext i
  exact h i.1 i.2

/-- The exact linear equivalence between polynomial coefficients and the native cusp
coefficients `q⁻ᴺ, ..., q⁰`, with explicit forward-substitution inverse. -/
@[expose] noncomputable def cuspTransportLinearEquiv (N : ℕ) :
    (Fin (N + 1) → ℂ) ≃ₗ[ℂ] (Fin (N + 1) → ℂ) where
  toFun := triangularCuspTransport N
  invFun := inverseCuspTransport N
  left_inv := inverseCuspTransport_triangularCuspTransport N
  right_inv := triangularCuspTransport_inverseCuspTransport N
  map_add' u v := by
    funext i
    simp only [triangularCuspTransport, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c u := by
    funext i
    change (∑ k : Fin i.1,
        cuspTransportMatrix N i ⟨k.1, lt_trans k.2 i.2⟩ *
          (c * u ⟨k.1, lt_trans k.2 i.2⟩)) + c * u i =
      c * ((∑ k : Fin i.1,
        cuspTransportMatrix N i ⟨k.1, lt_trans k.2 i.2⟩ *
          u ⟨k.1, lt_trans k.2 i.2⟩) + u i)
    rw [mul_add, Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro x hx
      ring
    · rfl

/-- The forward map of the explicit linear equivalence is the actual native cusp transport
matrix. -/
theorem cuspTransportLinearEquiv_apply (N : ℕ) (u : Fin (N + 1) → ℂ) :
    cuspTransportLinearEquiv N u = Matrix.mulVec (cuspTransportMatrix N) u :=
  (cuspTransportMatrix_mulVec_eq_triangularCuspTransport N u).symm

/-- Explicit forward substitution inverts multiplication by the native cusp transport
matrix. -/
theorem inverseCuspTransport_mulVec (N : ℕ) (u : Fin (N + 1) → ℂ) :
    inverseCuspTransport N (Matrix.mulVec (cuspTransportMatrix N) u) = u := by
  rw [cuspTransportMatrix_mulVec_eq_triangularCuspTransport,
    inverseCuspTransport_triangularCuspTransport]

/-- Conversely, multiplying the explicitly recovered descending polynomial coefficients by
the native cusp matrix returns the prescribed cusp data. -/
theorem cuspTransportMatrix_mulVec_inverseCuspTransport (N : ℕ)
    (c : Fin (N + 1) → ℂ) :
    Matrix.mulVec (cuspTransportMatrix N) (inverseCuspTransport N c) = c := by
  rw [cuspTransportMatrix_mulVec_eq_triangularCuspTransport,
    triangularCuspTransport_inverseCuspTransport]

@[simp]
theorem inverseCuspTransport_add (N : ℕ) (c d : Fin (N + 1) → ℂ) :
    inverseCuspTransport N (c + d) =
      inverseCuspTransport N c + inverseCuspTransport N d := by
  change (cuspTransportLinearEquiv N).symm (c + d) =
    (cuspTransportLinearEquiv N).symm c + (cuspTransportLinearEquiv N).symm d
  exact (cuspTransportLinearEquiv N).symm.map_add c d

@[simp]
theorem inverseCuspTransport_smul (N : ℕ) (a : ℂ) (c : Fin (N + 1) → ℂ) :
    inverseCuspTransport N (a • c) = a • inverseCuspTransport N c := by
  change (cuspTransportLinearEquiv N).symm (a • c) =
    a • (cuspTransportLinearEquiv N).symm c
  exact (cuspTransportLinearEquiv N).symm.map_smul a c

/-- The exact algebraic change of coordinates from intrinsic interior plus actual cusp data to
intrinsic interior plus descending polynomial coefficients. -/
@[expose] noncomputable def completePacketCoordinateLinearEquiv (A : InteriorPoleData) (N : ℕ) :
    CompletePacket A N ≃ₗ[ℂ]
      (A.PrincipalIndex → ℂ) × (Fin (N + 1) → ℂ) :=
  CompletePacket.splitLinearEquiv.trans
    (LinearEquiv.prodCongr (LinearEquiv.refl ℂ (A.PrincipalIndex → ℂ))
      (cuspTransportLinearEquiv N).symm)

/-- Reconstruct the algebraic partial-fraction packet from independently prescribed intrinsic
interior coefficients and actual cusp coefficients. -/
@[expose] noncomputable def InteriorPolePacket.ofComplete {A : InteriorPoleData} {N : ℕ}
    (u : CompletePacket A N) : InteriorPolePacket A :=
  ⟨descendingPolynomial N (inverseCuspTransport N u.cusp), u.interior⟩

@[simp]
theorem InteriorPolePacket.ofComplete_principalCoeff {A : InteriorPoleData} {N : ℕ}
    (u : CompletePacket A N) :
    (InteriorPolePacket.ofComplete u).principalCoeff = u.interior := rfl

@[simp]
theorem InteriorPolePacket.ofComplete_polynomialPart {A : InteriorPoleData} {N : ℕ}
    (u : CompletePacket A N) :
    (InteriorPolePacket.ofComplete u).polynomialPart =
      descendingPolynomial N (inverseCuspTransport N u.cusp) := rfl

@[simp]
theorem InteriorPolePacket.ofComplete_add {A : InteriorPoleData} {N : ℕ}
    (u v : CompletePacket A N) :
    InteriorPolePacket.ofComplete (u + v) =
      InteriorPolePacket.ofComplete u + InteriorPolePacket.ofComplete v := by
  apply Prod.ext
  · change descendingPolynomial N (inverseCuspTransport N (u.cusp + v.cusp)) =
      descendingPolynomial N (inverseCuspTransport N u.cusp) +
        descendingPolynomial N (inverseCuspTransport N v.cusp)
    rw [inverseCuspTransport_add, descendingPolynomial_add]
  · rfl

@[simp]
theorem InteriorPolePacket.ofComplete_smul {A : InteriorPoleData} {N : ℕ}
    (c : ℂ) (u : CompletePacket A N) :
    InteriorPolePacket.ofComplete (c • u) = c • InteriorPolePacket.ofComplete u := by
  apply Prod.ext
  · change descendingPolynomial N (inverseCuspTransport N (c • u.cusp)) =
      c • descendingPolynomial N (inverseCuspTransport N u.cusp)
    rw [inverseCuspTransport_smul, descendingPolynomial_smul]
  · rfl

/-- Reading algebraic coordinates after complete-packet reconstruction returns the prescribed
interior data and the explicitly recovered polynomial coefficients. -/
theorem completePacketCoordinateLinearEquiv_apply (A : InteriorPoleData) (N : ℕ)
    (u : CompletePacket A N) :
    completePacketCoordinateLinearEquiv A N u =
      ⟨u.interior, inverseCuspTransport N u.cusp⟩ := rfl

/-- The finite-dimensional target of bounded cleared numerators. -/
@[expose] def boundedNumeratorSubmodule (A : InteriorPoleData) (N : ℕ) : Submodule ℂ ℂ[X] where
  carrier := {P | P.natDegree ≤ N + A.totalMultiplicity}
  zero_mem' := by simp
  add_mem' := by
    intro P Q hP hQ
    exact le_trans (natDegree_add_le _ _) (max_le hP hQ)
  smul_mem' := by
    intro c P hP
    exact le_trans (natDegree_smul_le c P) hP

/-- Coefficient extraction is an exact linear equivalence between bounded numerators and
`N + M + 1` independent complex coordinates. -/
noncomputable def boundedNumeratorCoeffLinearEquiv (A : InteriorPoleData) (N : ℕ) :
    boundedNumeratorSubmodule A N ≃ₗ[ℂ]
      (Fin (N + A.totalMultiplicity + 1) → ℂ) where
  toFun P := fun k ↦ (P : ℂ[X]).coeff k
  invFun u := ⟨ascendingPolynomial (N + A.totalMultiplicity) u,
    ascendingPolynomial_natDegree_le _ u⟩
  left_inv P := by
    apply Subtype.ext
    exact ascendingPolynomial_coeff_reconstruct P P.property
  right_inv u := by
    funext k
    exact ascendingPolynomial_coeff _ u k
  map_add' P Q := by
    funext k
    simp
  map_smul' c P := by
    funext k
    simp

/-- The bounded-numerator codomain has the same dimension `N + M + 1` as the complete packet. -/
theorem boundedNumeratorSubmodule_finrank (A : InteriorPoleData) (N : ℕ) :
    Module.finrank ℂ (boundedNumeratorSubmodule A N) =
      N + A.totalMultiplicity + 1 := by
  rw [LinearEquiv.finrank_eq (boundedNumeratorCoeffLinearEquiv A N)]
  simp

/-- Domain and codomain of the complete numerator map have equal finite dimension. -/
theorem completePacket_finrank_eq_boundedNumerator (A : InteriorPoleData) (N : ℕ) :
    Module.finrank ℂ (CompletePacket A N) =
      Module.finrank ℂ (boundedNumeratorSubmodule A N) := by
  rw [CompletePacket.finrank, boundedNumeratorSubmodule_finrank]
  omega

/-- Clearing the packet reconstructed from complete data is a linear map into the exact
bounded-numerator space.  Proving this map bijective is precisely the remaining algebraic
partial-fraction theorem. -/
@[expose] noncomputable def completeNumeratorLinearMap (A : InteriorPoleData) (N : ℕ) :
    CompletePacket A N →ₗ[ℂ] boundedNumeratorSubmodule A N where
  toFun u := ⟨(InteriorPolePacket.ofComplete u).numerator,
    (InteriorPolePacket.ofComplete u).numerator_natDegree_le
      (descendingPolynomial_natDegree_le N (inverseCuspTransport N u.cusp))⟩
  map_add' u v := by
    apply Subtype.ext
    simp
  map_smul' c u := by
    apply Subtype.ext
    change (InteriorPolePacket.ofComplete (c • u)).numerator =
      c • (InteriorPolePacket.ofComplete u).numerator
    rw [InteriorPolePacket.ofComplete_smul, InteriorPolePacket.smul_numerator]

@[simp]
theorem completeNumeratorLinearMap_apply (A : InteriorPoleData) (N : ℕ)
    (u : CompletePacket A N) :
    (completeNumeratorLinearMap A N u : ℂ[X]) =
      (InteriorPolePacket.ofComplete u).numerator := rfl


end
end ModularForm
end TauCeti
