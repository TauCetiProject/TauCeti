/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.Convex.LogMajorization
public import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Analysis.Matrix.Compound
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.FunctionalCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Matrix.Trace.MonotoneConvex
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Cordes

/-!
# The Araki–Lieb–Thirring and Lieb–Thirring trace inequalities

For positive semidefinite complex matrices `A` and `B`, this file compares the powers of
`B^(1/2) A B^(1/2)` with the products `B^(t/2) A^t B^(t/2)` of powers. For `1 ≤ t` the sorted
eigenvalues of `(B^(1/2) A B^(1/2))^t` are weakly log-majorized by those of `B^(t/2) A^t B^(t/2)`
(Araki), and the two matrices have the same determinant, so the products of all eigenvalues agree.
Taking traces of `s`-th powers gives the Araki–Lieb–Thirring inequality

`Tr (B^(1/2) A B^(1/2))^(s t) ≤ Tr (B^(t/2) A^t B^(t/2))^s` for `0 ≤ s` and `1 ≤ t`.

For `t ∈ [0, 1]` both statements are reversed. For natural exponents, cyclicity of the trace turns
the inequality into `Tr (A^k B^k)^m ≤ Tr (A^m B^m)^k` for `k ≤ m`, whose case `k = 1` is the
Lieb–Thirring inequality `Tr (A B)^m ≤ Tr A^m B^m`.

The product of the `k` largest singular values of a matrix is the operator norm of its `k`-th
compound, and compounds commute with products and with real powers of positive semidefinite
matrices. So the Cordes inequality `‖A^s B^s‖ ≤ ‖A B‖^s` for the compounds of `A` and `B` compares
all these products, and the eigenvalues of `B^(t/2) A^t B^(t/2)` are the squared singular values of
`A^(t/2) B^(t/2)`.

## Main results

* `Matrix.PosSemidef.prod_singularValues_rpow_mul_rpow_le`,
  `Matrix.PosSemidef.rpow_prod_singularValues_mul_le`: the Cordes inequality and its reverse for
  products of the largest singular values.
* `Matrix.PosSemidef.isWeaklyLogMajorizedBy_eigenvalues₀_rpow_mul_rpow_mul_rpow_of_one_le`,
  `Matrix.PosSemidef.isWeaklyLogMajorizedBy_eigenvalues₀_rpow_mul_rpow_mul_rpow_of_le_one`: Araki's
  log-majorization.
* `Matrix.PosSemidef.det_rpow_mul_rpow_mul_rpow`,
  `Matrix.PosSemidef.prod_eigenvalues₀_rpow_mul_rpow_mul_rpow`: the determinants, and hence the
  products of all eigenvalues, are equal.
* `Matrix.PosSemidef.le_re_trace_rpow_mul_rpow_mul_rpow_rpow_of_one_le`,
  `Matrix.PosSemidef.re_trace_rpow_mul_rpow_mul_rpow_rpow_le_of_le_one`: the
  Araki–Lieb–Thirring inequality and its reverse.
* `Matrix.PosSemidef.re_trace_pow_mul_pow_pow_le`, `Matrix.PosSemidef.re_trace_mul_pow_le`: the
  Lieb–Thirring inequalities for natural exponents.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997), Theorem IX.2.9,
  Exercise IX.2.11 (pp. 257–258) and Problem IX.8.1 (p. 279).
* H. Araki, *On an inequality of Lieb and Thirring*, Lett. Math. Phys. **19** (1990), 167–170.
* E. H. Lieb, W. E. Thirring, *Inequalities for the moments of the eigenvalues of the Schrödinger
  Hamiltonian and their relation to Sobolev inequalities*, in *Studies in Mathematical Physics*,
  Princeton University Press (1976), 269–303.
-/

public section

open Finset
open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜} {t : ℝ}

/-- `B^(t/2) A^t B^(t/2)` is the Gram matrix of the product of the `t`-th powers of `A^(1/2)` and
`B^(1/2)`. -/
private theorem PosSemidef.rpow_half_mul_rpow_mul_rpow_half (hA : A.PosSemidef)
    (hB : B.PosSemidef) (ht : 0 ≤ t) :
    B ^ (t / 2) * A ^ t * B ^ (t / 2) =
      ((A ^ (1 / 2 : ℝ)) ^ t * (B ^ (1 / 2 : ℝ)) ^ t)ᴴ *
        ((A ^ (1 / 2 : ℝ)) ^ t * (B ^ (1 / 2 : ℝ)) ^ t) := by
  have hsq : A ^ t = A ^ (t / 2) * A ^ (t / 2) := by
    rw [← CFC.rpow_add_of_nonneg A (by positivity) (by positivity), add_halves]
  rw [CFC.rpow_rpow_of_exponent_nonneg A _ _ (by positivity) ht hA.nonneg,
    CFC.rpow_rpow_of_exponent_nonneg B _ _ (by positivity) ht hB.nonneg, one_div_mul_eq_div,
    conjTranspose_mul, (posSemidef_rpow A _).isHermitian.eq, (posSemidef_rpow B _).isHermitian.eq,
    hsq]
  simp only [Matrix.mul_assoc]

/-- The product of the `k` largest eigenvalues of `B^(t/2) A^t B^(t/2)`, in terms of the singular
values of the product of the `t`-th powers of `A^(1/2)` and `B^(1/2)`. -/
private theorem PosSemidef.prod_eigenvalues₀_rpow_mul_rpow_mul_rpow_eq (hA : A.PosSemidef)
    (hB : B.PosSemidef) (ht : 0 ≤ t) (h : (B ^ (t / 2) * A ^ t * B ^ (t / 2)).IsHermitian) (k : ℕ) :
    ∏ i : Fin (Fintype.card n) with i.val < k, h.eigenvalues₀ i =
      (∏ i ∈ range (min k (Fintype.card n)), (toEuclideanLin
        ((A ^ (1 / 2 : ℝ)) ^ t * (B ^ (1 / 2 : ℝ)) ^ t)).singularValues i) ^ 2 := by
  rw [h.eigenvalues₀_congr (hA.rpow_half_mul_rpow_mul_rpow_half hB ht)
    (isHermitian_conjTranspose_mul_self _), ← prod_pow,
    ← TauCeti.prod_filter_val_lt_eq_prod_range]
  simp only [eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues]

/-- The product of the `k` largest eigenvalues of `(B^(1/2) A B^(1/2))^t`, in terms of the singular
values of `A^(1/2) B^(1/2)`. -/
private theorem PosSemidef.prod_eigenvalues₀_rpow_eq (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ht : 0 ≤ t) (h : ((B ^ (1 / 2 : ℝ) * A * B ^ (1 / 2 : ℝ)) ^ t).IsHermitian) (k : ℕ) :
    ∏ i : Fin (Fintype.card n) with i.val < k, h.eigenvalues₀ i =
      ((∏ i ∈ range (min k (Fintype.card n)), (toEuclideanLin
        (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ))).singularValues i) ^ t) ^ 2 := by
  have hX := hA.rpow_mul_mul_rpow B (1 / 2)
  have h1 := hA.prod_eigenvalues₀_rpow_mul_rpow_mul_rpow_eq hB zero_le_one
    (by simpa only [CFC.rpow_one A hA.nonneg] using hX.isHermitian) k
  simp only [CFC.rpow_one A hA.nonneg, CFC.rpow_one _ CFC.rpow_nonneg] at h1
  have hσ : 0 ≤ ∏ i ∈ range (min k (Fintype.card n)), (toEuclideanLin
      (A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ))).singularValues i :=
    prod_nonneg fun i _ ↦ LinearMap.singularValues_nonneg _ i
  simp only [hX.eigenvalues₀_rpow ht]
  rw [Real.finsetProd_rpow _ _ (fun i _ ↦ hX.eigenvalues₀_nonneg i), h1,
    ← Real.rpow_natCast_mul hσ, mul_comm, Real.rpow_mul_natCast hσ]

/-- For positive semidefinite `A` and `B`, the matrices `B^(t/2) A^t B^(t/2)` and
`(B^(1/2) A B^(1/2))^t` have the same determinant, for every real `t`. -/
theorem PosSemidef.det_rpow_mul_rpow_mul_rpow (hA : A.PosSemidef) (hB : B.PosSemidef) (t : ℝ) :
    (B ^ (t / 2) * A ^ t * B ^ (t / 2)).det =
      ((B ^ (1 / 2 : ℝ) * A * B ^ (1 / 2 : ℝ)) ^ t).det := by
  have ha : 0 ≤ RCLike.re A.det := (RCLike.nonneg_iff.1 hA.det_nonneg).1
  have hb : 0 ≤ RCLike.re B.det := (RCLike.nonneg_iff.1 hB.det_nonneg).1
  have hre (x y : ℝ) (z : 𝕜) :
      RCLike.re ((RCLike.ofReal x : 𝕜) * z * (RCLike.ofReal y : 𝕜)) = x * RCLike.re z * y := by
    simp
  rw [(hA.rpow_mul_mul_rpow B _).det_rpow]
  simp only [det_mul, hB.det_rpow, hA.det_rpow, hre]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) ha,
    ← Real.rpow_mul hb, one_div_mul_eq_div]
  simp only [RCLike.ofReal_mul]

/-- For positive semidefinite `A` and `B`, the products of all the eigenvalues of
`B^(t/2) A^t B^(t/2)` and of `(B^(1/2) A B^(1/2))^t` agree, for every real `t`. -/
theorem PosSemidef.prod_eigenvalues₀_rpow_mul_rpow_mul_rpow (hA : A.PosSemidef)
    (hB : B.PosSemidef) (h₁ : (B ^ (t / 2) * A ^ t * B ^ (t / 2)).IsHermitian)
    (h₂ : ((B ^ (1 / 2 : ℝ) * A * B ^ (1 / 2 : ℝ)) ^ t).IsHermitian) :
    ∏ i, h₁.eigenvalues₀ i = ∏ i, h₂.eigenvalues₀ i := by
  have h := hA.det_rpow_mul_rpow_mul_rpow hB t
  rw [h₁.det_eq_prod_eigenvalues₀, h₂.det_eq_prod_eigenvalues₀] at h
  exact_mod_cast h

/-- By cyclicity of the trace, `Tr (B^(1/2) A B^(1/2))^m = Tr (A B)^m`. -/
private theorem PosSemidef.trace_rpow_half_mul_mul_rpow_half_pow (hB : B.PosSemidef)
    (A : Matrix n n 𝕜) (m : ℕ) :
    ((B ^ (1 / 2 : ℝ) * A * B ^ (1 / 2 : ℝ)) ^ m).trace = ((A * B) ^ m).trace := by
  have h : B ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) = B := by
    rw [← CFC.rpow_add_of_nonneg B (by positivity) (by positivity), add_halves,
      CFC.rpow_one B hB.nonneg]
  rw [Matrix.mul_assoc, trace_mul_pow_comm, Matrix.mul_assoc, h]

end RCLike

variable {A B : Matrix n n ℂ} {s t : ℝ}

open scoped Matrix.Norms.L2Operator in
/-- The products of the `k` largest singular values of `A * B` and of all `A ^ s * B ^ s` are the
operator norms of `C * D` and of `C ^ s * D ^ s`, for the same positive semidefinite matrices `C`
and `D`, namely the `k`-th compounds of `A` and `B`. -/
private theorem PosSemidef.exists_prod_singularValues_mul_eq_l2_opNorm (hA : A.PosSemidef)
    (hB : B.PosSemidef) (k : ℕ) :
    ∃ C D : Matrix (Set.powersetCard n k) (Set.powersetCard n k) ℂ,
      C.PosSemidef ∧ D.PosSemidef ∧
      ∏ i ∈ range k, (toEuclideanLin (A * B)).singularValues i = ‖C * D‖ ∧
      ∀ s : ℝ, ∏ i ∈ range k, (toEuclideanLin (A ^ s * B ^ s)).singularValues i =
        ‖C ^ s * D ^ s‖ := by
  -- Compounds are indexed using a linear order on `n`. The statement does not mention it, so any
  -- order will do.
  let _ : LinearOrder n := LinearOrder.lift' _ (Fintype.equivFin n).injective
  -- The order brings its own decidable equality. Identify it with the given one, so that
  -- `l2_opNorm_compound` applies to the matrices in the statement.
  obtain rfl : ‹DecidableEq n› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  refine ⟨A.compound k, B.compound k, hA.compound k, hB.compound k, ?_, fun s ↦ ?_⟩
  · rw [← l2_opNorm_compound, compound_mul]
  · rw [← l2_opNorm_compound, compound_mul, hA.compound_rpow, hB.compound_rpow]

open scoped Matrix.Norms.L2Operator in
/-- **The Cordes inequality for products of singular values.** For `s ∈ [0, 1]`, the product of the
`k` largest singular values of `A ^ s * B ^ s` is at most the `s`-th power of the product of the `k`
largest singular values of `A * B`. For `k = 1` this is `‖A ^ s * B ^ s‖ ≤ ‖A * B‖ ^ s`. -/
theorem PosSemidef.prod_singularValues_rpow_mul_rpow_le (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ∏ i ∈ range k, (toEuclideanLin (A ^ s * B ^ s)).singularValues i ≤
      (∏ i ∈ range k, (toEuclideanLin (A * B)).singularValues i) ^ s := by
  obtain ⟨C, D, _, _, hCD, hCDs⟩ := hA.exists_prod_singularValues_mul_eq_l2_opNorm hB k
  rw [hCD, hCDs]
  exact CFC.norm_rpow_mul_rpow_le hs C D

open scoped Matrix.Norms.L2Operator in
/-- **The reversed Cordes inequality for products of singular values.** For `1 ≤ s`, the `s`-th
power of the product of the `k` largest singular values of `A * B` is at most the product of the `k`
largest singular values of `A ^ s * B ^ s`. -/
theorem PosSemidef.rpow_prod_singularValues_mul_le (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hs : 1 ≤ s) (k : ℕ) :
    (∏ i ∈ range k, (toEuclideanLin (A * B)).singularValues i) ^ s ≤
      ∏ i ∈ range k, (toEuclideanLin (A ^ s * B ^ s)).singularValues i := by
  obtain ⟨C, D, hC, hD, hCD, hCDs⟩ := hA.exists_prod_singularValues_mul_eq_l2_opNorm hB k
  rw [hCD, hCDs]
  exact CFC.norm_mul_rpow_le_norm_rpow_mul_rpow hs hC.nonneg hD.nonneg

/-- **Araki's log-majorization.** For positive semidefinite `A` and `B` and `1 ≤ t`, the sorted
eigenvalues of `(B^(1/2) A B^(1/2))^t` are weakly log-majorized by those of `B^(t/2) A^t B^(t/2)`.
The products of all the eigenvalues agree, by
`Matrix.PosSemidef.prod_eigenvalues₀_rpow_mul_rpow_mul_rpow`. -/
theorem PosSemidef.isWeaklyLogMajorizedBy_eigenvalues₀_rpow_mul_rpow_mul_rpow_of_one_le
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ht : 1 ≤ t)
    (h₁ : ((B ^ (1 / 2 : ℝ) * A * B ^ (1 / 2 : ℝ)) ^ t).IsHermitian)
    (h₂ : (B ^ (t / 2) * A ^ t * B ^ (t / 2)).IsHermitian) :
    TauCeti.IsWeaklyLogMajorizedBy h₁.eigenvalues₀ h₂.eigenvalues₀ where
  antitone_left := h₁.eigenvalues₀_antitone
  antitone_right := h₂.eigenvalues₀_antitone
  nonneg_left := (posSemidef_rpow _ _).eigenvalues₀_nonneg
  nonneg_right := ((posSemidef_rpow A t).rpow_mul_mul_rpow B _).eigenvalues₀_nonneg
  prod_le k := by
    have ht0 := zero_le_one.trans ht
    have h := (posSemidef_rpow A (1 / 2)).rpow_prod_singularValues_mul_le
      (posSemidef_rpow B (1 / 2)) ht (min k (Fintype.card n))
    rw [hA.prod_eigenvalues₀_rpow_eq hB ht0, hA.prod_eigenvalues₀_rpow_mul_rpow_mul_rpow_eq hB ht0]
    exact pow_le_pow_left₀ (Real.rpow_nonneg
      (prod_nonneg fun i _ ↦ LinearMap.singularValues_nonneg _ i) t) h 2

/-- **Araki's log-majorization, reversed range.** For positive semidefinite `A` and `B` and
`t ∈ [0, 1]`, the sorted eigenvalues of `B^(t/2) A^t B^(t/2)` are weakly log-majorized by those of
`(B^(1/2) A B^(1/2))^t`. -/
theorem PosSemidef.isWeaklyLogMajorizedBy_eigenvalues₀_rpow_mul_rpow_mul_rpow_of_le_one
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : (B ^ (t / 2) * A ^ t * B ^ (t / 2)).IsHermitian)
    (h₂ : ((B ^ (1 / 2 : ℝ) * A * B ^ (1 / 2 : ℝ)) ^ t).IsHermitian) :
    TauCeti.IsWeaklyLogMajorizedBy h₁.eigenvalues₀ h₂.eigenvalues₀ where
  antitone_left := h₁.eigenvalues₀_antitone
  antitone_right := h₂.eigenvalues₀_antitone
  nonneg_left := ((posSemidef_rpow A t).rpow_mul_mul_rpow B _).eigenvalues₀_nonneg
  nonneg_right := (posSemidef_rpow _ _).eigenvalues₀_nonneg
  prod_le k := by
    have h := (posSemidef_rpow A (1 / 2)).prod_singularValues_rpow_mul_rpow_le
      (posSemidef_rpow B (1 / 2)) ht (min k (Fintype.card n))
    rw [hA.prod_eigenvalues₀_rpow_eq hB ht.1,
      hA.prod_eigenvalues₀_rpow_mul_rpow_mul_rpow_eq hB ht.1]
    exact pow_le_pow_left₀ (prod_nonneg fun i _ ↦ LinearMap.singularValues_nonneg _ i) h 2

/-- **The Araki–Lieb–Thirring inequality.** For positive semidefinite `A` and `B`, `0 ≤ s` and
`1 ≤ t`, `Tr (B^(1/2) A B^(1/2))^(s t) ≤ Tr (B^(t/2) A^t B^(t/2))^s`, stated for the real parts of
the traces. -/
theorem PosSemidef.le_re_trace_rpow_mul_rpow_mul_rpow_rpow_of_one_le (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hs : 0 ≤ s) (ht : 1 ≤ t) :
    ((B ^ (1 / 2 : ℝ) * A * B ^ (1 / 2 : ℝ)) ^ (s * t)).trace.re ≤
      ((B ^ (t / 2) * A ^ t * B ^ (t / 2)) ^ s).trace.re := by
  rw [mul_comm s t, ← CFC.rpow_rpow_of_exponent_nonneg _ _ _ (zero_le_one.trans ht) hs
    (hA.rpow_mul_mul_rpow B _).nonneg]
  exact TauCeti.re_trace_rpow_le_of_isWeaklyLogMajorizedBy (posSemidef_rpow _ _)
    ((posSemidef_rpow A t).rpow_mul_mul_rpow B _)
    (hA.isWeaklyLogMajorizedBy_eigenvalues₀_rpow_mul_rpow_mul_rpow_of_one_le hB ht _ _) hs

/-- **The Araki–Lieb–Thirring inequality, reversed range.** For positive semidefinite `A` and `B`,
`0 ≤ s` and `t ∈ [0, 1]`, `Tr (B^(t/2) A^t B^(t/2))^s ≤ Tr (B^(1/2) A B^(1/2))^(s t)`, stated for
the real parts of the traces. -/
theorem PosSemidef.re_trace_rpow_mul_rpow_mul_rpow_rpow_le_of_le_one (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hs : 0 ≤ s) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((B ^ (t / 2) * A ^ t * B ^ (t / 2)) ^ s).trace.re ≤
      ((B ^ (1 / 2 : ℝ) * A * B ^ (1 / 2 : ℝ)) ^ (s * t)).trace.re := by
  rw [mul_comm s t, ← CFC.rpow_rpow_of_exponent_nonneg _ _ _ ht.1 hs
    (hA.rpow_mul_mul_rpow B _).nonneg]
  exact TauCeti.re_trace_rpow_le_of_isWeaklyLogMajorizedBy
    ((posSemidef_rpow A t).rpow_mul_mul_rpow B _) (posSemidef_rpow _ _)
    (hA.isWeaklyLogMajorizedBy_eigenvalues₀_rpow_mul_rpow_mul_rpow_of_le_one hB ht _ _) hs

/-- **The Lieb–Thirring inequality for powers.** For positive semidefinite `A` and `B` and natural
`k ≤ m`, `Tr (A^k B^k)^m ≤ Tr (A^m B^m)^k`, stated for the real parts of the traces. -/
theorem PosSemidef.re_trace_pow_mul_pow_pow_le (hA : A.PosSemidef) (hB : B.PosSemidef) {k m : ℕ}
    (hkm : k ≤ m) :
    ((A ^ k * B ^ k) ^ m).trace.re ≤ ((A ^ m * B ^ m) ^ k).trace.re := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h := (hA.pow k).le_re_trace_rpow_mul_rpow_mul_rpow_rpow_of_one_le (hB.pow k)
    (s := k) (t := m / k) hk'.le ((one_le_div hk').2 (Nat.cast_le.2 hkm))
  have hpow {C : Matrix n n ℂ} (hC : C.PosSemidef) : (C ^ k) ^ ((m : ℝ) / k) = C ^ m := by
    rw [← CFC.rpow_natCast C k hC.nonneg, CFC.rpow_rpow_of_exponent_nonneg C _ _ hk'.le
      (by positivity) hC.nonneg, mul_div_cancel₀ _ hk'.ne', CFC.rpow_natCast C m hC.nonneg]
  have hhalf : (B ^ k) ^ ((m : ℝ) / k / 2) = (B ^ m) ^ (1 / 2 : ℝ) := by
    rw [← hpow hB, CFC.rpow_rpow_of_exponent_nonneg _ _ _ (by positivity) (by positivity)
      (hB.pow k).nonneg, mul_one_div]
  rw [mul_div_cancel₀ _ hk'.ne', CFC.rpow_natCast _ _ ((hA.pow k).rpow_mul_mul_rpow _ _).nonneg,
    (hB.pow k).trace_rpow_half_mul_mul_rpow_half_pow, hpow hA, hhalf,
    CFC.rpow_natCast _ _ ((hA.pow m).rpow_mul_mul_rpow _ _).nonneg,
    (hB.pow m).trace_rpow_half_mul_mul_rpow_half_pow] at h
  exact h

/-- **The Lieb–Thirring inequality.** For positive semidefinite `A` and `B` and every natural `m`,
`Tr (A B)^m ≤ Tr A^m B^m`, stated for the real parts of the traces. -/
theorem PosSemidef.re_trace_mul_pow_le (hA : A.PosSemidef) (hB : B.PosSemidef) (m : ℕ) :
    ((A * B) ^ m).trace.re ≤ (A ^ m * B ^ m).trace.re := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · simpa using hA.re_trace_pow_mul_pow_pow_le hB (Nat.one_le_iff_ne_zero.2 hm.ne')

end Matrix
