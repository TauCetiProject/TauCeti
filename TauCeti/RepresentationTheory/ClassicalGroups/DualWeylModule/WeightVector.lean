/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication.Basic
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Combinatorics.Young.Kostka

/-!
# Weight vectors of dual Weyl modules

Let `μ` be a Young diagram and `R` a commutative ring. The Schur matrix of a diagonal matrix
`Matrix.diagonal x` acts diagonally on the standard coordinate space `BoundedSSYT N μ → R`,
multiplying the `T`-th coordinate by `∏ a, x a ^ BoundedSSYT.weight T a`
(`TauCeti.DualWeylModule.schurMatrix_diagonal`). A vector `ζ : BoundedSSYT N μ → R` is a
*weight vector* of weight `w : Fin N → ℕ` if
`schurMatrix μ (Matrix.diagonal x) *ᵥ ζ = (∏ a, x a ^ w a) • ζ` for every `x : Fin N → R`.

## Main results

* `TauCeti.DualWeylModule.schurMatrix_diagonal_mulVec_eq_smul_iff` (combining
  `TauCeti.DualWeylModule.schurMatrix_diagonal_mulVec_eq_smul_of_support` and
  `TauCeti.DualWeylModule.weight_eq_of_schurMatrix_diagonal_mulVec_eq_smul`): over an additively
  torsion-free commutative ring, a vector has diagonal weight `w` if and only if every tableau in
  its support has weight `w`.
* `TauCeti.DualWeylModule.schurMatrix_mulVec_eq_smul_iff_gramPoly`: over an additively
  torsion-free commutative ring, `ζ` is an eigenvector of `schurMatrix μ z` with eigenvalue `c` if
  and only if `gramPoly R N μ hμ ζ` is an eigenvector of `mvPolynomialMulLeft zᵀ` with
  eigenvalue `c`.
* `TauCeti.DualWeylModule.weight_add_eq_of_mulMatrix_mulVec_ne_zero`: if `ν` has row lengths
  `μ.rowLen + μ'.rowLen` and `ζ` has weight `w`, then every pair `(T, T')` in the support of
  `mulMatrix R N h *ᵥ ζ` satisfies `BoundedSSYT.weight T a + BoundedSSYT.weight T' a = w a`.
* `TauCeti.DualWeylModule.le_weight_add_rowLen_of_mulMatrix_mulVec_ne_zero`: since each letter
  occurs at most `μ'.rowLen 0` times in any semistandard tableau of shape `μ'`, every pair
  `(T, T')` in the support of `mulMatrix R N h *ᵥ ζ` satisfies
  `w a ≤ BoundedSSYT.weight T a + μ'.rowLen 0`.
* `TauCeti.DualWeylModule.exists_eq_smul_schurMatrix_permMatrix_mulVec_single`: over an additively
  torsion-free commutative ring, a vector supported on tableaux in which every letter `a` occurs at
  least `μ.rowLen (σ a)` times is a multiple of the Schur matrix of `σ.permMatrix` applied to the
  highest-weight basis vector.
* `TauCeti.DualWeylModule.exists_mulMatrix_mulVec_eq_schurMatrix_permMatrix_mulVec_single`: under
  a weight inequality, the multiplication matrix sends a weight vector to a pure tensor whose first
  factor is such a permuted highest-weight vector.

## Provenance

Adapted and generalized from `New.GL.schur_diagonal_mulVec_eq_smul_of_toPoly_eq`,
`New.GL.tableauWeight_add_eq_of_comulMatrix_mulVec_ne_zero`, and the weight lower bound in
`New.GL.exists_comulMatrix_mulVec_eq_vec` in `src/Lib/GLn/Branching/NormBound.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision `72fead1`,
where these results were stated over `ℤ` for products of general linear groups; here they are stated
for `GL_N` in the standard bideterminant basis over any additively torsion-free commutative ring.
The last two results are ported from `New.GL.eq_smul_weylEval_of_diagramWeight_le` and
`New.GL.exists_comulMatrix_mulVec_eq_vec` in `src/Lib/GLn/Branching/NormBound.lean` of
leanprover-community/riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis,
Apache 2.0) at commit `bc0e48a9c6`, which descends from `grh-lean`.
-/

public section

namespace TauCeti

open Matrix Finset

open scoped Kronecker

namespace DualWeylModule

variable {R : Type*} [CommRing R] {N n : ℕ} {μ μ' ν : YoungDiagram}

/-- If every tableau `T` in the support of `ζ` has weight `w`, then `ζ` is a weight vector of
weight `w` for the diagonal Schur action. -/
theorem schurMatrix_diagonal_mulVec_eq_smul_of_support {ζ : BoundedSSYT N μ → R} {w : Fin N → ℕ}
    (hζ : ∀ T : BoundedSSYT N μ, ζ T ≠ 0 → ∀ a : Fin N, BoundedSSYT.weight T a = w a)
    (x : Fin N → R) :
    schurMatrix μ (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ := by
  classical
  ext T
  rw [schurMatrix_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hT : ζ T = 0
  · simp [hT]
  · exact congrArg (· * ζ T) (Finset.prod_congr rfl fun a _ ↦ by rw [hζ T hT a])

/-- Over an additively torsion-free commutative ring, if `ζ` is a weight vector of weight `w` for
the diagonal Schur action, then every tableau `T` in the support of `ζ` has weight `w`. -/
theorem weight_eq_of_schurMatrix_diagonal_mulVec_eq_smul [IsAddTorsionFree R]
    {ζ : BoundedSSYT N μ → R} {w : Fin N → ℕ}
    (hζ : ∀ x : Fin N → R, schurMatrix μ (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ)
    {T : BoundedSSYT N μ} (hT : ζ T ≠ 0) (a : Fin N) :
    BoundedSSYT.weight T a = w a := by
  classical
  refine Finset.eq_of_prod_pow_mul_eq hT (fun x ↦ ?_) a
  simpa only [schurMatrix_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using
    congrFun (hζ x) T

/-- Over an additively torsion-free commutative ring, a vector `ζ : BoundedSSYT N μ → R` is a
weight vector of weight `w` for the diagonal Schur action if and only if every tableau in its
support has weight `w`. -/
theorem schurMatrix_diagonal_mulVec_eq_smul_iff [IsAddTorsionFree R]
    {ζ : BoundedSSYT N μ → R} {w : Fin N → ℕ} :
    (∀ x : Fin N → R, schurMatrix μ (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ) ↔
      ∀ T : BoundedSSYT N μ, ζ T ≠ 0 → ∀ a : Fin N, BoundedSSYT.weight T a = w a :=
  ⟨fun hζ _ hT a ↦ weight_eq_of_schurMatrix_diagonal_mulVec_eq_smul hζ hT a,
    schurMatrix_diagonal_mulVec_eq_smul_of_support⟩

/-- Over an additively torsion-free commutative ring, `ζ` is an eigenvector of `schurMatrix μ z`
with eigenvalue `c` if and only if `gramPoly R N μ hμ ζ` is an eigenvector of
`mvPolynomialMulLeft zᵀ` with eigenvalue `c`. -/
theorem schurMatrix_mulVec_eq_smul_iff_gramPoly [IsAddTorsionFree R] (hμ : μ.colLen 0 ≤ n)
    (z : Matrix (Fin N) (Fin N) R) (ζ : BoundedSSYT N μ → R) (c : R) :
    schurMatrix μ z *ᵥ ζ = c • ζ ↔
      mvPolynomialMulLeft zᵀ (gramPoly R N μ hμ ζ) = c • gramPoly R N μ hμ ζ :=
  ⟨fun h ↦ by rw [← gramPoly_schurMatrix_mulVec hμ z ζ, h, map_smul],
    fun h ↦ gramPoly_injective hμ (by rw [gramPoly_schurMatrix_mulVec hμ z ζ, h, map_smul])⟩

/-- Over an additively torsion-free commutative ring, if `ζ` is a weight vector of weight `w` for
`ν = μ + μ'` and `(mulMatrix R N h *ᵥ ζ) (T, T') ≠ 0`, then the weights of `T` and `T'` sum to
`w`. -/
theorem weight_add_eq_of_mulMatrix_mulVec_ne_zero [IsAddTorsionFree R]
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    {ζ : BoundedSSYT N ν → R} {w : Fin N → ℕ}
    (hζ : ∀ x : Fin N → R, schurMatrix ν (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ)
    {T : BoundedSSYT N μ} {T' : BoundedSSYT N μ'}
    (hT : (mulMatrix R N h *ᵥ ζ) (T, T') ≠ 0) (a : Fin N) :
    BoundedSSYT.weight T a + BoundedSSYT.weight T' a = w a := by
  classical
  refine Finset.eq_of_prod_pow_mul_eq
    (u := fun b ↦ BoundedSSYT.weight T b + BoundedSSYT.weight T' b) hT (fun x ↦ ?_) a
  have hcomm : ((schurMatrix μ (diagonal x) ⊗ₖ schurMatrix μ' (diagonal x)) *ᵥ
      (mulMatrix R N h *ᵥ ζ)) (T, T') =
      (mulMatrix R N h *ᵥ (schurMatrix ν (diagonal x) *ᵥ ζ)) (T, T') := by
    rw [mulVec_mulVec, mulVec_mulVec,
      schurMatrix_kronecker_schurMatrix_mul_mulMatrix h (diagonal x)]
  rw [hζ x] at hcomm
  simpa only [schurMatrix_diagonal, diagonal_kronecker_diagonal, mulVec_diagonal, mulVec_smul,
    Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib, ← pow_add] using hcomm

/-- Over an additively torsion-free commutative ring, if `ζ` is a weight vector of weight `w` for
`ν = μ + μ'` and `(mulMatrix R N h *ᵥ ζ) (T, T') ≠ 0`, then
`w a ≤ BoundedSSYT.weight T a + μ'.rowLen 0` for every letter `a`. -/
theorem le_weight_add_rowLen_of_mulMatrix_mulVec_ne_zero [IsAddTorsionFree R]
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    {ζ : BoundedSSYT N ν → R} {w : Fin N → ℕ}
    (hζ : ∀ x : Fin N → R, schurMatrix ν (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ)
    {T : BoundedSSYT N μ} {T' : BoundedSSYT N μ'}
    (hT : (mulMatrix R N h *ᵥ ζ) (T, T') ≠ 0) (a : Fin N) :
    w a ≤ BoundedSSYT.weight T a + μ'.rowLen 0 := by
  rw [← weight_add_eq_of_mulMatrix_mulVec_ne_zero h hζ hT a]
  exact Nat.add_le_add_left (BoundedSSYT.weight_le_rowLen_zero T' a) _

/-- A tableau whose weight is the row-length function of its shape is the highest-weight
tableau. -/
theorem _root_.TauCeti.BoundedSSYT.eq_highestWeight_of_weight_eq (hN : μ.colLen 0 ≤ N)
    {T : BoundedSSYT N μ} (hT : ∀ a, BoundedSSYT.weight T a = μ.rowLen a) :
    T = BoundedSSYT.highestWeight μ hN := by
  refine Subtype.ext ((SemistandardYoungTableau.eq_highestWeight_of_content_eq_rowLen ?_).trans
    (BoundedSSYT.val_highestWeight μ hN).symm)
  ext i
  by_cases hi : i < N
  · simpa using hT ⟨i, hi⟩
  · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hN.trans (not_lt.mp hi)),
      ← BoundedSSYT.mapDomain_weight, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨a, rfl⟩
    exact hi a.isLt

/-- The highest-weight tableau has weight equal to the row lengths of its shape. -/
theorem _root_.TauCeti.BoundedSSYT.weight_highestWeight (hN : μ.colLen 0 ≤ N) (a : Fin N) :
    BoundedSSYT.weight (BoundedSSYT.highestWeight μ hN) a = μ.rowLen a := by
  rw [BoundedSSYT.weight_apply, BoundedSSYT.val_highestWeight,
    SemistandardYoungTableau.content_highestWeight]

/-- The highest-weight basis vector is a weight vector of weight `μ.rowLen`. -/
theorem schurMatrix_diagonal_mulVec_single_highestWeight [DecidableEq (BoundedSSYT N μ)]
    (hN : μ.colLen 0 ≤ N) (x : Fin N → R) :
    schurMatrix μ (diagonal x) *ᵥ Pi.single (BoundedSSYT.highestWeight μ hN) 1 =
      (∏ a, x a ^ μ.rowLen a) • Pi.single (BoundedSSYT.highestWeight μ hN) 1 :=
  schurMatrix_diagonal_mulVec_eq_smul_of_support (fun T hT a ↦ by
    obtain rfl : T = BoundedSSYT.highestWeight μ hN := by
      by_contra hne
      exact hT (Pi.single_eq_of_ne hne _)
    exact BoundedSSYT.weight_highestWeight hN a) x

/-- Moving a weight vector of weight `w` by the Schur matrix of the permutation matrix of `σ`
gives a weight vector of weight `w ∘ σ`. -/
theorem schurMatrix_diagonal_mulVec_schurMatrix_permMatrix_mulVec
    {ζ : BoundedSSYT N μ → R} {w : Fin N → ℕ}
    (hζ : ∀ x : Fin N → R, schurMatrix μ (diagonal x) *ᵥ ζ = (∏ a, x a ^ w a) • ζ)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → R) :
    schurMatrix μ (diagonal x) *ᵥ (schurMatrix μ (σ.permMatrix R) *ᵥ ζ) =
      (∏ a, x a ^ w (σ a)) • (schurMatrix μ (σ.permMatrix R) *ᵥ ζ) := by
  have hcomm : diagonal x * σ.permMatrix R = σ.permMatrix R * diagonal (x ∘ σ.symm) := by
    ext i j
    rw [diagonal_mul, mul_diagonal]
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, Function.comp_apply]
    split_ifs with h
    · subst h
      simp
    · simp
  rw [mulVec_mulVec, ← schurMatrix_mul, hcomm, schurMatrix_mul,
    ← mulVec_mulVec, hζ, mulVec_smul]
  congr 1
  exact Fintype.prod_equiv σ.symm _ _ fun a ↦ by simp


/-- Over an additively torsion-free commutative ring, a vector supported on tableaux in which
every letter `a` occurs at least `μ.rowLen (σ a)` times is a multiple of the image of the
highest-weight basis vector under the Schur matrix of the permutation matrix of `σ`. -/
theorem exists_eq_smul_schurMatrix_permMatrix_mulVec_single [IsAddTorsionFree R]
    [DecidableEq (BoundedSSYT N μ)] (hN : μ.colLen 0 ≤ N) (σ : Equiv.Perm (Fin N))
    {v : BoundedSSYT N μ → R}
    (hv : ∀ T, v T ≠ 0 → ∀ a, μ.rowLen (σ a) ≤ BoundedSSYT.weight T a) :
    ∃ c : R, v = c • (schurMatrix μ (σ.permMatrix R) *ᵥ
      Pi.single (BoundedSSYT.highestWeight μ hN) 1) := by
  -- The weights add up to `μ.card` on both sides, so the inequalities are equalities.
  have hexact (T : BoundedSSYT N μ) (hT : v T ≠ 0) (a : Fin N) :
      BoundedSSYT.weight T a = μ.rowLen (σ a) := by
    have hsum : ∑ a, μ.rowLen (σ a) = ∑ a, BoundedSSYT.weight T a := by
      rw [BoundedSSYT.sum_weight, Equiv.sum_comp σ (fun a ↦ μ.rowLen a),
        YoungDiagram.card_eq_sum_range_rowLen μ hN, Fin.sum_univ_eq_sum_range]
    exact ((Finset.sum_eq_sum_iff_of_le fun a _ ↦ hv T hT a).mp hsum a (mem_univ a)).symm
  -- Moving `v` by the inverse permutation gives a vector of the highest weight.
  set v' := schurMatrix μ ((σ⁻¹).permMatrix R) *ᵥ v with hv'
  have hw : ∀ x : Fin N → R, schurMatrix μ (diagonal x) *ᵥ v' = (∏ a, x a ^ μ.rowLen a) • v' :=
    fun x ↦ by
      have h0 := schurMatrix_diagonal_mulVec_schurMatrix_permMatrix_mulVec
        (schurMatrix_diagonal_mulVec_eq_smul_of_support (w := fun a ↦ μ.rowLen (σ a)) hexact)
        σ⁻¹ x
      simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hv'] using h0
  have hsingle : v' = v' (BoundedSSYT.highestWeight μ hN) •
      Pi.single (BoundedSSYT.highestWeight μ hN) 1 := by
    ext T
    by_cases hT : T = BoundedSSYT.highestWeight μ hN
    · subst hT
      simp
    · have : v' T = 0 := by
        by_contra hne
        exact hT (BoundedSSYT.eq_highestWeight_of_weight_eq hN fun a ↦
          weight_eq_of_schurMatrix_diagonal_mulVec_eq_smul hw hne a)
      simp [this, hT]
  refine ⟨v' (BoundedSSYT.highestWeight μ hN), ?_⟩
  rw [← mulVec_smul, ← hsingle, hv', mulVec_mulVec, ← schurMatrix_mul,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one, schurMatrix_one, one_mulVec]


/-- If a weight vector `ζ` for `ν` has weight `w` with `μ.rowLen (σ a) + μ'.rowLen 0 ≤ w a`
whenever `μ.rowLen (σ a) ≠ 0`, the multiplication matrix sends `ζ` to a pure tensor whose `μ`-factor
is the image of the highest-weight basis vector under the Schur matrix of `σ.permMatrix`. -/
theorem exists_mulMatrix_mulVec_eq_schurMatrix_permMatrix_mulVec_single [IsAddTorsionFree R]
    [DecidableEq (BoundedSSYT N μ)] (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    (hN : μ.colLen 0 ≤ N) (σ : Equiv.Perm (Fin N)) {ζ : BoundedSSYT N ν → R} {w : Fin N → ℕ}
    (hζ : ∀ x : Fin N → R, schurMatrix ν (diagonal x) *ᵥ ζ = (∏ a, x a ^ w a) • ζ)
    (hw : ∀ a, μ.rowLen (σ a) ≠ 0 → μ.rowLen (σ a) + μ'.rowLen 0 ≤ w a) :
    ∃ b : BoundedSSYT N μ' → R, mulMatrix R N h *ᵥ ζ = fun p ↦
      (schurMatrix μ (σ.permMatrix R) *ᵥ Pi.single (BoundedSSYT.highestWeight μ hN) 1) p.1 *
        b p.2 := by
  have hcol (T' : BoundedSSYT N μ') := exists_eq_smul_schurMatrix_permMatrix_mulVec_single hN σ
    (v := fun T ↦ (mulMatrix R N h *ᵥ ζ) (T, T')) fun T hT a ↦ by
      by_cases ha : μ.rowLen (σ a) = 0
      · simp [ha]
      · have := le_weight_add_rowLen_of_mulMatrix_mulVec_ne_zero h hζ hT a
        have := hw a ha
        omega
  choose b hb using hcol
  exact ⟨b, funext fun p ↦ by simpa [mul_comm] using congrFun (hb p.2) p.1⟩

end DualWeylModule

end TauCeti
