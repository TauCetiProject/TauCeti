/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication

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
* `TauCeti.DualWeylModule.le_weight_of_mulMatrix_mulVec_ne_zero`: since each letter occurs at most
  `μ'.rowLen 0` times in any semistandard tableau of shape `μ'`, every pair `(T, T')` in the
  support of `mulMatrix R N h *ᵥ ζ` satisfies `w a ≤ BoundedSSYT.weight T a + μ'.rowLen 0`.

## Provenance

Adapted and generalized from `New.GL.schur_diagonal_mulVec_eq_smul_of_toPoly_eq`,
`New.GL.tableauWeight_add_eq_of_comulMatrix_mulVec_ne_zero`, and the weight lower bound in
`New.GL.exists_comulMatrix_mulVec_eq_vec` in `src/Lib/GLn/Branching/NormBound.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
revision `72fead1`, where these results were stated over `ℤ` for products of general linear
groups; here they are stated for `GL_N` in the standard bideterminant basis over any additively
torsion-free commutative ring.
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
  let x : Fin N → R := fun b ↦ if b = a then 2 else 1
  have hprod (v : Fin N → ℕ) : ∏ b : Fin N, x b ^ v b = (2 : R) ^ v a := by
    rw [Finset.prod_eq_single a (fun b _ hb ↦ by simp [x, hb]) (by simp)]; simp [x]
  have heq : ((2 : ℤ) ^ BoundedSSYT.weight T a - (2 : ℤ) ^ w a) • ζ T = 0 := by
    have h := congrFun (hζ x) T
    simp only [schurMatrix_diagonal, mulVec_diagonal, hprod, Pi.smul_apply, smul_eq_mul] at h
    rw [zsmul_eq_mul, Int.cast_sub, Int.cast_pow, Int.cast_pow, Int.cast_ofNat, sub_mul, h,
      sub_self]
  have hpow : (2 : ℤ) ^ BoundedSSYT.weight T a = (2 : ℤ) ^ w a :=
    sub_eq_zero.mp (by_contra fun hne ↦ hT ((IsAddTorsionFree.zsmul_eq_zero_iff_right hne).mp heq))
  exact pow_right_injective₀ (by norm_num : (0 : ℤ) < 2) (by norm_num) hpow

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
  let x : Fin N → R := fun b ↦ if b = a then 2 else 1
  have hprod (v : Fin N → ℕ) : ∏ b : Fin N, x b ^ v b = (2 : R) ^ v a := by
    rw [Finset.prod_eq_single a (fun b _ hb ↦ by simp [x, hb]) (by simp)]; simp [x]
  have hcomm : ((schurMatrix μ (diagonal x) ⊗ₖ schurMatrix μ' (diagonal x)) *ᵥ
      (mulMatrix R N h *ᵥ ζ)) (T, T') =
      (mulMatrix R N h *ᵥ (schurMatrix ν (diagonal x) *ᵥ ζ)) (T, T') := by
    rw [mulVec_mulVec, mulVec_mulVec,
      schurMatrix_kronecker_schurMatrix_mul_mulMatrix h (diagonal x)]
  have heq : ((2 : ℤ) ^ (BoundedSSYT.weight T a + BoundedSSYT.weight T' a) - (2 : ℤ) ^ w a) •
      (mulMatrix R N h *ᵥ ζ) (T, T') = 0 := by
    rw [hζ x, mulVec_smul, Pi.smul_apply, smul_eq_mul, schurMatrix_diagonal, schurMatrix_diagonal,
      diagonal_kronecker_diagonal, mulVec_diagonal] at hcomm
    simp only [hprod, ← pow_add] at hcomm
    rw [zsmul_eq_mul, Int.cast_sub, Int.cast_pow, Int.cast_pow, Int.cast_ofNat, sub_mul, hcomm,
      sub_self]
  have hpow : (2 : ℤ) ^ (BoundedSSYT.weight T a + BoundedSSYT.weight T' a) = (2 : ℤ) ^ w a :=
    sub_eq_zero.mp (by_contra fun hne ↦ hT ((IsAddTorsionFree.zsmul_eq_zero_iff_right hne).mp heq))
  exact pow_right_injective₀ (by norm_num : (0 : ℤ) < 2) (by norm_num) hpow

/-- Over an additively torsion-free commutative ring, if `ζ` is a weight vector of weight `w` for
`ν = μ + μ'` and `(mulMatrix R N h *ᵥ ζ) (T, T') ≠ 0`, then
`w a ≤ BoundedSSYT.weight T a + μ'.rowLen 0` for every letter `a`. -/
theorem le_weight_of_mulMatrix_mulVec_ne_zero [IsAddTorsionFree R]
    (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    {ζ : BoundedSSYT N ν → R} {w : Fin N → ℕ}
    (hζ : ∀ x : Fin N → R, schurMatrix ν (diagonal x) *ᵥ ζ = (∏ a : Fin N, x a ^ w a) • ζ)
    {T : BoundedSSYT N μ} {T' : BoundedSSYT N μ'}
    (hT : (mulMatrix R N h *ᵥ ζ) (T, T') ≠ 0) (a : Fin N) :
    w a ≤ BoundedSSYT.weight T a + μ'.rowLen 0 := by
  have hle : BoundedSSYT.weight T' a ≤ μ'.rowLen 0 := by
    rw [BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply,
      ← Finset.card_range (μ'.rowLen 0)]
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · rintro ⟨i, j⟩ hc
      rw [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hc
      rw [Finset.mem_coe, Finset.mem_range]
      exact (YoungDiagram.mem_iff_lt_rowLen.mp hc.left).trans_le
        (μ'.rowLen_anti 0 i (Nat.zero_le i))
    · rintro ⟨i₁, j₁⟩ hc₁ ⟨i₂, j₂⟩ hc₂ hcol
      dsimp only at hcol; subst hcol
      rw [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hc₁ hc₂
      refine Prod.ext (by_contra fun hne ↦ ?_) rfl
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hc := T'.val.col_strict hlt hc₂.left
        rw [hc₁.right, hc₂.right] at hc; exact lt_irrefl _ hc
      · have hc := T'.val.col_strict hgt hc₁.left
        rw [hc₁.right, hc₂.right] at hc; exact lt_irrefl _ hc
  rw [← weight_add_eq_of_mulMatrix_mulVec_ne_zero h hζ hT a]
  exact Nat.add_le_add_left hle _

end DualWeylModule

end TauCeti
