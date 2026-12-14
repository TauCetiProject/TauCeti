/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic

/-!
# The highest matrix coefficient of a dual Weyl module

For a permutation `p : Equiv.Perm (Fin N)` and a Young diagram `μ` with `μ.colLen 0 ≤ N`, let
`y_p := p.permMatrix R` be the permutation matrix with `(y_p)_{a, i} = 1` if `i = p a` and `0`
otherwise, and let `v := evalVector μ hμ y_p` be its evaluation vector in the Weyl module
`R ^ BoundedSSYT N μ`.

Over any commutative ring `R` and any square matrix `g : Matrix (Fin N) (Fin N) R`, the Weyl
kernel expansion expresses `v ⬝ᵥ (G *ᵥ (S_μ(g) *ᵥ v))` as the product over columns `j < μ.rowLen 0`
of the principal minors of `g` on `{a | j < μ.rowLen (p a)}`. Setting `g = 1` gives `⟨v, v⟩_G = 1`
over every commutative star ring `R`. Over a field `K`, for `g ∈ GL (Fin N) K` and integer twist
`e : ℤ`, this evaluates to `g.principalMinorProd (fun a ↦ e + μ.rowLen (p a))`, and taking
`Matrix.kroneckerPi` extends both identities to any finite family of places.

## Main results

* `TauCeti.DualWeylModule.evalVector_permMatrix_dotProduct_gramMatrix_mulVec_schurMatrix_eq_prod`:
  over any commutative ring `R` and any matrix `g`, the diagonal Gram matrix coefficient of
  `schurMatrix μ g` at `evalVector μ hμ (p.permMatrix R)` is the product of principal minors of `g`
  on `{a | j < μ.rowLen (p a)}`.
* `TauCeti.DualWeylModule.evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self`,
  `TauCeti.DualWeylModule.star_evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self`, and
  `TauCeti.DualWeylModule.star_evalVector_one_dotProduct_gramMatrix_mulVec_self`: the evaluation
  vector of a permutation matrix (in particular the identity matrix) has Gram norm `1`.
* `TauCeti.DualWeylModule.evalVector_permMatrix_dotProduct_gramMatrix_mulVec_schurMatrix`: over any
  field `K` and invertible `g`, the `schurMatrix` diagonal coefficient equals
  `g.principalMinorProd (fun a ↦ (μ.rowLen (p a) : ℤ))`.
* `TauCeti.DualWeylModule.evalVector_permMatrix_dotProduct_gramMatrix_mulVec_schurRep`: over any
  field `K`, for `g : GL (Fin N) K` and twist `e : ℤ`, the `schurRep` diagonal coefficient equals
  `g.principalMinorProd (fun a ↦ e + μ.rowLen (p a))`.
* `star_prod_evalVector_permMatrix_dotProduct_kroneckerPi_gramMatrix_mulVec_self` and
  `prod_evalVector_permMatrix_dotProduct_kroneckerPi_gramMatrix_mulVec_kroneckerPi_schurRep`
  (in `TauCeti.DualWeylModule`): multi-place versions via `Matrix.kroneckerPi`.

## References

* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5.
* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. **8** (1995), 1–182.

## Provenance

These statements follow `New.GL.weylNormSq_weylEval_permArray`
(`src/Lib/GLn/SchurModule/GramMatrix.lean`) and `New.gramForm_highestVector_self` /
`New.weylRep_coeff_eq_prod_weightMinors` (`src/Lib/GLn/SchurModule/SchurOrthogonality.lean`) of
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic PBC) at
revision `72fead1`, generalized here to arbitrary commutative star rings and arbitrary fields in
the semistandard-tableau basis.
-/

public section

open Matrix Finset

namespace TauCeti.DualWeylModule

section SinglePlace

variable {N : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N)

/-- **Highest coefficient over any commutative ring:** for any matrix `g : Matrix (Fin N) (Fin N) R`
and permutation `p`, the diagonal Gram matrix coefficient of `schurMatrix μ g` at
`evalVector μ hμ (p.permMatrix R)` is the product over `j < μ.rowLen 0` of the principal minors of
`g` on `{a | j < μ.rowLen (p a)}`. -/
theorem evalVector_permMatrix_dotProduct_gramMatrix_mulVec_schurMatrix_eq_prod
    {R : Type*} [CommRing R] (p : Equiv.Perm (Fin N)) (g : Matrix (Fin N) (Fin N) R) :
    evalVector μ hμ (p.permMatrix R) ⬝ᵥ
        (gramMatrix R N μ *ᵥ (schurMatrix μ g *ᵥ evalVector μ hμ (p.permMatrix R))) =
      ∏ j : Fin (μ.rowLen 0), g.principalMinor {a | (j : ℕ) < μ.rowLen (p a)} := by
  rw [schurMatrix_mulVec_evalVector, ← weylKernel_eq_dotProduct_gramMatrix_mulVec, weylKernel_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hmul : (g * p.permMatrix R)ᵀ * p.permMatrix R = gᵀ.submatrix p.symm p.symm := by
    rw [Matrix.transpose_mul, Matrix.transpose_permMatrix, Equiv.Perm.permMatrix,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext a b
    simp [Matrix.submatrix_apply]
  rw [hmul, Matrix.submatrix_submatrix, ← Matrix.principalMinor_transpose,
    Matrix.principalMinor_def]
  refine Matrix.det_submatrix_eq_of_range_eq
    (p.symm.injective.comp (Fin.castLE_injective _)) ?_ gᵀ
  ext a
  simp only [Set.mem_range, Function.comp_apply, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    rw [Equiv.apply_symm_apply]
    exact μ.mem_iff_lt_rowLen.mp (μ.mem_iff_lt_colLen.mpr k.isLt)
  · intro ha
    have hlt : (p a : ℕ) < μ.colLen j := μ.mem_iff_lt_colLen.mp (μ.mem_iff_lt_rowLen.mpr ha)
    exact ⟨⟨p a, hlt⟩, by simp⟩

/-- The bilinear Gram self-pairing of `evalVector μ hμ (p.permMatrix R)` is `1` over every
commutative ring `R`. -/
theorem evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self {R : Type*} [CommRing R]
    (p : Equiv.Perm (Fin N)) :
    evalVector μ hμ (p.permMatrix R) ⬝ᵥ
        (gramMatrix R N μ *ᵥ evalVector μ hμ (p.permMatrix R)) = 1 := by
  classical
  simpa only [schurMatrix_one, Matrix.one_mulVec, Matrix.principalMinor_one,
    Finset.prod_const_one] using
    evalVector_permMatrix_dotProduct_gramMatrix_mulVec_schurMatrix_eq_prod hμ p
      (1 : Matrix (Fin N) (Fin N) R)

/-- The Hermitian Gram self-pairing of `evalVector μ hμ (p.permMatrix R)` is `1` over every
commutative star ring `R`. -/
theorem star_evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self {R : Type*} [CommRing R]
    [StarRing R] (p : Equiv.Perm (Fin N)) :
    star (evalVector μ hμ (p.permMatrix R)) ⬝ᵥ
        (gramMatrix R N μ *ᵥ evalVector μ hμ (p.permMatrix R)) = 1 := by
  have hperm : (p.permMatrix R).map (starRingEnd R) = p.permMatrix R := by
    rw [Equiv.Perm.permMatrix, PEquiv.map_toMatrix]
  have hstar : star (evalVector μ hμ (p.permMatrix R)) = evalVector μ hμ (p.permMatrix R) := by
    funext T
    have h := congrFun (evalVector_map μ hμ (starRingEnd R) (p.permMatrix R)) T
    rw [hperm] at h
    simpa only [Pi.star_apply, Function.comp_apply, starRingEnd_apply] using h.symm
  rw [hstar, evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self]

/-- The Hermitian Gram self-pairing of the identity evaluation vector `evalVector μ hμ 1` is `1`
over every commutative star ring `R`. -/
theorem star_evalVector_one_dotProduct_gramMatrix_mulVec_self {R : Type*} [CommRing R]
    [StarRing R] :
    star (evalVector μ hμ (1 : Matrix (Fin N) (Fin N) R)) ⬝ᵥ
        (gramMatrix R N μ *ᵥ evalVector μ hμ (1 : Matrix (Fin N) (Fin N) R)) = 1 := by
  simpa only [Matrix.permMatrix_one] using
    star_evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self (R := R) hμ 1

/-- **Highest coefficient for `schurMatrix`:** over any field `K`, for an invertible matrix
`g : Matrix (Fin N) (Fin N) K` and permutation `p`, the diagonal Gram matrix coefficient of
`schurMatrix μ g` at `evalVector μ hμ (p.permMatrix K)` is the product of principal minors of `g`
of weight `a ↦ μ.rowLen (p a)`. -/
theorem evalVector_permMatrix_dotProduct_gramMatrix_mulVec_schurMatrix {K : Type*} [Field K]
    (p : Equiv.Perm (Fin N)) {g : Matrix (Fin N) (Fin N) K} (hg : g.det ≠ 0) :
    evalVector μ hμ (p.permMatrix K) ⬝ᵥ
        (gramMatrix K N μ *ᵥ (schurMatrix μ g *ᵥ evalVector μ hμ (p.permMatrix K))) =
      g.principalMinorProd (fun a ↦ (μ.rowLen (p a) : ℤ)) := by
  rw [evalVector_permMatrix_dotProduct_gramMatrix_mulVec_schurMatrix_eq_prod,
    Matrix.principalMinorProd_natCast_eq_prod_range hg (M := μ.rowLen 0)
      (fun a ↦ μ.rowLen_anti 0 (p a) (Nat.zero_le _))]
  exact Fin.prod_univ_eq_prod_range (fun j ↦ g.principalMinor {a | j < μ.rowLen (p a)}) _

/-- **Highest coefficient for `schurRep`:** over any field `K`, for `g : GL (Fin N) K`, integer
twist `e : ℤ`, and permutation `p`, the diagonal Gram matrix coefficient of `schurRep μ e g` at
`evalVector μ hμ (p.permMatrix K)` equals `g.principalMinorProd (fun a ↦ e + μ.rowLen (p a))`. -/
theorem evalVector_permMatrix_dotProduct_gramMatrix_mulVec_schurRep {K : Type*} [Field K]
    [DecidableEq (BoundedSSYT N μ)] (p : Equiv.Perm (Fin N)) (e : ℤ) (g : GL (Fin N) K) :
    evalVector μ hμ (p.permMatrix K) ⬝ᵥ
        (gramMatrix K N μ *ᵥ
          ((schurRep μ e g : Matrix _ _ K) *ᵥ evalVector μ hμ (p.permMatrix K))) =
      (g : Matrix (Fin N) (Fin N) K).principalMinorProd (fun a ↦ e + (μ.rowLen (p a) : ℤ)) := by
  have hg : (g : Matrix (Fin N) (Fin N) K).det ≠ 0 := by
    rw [← GeneralLinearGroup.val_det_apply]
    exact (GeneralLinearGroup.det g).ne_zero
  rw [coe_schurRep_apply, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    evalVector_permMatrix_dotProduct_gramMatrix_mulVec_schurMatrix hμ p hg,
    Matrix.principalMinorProd_const_add hg, Units.val_zpow_eq_zpow_val,
    GeneralLinearGroup.val_det_apply]

end SinglePlace

section MultiPlace

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}
  (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)

/-- **Multi-place norm-1 identity:** the pure tensor of permutation-matrix evaluation vectors has
Hermitian Gram norm `1` over every commutative star ring `R`. -/
theorem star_prod_evalVector_permMatrix_dotProduct_kroneckerPi_gramMatrix_mulVec_self
    {R : Type*} [CommRing R] [StarRing R] (p : ∀ τ, Equiv.Perm (Fin (N τ))) :
    star (fun j : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
          ∏ τ, evalVector (μ τ) (hμ τ) ((p τ).permMatrix R) (j τ)) ⬝ᵥ
        (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *ᵥ
          fun j ↦ ∏ τ, evalVector (μ τ) (hμ τ) ((p τ).permMatrix R) (j τ)) = 1 := by
  have hstar :
      star (fun j : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
          ∏ τ, evalVector (μ τ) (hμ τ) ((p τ).permMatrix R) (j τ)) =
        fun j ↦ ∏ τ, star (evalVector (μ τ) (hμ τ) ((p τ).permMatrix R) (j τ)) := by
    funext j
    simp [star_prod]
  rw [hstar, Matrix.prod_dotProduct_kroneckerPi_mulVec_prod
    (u := fun τ j ↦ star (evalVector (μ τ) (hμ τ) ((p τ).permMatrix R) j))]
  exact Finset.prod_eq_one fun τ _ ↦
    star_evalVector_permMatrix_dotProduct_gramMatrix_mulVec_self (hμ τ) (p τ)

/-- **Multi-place highest coefficient:** for any finite family of invertible matrices
`g τ : GL (Fin (N τ)) K`, integer twists `e τ : ℤ`, and permutations `p τ`, the diagonal Gram
matrix coefficient of `kroneckerPi (fun τ ↦ schurRep (μ τ) (e τ) (g τ))` at the pure tensor of
permutation-matrix evaluation vectors is
`∏ τ, (g τ).principalMinorProd (fun a ↦ e τ + (μ τ).rowLen (p τ a))`. -/
theorem prod_evalVector_permMatrix_dotProduct_kroneckerPi_gramMatrix_mulVec_kroneckerPi_schurRep
    {K : Type*} [Field K] [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (p : ∀ τ, Equiv.Perm (Fin (N τ))) (e : Φ → ℤ) (g : ∀ τ, GL (Fin (N τ)) K) :
    (fun j : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
          ∏ τ, evalVector (μ τ) (hμ τ) ((p τ).permMatrix K) (j τ)) ⬝ᵥ
        (kroneckerPi (fun τ ↦ gramMatrix K (N τ) (μ τ)) *ᵥ
          (kroneckerPi (fun τ ↦ (schurRep (μ τ) (e τ) (g τ) : Matrix _ _ K)) *ᵥ
            fun j ↦ ∏ τ, evalVector (μ τ) (hμ τ) ((p τ).permMatrix K) (j τ))) =
      ∏ τ, (g τ : Matrix (Fin (N τ)) (Fin (N τ)) K).principalMinorProd
        (fun a ↦ e τ + ((μ τ).rowLen (p τ a) : ℤ)) := by
  rw [Matrix.kroneckerPi_mulVec_prod, Matrix.prod_dotProduct_kroneckerPi_mulVec_prod]
  exact Finset.prod_congr rfl fun τ _ ↦
    evalVector_permMatrix_dotProduct_gramMatrix_mulVec_schurRep (hμ τ) (p τ) (e τ) (g τ)

end MultiPlace

end TauCeti.DualWeylModule
