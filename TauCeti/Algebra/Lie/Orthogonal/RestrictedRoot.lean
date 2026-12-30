/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.Split
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Restricted roots of `𝔰𝔬(p, q)`

On `𝔰𝔬(p, q) = LieAlgebra.Orthogonal.so' p q ℝ`, skew-adjoint for `J = diag(1_p, -1_q)`, with the
involution `θ X = -Xᵀ`, let `e : p → q` be injective and let `𝔞` be the maximal abelian subspace
of `𝔭` spanned by the matrices `H_i = E_(i, e i) + E_(e i, i)`
(`LieAlgebra.Orthogonal.splitCartanSubmodule e`). The `H_i` form a basis of `𝔞`
(`LieAlgebra.Orthogonal.splitCartanBasis e`); write `f_i` for the dual coordinates
`(LieAlgebra.Orthogonal.splitCartanBasis e).coord i`, so that `f_i(H_k) = δ_ik`.

This file computes the restricted roots of `𝔞` and their multiplicities in every rank:

* the restricted roots are the functionals `±f_i ± f_j` for `i ≠ j`, together with the `±f_i` if
  some index of `q` lies outside the range of `e` (that is, if `p < q`);
* `m_{±f_i ± f_j} = 1` for `i ≠ j`, and `m_{±f_i} = q - p`.

These are the roots of type `B_p` for `p < q` and of type `D_p` for `p = q`, and no restricted root
is twice another. The file states the set `Σ` and the multiplicities directly; it does not
identify `Σ` with a named root system. For `p = q = 1` there are no restricted roots: `𝔰𝔬(1, 1)`
is abelian. For `p = 1` and `q ≥ 2` there are no pairs `i ≠ j`, and the statement reduces to
`Σ = {±f}` with `m_f = q - 1`, which is `LieAlgebra.Orthogonal.restrictedRoots_rankOne` and
`LieAlgebra.Orthogonal.finrank_restrictedRootSpace_rankOne`.

## The computation

For `X ∈ 𝔰𝔬(p, q)` the matrix `X J` is skew-symmetric, and for a symmetric `H ∈ 𝔰𝔬(p, q)` one has
`[H, X] J = H (X J) + (X J) H`: the adjoint action of `𝔞` on `𝔰𝔬(p, q)` is its action on
skew-symmetric bilinear forms. The standard basis vectors `u_i` (`i : p`), `v_c` (`c : q`) combine
into joint eigenvectors of the `H_k`: `u_i + v_(e i)` with weight `f_i`, `u_i - v_(e i)` with weight
`-f_i`, and `v_c` with weight `0` for `c` outside the range of `e`. Let `P` be the symmetric
invertible matrix whose columns are these eigenvectors, up to sign: column `i : p` is
`u_i + v_(e i)`, column `e i` is `u_i - v_(e i)`, and column `c` is `-v_c` for `c` outside the range
of `e`. Then `Y = P (X J) P` is skew-symmetric, and `X ∈ 𝔤_μ` exactly when `Y_(a, b) = 0` for all
pairs of columns whose weights do not add up to `μ`. So the dimension of `𝔤_μ` is the number of
unordered pairs of distinct columns whose weights add up to `μ`, and the restricted roots are the
nonzero sums of the weights of two distinct columns.

## Main results

All of them assume that `e` is injective.

* `LieAlgebra.Orthogonal.mem_restrictedRoots_splitCartanSubmodule_iff`: the restricted roots are
  the `±f_i ± f_j`, `i ≠ j`, and, if `e` is not surjective, the `±f_i`.
* `LieAlgebra.Orthogonal.finrank_restrictedRootSpace_splitCartanBasis_coord_add_coord`,
  `LieAlgebra.Orthogonal.finrank_restrictedRootSpace_splitCartanBasis_coord_sub_coord`:
  `m_{f_i + f_j} = m_{f_i - f_j} = 1` for `i ≠ j`.
* `LieAlgebra.Orthogonal.finrank_restrictedRootSpace_splitCartanBasis_coord`: `m_{f_i} = q - p`.

The multiplicities of the remaining roots `-f_i - f_j` and `-f_i` follow from `m_{-μ} = m_μ`
(`LieEquiv.finrank_restrictedRootSpace_neg`, with `𝔞 ⊆ 𝔭` from
`LieAlgebra.Orthogonal.splitCartanSubmodule_le_cartanP`).

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4, and Appendix C.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter X, Table VI.
-/

public section

open LieAlgebra Matrix Module Submodule

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Orthogonal

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

variable (e : p → q)

/-! ### The joint eigenvectors of `𝔞` -/

/-- The matrix of `e`, with entry `1` at `(i, e i)`. -/
private abbrev splitIndexMatrix : Matrix p q ℝ :=
  (1 : Matrix q q ℝ).submatrix e id

/-- The symmetric matrix `P` whose column `i : p` is `u_i + v_(e i)` and whose column `c : q` is
`-v_c` plus the sum of the `u_i` with `e i = c`. For injective `e` its columns are joint
eigenvectors of the matrices `H_k`: `u_i + v_(e i)`, `u_i - v_(e i)`, and `-v_c` for `c` outside
the range of `e`. -/
private def splitEigenMatrix : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  fromBlocks 1 (splitIndexMatrix e) (splitIndexMatrix e)ᵀ (-1)

/-- The inverse of `splitEigenMatrix e`, for injective `e`. -/
private noncomputable def splitEigenInv : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  fromBlocks ((2 : ℝ)⁻¹ • 1) ((2 : ℝ)⁻¹ • splitIndexMatrix e) ((2 : ℝ)⁻¹ • (splitIndexMatrix e)ᵀ)
    ((2 : ℝ)⁻¹ • ((splitIndexMatrix e)ᵀ * splitIndexMatrix e) - 1)

/-- For injective `e`, the weight of the column `a` of `splitEigenMatrix e` under `H_k`: `1` for
`a = k`, `-1` for `a = e k`, and `0` otherwise. -/
private def splitWeight (k : p) : p ⊕ q → ℝ :=
  Sum.elim (fun i ↦ if k = i then 1 else 0) fun c ↦ if e k = c then -1 else 0

omit [Fintype p] [Fintype q] in
private theorem splitEigenMatrix_transpose : (splitEigenMatrix e)ᵀ = splitEigenMatrix e := by
  simp [splitEigenMatrix, fromBlocks_transpose]

omit [Fintype q] in
private theorem splitEigenInv_transpose : (splitEigenInv e)ᵀ = splitEigenInv e := by
  simp [splitEigenInv, fromBlocks_transpose, transpose_mul]

variable {e}

private theorem splitEigenInv_mul_splitEigenMatrix (he : Function.Injective e) :
    splitEigenInv e * splitEigenMatrix e = 1 := by
  have hE : splitIndexMatrix e * (splitIndexMatrix e)ᵀ = 1 := by
    rw [transpose_submatrix, transpose_one]
    exact submatrix_one_mul_submatrix_one ⟨e, he⟩
  rw [splitEigenInv, splitEigenMatrix, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · rw [Matrix.mul_one, Matrix.smul_mul, hE, ← add_smul]
    norm_num
  · simp
  · rw [Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hE, Matrix.mul_one,
      Matrix.one_mul]
    module
  · simp [Matrix.smul_mul]

/-- For injective `e`, the columns of `splitEigenMatrix e` are eigenvectors of `H_k`. -/
private theorem coe_splitCartanElement_mul_splitEigenMatrix (he : Function.Injective e) (k : p) :
    (splitCartanElement e k : Matrix (p ⊕ q) (p ⊕ q) ℝ) * splitEigenMatrix e =
      splitEigenMatrix e * diagonal (splitWeight e k) := by
  ext a b
  rw [coe_splitCartanElement_mul_apply, mul_diagonal]
  rcases a with i | c <;> rcases b with j | c' <;>
    simp [splitEigenMatrix, splitWeight, Matrix.one_apply] <;> grind

private theorem splitEigenMatrix_mul_coe_splitCartanElement (he : Function.Injective e) (k : p) :
    splitEigenMatrix e * (splitCartanElement e k : Matrix (p ⊕ q) (p ⊕ q) ℝ) =
      diagonal (splitWeight e k) * splitEigenMatrix e := by
  have h := congrArg transpose (coe_splitCartanElement_mul_splitEigenMatrix he k)
  rwa [transpose_mul, transpose_mul, splitEigenMatrix_transpose, diagonal_transpose,
    transpose_coe_splitCartanElement] at h

/-! ### The change of coordinates `X ↦ P (X J) P` -/

/-- The matrix `splitEigenMatrix e` as a unit, for injective `e`. -/
private noncomputable def splitEigenUnit (he : Function.Injective e) :
    (Matrix (p ⊕ q) (p ⊕ q) ℝ)ˣ :=
  ⟨splitEigenMatrix e, splitEigenInv e,
    mul_eq_one_comm.mp (splitEigenInv_mul_splitEigenMatrix he),
    splitEigenInv_mul_splitEigenMatrix he⟩

variable (p q) in
/-- The Gram matrix `J = diag(1_p, -1_q)` as a unit; it is its own inverse. -/
private def indefiniteDiagonalUnit : (Matrix (p ⊕ q) (p ⊕ q) ℝ)ˣ :=
  ⟨indefiniteDiagonal p q ℝ, indefiniteDiagonal p q ℝ, indefiniteDiagonal_mul_indefiniteDiagonal,
    indefiniteDiagonal_mul_indefiniteDiagonal⟩

/-- The change of coordinates `M ↦ P (M J) P`, where `P = splitEigenMatrix e`, for injective `e`.
It maps `𝔰𝔬(p, q)` onto the skew-symmetric matrices and diagonalizes the adjoint action of
`𝔞`. -/
private noncomputable def splitConj (he : Function.Injective e) :
    Matrix (p ⊕ q) (p ⊕ q) ℝ ≃ₗ[ℝ] Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  (Units.mulLeftLinearEquiv ℝ _ (splitEigenUnit he)).trans
    (Units.mulRightLinearEquiv ℝ (indefiniteDiagonalUnit p q * splitEigenUnit he))

private theorem splitConj_apply (he : Function.Injective e) (M : Matrix (p ⊕ q) (p ⊕ q) ℝ) :
    splitConj he M =
      splitEigenMatrix e * (M * indefiniteDiagonal p q ℝ) * splitEigenMatrix e := by
  simp [splitConj, splitEigenUnit, indefiniteDiagonalUnit, Matrix.mul_assoc]

private theorem splitConj_symm_apply (he : Function.Injective e)
    (Y : Matrix (p ⊕ q) (p ⊕ q) ℝ) :
    (splitConj he).symm Y = splitEigenInv e * Y * splitEigenInv e * indefiniteDiagonal p q ℝ := by
  simp [splitConj, splitEigenUnit, indefiniteDiagonalUnit, Matrix.mul_assoc]

private theorem splitConj_mem_so (he : Function.Injective e) {X : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hX : X ∈ so' p q ℝ) : splitConj he X ∈ so (p ⊕ q) ℝ := by
  have h := mul_mul_transpose_mem_so (splitEigenMatrix e)
    (mul_indefiniteDiagonal_mem_so_iff.mpr hX)
  rwa [splitEigenMatrix_transpose, ← splitConj_apply he] at h

private theorem splitConj_symm_mem_so' (he : Function.Injective e)
    {Y : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hY : Y ∈ so (p ⊕ q) ℝ) :
    (splitConj he).symm Y ∈ so' p q ℝ := by
  have h := mul_mul_transpose_mem_so (splitEigenInv e) hY
  rw [splitEigenInv_transpose] at h
  rwa [splitConj_symm_apply, ← mul_indefiniteDiagonal_mem_so_iff, Matrix.mul_assoc,
    indefiniteDiagonal_mul_indefiniteDiagonal, Matrix.mul_one]

/-- The change of coordinates diagonalizes `ad H_k`: it turns `[H_k, X]` into
`D Y + Y D` for the diagonal matrix `D` of the weights of `H_k`. -/
private theorem splitConj_lie (he : Function.Injective e) (k : p)
    (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) :
    splitConj he ((splitCartanElement e k : Matrix (p ⊕ q) (p ⊕ q) ℝ) * X -
        X * (splitCartanElement e k : Matrix (p ⊕ q) (p ⊕ q) ℝ)) =
      diagonal (splitWeight e k) * splitConj he X +
        splitConj he X * diagonal (splitWeight e k) := by
  have hHJ : (splitCartanElement e k : Matrix (p ⊕ q) (p ⊕ q) ℝ) * indefiniteDiagonal p q ℝ =
      -(indefiniteDiagonal p q ℝ * (splitCartanElement e k : Matrix (p ⊕ q) (p ⊕ q) ℝ)) := by
    have h := mem_so'.mp (splitCartanElement e k).property
    rwa [transpose_coe_splitCartanElement, Matrix.mul_neg] at h
  simp only [splitConj_apply]
  rw [← Matrix.mul_assoc (diagonal _), ← Matrix.mul_assoc (diagonal _),
    ← splitEigenMatrix_mul_coe_splitCartanElement he, Matrix.mul_assoc _ _ (diagonal _),
    ← coe_splitCartanElement_mul_splitEigenMatrix he, Matrix.sub_mul, Matrix.mul_assoc X,
    hHJ]
  simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, sub_neg_eq_add]

/-- The eigenvector equation `[H_k, X] = c X`, read on the entries of `Y = P (X J) P`. -/
private theorem lie_splitCartanElement_eq_smul_iff (he : Function.Injective e) (k : p)
    (X : so' p q ℝ) (c : ℝ) :
    ⁅splitCartanElement e k, X⁆ = c • X ↔
      ∀ a b, (splitWeight e k a + splitWeight e k b) * splitConj he X.val a b =
        c * splitConj he X.val a b := by
  rw [Subtype.ext_iff, LieSubalgebra.coe_bracket, Ring.lie_def, ← (splitConj he).injective.eq_iff,
    splitConj_lie he, SetLike.val_smul, map_smul, ← Matrix.ext_iff]
  simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  exact forall₂_congr fun a b ↦ by rw [add_mul, mul_comm (splitConj he X.val a b)]

variable (e) in
/-- The weights of the columns `a` and `b` of `splitEigenMatrix e` add up to `μ`. -/
private def IsSplitWeightPair (μ : Dual ℝ (splitCartanSubmodule e)) (a b : p ⊕ q) : Prop :=
  ∀ k, μ (splitCartanBasis e k) = splitWeight e k a + splitWeight e k b

/-- **The restricted root spaces of `𝔰𝔬(p, q)` in the coordinates `Y = P (X J) P`**: `X ∈ 𝔤_μ`
exactly when `Y` is supported on the pairs of columns whose weights add up to `μ`. -/
private theorem mem_restrictedRootSpace_splitCartanSubmodule_iff (he : Function.Injective e)
    {μ : Dual ℝ (splitCartanSubmodule e)} {X : so' p q ℝ} :
    X ∈ (splitCartanSubmodule e).restrictedRootSpace μ ↔
      ∀ a b, splitConj he X.val a b ≠ 0 → IsSplitWeightPair e μ a b := by
  rw [mem_restrictedRootSpace_iff_of_span_eq_top (splitCartanBasis e).span_eq]
  simp only [coe_splitCartanBasis_apply, lie_splitCartanElement_eq_smul_iff he, IsSplitWeightPair]
  refine ⟨fun h a b hab k ↦ (mul_right_cancel₀ hab (h k a b)).symm, fun h k a b ↦ ?_⟩
  by_cases hab : splitConj he X.val a b = 0
  · rw [hab, mul_zero, mul_zero]
  · rw [h a b hab k]

/-! ### Multiplicities -/

/-- The entries of `Y = P (X J) P` at the pairs in `T`, for `X ∈ 𝔤_μ`. -/
private noncomputable def splitConjEntries (he : Function.Injective e)
    (μ : Dual ℝ (splitCartanSubmodule e)) (T : Finset ((p ⊕ q) × (p ⊕ q))) :
    (splitCartanSubmodule e).restrictedRootSpace μ →ₗ[ℝ] (T → ℝ) :=
  LinearMap.pi fun t ↦ entryLinearMap ℝ ℝ t.val.1 t.val.2 ∘ₗ (splitConj he).toLinearMap ∘ₗ
    (so' p q ℝ).toSubmodule.subtype ∘ₗ ((splitCartanSubmodule e).restrictedRootSpace μ).subtype

private theorem splitConjEntries_apply (he : Function.Injective e)
    {μ : Dual ℝ (splitCartanSubmodule e)} {T : Finset ((p ⊕ q) × (p ⊕ q))}
    (X : (splitCartanSubmodule e).restrictedRootSpace μ) (t : T) :
    splitConjEntries he μ T X t = splitConj he (X : so' p q ℝ).val t.val.1 t.val.2 :=
  rfl

/-- If the pairs of columns whose weights add up to `μ` are the pairs in `T` and their transposes,
and `T` contains no pair together with its transpose, then `𝔤_μ` has dimension `|T|`. -/
private theorem finrank_restrictedRootSpace_eq_card (he : Function.Injective e)
    {μ : Dual ℝ (splitCartanSubmodule e)} (T : Finset ((p ⊕ q) × (p ⊕ q)))
    (hT : ∀ a b, IsSplitWeightPair e μ a b ↔ (a, b) ∈ T ∨ (b, a) ∈ T)
    (hT' : ∀ a b, (a, b) ∈ T → (b, a) ∉ T) :
    finrank ℝ ((splitCartanSubmodule e).restrictedRootSpace μ) = T.card := by
  have hinj : Function.Injective (splitConjEntries he μ T) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    have hso := splitConj_mem_so he (X : so' p q ℝ).property
    have hentry (a b : p ⊕ q) (hab : (a, b) ∈ T) : splitConj he (X : so' p q ℝ).val a b = 0 := by
      simpa only [splitConjEntries_apply, Pi.zero_apply] using congrFun hX ⟨(a, b), hab⟩
    -- the entries of `Y` vanish on `T` by assumption, on its transpose because `Y` is
    -- skew-symmetric, and elsewhere because `X ∈ 𝔤_μ`
    have hzero : splitConj he (X : so' p q ℝ).val = 0 := by
      ext a b
      rw [Matrix.zero_apply]
      by_cases hab : (a, b) ∈ T
      · exact hentry a b hab
      by_cases hba : (b, a) ∈ T
      · rw [apply_swap_of_mem_so hso b a, hentry b a hba, neg_zero]
      · by_contra h
        exact not_or.mpr ⟨hab, hba⟩ <| (hT a b).mp <|
          (mem_restrictedRootSpace_splitCartanSubmodule_iff he).mp X.property a b h
    exact Submodule.coe_eq_zero.mp
      (ZeroMemClass.coe_eq_zero.mp ((LinearEquiv.map_eq_zero_iff _).mp hzero))
  have hsurj : Function.Surjective (splitConjEntries he μ T) := by
    intro c
    let Y : Matrix (p ⊕ q) (p ⊕ q) ℝ := of fun a b ↦
      (if h : (a, b) ∈ T then c ⟨(a, b), h⟩ else 0) - if h : (b, a) ∈ T then c ⟨(b, a), h⟩ else 0
    have hY : Y ∈ so (p ⊕ q) ℝ := by
      rw [mem_so]
      ext a b
      simp [Y]
    refine ⟨⟨⟨(splitConj he).symm Y, splitConj_symm_mem_so' he hY⟩, ?_⟩, ?_⟩
    · rw [mem_restrictedRootSpace_splitCartanSubmodule_iff he]
      intro a b hab
      rw [LinearEquiv.apply_symm_apply] at hab
      refine (hT a b).mpr ?_
      by_contra hn
      rw [not_or] at hn
      exact hab (by simp [Y, hn.1, hn.2])
    · ext t
      rw [splitConjEntries_apply, LinearEquiv.apply_symm_apply]
      simp [Y, hT' _ _ t.property]
  rw [(LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

/-! ### The weights of the columns -/

section splitWeight

omit [Fintype p] [Fintype q]

private theorem splitWeight_inl (k i : p) :
    splitWeight e k (.inl i) = if k = i then 1 else 0 :=
  rfl

private theorem splitWeight_inr (k : p) (c : q) :
    splitWeight e k (.inr c) = if e k = c then -1 else 0 :=
  rfl

/-- Only the column `i : p` has positive weight under `H_i`. -/
private theorem splitWeight_self_nonpos {i : p} {a : p ⊕ q} (ha : a ≠ .inl i) :
    splitWeight e i a ≤ 0 := by
  rcases a with x | c
  · have hx : i ≠ x := fun h ↦ ha (by rw [h])
    simp [splitWeight_inl, hx]
  · rw [splitWeight_inr]
    split_ifs <;> norm_num

/-- If the weights of the columns `a` and `b` add up to `f_i + w` with `0 ≤ w i`, then one of them
is the column `i : p` and the other has weight `w`. -/
private theorem forall_splitWeight_add_eq_iff (i : p) (w : p → ℝ) (hw : 0 ≤ w i) (a b : p ⊕ q) :
    (∀ k, (if k = i then 1 else 0) + w k = splitWeight e k a + splitWeight e k b) ↔
      (a = .inl i ∧ ∀ k, splitWeight e k b = w k) ∨
        (b = .inl i ∧ ∀ k, splitWeight e k a = w k) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases ha : a = .inl i
    · refine .inl ⟨ha, fun k ↦ ?_⟩
      have := h k
      rw [ha, splitWeight_inl] at this
      linarith
    by_cases hb : b = .inl i
    · refine .inr ⟨hb, fun k ↦ ?_⟩
      have := h k
      rw [hb, splitWeight_inl] at this
      linarith
    · have := h i
      simp only [↓reduceIte] at this
      linarith [splitWeight_self_nonpos (e := e) ha, splitWeight_self_nonpos (e := e) hb]
  · rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩) k
    · rw [hb, splitWeight_inl]
    · rw [ha, splitWeight_inl, add_comm]

/-- The column `j : p` is the only one of weight `f_j`. -/
private theorem forall_splitWeight_eq_ite_iff (j : p) (b : p ⊕ q) :
    (∀ k, splitWeight e k b = if k = j then 1 else 0) ↔ b = .inl j := by
  refine ⟨fun h ↦ ?_, fun h k ↦ by rw [h, splitWeight_inl]⟩
  by_contra hb
  have := splitWeight_self_nonpos (e := e) hb
  simp only [h j, ↓reduceIte] at this
  linarith

/-- For injective `e`, the column `e j` is the only one of weight `-f_j`. -/
private theorem forall_splitWeight_eq_neg_ite_iff (he : Function.Injective e) (j : p)
    (b : p ⊕ q) :
    (∀ k, splitWeight e k b = -(if k = j then 1 else 0)) ↔ b = .inr (e j) := by
  refine ⟨fun h ↦ ?_, fun h k ↦ ?_⟩
  · rcases b with y | c
    · have := h y
      rw [splitWeight_inl] at this
      grind
    · have := h j
      rw [splitWeight_inr] at this
      grind
  · rw [h, splitWeight_inr]
    simp only [he.eq_iff]
    split_ifs <;> simp

/-- The columns of weight `0` are those of the indices of `q` outside the range of `e`. -/
private theorem forall_splitWeight_eq_zero_iff (b : p ⊕ q) :
    (∀ k, splitWeight e k b = 0) ↔ ∃ c, c ∉ Set.range e ∧ b = .inr c := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases b with y | c
    · have := h y
      simp [splitWeight_inl] at this
    · exact ⟨c, fun ⟨k, hk⟩ ↦ by simpa [splitWeight_inr, hk] using h k, rfl⟩
  · rintro ⟨c, hc, rfl⟩ k
    have hk : e k ≠ c := fun h ↦ hc ⟨k, h⟩
    simp [splitWeight_inr, hk]

/-- For injective `e`, every column of `splitEigenMatrix e` has weight `f_i`, `-f_i` or `0`. -/
private theorem splitWeight_cases (he : Function.Injective e) (a : p ⊕ q) :
    (∃ i, a = .inl i ∧ ∀ k, splitWeight e k a = if k = i then 1 else 0) ∨
      (∃ i, a = .inr (e i) ∧ ∀ k, splitWeight e k a = if k = i then -1 else 0) ∨
      ∃ c, c ∉ Set.range e ∧ a = .inr c ∧ ∀ k, splitWeight e k a = 0 := by
  rcases a with i | c
  · exact .inl ⟨i, rfl, fun k ↦ splitWeight_inl k i⟩
  by_cases hc : c ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hc
    exact .inr (.inl ⟨i, rfl, fun k ↦ by simp only [splitWeight_inr, he.eq_iff]⟩)
  · exact .inr (.inr ⟨c, hc, rfl, (forall_splitWeight_eq_zero_iff _).mpr ⟨c, hc, rfl⟩⟩)

end splitWeight

/-- The pairs of columns whose weights add up to `f_i + f_j`. -/
private theorem isSplitWeightPair_coord_add_coord_iff (i j : p) (a b : p ⊕ q) :
    IsSplitWeightPair e ((splitCartanBasis e).coord i + (splitCartanBasis e).coord j) a b ↔
      (a = .inl i ∧ b = .inl j) ∨ (b = .inl i ∧ a = .inl j) := by
  simp only [IsSplitWeightPair, LinearMap.add_apply, Basis.coord_apply, Basis.repr_self_apply]
  refine (forall_splitWeight_add_eq_iff (e := e) i (fun k ↦ if k = j then 1 else 0)
    (by positivity) a b).trans ?_
  simp only [forall_splitWeight_eq_ite_iff]

/-- The pairs of columns whose weights add up to `f_i - f_j`, for `i ≠ j` and injective `e`. -/
private theorem isSplitWeightPair_coord_sub_coord_iff (he : Function.Injective e) {i j : p}
    (hij : i ≠ j) (a b : p ⊕ q) :
    IsSplitWeightPair e ((splitCartanBasis e).coord i - (splitCartanBasis e).coord j) a b ↔
      (a = .inl i ∧ b = .inr (e j)) ∨ (b = .inl i ∧ a = .inr (e j)) := by
  simp only [IsSplitWeightPair, LinearMap.sub_apply, Basis.coord_apply, Basis.repr_self_apply]
  simp only [sub_eq_add_neg]
  refine (forall_splitWeight_add_eq_iff (e := e) i (fun k ↦ -(if k = j then 1 else 0))
    (by simp [hij]) a b).trans ?_
  simp only [forall_splitWeight_eq_neg_ite_iff he]

/-- The pairs of columns whose weights add up to `f_i`. -/
private theorem isSplitWeightPair_coord_iff (i : p) (a b : p ⊕ q) :
    IsSplitWeightPair e ((splitCartanBasis e).coord i) a b ↔
      (a = .inl i ∧ ∃ c, c ∉ Set.range e ∧ b = .inr c) ∨
        (b = .inl i ∧ ∃ c, c ∉ Set.range e ∧ a = .inr c) := by
  simp only [IsSplitWeightPair, Basis.coord_apply, Basis.repr_self_apply]
  refine Iff.trans ?_ ((forall_splitWeight_add_eq_iff (e := e) i 0 le_rfl a b).trans ?_)
  · simp only [Pi.zero_apply, add_zero]
  · simp only [Pi.zero_apply, forall_splitWeight_eq_zero_iff]

/-- If the weights of two distinct columns add up to `μ ≠ 0`, then `μ` is one of `±f_i ± f_j`,
`i ≠ j`, or one of `±f_i`, the latter only if `e` is not surjective. -/
private theorem IsSplitWeightPair.exists_eq (he : Function.Injective e)
    {μ : Dual ℝ (splitCartanSubmodule e)} {a b : p ⊕ q} (h : IsSplitWeightPair e μ a b)
    (hab : a ≠ b) (hμ : μ ≠ 0) :
    (∃ i j, i ≠ j ∧ (μ = (splitCartanBasis e).coord i + (splitCartanBasis e).coord j ∨
        μ = (splitCartanBasis e).coord i - (splitCartanBasis e).coord j ∨
        μ = -(splitCartanBasis e).coord i - (splitCartanBasis e).coord j)) ∨
      (Set.range e)ᶜ.Nonempty ∧
        ∃ i, μ = (splitCartanBasis e).coord i ∨ μ = -(splitCartanBasis e).coord i := by
  have hf (i k : p) : (splitCartanBasis e).coord i (splitCartanBasis e k) =
      if k = i then 1 else 0 := by
    rw [Basis.coord_apply, Basis.repr_self_apply]
  -- a functional with the values of `μ` on the `H_k` is `μ`
  have key (ν : Dual ℝ (splitCartanSubmodule e))
      (hν : ∀ k, ν (splitCartanBasis e k) = splitWeight e k a + splitWeight e k b) : μ = ν :=
    (splitCartanBasis e).ext fun k ↦ (h k).trans (hν k).symm
  obtain ⟨x, rfl, ha⟩ | ⟨x, rfl, ha⟩ | ⟨c, hc, rfl, ha⟩ := splitWeight_cases he a <;>
  obtain ⟨y, rfl, hb⟩ | ⟨y, rfl, hb⟩ | ⟨c', hc', rfl, hb⟩ := splitWeight_cases he b <;>
  simp only [ha, hb] at key
  · exact .inl ⟨x, y, by grind, .inl <| key _ fun k ↦ by grind [LinearMap.add_apply]⟩
  · have hxy : x ≠ y := fun hxy ↦ hμ <| key _ fun k ↦ by grind [LinearMap.zero_apply]
    exact .inl ⟨x, y, hxy, .inr <| .inl <| key _ fun k ↦ by grind [LinearMap.sub_apply]⟩
  · exact .inr ⟨⟨c', hc'⟩, x, .inl <| key _ fun k ↦ by grind⟩
  · have hxy : y ≠ x := fun hxy ↦ hμ <| key _ fun k ↦ by grind [LinearMap.zero_apply]
    exact .inl ⟨y, x, hxy, .inr <| .inl <| key _ fun k ↦ by grind [LinearMap.sub_apply]⟩
  · exact .inl ⟨x, y, by grind, .inr <| .inr <| key _ fun k ↦ by
      grind [LinearMap.sub_apply, LinearMap.neg_apply]⟩
  · exact .inr ⟨⟨c', hc'⟩, x, .inr <| key _ fun k ↦ by grind [LinearMap.neg_apply]⟩
  · exact .inr ⟨⟨c, hc⟩, y, .inl <| key _ fun k ↦ by grind⟩
  · exact .inr ⟨⟨c, hc⟩, y, .inr <| key _ fun k ↦ by grind [LinearMap.neg_apply]⟩
  · exact absurd (key 0 fun k ↦ by grind [LinearMap.zero_apply]) hμ

/-! ### The restricted roots and their multiplicities -/

/-- **`m_{f_i + f_j} = 1`** for `i ≠ j` and injective `e`: the restricted root space of
`f_i + f_j` in `𝔰𝔬(p, q)` is a line. -/
theorem finrank_restrictedRootSpace_splitCartanBasis_coord_add_coord
    (he : Function.Injective e) {i j : p} (hij : i ≠ j) :
    finrank ℝ ((splitCartanSubmodule e).restrictedRootSpace
      ((splitCartanBasis e).coord i + (splitCartanBasis e).coord j)) = 1 := by
  rw [finrank_restrictedRootSpace_eq_card he {(.inl i, .inl j)}
    (fun a b ↦ by simpa using isSplitWeightPair_coord_add_coord_iff i j a b)
    (fun a b ↦ by grind), Finset.card_singleton]

/-- **`m_{f_i - f_j} = 1`** for `i ≠ j` and injective `e`: the restricted root space of
`f_i - f_j` in `𝔰𝔬(p, q)` is a line. -/
theorem finrank_restrictedRootSpace_splitCartanBasis_coord_sub_coord
    (he : Function.Injective e) {i j : p} (hij : i ≠ j) :
    finrank ℝ ((splitCartanSubmodule e).restrictedRootSpace
      ((splitCartanBasis e).coord i - (splitCartanBasis e).coord j)) = 1 := by
  rw [finrank_restrictedRootSpace_eq_card he {(.inl i, .inr (e j))}
    (fun a b ↦ by simpa using isSplitWeightPair_coord_sub_coord_iff he hij a b)
    (fun a b ↦ by grind), Finset.card_singleton]

/-- **`m_{f_i} = q - p`** for injective `e`: the restricted root space of `f_i` in `𝔰𝔬(p, q)` has
dimension `q - p`, the number of indices of `q` outside the range of `e`. In particular it
vanishes for `p = q`. -/
theorem finrank_restrictedRootSpace_splitCartanBasis_coord (he : Function.Injective e) (i : p) :
    finrank ℝ ((splitCartanSubmodule e).restrictedRootSpace ((splitCartanBasis e).coord i)) =
      Fintype.card q - Fintype.card p := by
  -- the pairs `(i, c)` with `c` outside the range of `e`
  let T : Finset ((p ⊕ q) × (p ⊕ q)) := ((Finset.univ.image e)ᶜ).image fun c ↦ (.inl i, .inr c)
  have hT (a b : p ⊕ q) : IsSplitWeightPair e ((splitCartanBasis e).coord i) a b ↔
      (a, b) ∈ T ∨ (b, a) ∈ T := by
    rw [isSplitWeightPair_coord_iff i a b]
    simp only [T, Set.mem_range, not_exists, Finset.mem_image, Finset.mem_compl, Finset.mem_univ,
      true_and, Prod.mk.injEq]
    grind
  have hT' (a b : p ⊕ q) (hab : (a, b) ∈ T) : (b, a) ∉ T := by
    simp only [T, Finset.mem_image, Prod.mk.injEq] at hab ⊢
    grind
  rw [finrank_restrictedRootSpace_eq_card he T hT hT',
    Finset.card_image_of_injective _ fun c c' h ↦ by simpa using h, Finset.card_compl,
    Finset.card_image_of_injective _ he, Finset.card_univ]

/-- **The restricted roots of `𝔰𝔬(p, q)`.** For an injection `e : p → q` and the maximal abelian
subspace `𝔞` of `𝔭` with basis `H_i = E_(i, e i) + E_(e i, i)` and dual coordinates `f_i`, the
restricted roots are the functionals `±f_i ± f_j` with `i ≠ j`, together with the `±f_i` if `e` is
not surjective: the roots of type `D_p` for `p = q` and of type `B_p` for `p < q`. There are none
for `p = q = 1`. -/
theorem mem_restrictedRoots_splitCartanSubmodule_iff (he : Function.Injective e)
    {μ : Dual ℝ (splitCartanSubmodule e)} :
    μ ∈ (splitCartanSubmodule e).restrictedRoots ↔
      (∃ i j, i ≠ j ∧ (μ = (splitCartanBasis e).coord i + (splitCartanBasis e).coord j ∨
        μ = (splitCartanBasis e).coord i - (splitCartanBasis e).coord j ∨
        μ = -(splitCartanBasis e).coord i - (splitCartanBasis e).coord j)) ∨
      (Set.range e)ᶜ.Nonempty ∧
        ∃ i, μ = (splitCartanBasis e).coord i ∨ μ = -(splitCartanBasis e).coord i := by
  have hle := splitCartanSubmodule_le_cartanP e
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hμ, hbot⟩ := mem_restrictedRoots.mp h
    obtain ⟨X, hX, hX0⟩ := (Submodule.ne_bot_iff _).mp hbot
    -- a nonzero `X ∈ 𝔤_μ` has a nonzero entry of `Y = P (X J) P`, necessarily off the diagonal
    obtain ⟨a, b, hab⟩ : ∃ a b, splitConj he X.val a b ≠ 0 := by
      by_contra hn
      have h0 : splitConj he X.val = 0 := Matrix.ext fun a b ↦ by
        rw [Matrix.zero_apply]
        exact not_not.mp fun h ↦ hn ⟨a, b, h⟩
      exact hX0 (ZeroMemClass.coe_eq_zero.mp ((LinearEquiv.map_eq_zero_iff _).mp h0))
    have hne : a ≠ b := by
      rintro rfl
      exact hab (CharZero.eq_neg_self_iff.mp
        (apply_swap_of_mem_so (splitConj_mem_so he X.property) a a))
    exact ((mem_restrictedRootSpace_splitCartanSubmodule_iff he).mp hX a b hab).exists_eq he hne
      hμ
  · have key (ν : Dual ℝ (splitCartanSubmodule e)) (h0 : ν ≠ 0)
        (hfin : finrank ℝ ((splitCartanSubmodule e).restrictedRootSpace ν) ≠ 0) :
        ν ∈ (splitCartanSubmodule e).restrictedRoots :=
      mem_restrictedRoots.mpr ⟨h0, fun hbot ↦ hfin (by rw [hbot, finrank_bot])⟩
    have hadd (i j : p) (hij : i ≠ j) : (splitCartanBasis e).coord i +
        (splitCartanBasis e).coord j ∈ (splitCartanSubmodule e).restrictedRoots := by
      refine key _ (fun h ↦ ?_) ?_
      · simpa [Finsupp.single_apply, hij] using LinearMap.congr_fun h (splitCartanBasis e i)
      · rw [finrank_restrictedRootSpace_splitCartanBasis_coord_add_coord he hij]
        exact one_ne_zero
    have hone (i : p) (h : (Set.range e)ᶜ.Nonempty) :
        (splitCartanBasis e).coord i ∈ (splitCartanSubmodule e).restrictedRoots := by
      obtain ⟨c, hc⟩ := h
      refine key _ (fun h ↦ ?_) ?_
      · simpa using LinearMap.congr_fun h (splitCartanBasis e i)
      · rw [finrank_restrictedRootSpace_splitCartanBasis_coord he]
        exact Nat.sub_ne_zero_of_lt (Fintype.card_lt_of_injective_of_notMem e he hc)
    rintro (⟨i, j, hij, rfl | rfl | rfl⟩ | ⟨hc, i, rfl | rfl⟩)
    · exact hadd i j hij
    · refine key _ (fun h ↦ ?_) ?_
      · simpa [Finsupp.single_apply, hij] using LinearMap.congr_fun h (splitCartanBasis e i)
      · rw [finrank_restrictedRootSpace_splitCartanBasis_coord_sub_coord he hij]
        exact one_ne_zero
    · rw [← neg_add', LieEquiv.neg_mem_restrictedRoots_iff hle]
      exact hadd i j hij
    · exact hone i hc
    · rw [LieEquiv.neg_mem_restrictedRoots_iff hle]
      exact hone i hc

end LieAlgebra.Orthogonal
