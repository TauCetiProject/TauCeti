/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Split
public import TauCeti.Algebra.Lie.Orthogonal.Cartan
import TauCeti.Data.Matrix.Basis

/-!
# `𝔰𝔬(n, n)` and `𝔰𝔬(n, n + 1)` are split, `𝔰𝔬(p, p + k)` for `k ≥ 2` has `𝔪 ≠ 0`

On `𝔰𝔬(p, q) = LieAlgebra.Orthogonal.so' p q ℝ`, skew-adjoint for `diag(1_p, -1_q)`, with the
Cartan involution `θ X = -Xᵀ`, let `e : p → q` be injective and put
`H_i = E_(i, e i) + E_(e i, i)` for `i ∈ p` (`LieAlgebra.Orthogonal.splitCartanElement`). These
symmetric matrices commute (their `2 × 2` blocks are disjoint), so they span an abelian subspace
`𝔞` of `𝔭` (`LieAlgebra.Orthogonal.splitCartanSubmodule`).

If at most one index of `q` lies outside the range of `e` (for example `𝔰𝔬(n, n)` and
`𝔰𝔬(n, n + 1)`), an element of `𝔰𝔬(p, q)` commuting with every `H_i` is a combination of the `H_i`
(`LieAlgebra.Orthogonal.eq_sum_smul_splitCartanElement`): commuting with `H_i` forces it to
preserve the block `{i, e i}`, to be symmetric under exchanging `i` and `e i` there, and, being
skew-adjoint, to vanish on the diagonal. So the centralizer `𝔤_0` of `𝔞` is `𝔞`, `𝔞` is maximal
abelian in `𝔭`, `𝔪 = 0`, and `𝔞` is a Cartan subalgebra: **`𝔰𝔬(n, n)` and `𝔰𝔬(n, n + 1)` are
split** (`LieAlgebra.Orthogonal.isCartanSubalgebra_splitCartanSubalgebra_id` and
`LieAlgebra.Orthogonal.isCartanSubalgebra_splitCartanSubalgebra_castSucc`).

For every injective `e`, a symmetric element of `𝔰𝔬(p, q)` commuting with every `H_i` is still a
combination of the `H_i`, so `𝔞` is maximal abelian in `𝔭`
(`LieAlgebra.Orthogonal.isMaximalAbelianInP_splitCartanSubmodule`). With two indices
`a ≠ b` outside the range of `e`, the skew-symmetric `E_(a, b) - E_(b, a)`
(`LieAlgebra.Orthogonal.splitCompactElement`) commutes with every `H_i`, so `𝔪 ≠ 0` and `𝔞` is not
a Cartan subalgebra: `𝔞` is a Cartan subalgebra exactly when at most one index lies outside the
range of `e` (`LieAlgebra.Orthogonal.isCartanSubalgebra_splitCartanSubalgebra_iff`).

More precisely, `𝔪` is `𝔰𝔬` of the indices outside the range of `e`: for an embedding `f : s ↪ q`
with range the complement of the range of `e`, an element of `𝔪` is skew-symmetric, so it vanishes
on the upper right block, and commuting with `H_i` it vanishes on the rows `i` and `e i`; it is
therefore the image of a skew-symmetric matrix on the indices `f l` under the embedding
`LieAlgebra.Orthogonal.splitCompactHom p f : 𝔰𝔬(s) → 𝔰𝔬(p, q)`.

## Main results

* `LieAlgebra.Orthogonal.finrank_splitCartanSubmodule`: `𝔞` has dimension `p`.
* `LieAlgebra.Orthogonal.splitCartanBasis`: the `H_i` form a basis of `𝔞`, whose coordinates are
  the matrix entries at `(i, e i)` (`LieAlgebra.Orthogonal.splitCartanBasis_repr_apply`).
* `LieAlgebra.Orthogonal.splitCartanSubmodule_le_cartanP`: `𝔞 ⊆ 𝔭`.
* `LieAlgebra.Orthogonal.restrictedRootSpace_zero_splitCartanSubmodule`: `𝔤_0 = 𝔞`.
* `LieAlgebra.Orthogonal.isMaximalAbelianInP_splitCartanSubmodule`: `𝔞` is maximal abelian in `𝔭`
  for every injective `e`.
* `LieAlgebra.Orthogonal.restrictedRootSpace_zero_inf_fixedSubalgebra_splitCartanSubmodule`:
  `𝔪 = 0`.
* `restrictedRootSpace_zero_inf_fixedSubalgebra_splitCartanSubmodule_eq_bot_iff`:
  `𝔪 = 0` exactly when at most one index lies outside the range of `e`.
* `LieAlgebra.Orthogonal.isCartanSubalgebra_splitCartanSubalgebra_iff`: the same criterion for `𝔞`
  to be a Cartan subalgebra.
* `LieAlgebra.Orthogonal.range_splitCompactHom`: `𝔪 = 𝔰𝔬(s)` for `f : s ↪ q` with range the
  complement of the range of `e`, through the injective Lie algebra map
  `LieAlgebra.Orthogonal.splitCompactHom` (`LieAlgebra.Orthogonal.splitCompactHom_injective`).
* `LieAlgebra.Orthogonal.isCartanSubalgebra_splitCartanSubalgebra_id`,
  `LieAlgebra.Orthogonal.isCartanSubalgebra_splitCartanSubalgebra_castSucc`: `𝔰𝔬(n, n)` and
  `𝔰𝔬(n, n + 1)` are split.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §§5–6.
-/

public section

open LieAlgebra Matrix Module Submodule

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Orthogonal

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

variable (e : p → q)

/-- The element `H_i = E_(i, e i) + E_(e i, i)` of `𝔰𝔬(p, q)`. -/
def splitCartanElement (i : p) : so' p q ℝ :=
  ⟨single (.inl i) (.inr (e i)) 1 + single (.inr (e i)) (.inl i) 1, by
    rw [mem_so'_iff_forall]
    intro a b
    simp only [Matrix.add_apply, single_apply, indefiniteDiagonal, diagonal_apply_eq]
    rcases a with a | a <;> rcases b with b | b <;> simp <;> grind⟩

/-- The span `𝔞` of the `H_i = E_(i, e i) + E_(e i, i)`. -/
def splitCartanSubmodule : Submodule ℝ (so' p q ℝ) :=
  span ℝ (Set.range (splitCartanElement e))

/-- `𝔞` is the span of the `H_i`. -/
theorem splitCartanSubmodule_eq_span :
    splitCartanSubmodule e = span ℝ (Set.range (splitCartanElement e)) :=
  (rfl)

/-- The elements of `𝔞` are the combinations `∑ᵢ c_i H_i`. -/
theorem mem_splitCartanSubmodule_iff {x : so' p q ℝ} :
    x ∈ splitCartanSubmodule e ↔ ∃ c : p → ℝ, ∑ i, c i • splitCartanElement e i = x :=
  mem_span_range_iff_exists_fun ℝ

/-- Each `H_i` lies in `𝔞`. -/
theorem splitCartanElement_mem_splitCartanSubmodule (i : p) :
    splitCartanElement e i ∈ splitCartanSubmodule e :=
  subset_span ⟨i, rfl⟩

/-- The Lie subalgebra of `𝔰𝔬(p, q)` generated by the `H_i = E_(i, e i) + E_(e i, i)`; for
injective `e` its underlying submodule is `𝔞` (`splitCartanSubalgebra_toSubmodule`). -/
def splitCartanSubalgebra : LieSubalgebra ℝ (so' p q ℝ) :=
  LieSubalgebra.lieSpan ℝ _ (Set.range (splitCartanElement e))

/-- `splitCartanSubalgebra` is the Lie span of the `H_i`. -/
theorem splitCartanSubalgebra_eq_lieSpan :
    splitCartanSubalgebra e = LieSubalgebra.lieSpan ℝ _ (Set.range (splitCartanElement e)) :=
  (rfl)

/-- The underlying matrix of `H_i` is `E_(i, e i) + E_(e i, i)`. -/
@[simp]
theorem coe_splitCartanElement (i : p) :
    (splitCartanElement e i : Matrix (p ⊕ q) (p ⊕ q) ℝ) =
      single (.inl i) (.inr (e i)) 1 + single (.inr (e i)) (.inl i) 1 :=
  (rfl)

/-- The entries of `H_i = E_(i, e i) + E_(e i, i)`. -/
theorem coe_splitCartanElement_apply (i : p) (a b : p ⊕ q) :
    (splitCartanElement e i : Matrix (p ⊕ q) (p ⊕ q) ℝ) a b =
      (if a = .inl i ∧ b = .inr (e i) then 1 else 0) +
        if a = .inr (e i) ∧ b = .inl i then 1 else 0 := by
  simp only [coe_splitCartanElement, Matrix.add_apply, single_apply]
  congr 1 <;> grind

/-- The `(i, j)` entry of the upper right block of `∑ₖ c_k H_k` is `c_i` if `j = e i` and `0`
otherwise. -/
theorem coe_sum_smul_splitCartanElement_apply_inl_inr (c : p → ℝ) (i : p) (j : q) :
    ((∑ k, c k • splitCartanElement e k : so' p q ℝ) : Matrix (p ⊕ q) (p ⊕ q) ℝ)
      (.inl i) (.inr j) = if j = e i then c i else 0 := by
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
    Matrix.smul_apply, coe_splitCartanElement_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  simp

/-- The `H_i` are linearly independent. -/
theorem linearIndependent_splitCartanElement : LinearIndependent ℝ (splitCartanElement e) :=
  Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    simpa [hc] using (coe_sum_smul_splitCartanElement_apply_inl_inr e c i (e i)).symm

/-- `𝔞` has dimension `p`. -/
theorem finrank_splitCartanSubmodule : finrank ℝ (splitCartanSubmodule e) = Fintype.card p :=
  finrank_span_eq_card (linearIndependent_splitCartanElement e)

/-- The basis `H_i = E_(i, e i) + E_(e i, i)` of the subspace `𝔞` of `𝔰𝔬(p, q)`. -/
noncomputable def splitCartanBasis : Basis p ℝ (splitCartanSubmodule e) :=
  (Basis.span (linearIndependent_splitCartanElement e)).map
    (LinearEquiv.ofEq _ _ (splitCartanSubmodule_eq_span e).symm)

/-- The `i`-th vector of `splitCartanBasis e` is `H_i`. -/
@[simp]
theorem coe_splitCartanBasis_apply (i : p) :
    (splitCartanBasis e i : so' p q ℝ) = splitCartanElement e i := by
  simp [splitCartanBasis, Basis.span_apply]

/-- The coordinates of `x ∈ 𝔞` in the basis `H_i` are its matrix entries at `(i, e i)`. -/
@[simp]
theorem splitCartanBasis_repr_apply (x : splitCartanSubmodule e) (i : p) :
    (splitCartanBasis e).repr x i =
      ((x : so' p q ℝ) : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inl i) (.inr (e i)) := by
  have h := congrArg (fun y : splitCartanSubmodule e ↦ (y : so' p q ℝ))
    ((splitCartanBasis e).sum_repr x)
  simp only [Submodule.coe_sum, Submodule.coe_smul, coe_splitCartanBasis_apply] at h
  rw [← h, coe_sum_smul_splitCartanElement_apply_inl_inr]
  simp

/-- The `H_i` are symmetric matrices. -/
theorem transpose_coe_splitCartanElement (i : p) :
    (splitCartanElement e i : Matrix (p ⊕ q) (p ⊕ q) ℝ)ᵀ = splitCartanElement e i := by
  rw [coe_splitCartanElement, transpose_add, transpose_single, transpose_single, add_comm]

/-- `𝔞` lies in the `-1`-eigenspace `𝔭` of `θ X = -Xᵀ`: the `H_i` are symmetric. -/
theorem splitCartanSubmodule_le_cartanP :
    splitCartanSubmodule e ≤ ((so' p q ℝ).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_so').cartanP := by
  refine span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe, LieSubalgebra.mem_cartanP_restrictNegConjTranspose_iff,
    conjTranspose_eq_transpose_of_trivial, transpose_coe_splitCartanElement]

variable {e}

/-- The entries of `H_i X`. -/
theorem coe_splitCartanElement_mul_apply (i : p) (X : Matrix (p ⊕ q) (p ⊕ q) ℝ)
    (a b : p ⊕ q) :
    ((splitCartanElement e i : Matrix (p ⊕ q) (p ⊕ q) ℝ) * X) a b =
      (if a = .inl i then X (.inr (e i)) b else 0) + if a = .inr (e i) then X (.inl i) b else 0 :=
  by simp [add_mul, single_mul_apply]

/-- The entries of `X H_i`. -/
theorem mul_coe_splitCartanElement_apply (i : p) (X : Matrix (p ⊕ q) (p ⊕ q) ℝ)
    (a b : p ⊕ q) :
    (X * (splitCartanElement e i : Matrix (p ⊕ q) (p ⊕ q) ℝ)) a b =
      (if b = .inr (e i) then X a (.inl i) else 0) + if b = .inl i then X a (.inr (e i)) else 0 :=
  by simp [mul_add, mul_single_apply]

/-- The `H_i` commute. -/
theorem lie_splitCartanElement_splitCartanElement (he : Function.Injective e) (i j : p) :
    ⁅splitCartanElement e i, splitCartanElement e j⁆ = 0 := by
  refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero, Matrix.zero_apply,
    Matrix.sub_apply, mul_coe_splitCartanElement_apply, sub_eq_zero, coe_splitCartanElement_apply]
  rcases a with a | a <;> rcases b with b | b <;> simp [he.eq_iff] <;> grind

/-- The underlying submodule of `splitCartanSubalgebra` is `splitCartanSubmodule` when `e` is
injective. -/
theorem splitCartanSubalgebra_toSubmodule (he : Function.Injective e) :
    (splitCartanSubalgebra e).toSubmodule = splitCartanSubmodule e :=
  LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero <| by
    rintro - ⟨i, rfl⟩ - ⟨j, rfl⟩
    exact lie_splitCartanElement_splitCartanElement he i j

/-- `splitCartanSubalgebra` is abelian when `e` is injective. -/
theorem isLieAbelian_splitCartanSubalgebra (he : Function.Injective e) :
    IsLieAbelian (splitCartanSubalgebra e) :=
  LieSubalgebra.isLieAbelian_lieSpan_iff.mpr <| by
    rintro - ⟨i, rfl⟩ - ⟨j, rfl⟩
    exact lie_splitCartanElement_splitCartanElement he i j

/-- `𝔞` is abelian. -/
theorem lie_eq_zero_of_mem_splitCartanSubmodule (he : Function.Injective e) {x y : so' p q ℝ}
    (hx : x ∈ splitCartanSubmodule e) (hy : y ∈ splitCartanSubmodule e) : ⁅x, y⁆ = 0 := by
  have := isLieAbelian_splitCartanSubalgebra he
  rw [← splitCartanSubalgebra_toSubmodule he] at hx hy
  simpa using congrArg Subtype.val
    (trivial_lie_zero (splitCartanSubalgebra e) (splitCartanSubalgebra e) ⟨x, hx⟩ ⟨y, hy⟩)

/-- If `X` commutes with `H_i`, its entries in the rows `i` and `e i` vanish outside the columns
`i` and `e i`. -/
private theorem apply_eq_zero_of_lie_splitCartanElement_eq_zero {X : so' p q ℝ} {i : p}
    (hX : ⁅splitCartanElement e i, X⁆ = 0) {b : p ⊕ q} (hb1 : b ≠ .inl i)
    (hb2 : b ≠ .inr (e i)) :
    (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inr (e i)) b = 0 ∧
      (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inl i) b = 0 := by
  have hcomm (a : p ⊕ q) :
      ((splitCartanElement e i : Matrix (p ⊕ q) (p ⊕ q) ℝ) * X) a b =
        (X * (splitCartanElement e i : Matrix (p ⊕ q) (p ⊕ q) ℝ)) a b := by
    have := congrArg (fun Y : so' p q ℝ ↦ (Y : Matrix (p ⊕ q) (p ⊕ q) ℝ) a b) hX
    simpa only [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero, Matrix.zero_apply,
      Matrix.sub_apply, sub_eq_zero] using this
  have h1 := hcomm (.inl i)
  have h2 := hcomm (.inr (e i))
  rw [coe_splitCartanElement_mul_apply, mul_coe_splitCartanElement_apply] at h1 h2
  exact ⟨by simpa [hb1, hb2] using h1, by simpa [hb1, hb2] using h2⟩

/-- An element `X` of `𝔰𝔬(p, q)` commuting with every `H_i` and vanishing on the lower right block
is `∑ᵢ X_(i, e i) H_i`. -/
private theorem eq_sum_smul_splitCartanElement_of_apply_inr_inr {X : so' p q ℝ}
    (hX : ∀ i, ⁅splitCartanElement e i, X⁆ = 0)
    (hinr : ∀ j j', (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inr j) (.inr j') = 0) :
    X = ∑ i, (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inl i) (.inr (e i)) • splitCartanElement e i := by
  have hinl (i i' : p) : (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inl i) (.inl i') = 0 := by
    by_cases hii : i' = i
    · rw [hii]
      exact apply_self_of_mem_so' X.property (IsRegular.of_ne_zero two_ne_zero) _
    · exact (apply_eq_zero_of_lie_splitCartanElement_eq_zero (hX i) (by simpa using hii)
        Sum.inl_ne_inr).2
  have hinlr (i : p) (j : q) : (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inl i) (.inr j) =
      ((∑ k, (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inl k) (.inr (e k)) • splitCartanElement e k :
        so' p q ℝ) : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inl i) (.inr j) := by
    rw [coe_sum_smul_splitCartanElement_apply_inl_inr]
    split_ifs with hj
    · rw [hj]
    · exact (apply_eq_zero_of_lie_splitCartanElement_eq_zero (hX i) Sum.inr_ne_inl
        (by simpa using hj)).2
  refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
  rcases a with i | j <;> rcases b with i' | j'
  · simp [Matrix.sum_apply, hinl]
  · exact hinlr i j'
  · exact (apply_inr_inl_of_mem_so' X.property i' j).trans <| (hinlr i' j).trans
      (apply_inr_inl_of_mem_so' (SetLike.coe_mem _) i' j).symm
  · simp [Matrix.sum_apply, hinr]

/-- **The centralizer of the `H_i`.** If at most one index of `q` lies outside the range of `e`,
an element `X` of `𝔰𝔬(p, q)` commuting with every `H_i` is `∑ᵢ X_(i, e i) H_i`. -/
theorem eq_sum_smul_splitCartanElement
    (hc : (Set.range e)ᶜ.Subsingleton) {X : so' p q ℝ}
    (hX : ∀ i, ⁅splitCartanElement e i, X⁆ = 0) :
    X = ∑ i, (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inl i) (.inr (e i)) • splitCartanElement e i := by
  refine eq_sum_smul_splitCartanElement_of_apply_inr_inr hX fun j j' ↦ ?_
  have hM := X.property
  -- the entries of the lower right block in a row `e i` vanish outside the column `e i`
  have hrow (i : p) (b : q) (hb : b ≠ e i) :
      (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inr (e i)) (.inr b) = 0 :=
    (apply_eq_zero_of_lie_splitCartanElement_eq_zero (hX i) Sum.inr_ne_inl (by simpa using hb)).1
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    by_cases hj' : j' = e i
    · rw [hj']
      exact apply_self_of_mem_so' hM (IsRegular.of_ne_zero two_ne_zero) _
    · exact hrow i j' hj'
  by_cases hj' : j' ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj'
    rw [apply_inr_inr_of_mem_so' hM, neg_eq_zero]
    by_cases hji : j = e i
    · rw [hji]
      exact apply_self_of_mem_so' hM (IsRegular.of_ne_zero two_ne_zero) _
    · exact hrow i j hji
  rw [hc hj hj']
  exact apply_self_of_mem_so' hM (IsRegular.of_ne_zero two_ne_zero) _

/-- **The centralizer of the `H_i` in `𝔭`.** For every `e`, an element `X` of `𝔭 ⊆ 𝔰𝔬(p, q)`
commuting with every `H_i` is `∑ᵢ X_(i, e i) H_i`. -/
theorem eq_sum_smul_splitCartanElement_of_mem_cartanP {X : so' p q ℝ}
    (hXp : X ∈ ((so' p q ℝ).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_so').cartanP)
    (hX : ∀ i, ⁅splitCartanElement e i, X⁆ = 0) :
    X = ∑ i, (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inl i) (.inr (e i)) • splitCartanElement e i := by
  rw [LieSubalgebra.mem_cartanP_restrictNegConjTranspose_iff,
    conjTranspose_eq_transpose_of_trivial] at hXp
  -- the lower right block is both symmetric and skew-symmetric
  refine eq_sum_smul_splitCartanElement_of_apply_inr_inr hX fun j j' ↦ ?_
  have h1 := apply_inr_inr_of_mem_so' X.property j' j
  have h2 : (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inr j') (.inr j) =
      (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inr j) (.inr j') := by
    simpa using congrFun (congrFun hXp (.inr j)) (.inr j')
  linarith

/-- **The centralizer `𝔤_0` of `𝔞` is `𝔞`** when `e` is injective and at most one index of `q`
lies outside its range. -/
theorem restrictedRootSpace_zero_splitCartanSubmodule (he : Function.Injective e)
    (hc : (Set.range e)ᶜ.Subsingleton) :
    (splitCartanSubmodule e).restrictedRootSpace 0 = splitCartanSubmodule e := by
  refine le_antisymm (fun X hX ↦ ?_) (Submodule.le_restrictedRootSpace_zero
    fun _ hx _ hy ↦ lie_eq_zero_of_mem_splitCartanSubmodule he hx hy)
  rw [mem_restrictedRootSpace_zero] at hX
  rw [eq_sum_smul_splitCartanElement hc fun i ↦
    hX ⟨_, splitCartanElement_mem_splitCartanSubmodule e i⟩]
  exact (mem_splitCartanSubmodule_iff e).mpr ⟨_, rfl⟩

/-- **`𝔞` is a maximal abelian subspace of `𝔭`** for every injective `e`. -/
theorem isMaximalAbelianInP_splitCartanSubmodule (he : Function.Injective e) :
    ((so' p q ℝ).restrictNegConjTranspose fun _ ↦ conjTranspose_mem_so').IsMaximalAbelianInP
      (splitCartanSubmodule e) := by
  refine LieEquiv.isMaximalAbelianInP_iff_isMaximalAbelianIn.mpr <|
    .mk (splitCartanSubmodule_le_cartanP e)
      (fun _ hx _ hy ↦ lie_eq_zero_of_mem_splitCartanSubmodule he hx hy)
      fun 𝔟 h𝔟p h𝔟ab hle Y hY ↦ ?_
  rw [eq_sum_smul_splitCartanElement_of_mem_cartanP (h𝔟p hY) fun i ↦
    h𝔟ab _ (hle (splitCartanElement_mem_splitCartanSubmodule e i)) Y hY]
  exact (mem_splitCartanSubmodule_iff e).mpr ⟨_, rfl⟩

/-- **`𝔪 = 0`** when `e` is injective and at most one index of `q` lies outside its range. -/
theorem restrictedRootSpace_zero_inf_fixedSubalgebra_splitCartanSubmodule
    (he : Function.Injective e) (hc : (Set.range e)ᶜ.Subsingleton) :
    (splitCartanSubmodule e).restrictedRootSpace 0 ⊓
      ((so' p q ℝ).restrictNegConjTranspose
        fun _ ↦ conjTranspose_mem_so').toLieHom.fixedSubalgebra.toSubmodule = ⊥ :=
  ((isMaximalAbelianInP_splitCartanSubmodule he).restrictedRootSpace_zero_eq_iff
    two_ne_zero.isUnit (LieSubalgebra.restrictNegConjTranspose_involutive _ _)).mp
      (restrictedRootSpace_zero_splitCartanSubmodule he hc)

/-- The element `E_(a, b) - E_(b, a)` of the lower right block of `𝔰𝔬(p, q)`, for `a b : q`. -/
def splitCompactElement (a b : q) : so' p q ℝ :=
  ⟨single (.inr a) (.inr b) 1 - single (.inr b) (.inr a) 1, by
    rw [mem_so'_iff_forall]
    intro x y
    simp only [Matrix.sub_apply, single_apply, indefiniteDiagonal, diagonal_apply_eq]
    rcases x with x | x <;> rcases y with y | y <;> grind⟩

/-- The underlying matrix of `splitCompactElement a b` is `E_(a, b) - E_(b, a)`. -/
@[simp]
theorem coe_splitCompactElement (a b : q) :
    (splitCompactElement (p := p) a b : Matrix (p ⊕ q) (p ⊕ q) ℝ) =
      single (.inr a) (.inr b) 1 - single (.inr b) (.inr a) 1 :=
  (rfl)

/-- `E_(a, b) - E_(b, a)` is skew-symmetric, so it lies in `𝔨`. -/
theorem splitCompactElement_mem_fixedSubalgebra (a b : q) :
    splitCompactElement (p := p) a b ∈ ((so' p q ℝ).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_so').toLieHom.fixedSubalgebra := by
  rw [LieSubalgebra.mem_fixedSubalgebra_restrictNegConjTranspose_iff,
    conjTranspose_eq_transpose_of_trivial, coe_splitCompactElement, transpose_sub,
    transpose_single, transpose_single, neg_sub]

/-- `E_(a, b) - E_(b, a)` is nonzero for `a ≠ b`. -/
theorem splitCompactElement_ne_zero {a b : q} (hab : a ≠ b) :
    splitCompactElement (p := p) a b ≠ 0 := by
  intro h
  have := congrFun (congrFun (congrArg Subtype.val h) (.inr a)) (.inr b)
  simp [hab] at this

/-- `E_(a, b) - E_(b, a)` commutes with every `H_i` when `a` and `b` are outside the range of
`e`. -/
theorem lie_splitCartanElement_splitCompactElement {a b : q} (ha : a ∉ Set.range e)
    (hb : b ∉ Set.range e) (i : p) :
    ⁅splitCartanElement e i, splitCompactElement (p := p) a b⁆ = 0 := by
  have ha' : e i ≠ a := fun h ↦ ha ⟨i, h⟩
  have hb' : e i ≠ b := fun h ↦ hb ⟨i, h⟩
  refine Subtype.ext (Matrix.ext fun x y ↦ ?_)
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero, Matrix.zero_apply,
    Matrix.sub_apply, coe_splitCartanElement_mul_apply, mul_coe_splitCartanElement_apply,
    coe_splitCompactElement, single_apply, sub_eq_zero]
  rcases x with x | x <;> rcases y with y | y <;> simp <;> grind

/-- **`𝔪 ≠ 0` with two indices outside the range of `e`**: for distinct `a`, `b` outside the
range, `E_(a, b) - E_(b, a)` lies in `𝔪 = 𝔤_0 ∩ 𝔨`. -/
theorem splitCompactElement_mem_restrictedRootSpace_zero_inf_fixedSubalgebra {a b : q}
    (ha : a ∉ Set.range e) (hb : b ∉ Set.range e) :
    splitCompactElement (p := p) a b ∈ (splitCartanSubmodule e).restrictedRootSpace 0 ⊓
      ((so' p q ℝ).restrictNegConjTranspose
        fun _ ↦ conjTranspose_mem_so').toLieHom.fixedSubalgebra.toSubmodule := by
  refine ⟨mem_restrictedRootSpace_zero.mpr fun ⟨H, hH⟩ ↦ ?_,
    splitCompactElement_mem_fixedSubalgebra a b⟩
  obtain ⟨c, rfl⟩ := (mem_splitCartanSubmodule_iff e).mp hH
  simp [sum_lie, lie_splitCartanElement_splitCompactElement ha hb]

/-- **`𝔰𝔬(p, q)` with `𝔞` the span of the `H_i`, for injective `e`, has `𝔪 = 0` exactly when at
most one index of `q` lies outside the range of `e`.** -/
theorem restrictedRootSpace_zero_inf_fixedSubalgebra_splitCartanSubmodule_eq_bot_iff
    (he : Function.Injective e) :
    (splitCartanSubmodule e).restrictedRootSpace 0 ⊓
      ((so' p q ℝ).restrictNegConjTranspose
        fun _ ↦ conjTranspose_mem_so').toLieHom.fixedSubalgebra.toSubmodule = ⊥ ↔
      (Set.range e)ᶜ.Subsingleton := by
  refine ⟨fun h a ha b hb ↦ by_contra fun hab ↦ splitCompactElement_ne_zero (p := p) hab ?_,
    restrictedRootSpace_zero_inf_fixedSubalgebra_splitCartanSubmodule he⟩
  have := splitCompactElement_mem_restrictedRootSpace_zero_inf_fixedSubalgebra (p := p) ha hb
  rw [h] at this
  simpa using this

/-- **`𝔞` is a Cartan subalgebra of `𝔰𝔬(p, q)` exactly when at most one index of `q` lies outside
the range of the injective `e`**, for `p + q ≥ 3`. In particular, for `p ≤ q`, the span of the
`H_i` is a Cartan subalgebra exactly when `q ≤ p + 1`: `𝔰𝔬(n, n)` and `𝔰𝔬(n, n + 1)` are split,
while for `q ≥ p + 2` the block `𝔰𝔬(q - p)` lies in `𝔪`. -/
theorem isCartanSubalgebra_splitCartanSubalgebra_iff
    (hpq : 3 ≤ Fintype.card p + Fintype.card q) (he : Function.Injective e) :
    (splitCartanSubalgebra e).IsCartanSubalgebra ↔ (Set.range e)ᶜ.Subsingleton := by
  rw [LieEquiv.IsMaximalAbelianInP.isCartanSubalgebra_iff
      (isCartanInvolution_restrictNegConjTranspose_so' hpq)
      (by rw [splitCartanSubalgebra_toSubmodule he]
          exact isMaximalAbelianInP_splitCartanSubmodule he),
    splitCartanSubalgebra_toSubmodule he,
    restrictedRootSpace_zero_inf_fixedSubalgebra_splitCartanSubmodule_eq_bot_iff he]

/-- **`𝔰𝔬(n, n)` is split** for `n ≥ 2`. -/
theorem isCartanSubalgebra_splitCartanSubalgebra_id (hp : 2 ≤ Fintype.card p) :
    (splitCartanSubalgebra (id : p → p)).IsCartanSubalgebra :=
  (isCartanSubalgebra_splitCartanSubalgebra_iff (by omega) Function.injective_id).mpr <| by
    simp

/-- **`𝔰𝔬(n, n + 1)` is split** for `n ≥ 1`. -/
theorem isCartanSubalgebra_splitCartanSubalgebra_castSucc {n : ℕ} (hn : 1 ≤ n) :
    (splitCartanSubalgebra (Fin.castSucc : Fin n → Fin (n + 1))).IsCartanSubalgebra :=
  (isCartanSubalgebra_splitCartanSubalgebra_iff (by simp only [Fintype.card_fin]; omega)
    (Fin.castSucc_injective n)).mpr
    fun j hj j' hj' ↦ by
      rw [Set.mem_compl_iff, Fin.range_castSucc] at hj hj'
      simp only [Set.mem_ofPred_eq, not_lt] at hj hj'
      exact Fin.ext (by have := j.isLt; have := j'.isLt; omega)

/-! ### `𝔪` is `𝔰𝔬` of the indices outside the range of `e` -/

section Compact

variable {s : Type*} [Fintype s] [DecidableEq s]

variable (p) in
/-- The `(p ⊕ q)`-indexed matrix with the entries of `M` on the indices `f i` of `q` and zeros
elsewhere; it lies in `𝔰𝔬(p, q)` when `M` is skew-symmetric (`splitCompactMatrix_mem_so'`). -/
noncomputable def splitCompactMatrix (f : s ↪ q) (M : Matrix s s ℝ) : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  fromBlocks 0 0 0
    (Matrix.of fun j j' ↦ Function.extend f (fun i ↦ Function.extend f (M i) 0 j') 0 j)

omit [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Fintype s] [DecidableEq s] in
/-- On the indices `f i`, the entries are those of `M`. -/
@[simp]
theorem splitCompactMatrix_inr_inr (f : s ↪ q) (M : Matrix s s ℝ) (i j : s) :
    splitCompactMatrix p f M (.inr (f i)) (.inr (f j)) = M i j := by
  simp [splitCompactMatrix, f.injective.extend_apply]

omit [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Fintype s] [DecidableEq s] in
/-- The rows of the indices other than the `f i` vanish. -/
theorem splitCompactMatrix_apply_of_forall_ne_left {f : s ↪ q} (M : Matrix s s ℝ)
    {a : p ⊕ q} (ha : ∀ i, a ≠ .inr (f i)) (b : p ⊕ q) : splitCompactMatrix p f M a b = 0 := by
  rcases a with _ | j
  · rcases b with _ | _ <;> simp [splitCompactMatrix]
  have hj : j ∉ Set.range f := fun ⟨i, hi⟩ ↦ ha i (by rw [hi])
  rcases b with _ | _
  · simp [splitCompactMatrix]
  · simp [splitCompactMatrix, Function.extend_apply' _ _ _ hj]

omit [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Fintype s] [DecidableEq s] in
/-- The columns of the indices other than the `f i` vanish. -/
theorem splitCompactMatrix_apply_of_forall_ne_right {f : s ↪ q} (M : Matrix s s ℝ)
    (a : p ⊕ q) {b : p ⊕ q} (hb : ∀ i, b ≠ .inr (f i)) : splitCompactMatrix p f M a b = 0 := by
  rcases b with _ | j
  · rcases a with _ | _ <;> simp [splitCompactMatrix]
  have hj : j ∉ Set.range f := fun ⟨i, hi⟩ ↦ hb i (by rw [hi])
  rcases a with _ | j'
  · simp [splitCompactMatrix]
  by_cases hj' : j' ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hj'
    simp [splitCompactMatrix, Function.extend_apply' _ _ _ hj, f.injective.extend_apply]
  · simp [splitCompactMatrix, Function.extend_apply' _ _ _ hj']

omit [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Fintype s] [DecidableEq s] in
/-- Two matrices vanishing outside the indices `f i` agree if they agree on them. -/
private theorem ext_of_forall_ne {f : s ↪ q} {A B : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hA : ∀ a b, ((∀ i, a ≠ .inr (f i)) ∨ ∀ i, b ≠ .inr (f i)) → A a b = 0)
    (hB : ∀ a b, ((∀ i, a ≠ .inr (f i)) ∨ ∀ i, b ≠ .inr (f i)) → B a b = 0)
    (h : ∀ i j, A (.inr (f i)) (.inr (f j)) = B (.inr (f i)) (.inr (f j))) : A = B := by
  refine Matrix.ext fun a b ↦ ?_
  by_cases ha : ∃ i, a = .inr (f i)
  · by_cases hb : ∃ j, b = .inr (f j)
    · obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      exact h i j
    · simp only [not_exists] at hb
      rw [hA a b (.inr hb), hB a b (.inr hb)]
  · simp only [not_exists] at ha
    rw [hA a b (.inl ha), hB a b (.inl ha)]

omit [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Fintype s] [DecidableEq s] in
/-- `splitCompactMatrix` vanishes outside the indices `f i`. -/
private theorem splitCompactMatrix_apply_of_forall_ne {f : s ↪ q} (M : Matrix s s ℝ)
    (a b : p ⊕ q) (h : (∀ i, a ≠ .inr (f i)) ∨ ∀ i, b ≠ .inr (f i)) :
    splitCompactMatrix p f M a b = 0 :=
  h.elim (fun ha ↦ splitCompactMatrix_apply_of_forall_ne_left M ha b)
    fun hb ↦ splitCompactMatrix_apply_of_forall_ne_right M a hb

omit [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Fintype s] [DecidableEq s] in
/-- `splitCompactMatrix` is additive. -/
theorem splitCompactMatrix_add {f : s ↪ q} (M N : Matrix s s ℝ) :
    splitCompactMatrix p f (M + N) = splitCompactMatrix p f M + splitCompactMatrix p f N :=
  ext_of_forall_ne (splitCompactMatrix_apply_of_forall_ne _)
    (fun a b h ↦ by simp [splitCompactMatrix_apply_of_forall_ne _ a b h]) fun _ _ ↦ by simp

omit [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Fintype s] [DecidableEq s] in
/-- `splitCompactMatrix` is homogeneous. -/
theorem splitCompactMatrix_smul {f : s ↪ q} (c : ℝ) (M : Matrix s s ℝ) :
    splitCompactMatrix p f (c • M) = c • splitCompactMatrix p f M :=
  ext_of_forall_ne (splitCompactMatrix_apply_of_forall_ne _)
    (fun a b h ↦ by simp [splitCompactMatrix_apply_of_forall_ne _ a b h]) fun _ _ ↦ by simp

omit [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Fintype s] [DecidableEq s] in
/-- `splitCompactMatrix` commutes with negation. -/
theorem splitCompactMatrix_neg {f : s ↪ q} (M : Matrix s s ℝ) :
    splitCompactMatrix p f (-M) = -splitCompactMatrix p f M :=
  ext_of_forall_ne (splitCompactMatrix_apply_of_forall_ne _)
    (fun a b h ↦ by simp [splitCompactMatrix_apply_of_forall_ne _ a b h]) fun _ _ ↦ by simp

omit [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Fintype s] [DecidableEq s] in
/-- `splitCompactMatrix` commutes with subtraction. -/
theorem splitCompactMatrix_sub {f : s ↪ q} (M N : Matrix s s ℝ) :
    splitCompactMatrix p f (M - N) = splitCompactMatrix p f M - splitCompactMatrix p f N :=
  ext_of_forall_ne (splitCompactMatrix_apply_of_forall_ne _)
    (fun a b h ↦ by simp [splitCompactMatrix_apply_of_forall_ne _ a b h]) fun _ _ ↦ by simp

omit [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] [Fintype s] [DecidableEq s] in
/-- `splitCompactMatrix` commutes with transposition. -/
theorem splitCompactMatrix_transpose {f : s ↪ q} (M : Matrix s s ℝ) :
    (splitCompactMatrix p f M)ᵀ = splitCompactMatrix p f Mᵀ :=
  ext_of_forall_ne (fun a b h ↦ splitCompactMatrix_apply_of_forall_ne _ b a h.symm)
    (splitCompactMatrix_apply_of_forall_ne _) fun _ _ ↦ by simp

omit [DecidableEq p] [DecidableEq q] [DecidableEq s] in
/-- `splitCompactMatrix` is multiplicative. -/
theorem splitCompactMatrix_mul {f : s ↪ q} (M N : Matrix s s ℝ) :
    splitCompactMatrix p f M * splitCompactMatrix p f N = splitCompactMatrix p f (M * N) := by
  refine ext_of_forall_ne (fun a b h ↦ (Matrix.mul_apply ..).trans <|
    Finset.sum_eq_zero fun c _ ↦ ?_) (splitCompactMatrix_apply_of_forall_ne _) fun i j ↦ ?_
  · rcases h with h | h
    · rw [splitCompactMatrix_apply_of_forall_ne_left M h, zero_mul]
    · rw [splitCompactMatrix_apply_of_forall_ne_right N c h, mul_zero]
  rw [Matrix.mul_apply, Fintype.sum_sum_type, splitCompactMatrix_inr_inr, Matrix.mul_apply]
  simp only [splitCompactMatrix_apply_of_forall_ne_right M _ (fun _ ↦ Sum.inl_ne_inr), zero_mul,
    Finset.sum_const_zero, zero_add]
  refine (Fintype.sum_of_injective f f.injective _ _ (fun k hk ↦ ?_) fun l ↦ by simp).symm
  rw [splitCompactMatrix_apply_of_forall_ne_right M _ fun l hl ↦ hk ⟨l, Sum.inr_injective hl.symm⟩,
    zero_mul]

/-- The block matrix of a skew-symmetric `M` lies in `𝔰𝔬(p, q)`. -/
theorem splitCompactMatrix_mem_so' {f : s ↪ q} {M : Matrix s s ℝ}
    (hM : M ∈ so s ℝ) : splitCompactMatrix p f M ∈ so' p q ℝ := by
  rw [mem_so] at hM
  rw [mem_so', splitCompactMatrix_transpose, hM, splitCompactMatrix_neg, splitCompactMatrix,
    indefiniteDiagonal_eq_fromBlocks]
  simp [fromBlocks_multiply]

variable (p) in
/-- The embedding `𝔰𝔬(s) → 𝔰𝔬(p, q)` on the indices `f i` of `q`; for `f` with range the
complement of the range of `e`, its range is `𝔪 = 𝔤_0 ∩ 𝔨` (`range_splitCompactHom`). -/
noncomputable def splitCompactHom (f : s ↪ q) : so s ℝ →ₗ⁅ℝ⁆ so' p q ℝ where
  toFun M := ⟨splitCompactMatrix p f M, splitCompactMatrix_mem_so' M.property⟩
  map_add' M N := Subtype.ext <| by
    simp only [AddMemClass.coe_add, splitCompactMatrix_add]
  map_smul' c M := Subtype.ext <| by
    simp only [RingHom.id_apply, SetLike.val_smul, splitCompactMatrix_smul]
  map_lie' {M N} := Subtype.ext <| by
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, splitCompactMatrix_sub,
      splitCompactMatrix_mul]

/-- `splitCompactHom` puts `M` on the indices `f i` of `q`. -/
@[simp]
theorem coe_splitCompactHom (f : s ↪ q) (M : so s ℝ) :
    (splitCompactHom p f M : Matrix (p ⊕ q) (p ⊕ q) ℝ) = splitCompactMatrix p f M :=
  (rfl)

/-- `splitCompactHom` is injective. -/
theorem splitCompactHom_injective (f : s ↪ q) : Function.Injective (splitCompactHom p f) := by
  intro M N h
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  simpa using congrFun (congrFun (congrArg Subtype.val h) (.inr (f i))) (.inr (f j))

/-- The image of `splitCompactHom f` commutes with every `H_i` when the ranges of `e` and `f` are
disjoint. -/
theorem lie_splitCartanElement_splitCompactHom {f : s ↪ q}
    (hef : Disjoint (Set.range e) (Set.range f)) (i : p) (M : so s ℝ) :
    ⁅splitCartanElement e i, splitCompactHom p f M⁆ = 0 := by
  have hi : ∀ l, Sum.inr (e i) ≠ (.inr (f l) : p ⊕ q) := fun l h ↦
    Set.disjoint_left.mp hef ⟨i, rfl⟩ ⟨l, (Sum.inr_injective h).symm⟩
  refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply,
    coe_splitCartanElement_mul_apply, mul_coe_splitCartanElement_apply, coe_splitCompactHom,
    splitCompactMatrix_apply_of_forall_ne_left _ hi,
    splitCompactMatrix_apply_of_forall_ne_right _ _ hi,
    splitCompactMatrix_apply_of_forall_ne_left _ (fun _ ↦ Sum.inl_ne_inr),
    splitCompactMatrix_apply_of_forall_ne_right _ _ (fun _ ↦ Sum.inl_ne_inr), ite_self, add_zero,
    sub_zero, ZeroMemClass.coe_zero, Matrix.zero_apply]

omit [Fintype s] [DecidableEq s] in
/-- An element `X` of `𝔪 = 𝔤_0 ∩ 𝔨` vanishes on the rows outside the indices `f l` of `q` when
the range of `f` contains the complement of the range of `e`. -/
private theorem apply_eq_zero_of_lie_splitCartanElement_eq_zero_of_transpose {f : s ↪ q}
    (hef : (Set.range e)ᶜ ⊆ Set.range f) {X : so' p q ℝ}
    (hX : ∀ i, ⁅splitCartanElement e i, X⁆ = 0)
    (hXt : (X : Matrix (p ⊕ q) (p ⊕ q) ℝ)ᵀ = -X) (a : p ⊕ q) (ha : ∀ l, a ≠ .inr (f l))
    (b : p ⊕ q) : (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) a b = 0 := by
  have hM := X.property
  -- the upper right block vanishes, being both symmetric and skew-symmetric
  have hpq (i : p) (j : q) : (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inl i) (.inr j) = 0 := by
    have h := congrFun (congrFun hXt (.inr j)) (.inl i)
    rw [transpose_apply, Matrix.neg_apply, apply_inr_inl_of_mem_so' hM] at h
    linarith
  -- the rows `i` and `e i` vanish
  have hrow (i : p) : (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inl i) b = 0 ∧
      (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inr (e i)) b = 0 := by
    by_cases hb1 : b = .inl i
    · subst hb1
      exact ⟨apply_self_of_mem_so' hM (IsRegular.of_ne_zero two_ne_zero) _,
        (apply_inr_inl_of_mem_so' hM _ _).trans (hpq _ _)⟩
    by_cases hb2 : b = .inr (e i)
    · subst hb2
      exact ⟨hpq _ _, apply_self_of_mem_so' hM (IsRegular.of_ne_zero two_ne_zero) _⟩
    exact (apply_eq_zero_of_lie_splitCartanElement_eq_zero (hX i) hb1 hb2).symm
  rcases a with i | j
  · exact (hrow i).1
  obtain ⟨i, rfl⟩ : j ∈ Set.range e := by
    by_contra hj
    obtain ⟨l, rfl⟩ := hef hj
    exact ha l rfl
  exact (hrow i).2

/-- **`𝔪 = 𝔰𝔬(s)`**: when the range of `f` is the complement of the range of `e`, the
centralizer `𝔪 = 𝔤_0 ∩ 𝔨` of `𝔞` in `𝔨` is the image of `𝔰𝔬(s)` on the indices `f i` of `q`
(which is `𝔰𝔬(q - p)` when `e` is injective). -/
theorem range_splitCompactHom {f : s ↪ q} (hef : IsCompl (Set.range e) (Set.range f)) :
    (splitCompactHom p f).range.toSubmodule =
      (splitCartanSubmodule e).restrictedRootSpace 0 ⊓
        ((so' p q ℝ).restrictNegConjTranspose
          fun _ ↦ conjTranspose_mem_so').toLieHom.fixedSubalgebra.toSubmodule := by
  ext X
  simp only [LieSubalgebra.mem_toSubmodule, LieHom.mem_range, Submodule.mem_inf,
    LieSubalgebra.mem_fixedSubalgebra_restrictNegConjTranspose_iff,
    conjTranspose_eq_transpose_of_trivial, mem_restrictedRootSpace_zero]
  constructor
  · rintro ⟨M, rfl⟩
    refine ⟨fun ⟨H, hH⟩ ↦ ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := (mem_splitCartanSubmodule_iff e).mp hH
      simp [sum_lie, lie_splitCartanElement_splitCompactHom hef.disjoint]
    · have hM := M.property
      rw [mem_so] at hM
      rw [coe_splitCompactHom, splitCompactMatrix_transpose, hM, splitCompactMatrix_neg]
  · rintro ⟨hX, hXt⟩
    have hrow := apply_eq_zero_of_lie_splitCartanElement_eq_zero_of_transpose
      hef.compl_eq.le (fun i ↦ hX ⟨_, splitCartanElement_mem_splitCartanSubmodule e i⟩) hXt
    let M : so s ℝ :=
      ⟨Matrix.of fun i j ↦ (X : Matrix (p ⊕ q) (p ⊕ q) ℝ) (.inr (f i)) (.inr (f j)), by
        rw [mem_so]
        ext i j
        exact apply_inr_inr_of_mem_so' X.property _ _⟩
    refine ⟨M, Subtype.ext (ext_of_forall_ne (splitCompactMatrix_apply_of_forall_ne _)
      (fun a b h ↦ ?_) fun i j ↦ by simp [M])⟩
    rcases h with h | h
    · exact hrow a h b
    · have h' := congrFun (congrFun hXt b) a
      rw [transpose_apply, Matrix.neg_apply, hrow b h a] at h'
      linarith

end Compact

end LieAlgebra.Orthogonal
