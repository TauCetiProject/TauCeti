/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.Split

/-!
# Restricted roots of `𝔰𝔬(1, n)`

On `𝔰𝔬(1, r + 1) = LieAlgebra.Orthogonal.so' Unit (Option r) ℝ`, skew-adjoint for
`diag(1, -1_{r+1})` (isomorphic to `𝔰𝔬(r + 1, 1)` by negating the form), with the Cartan involution
`θ X = -Xᵀ`, take the index `0` of `Unit` and the index `0' = none` of `Option r`, and let
`𝔞 = ℝH` for `H = E_(0, 0') + E_(0', 0)`: the span `LieAlgebra.Orthogonal.splitCartanSubmodule`
for the embedding `LieAlgebra.Orthogonal.rankOneIndex r : Unit → Option r` onto `0'`. It is maximal
abelian in `𝔭` by `LieAlgebra.Orthogonal.isMaximalAbelianInP_splitCartanSubmodule`.

Let `λ` be the functional on `𝔞` with `λ(H) = 1` (`LieAlgebra.Orthogonal.rankOneRestrictedRoot`).
For `j : r`, put `P_j = E_(0, j) + E_(j, 0)` and `Q_j = E_(0', j) - E_(j, 0')`; then
`[H, P_j] = Q_j` and `[H, Q_j] = P_j`, so `P_j + cQ_j`
(`LieAlgebra.Orthogonal.rankOneRootVector c j`) lies in `𝔤_{cλ}` for `c = ±1`. Conversely, reading
`[H, X] = cX` entrywise shows that for `c ≠ 0` an eigenvector is a combination of the `P_j + cQ_j`,
and that `c² = 1` unless it is zero.

## Main results

* `LieAlgebra.Orthogonal.restrictedRootSpace_rankOne`: for `μ(H) = ±1`, `𝔤_μ` is spanned by the
  linearly independent `P_j + μ(H) Q_j`.
* `LieAlgebra.Orthogonal.finrank_restrictedRootSpace_rankOne`: **`m_{±λ} = n - 1`**, where
  `n = r + 1`.
* `LieAlgebra.Orthogonal.restrictedRoots_rankOne`: **`Σ = {±λ}`** for nonempty `r`.
* `LieAlgebra.Orthogonal.rankOneCompactHom`: the embedding `𝔰𝔬(r) → 𝔰𝔬(1, r + 1)` on the block
  of the indices `j : r`, injective
  (`LieAlgebra.Orthogonal.rankOneCompactHom_injective`), with range
  **`𝔪 = 𝔤_0 ∩ 𝔨 = 𝔰𝔬(n - 1)`** (`LieAlgebra.Orthogonal.range_rankOneCompactHom`).

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open LieAlgebra Matrix Module Submodule

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Orthogonal

variable (r : Type*) [Fintype r] [DecidableEq r]

/-- The embedding of `Unit` onto the index `none` of `Option r`, whose `𝔞` in `𝔰𝔬(1, r + 1)` is
`ℝ(E_(0, 0') + E_(0', 0))`. -/
abbrev rankOneIndex : Unit → Option r := fun _ ↦ none

/-- The restricted root `λ` of `𝔞 = ℝH` in `𝔰𝔬(1, r + 1)`, `H = E_(0, 0') + E_(0', 0)`: the
`(0, 0')` entry, so `λ(H) = 1`. -/
def rankOneRestrictedRoot : Dual ℝ (splitCartanSubmodule (rankOneIndex r)) where
  toFun x := (x : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr none)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {r}

/-- `λ` is the `(0, 0')` entry. -/
theorem rankOneRestrictedRoot_apply (x : splitCartanSubmodule (rankOneIndex r)) :
    rankOneRestrictedRoot r x =
      (x : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr none) :=
  (rfl)

/-- `H = E_(0, 0') + E_(0', 0)` as an element of `𝔞`. -/
def rankOneCartanElement : splitCartanSubmodule (rankOneIndex r) :=
  ⟨splitCartanElement (rankOneIndex r) (), splitCartanElement_mem_splitCartanSubmodule _ ()⟩

/-- `rankOneCartanElement` is `H = E_(0, 0') + E_(0', 0)`. -/
@[simp]
theorem coe_rankOneCartanElement :
    (rankOneCartanElement : splitCartanSubmodule (rankOneIndex r) ) =
      splitCartanElement (rankOneIndex r) () :=
  (rfl)

/-- `λ(H) = 1`. -/
@[simp]
theorem rankOneRestrictedRoot_rankOneCartanElement :
    rankOneRestrictedRoot r rankOneCartanElement = 1 := by
  simp [rankOneRestrictedRoot_apply]

/-- Every element of `𝔞` is `λ(x) H`. -/
theorem eq_rankOneRestrictedRoot_smul (x : splitCartanSubmodule (rankOneIndex r)) :
    x = rankOneRestrictedRoot r x • rankOneCartanElement := by
  obtain ⟨c, hc⟩ := (mem_splitCartanSubmodule_iff _).mp x.property
  have hx : (x : so' Unit (Option r) ℝ) = c () • splitCartanElement (rankOneIndex r) () := by
    simpa using hc.symm
  refine Subtype.ext ?_
  rw [Submodule.coe_smul, coe_rankOneCartanElement, rankOneRestrictedRoot_apply, hx]
  simp

/-- A functional on `𝔞` is `μ(H) λ`. -/
theorem eq_apply_smul_rankOneRestrictedRoot (μ : Dual ℝ (splitCartanSubmodule (rankOneIndex r))) :
    μ = μ rankOneCartanElement • rankOneRestrictedRoot r := by
  ext x
  conv_lhs => rw [eq_rankOneRestrictedRoot_smul x]
  simp [mul_comm]

/-- Membership in `𝔤_μ` is the single eigenvector equation `[H, X] = μ(H) X`. -/
theorem mem_restrictedRootSpace_rankOne_iff {μ : Dual ℝ (splitCartanSubmodule (rankOneIndex r))}
    {X : so' Unit (Option r) ℝ} :
    X ∈ (splitCartanSubmodule (rankOneIndex r)).restrictedRootSpace μ ↔
      ⁅splitCartanElement (rankOneIndex r) (), X⁆ = μ rankOneCartanElement • X := by
  refine ⟨fun h ↦ mem_restrictedRootSpace.mp h rankOneCartanElement, fun h ↦ ?_⟩
  refine mem_restrictedRootSpace.mpr fun x ↦ ?_
  conv_lhs => rw [eq_rankOneRestrictedRoot_smul x]
  conv_rhs => rw [eq_rankOneRestrictedRoot_smul x]
  rw [Submodule.coe_smul, smul_lie, coe_rankOneCartanElement, h, map_smul, smul_eq_mul, mul_smul]

/-- The entries of `[H, X]`. -/
theorem coe_lie_rankOne_apply (X : so' Unit (Option r) ℝ) (a b : Unit ⊕ Option r) :
    ((⁅splitCartanElement (rankOneIndex r) (), X⁆ : so' Unit (Option r) ℝ) :
        Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) a b =
      (if a = .inl () then (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inr none) b
        else 0) +
        (if a = .inr none then (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) b
          else 0) -
        ((if b = .inr none then (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) a (.inl ())
          else 0) +
          if b = .inl () then (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) a (.inr none)
            else 0) := by
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply,
    coe_splitCartanElement_mul_apply, mul_coe_splitCartanElement_apply]

variable (r) in
/-- The vector `P_j + cQ_j` of `𝔰𝔬(1, r + 1)`, `P_j = E_(0, j) + E_(j, 0)` and
`Q_j = E_(0', j) - E_(j, 0')`; for `c = ±1` it lies in `𝔤_{cλ}`. -/
def rankOneRootVector (c : ℝ) (j : r) : so' Unit (Option r) ℝ :=
  splitCartanElement (fun _ : Unit ↦ some j) () + c • splitCompactElement none (some j)

/-- The entries of `P_j + cQ_j`. -/
theorem coe_rankOneRootVector_apply (c : ℝ) (j : r) (a b : Unit ⊕ Option r) :
    (rankOneRootVector r c j : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) a b =
      (if a = .inl () ∧ b = .inr (some j) then 1 else 0) +
        (if a = .inr (some j) ∧ b = .inl () then 1 else 0) +
        c * ((if a = .inr none ∧ b = .inr (some j) then 1 else 0) -
          if a = .inr (some j) ∧ b = .inr none then 1 else 0) := by
  simp only [rankOneRootVector, AddMemClass.coe_add, SetLike.val_smul, Matrix.add_apply,
    Matrix.smul_apply, coe_splitCartanElement_apply, coe_splitCompactElement, Matrix.sub_apply,
    single_apply, smul_eq_mul]
  congr 3 <;> simp [eq_comm]

/-- `[H, P_j + cQ_j] = c(P_j + cQ_j)` when `c² = 1`. -/
theorem lie_rankOneRootVector {c : ℝ} (hc : c * c = 1) (j : r) :
    ⁅splitCartanElement (rankOneIndex r) (), rankOneRootVector r c j⁆ =
      c • rankOneRootVector r c j := by
  refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
  rw [coe_lie_rankOne_apply, SetLike.val_smul, Matrix.smul_apply]
  simp only [coe_rankOneRootVector_apply, smul_eq_mul]
  rcases a with a | (_ | a) <;> rcases b with b | (_ | b) <;> simp <;> grind

/-- The `(0, j)` entry of a combination of the `P_k + cQ_k`. -/
theorem coe_sum_smul_rankOneRootVector_apply_inl_some (c : ℝ) (b : r → ℝ) (j : r) :
    ((∑ k, b k • rankOneRootVector r c k : so' Unit (Option r) ℝ) :
        Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr (some j)) = b j := by
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
    Matrix.smul_apply, coe_rankOneRootVector_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  simp

/-- The `P_j + cQ_j` are linearly independent. -/
theorem linearIndependent_rankOneRootVector (c : ℝ) :
    LinearIndependent ℝ (rankOneRootVector r c) := by
  refine Fintype.linearIndependent_iff.mpr fun b hb j ↦ ?_
  have := congrArg (fun X : so' Unit (Option r) ℝ ↦
    (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr (some j))) hb
  simpa [coe_sum_smul_rankOneRootVector_apply_inl_some] using this

/-- If `[H, X] = cX`, the entries of `X` satisfy `X_(0', j) = c X_(0, j)`,
`X_(0, j) = c X_(0', j)`, `c X_(0, 0') = 0` and `c X_(i, j) = 0` for `i, j : r`. -/
private theorem apply_of_lie_eq_smul {c : ℝ} {X : so' Unit (Option r) ℝ}
    (hX : ⁅splitCartanElement (rankOneIndex r) (), X⁆ = c • X) :
    (∀ j : r, (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inr none) (.inr (some j)) =
      c * (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr (some j))) ∧
    (∀ j : r, (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr (some j)) =
      c * (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inr none) (.inr (some j))) ∧
    c * (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr none) = 0 ∧
    ∀ i j : r,
      c * (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inr (some i)) (.inr (some j)) =
        0 := by
  have h (a b : Unit ⊕ Option r) := congrArg
    (fun Y : so' Unit (Option r) ℝ ↦ (Y : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) a b) hX
  simp only [coe_lie_rankOne_apply, SetLike.val_smul, Matrix.smul_apply,
    smul_eq_mul] at h
  have hdiag := diag_eq_zero_of_mem_so' X.property
  have hd (a : Unit ⊕ Option r) : (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) a a = 0 :=
    congrFun hdiag a
  refine ⟨fun j ↦ by simpa using h (.inl ()) (.inr (some j)),
    fun j ↦ by simpa using h (.inr none) (.inr (some j)), ?_, fun i j ↦ by
      simpa using (h (.inr (some i)) (.inr (some j))).symm⟩
  have := h (.inl ()) (.inr none)
  simp only [↓reduceIte, reduceCtorEq, add_zero, hd] at this
  linarith

/-- **An eigenvector of `ad H` with nonzero eigenvalue `c`** is `∑ⱼ X_(0, j) (P_j + cQ_j)`. -/
theorem eq_sum_smul_rankOneRootVector {c : ℝ} (hc : c ≠ 0) {X : so' Unit (Option r) ℝ}
    (hX : ⁅splitCartanElement (rankOneIndex r) (), X⁆ = c • X) :
    X = ∑ j, (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr (some j)) •
      rankOneRootVector r c j := by
  obtain ⟨h1, -, h3, h4⟩ := apply_of_lie_eq_smul hX
  have hM := X.property
  have hd (a : Unit ⊕ Option r) : (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) a a = 0 :=
    congrFun (diag_eq_zero_of_mem_so' hM) a
  have h3' : (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr none) = 0 :=
    (mul_eq_zero.mp h3).resolve_left hc
  have h4' (i j : r) :
      (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inr (some i)) (.inr (some j)) = 0 :=
    (mul_eq_zero.mp (h4 i j)).resolve_left hc
  refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
    Matrix.smul_apply, coe_rankOneRootVector_apply, smul_eq_mul]
  rcases a with ⟨⟩ | (_ | i) <;> rcases b with ⟨⟩ | (_ | j)
  · simp [hd]
  · simp [h3']
  · simp
  · rw [apply_inr_inl_of_mem_so' hM]
    simp [h3']
  · simp [hd]
  · simp [h1, mul_comm]
  · rw [apply_inr_inl_of_mem_so' hM]
    simp
  · rw [apply_inr_inr_of_mem_so' hM, h1]
    simp [mul_comm]
  · simp [h4']

/-- An eigenvector of `ad H` with eigenvalue `c ≠ 0` is zero unless `c² = 1`. -/
theorem mul_self_eq_one_of_lie_eq_smul {c : ℝ} (hc : c ≠ 0) {X : so' Unit (Option r) ℝ}
    (hX : ⁅splitCartanElement (rankOneIndex r) (), X⁆ = c • X) (hX0 : X ≠ 0) : c * c = 1 := by
  obtain ⟨h1, h2, -, -⟩ := apply_of_lie_eq_smul hX
  by_contra hcc
  refine hX0 ((eq_sum_smul_rankOneRootVector hc hX).trans ?_)
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have : (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr (some j)) = 0 := by
    have h := h2 j
    rw [h1, ← mul_assoc] at h
    have : (1 - c * c) *
        (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr (some j)) = 0 := by
      linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hcc))
  rw [this, zero_smul]

/-- **The restricted root space `𝔤_μ` for `μ(H) = ±1`** is spanned by the `P_j + μ(H) Q_j`. -/
theorem restrictedRootSpace_rankOne {μ : Dual ℝ (splitCartanSubmodule (rankOneIndex r))}
    (hμ : μ rankOneCartanElement * μ rankOneCartanElement = 1) :
    (splitCartanSubmodule (rankOneIndex r)).restrictedRootSpace μ =
      span ℝ (Set.range (rankOneRootVector r (μ rankOneCartanElement))) := by
  have hc : μ rankOneCartanElement ≠ 0 := by
    rintro h
    simp [h] at hμ
  refine le_antisymm (fun X hX ↦ ?_) (span_le.mpr ?_)
  · rw [mem_restrictedRootSpace_rankOne_iff] at hX
    rw [eq_sum_smul_rankOneRootVector hc hX]
    exact sum_mem fun j _ ↦ smul_mem _ _ (subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    exact mem_restrictedRootSpace_rankOne_iff.mpr (lie_rankOneRootVector hμ j)

/-- **`m_μ = n - 1`** for `μ(H) = ±1`, where `n = r + 1`: `𝔤_μ` has dimension `r`. -/
theorem finrank_restrictedRootSpace_rankOne
    {μ : Dual ℝ (splitCartanSubmodule (rankOneIndex r))}
    (hμ : μ rankOneCartanElement * μ rankOneCartanElement = 1) :
    finrank ℝ ((splitCartanSubmodule (rankOneIndex r)).restrictedRootSpace μ) =
      Fintype.card r := by
  rw [restrictedRootSpace_rankOne hμ, finrank_span_eq_card (linearIndependent_rankOneRootVector _)]

/-- `μ` is a restricted root exactly when `μ(H) = ±1`, for nonempty `r`. -/
theorem mem_restrictedRoots_rankOne_iff [Nonempty r]
    {μ : Dual ℝ (splitCartanSubmodule (rankOneIndex r))} :
    μ ∈ (splitCartanSubmodule (rankOneIndex r)).restrictedRoots ↔
      μ rankOneCartanElement * μ rankOneCartanElement = 1 := by
  rw [mem_restrictedRoots]
  refine ⟨fun ⟨hμ, h⟩ ↦ ?_, fun h ↦ ⟨fun hμ ↦ by simp [hμ] at h, fun h0 ↦ ?_⟩⟩
  · have hc : μ rankOneCartanElement ≠ 0 := fun hc ↦ hμ <| by
      rw [eq_apply_smul_rankOneRestrictedRoot μ, hc, zero_smul]
    obtain ⟨X, hX, hX0⟩ := (Submodule.ne_bot_iff _).mp h
    exact mul_self_eq_one_of_lie_eq_smul hc (mem_restrictedRootSpace_rankOne_iff.mp hX) hX0
  · have hlin := linearIndependent_rankOneRootVector (r := r) (μ rankOneCartanElement)
    have hmem : rankOneRootVector r (μ rankOneCartanElement) (Classical.arbitrary r) ∈
        (splitCartanSubmodule (rankOneIndex r)).restrictedRootSpace μ := by
      rw [restrictedRootSpace_rankOne h]
      exact subset_span ⟨_, rfl⟩
    rw [h0] at hmem
    exact hlin.ne_zero _ ((Submodule.mem_bot ℝ).mp hmem)

/-- **`Σ = {±λ}`** for `𝔰𝔬(1, n)`, `n ≥ 2`. -/
theorem restrictedRoots_rankOne [Nonempty r] :
    (splitCartanSubmodule (rankOneIndex r)).restrictedRoots =
      {rankOneRestrictedRoot r, -rankOneRestrictedRoot r} := by
  ext μ
  rw [mem_restrictedRoots_rankOne_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    mul_self_eq_one_iff]
  conv_rhs => rw [eq_apply_smul_rankOneRestrictedRoot μ]
  refine or_congr ⟨fun h ↦ by rw [h, one_smul], fun h ↦ ?_⟩
    ⟨fun h ↦ by rw [h]; ext x; simp, fun h ↦ ?_⟩
  · simpa using congrArg (fun ν ↦ ν rankOneCartanElement) h
  · simpa using congrArg (fun ν ↦ ν rankOneCartanElement) h

/-! ### `𝔪 = 𝔰𝔬(n - 1)` -/

variable (r) in
/-- The matrix of `𝔰𝔬(1, r + 1)` with block `M` on the indices `j : r` and zeros elsewhere. -/
def rankOneCompactMatrix (M : Matrix r r ℝ) : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ :=
  fun a b ↦ match a, b with
    | .inr (some i), .inr (some j) => M i j
    | _, _ => 0

omit [Fintype r] [DecidableEq r] in
/-- On the block of the indices `j : r`, the entries are those of `M`. -/
@[simp]
theorem rankOneCompactMatrix_some_some (M : Matrix r r ℝ) (i j : r) :
    rankOneCompactMatrix r M (.inr (some i)) (.inr (some j)) = M i j :=
  (rfl)

omit [Fintype r] [DecidableEq r] in
/-- The row of the index `0` vanishes. -/
@[simp]
theorem rankOneCompactMatrix_inl (M : Matrix r r ℝ) (a : Unit) (b : Unit ⊕ Option r) :
    rankOneCompactMatrix r M (.inl a) b = 0 :=
  (rfl)

omit [Fintype r] [DecidableEq r] in
/-- The column of the index `0` vanishes. -/
@[simp]
theorem rankOneCompactMatrix_inl_right (M : Matrix r r ℝ) (a : Unit ⊕ Option r) (b : Unit) :
    rankOneCompactMatrix r M a (.inl b) = 0 := by
  rcases a with _ | (_ | _) <;> rfl

omit [Fintype r] [DecidableEq r] in
/-- The row of the index `0'` vanishes. -/
@[simp]
theorem rankOneCompactMatrix_none (M : Matrix r r ℝ) (b : Unit ⊕ Option r) :
    rankOneCompactMatrix r M (.inr none) b = 0 :=
  (rfl)

omit [Fintype r] [DecidableEq r] in
/-- The column of the index `0'` vanishes. -/
@[simp]
theorem rankOneCompactMatrix_none_right (M : Matrix r r ℝ) (a : Unit ⊕ Option r) :
    rankOneCompactMatrix r M a (.inr none) = 0 := by
  rcases a with _ | (_ | _) <;> rfl

omit [DecidableEq r] in
/-- `rankOneCompactMatrix` is multiplicative. -/
theorem rankOneCompactMatrix_mul (M N : Matrix r r ℝ) :
    rankOneCompactMatrix r M * rankOneCompactMatrix r N = rankOneCompactMatrix r (M * N) := by
  refine Matrix.ext fun a b ↦ ?_
  rcases a with _ | (_ | i) <;> rcases b with _ | (_ | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_option]

/-- The block matrix of a skew-symmetric `M` lies in `𝔰𝔬(1, r + 1)`. -/
theorem rankOneCompactMatrix_mem_so' {M : Matrix r r ℝ} (hM : M ∈ so r ℝ) :
    rankOneCompactMatrix r M ∈ so' Unit (Option r) ℝ := by
  rw [mem_so] at hM
  have hM' (i j : r) : M j i = -M i j := by
    simpa using congrFun (congrFun hM i) j
  rw [mem_so'_iff_forall]
  intro a b
  rcases a with _ | (_ | i) <;> rcases b with _ | (_ | j) <;> simp [indefiniteDiagonal]
  linarith [hM' i j]

variable (r) in
/-- The embedding `𝔰𝔬(r) → 𝔰𝔬(1, r + 1)` on the block of the indices `j : r`; its range is
`𝔪 = 𝔤_0 ∩ 𝔨` (`range_rankOneCompactHom`). -/
def rankOneCompactHom : so r ℝ →ₗ⁅ℝ⁆ so' Unit (Option r) ℝ where
  toFun M := ⟨rankOneCompactMatrix r M, rankOneCompactMatrix_mem_so' M.property⟩
  map_add' M N := Subtype.ext <| Matrix.ext fun a b ↦ by
    rcases a with _ | (_ | i) <;> rcases b with _ | (_ | j) <;> simp
  map_smul' c M := Subtype.ext <| Matrix.ext fun a b ↦ by
    rcases a with _ | (_ | i) <;> rcases b with _ | (_ | j) <;> simp
  map_lie' {M N} := Subtype.ext <| by
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, rankOneCompactMatrix_mul]
    refine Matrix.ext fun a b ↦ ?_
    rcases a with _ | (_ | i) <;> rcases b with _ | (_ | j) <;> simp

/-- `rankOneCompactHom` puts `M` on the block of the indices `j : r`. -/
@[simp]
theorem coe_rankOneCompactHom (M : so r ℝ) :
    (rankOneCompactHom r M : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) =
      rankOneCompactMatrix r M :=
  (rfl)

/-- `rankOneCompactHom` is injective. -/
theorem rankOneCompactHom_injective : Function.Injective (rankOneCompactHom r) := by
  intro M N h
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  simpa using congrFun (congrFun (congrArg Subtype.val h) (.inr (some i))) (.inr (some j))

/-- **`𝔪 = 𝔰𝔬(n - 1)`**: for `𝔞 = ℝH` in `𝔰𝔬(1, n)`, `𝔪 = 𝔤_0 ∩ 𝔨` is the image of `𝔰𝔬(n - 1)`
on the block of the indices `j : r`. -/
theorem range_rankOneCompactHom :
    (rankOneCompactHom r).range.toSubmodule =
      (splitCartanSubmodule (rankOneIndex r)).restrictedRootSpace 0 ⊓
        ((so' Unit (Option r) ℝ).restrictNegConjTranspose
          fun _ ↦ conjTranspose_mem_so').toLieHom.fixedSubalgebra.toSubmodule := by
  ext X
  simp only [LieSubalgebra.mem_toSubmodule, LieHom.mem_range, Submodule.mem_inf,
    LieSubalgebra.mem_fixedSubalgebra_restrictNegConjTranspose_iff,
    conjTranspose_eq_transpose_of_trivial]
  rw [mem_restrictedRootSpace_rankOne_iff, LinearMap.zero_apply, zero_smul]
  have hM := X.property
  have hd (a : Unit ⊕ Option r) : (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) a a = 0 :=
    congrFun (diag_eq_zero_of_mem_so' hM) a
  constructor
  · rintro ⟨M, rfl⟩
    refine ⟨Subtype.ext (Matrix.ext fun a b ↦ ?_), Matrix.ext fun a b ↦ ?_⟩
    · rw [coe_lie_rankOne_apply]
      rcases a with _ | (_ | i) <;> rcases b with _ | (_ | j) <;> simp
    · have hMt := M.property
      rw [mem_so] at hMt
      rcases a with _ | (_ | i) <;> rcases b with _ | (_ | j) <;> simp
      have := congrFun (congrFun hMt i) j
      simp only [transpose_apply, Matrix.neg_apply] at this
      linarith
  · rintro ⟨hX, hXt⟩
    obtain ⟨h1, h2, -, -⟩ := apply_of_lie_eq_smul (c := 0) (hX.trans (zero_smul ℝ X).symm)
    simp only [zero_mul] at h1 h2
    have h0 : (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inl ()) (.inr none) = 0 := by
      have h := congrFun (congrFun hXt (.inr none)) (.inl ())
      rw [transpose_apply, Matrix.neg_apply, apply_inr_inl_of_mem_so' hM] at h
      linarith
    let M : so r ℝ :=
      ⟨Matrix.of fun i j ↦
        (X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℝ) (.inr (some i)) (.inr (some j)), by
      rw [mem_so]
      ext i j
      exact apply_inr_inr_of_mem_so' hM _ _⟩
    refine ⟨M, Subtype.ext (Matrix.ext fun a b ↦ ?_)⟩
    rw [coe_rankOneCompactHom]
    rcases a with ⟨⟩ | (_ | i) <;> rcases b with ⟨⟩ | (_ | j)
    · simp [hd]
    · simp [h0]
    · simp [h2]
    · simp [apply_inr_inl_of_mem_so' hM, h0]
    · simp [hd]
    · simp [h1]
    · simp [apply_inr_inl_of_mem_so' hM, h2]
    · rw [apply_inr_inr_of_mem_so' hM none (some i), h1]
      simp
    · rfl

end LieAlgebra.Orthogonal
