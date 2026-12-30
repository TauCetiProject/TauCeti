/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.WeightSupport
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.MulVec.Bijective
import TauCeti.LinearAlgebra.Matrix.Rank.Idempotent

/-!
# The grading of matrices by weights

Let `μ : n → X` be a family of weights in an additive group. A square matrix `M` is supported in
weight `β` for `μ` if `M a b = 0` unless `μ a - μ b = β`. If the basis vectors `v_b` have weights
`μ b`, this says that `M` raises weights by `β`. The matrices supported in weight `β` form a
submodule. By `Matrix.mul_apply_eq_zero_of_sub_ne_add`, weights add under multiplication, so these
submodules form a graded monoid.

## Main definitions

* `Matrix.weightSubmodule`: the submodule of the matrices supported in weight `β`.

## Main results

* `Matrix.mem_weightSubmodule_iff_hasWeightShift`: membership is a shift into a singleton.
* `Matrix.weightSubmodule.gradedMonoid`: `1` has weight `0`, and weights add under multiplication.
* `Matrix.pow_mem_weightSubmodule_natCast`: the `m`th power of a matrix of weight `1` has weight
  `m`.
* `Matrix.diagonal_mul_mul_diagonal_of_mem_weightSubmodule`: conjugation by the diagonal matrix with
  entries `q^(p (μ a))` scales a matrix of weight `β` by `q^(p β)`.
* `Matrix.eq_zero_of_mem_weightSubmodule`: a matrix of weight `β` is zero if no two weights differ
  by `β`.
* `Matrix.inv_mem_weightSubmodule`: the inverse of a matrix of weight `β` has weight `-β`.
* `Matrix.mulVec_indicator_of_mem_weightSubmodule`,
  `Matrix.indicator_vecMul_of_mem_weightSubmodule`: a matrix of weight `β` carries the part of
  weight `i` of a vector to the part of weight `β + i`, and the part of weight `i` of a row vector
  to the part of weight `-β + i`.
* `Matrix.vecMulVec_mem_weightSubmodule`: the rank-one matrix of a column vector of weight `i` and
  a row vector of weight `j` has weight `i - j`.
* `Matrix.dotProduct_mulVec_eq_zero_of_mem_weightSubmodule`: the form of a matrix of weight `β`
  pairs the parts of weight `i` and `j` to zero unless `i = β + j`.
* `Matrix.exists_vecMul_eq_zero_of_mem_weightSubmodule`: if at least as many coordinates
  have weight `β + i` as weight `i` and a matrix of weight `β` kills a nonzero vector of weight `i`,
  then some nonzero row vector of weight `β + i` vanishes on its image.
* `Matrix.exists_homogeneous_complement_of_mul_eq_one`: homogeneous vectors over a field with dual
  homogeneous linear forms can be completed to a homogeneous basis and its dual basis.
-/

public section

universe v

namespace Matrix

variable (R : Type*) {n X : Type*} [Semiring R]

/-- The matrices supported in weight `β` for the family of weights `μ`: those with `M a b = 0`
unless `μ a - μ b = β`. -/
def weightSubmodule [Sub X] (μ : n → X) (β : X) : Submodule R (Matrix n n R) where
  carrier := {M | ∀ a b, μ a - μ b ≠ β → M a b = 0}
  zero_mem' := hasWeightShift_singleton_iff.mp (hasWeightShift_zero μ {β})
  add_mem' hM hN := hasWeightShift_singleton_iff.mp
    ((hasWeightShift_singleton_iff.mpr hM).add (hasWeightShift_singleton_iff.mpr hN))
  smul_mem' c _ hM := hasWeightShift_singleton_iff.mp ((hasWeightShift_singleton_iff.mpr hM).smul c)

variable {R}

theorem mem_weightSubmodule [Sub X] {μ : n → X} {β : X} {M : Matrix n n R} :
    M ∈ weightSubmodule R μ β ↔ ∀ a b, μ a - μ b ≠ β → M a b = 0 :=
  Iff.rfl

/-- Membership in the weight submodule is the singleton weight-shift condition. -/
theorem mem_weightSubmodule_iff_hasWeightShift [Sub X] {μ : n → X} {β : X}
    {M : Matrix n n R} : M ∈ weightSubmodule R μ β ↔ HasWeightShift μ {β} M :=
  mem_weightSubmodule.trans hasWeightShift_singleton_iff.symm

/-- A matrix has weight `β` if and only if `μ a = μ b + β` for each of its nonzero entries
`M a b`. -/
theorem mem_weightSubmodule_iff_eq_add [AddCommGroup X] {μ : n → X} {β : X} {M : Matrix n n R} :
    M ∈ weightSubmodule R μ β ↔ ∀ a b, M a b ≠ 0 → μ a = μ b + β :=
  mem_weightSubmodule.trans <| forall₂_congr fun a b => by
    rw [← sub_eq_iff_eq_add']
    exact not_imp_comm

/-- If no two weights differ by `β`, then every matrix of weight `β` is zero. -/
theorem eq_zero_of_mem_weightSubmodule [Sub X] {μ : n → X} {β : X} {M : Matrix n n R}
    (hM : M ∈ weightSubmodule R μ β) (hβ : ∀ a b, μ a - μ b ≠ β) : M = 0 := by
  ext a b
  exact mem_weightSubmodule.mp hM a b (hβ a b)

/-- Applying a zero-preserving map to the entries preserves the weight. -/
theorem map_mem_weightSubmodule {S F : Type*} [Semiring S] [FunLike F R S] [ZeroHomClass F R S]
    [Sub X] {μ : n → X} {β : X} {M : Matrix n n R} (hM : M ∈ weightSubmodule R μ β) (f : F) :
    M.map f ∈ weightSubmodule S μ β :=
  mem_weightSubmodule.2 fun a b h ↦ by rw [map_apply, mem_weightSubmodule.1 hM a b h, map_zero]

/-- For a matrix `M` of weight `β`, the entry of `M *ᵥ v` at `a` only depends on the entries of `v`
at the indices `b` with `μ a - μ b = β`. -/
theorem mulVec_congr_of_mem_weightSubmodule [Sub X] [Fintype n] {μ : n → X} {β : X}
    {M : Matrix n n R} (hM : M ∈ weightSubmodule R μ β) {a : n} {v w : n → R}
    (h : ∀ b, μ a - μ b = β → v b = w b) : (M *ᵥ v) a = (M *ᵥ w) a :=
  Finset.sum_congr rfl fun b _ ↦ by
    beta_reduce
    by_cases hb : μ a - μ b = β
    · rw [h b hb]
    · rw [mem_weightSubmodule.1 hM a b hb, zero_mul, zero_mul]

/-- For a matrix `M` of weight `β`, the entry of `v ᵥ* M` at `b` only depends on the entries of `v`
at the indices `a` with `μ a - μ b = β`. -/
theorem vecMul_congr_of_mem_weightSubmodule [Sub X] [Fintype n] {μ : n → X} {β : X}
    {M : Matrix n n R} (hM : M ∈ weightSubmodule R μ β) {b : n} {v w : n → R}
    (h : ∀ a, μ a - μ b = β → v a = w a) : (v ᵥ* M) b = (w ᵥ* M) b :=
  Finset.sum_congr rfl fun a _ ↦ by
    beta_reduce
    by_cases ha : μ a - μ b = β
    · rw [h a ha]
    · rw [mem_weightSubmodule.1 hM a b ha, mul_zero, mul_zero]

/-- A matrix of weight `β` carries the part of weight `i` of a vector to the part of weight
`β + i`. -/
theorem mulVec_indicator_of_mem_weightSubmodule [AddGroup X] [Fintype n] {μ : n → X} {β : X}
    {M : Matrix n n R} (hM : M ∈ weightSubmodule R μ β) (i : X) (v : n → R) :
    M *ᵥ (μ ⁻¹' {i}).indicator v = (μ ⁻¹' {β + i}).indicator (M *ᵥ v) := by
  ext a
  by_cases ha : a ∈ μ ⁻¹' {β + i}
  · rw [Set.indicator_of_mem ha]
    refine mulVec_congr_of_mem_weightSubmodule hM fun b hb ↦ Set.indicator_of_mem ?_ v
    rw [Set.mem_preimage, Set.mem_singleton_iff] at ha ⊢
    exact (add_right_inj β).1 ((sub_eq_iff_eq_add.1 hb).symm.trans ha)
  · rw [Set.indicator_of_notMem ha]
    refine (mulVec_congr_of_mem_weightSubmodule hM (w := 0) fun b hb ↦
      Set.indicator_of_notMem (fun hi ↦ ha ?_) v).trans (congr_fun (mulVec_zero M) a)
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hi ⊢
    rw [← hb, ← hi, sub_add_cancel]

/-- A matrix of weight `β`, acting on row vectors, carries the part of weight `i` to the part of
weight `-β + i`. -/
theorem indicator_vecMul_of_mem_weightSubmodule [AddGroup X] [Fintype n] {μ : n → X} {β : X}
    {M : Matrix n n R} (hM : M ∈ weightSubmodule R μ β) (i : X) (v : n → R) :
    (μ ⁻¹' {i}).indicator v ᵥ* M = (μ ⁻¹' {-β + i}).indicator (v ᵥ* M) := by
  ext b
  by_cases hb : b ∈ μ ⁻¹' {-β + i}
  · rw [Set.indicator_of_mem hb]
    refine vecMul_congr_of_mem_weightSubmodule hM fun a ha ↦ Set.indicator_of_mem ?_ v
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hb ⊢
    rw [sub_eq_iff_eq_add.1 ha, hb, add_neg_cancel_left]
  · rw [Set.indicator_of_notMem hb]
    refine (vecMul_congr_of_mem_weightSubmodule hM (w := 0) fun a ha ↦
      Set.indicator_of_notMem (fun hi ↦ hb ?_) v).trans (congr_fun (zero_vecMul M) b)
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hi ⊢
    rw [← hi, sub_eq_iff_eq_add.1 ha, neg_add_cancel_left]

/-- The rank-one matrix `z φ`, for a column vector `z` of weight `i` and a row vector `φ` of weight
`j`, has weight `i - j`. -/
theorem vecMulVec_mem_weightSubmodule [Sub X] {μ : n → X} {i j : X} {z φ : n → R}
    (hz : (μ ⁻¹' {i}).indicator z = z) (hφ : (μ ⁻¹' {j}).indicator φ = φ) :
    vecMulVec z φ ∈ weightSubmodule R μ (i - j) := by
  refine mem_weightSubmodule.2 fun a b hab ↦ ?_
  rw [vecMulVec_apply]
  by_cases ha : μ a = i
  · rw [← hφ, Set.indicator_of_notMem fun hb : μ b = j ↦ hab (by rw [ha, hb]), mul_zero]
  · rw [← hz, Set.indicator_of_notMem ha, zero_mul]

/-- A diagonal matrix has weight `0`. -/
theorem diagonal_mem_weightSubmodule_zero [AddGroup X] [DecidableEq n] (μ : n → X) (d : n → R) :
    diagonal d ∈ weightSubmodule R μ 0 :=
  mem_weightSubmodule.mpr fun a b h =>
    diagonal_apply_ne d fun hab => h (by rw [hab, sub_self])

/-- The identity matrix has weight `0`, and the weight of a product is the sum of the weights. -/
instance weightSubmodule.gradedMonoid [AddGroup X] [Fintype n] [DecidableEq n] (μ : n → X) :
    SetLike.GradedMonoid (weightSubmodule R μ) where
  one_mem := by
    rw [← diagonal_one]
    exact diagonal_mem_weightSubmodule_zero μ _
  mul_mem β γ M N hM hN := mem_weightSubmodule.mpr <|
    mul_apply_eq_zero_of_sub_ne_add μ β γ M N (mem_weightSubmodule.mp hM)
      (mem_weightSubmodule.mp hN)

/-- The `m`th power of a matrix of weight `1` has weight `m`. For a matrix of any weight `β`, the
`m`th power has weight `m • β` by `SetLike.pow_mem_graded`. -/
theorem pow_mem_weightSubmodule_natCast [AddGroupWithOne X] [Fintype n] [DecidableEq n]
    {μ : n → X} {M : Matrix n n R} (hM : M ∈ weightSubmodule R μ 1) (m : ℕ) :
    M ^ m ∈ weightSubmodule R μ m := by
  simpa using SetLike.pow_mem_graded m hM

/-- The inverse of a matrix of weight `β` has weight `-β`. -/
theorem inv_mem_weightSubmodule {S : Type*} [CommRing S] [AddGroup X] [Fintype n] [DecidableEq n]
    {μ : n → X} {β : X} {M : Matrix n n S} (hM : M ∈ weightSubmodule S μ β) :
    M⁻¹ ∈ weightSubmodule S μ (-β) := by
  by_cases h : IsUnit M.det
  · refine mem_weightSubmodule.2 fun a b hab ↦ ?_
    by_contra hM'
    -- `M` joins only equal degrees if the columns are given the degrees `β + μ j`
    have := eq_of_mul_eq_one_of_mul_eq_one_of_apply_ne_zero (gm := μ) (gn := fun j ↦ β + μ j)
      (fun i j hij ↦ sub_eq_iff_eq_add.1 (not_imp_comm.1 (mem_weightSubmodule.1 hM i j) hij))
      (mul_nonsing_inv M h) (nonsing_inv_mul M h) hM'
    exact hab (by rw [← this, sub_eq_add_neg, neg_add_rev, add_neg_cancel_left])
  · rw [nonsing_inv_apply_not_isUnit M h]
    exact zero_mem _

/-- For a matrix `M` of weight `β`, a row vector `φ` of weight `i` and a vector `z` of weight `j`,
the pairing `φ ⬝ᵥ M *ᵥ z` vanishes unless `i = β + j`. -/
theorem dotProduct_mulVec_eq_zero_of_mem_weightSubmodule [AddGroup X] [Fintype n] {μ : n → X}
    {β : X} {M : Matrix n n R} (hM : M ∈ weightSubmodule R μ β) {i j : X} {φ z : n → R}
    (hφ : (μ ⁻¹' {i}).indicator φ = φ) (hz : (μ ⁻¹' {j}).indicator z = z) (h : i ≠ β + j) :
    φ ⬝ᵥ (M *ᵥ z) = 0 := by
  rw [← hz, mulVec_indicator_of_mem_weightSubmodule hM, ← hφ, indicator_dotProduct,
    Set.indicator_indicator, ← Set.preimage_inter, Set.singleton_inter_eq_empty.2 h,
    Set.preimage_empty, Set.indicator_empty', dotProduct_zero]

/-- Let `M` be a matrix of weight `β` over a commutative ring. If at least as many coordinates
have weight `β + i` as weight `i` and `M` kills a nonzero vector of weight `i`, then some nonzero
row vector of weight `β + i` vanishes on the image of `M`. -/
theorem exists_vecMul_eq_zero_of_mem_weightSubmodule {S : Type*} [CommRing S]
    [AddGroup X] [DecidableEq X] [Fintype n] {μ : n → X} {β : X} {M : Matrix n n S}
    (hM : M ∈ weightSubmodule S μ β) {i : X}
    (hd : Fintype.card {x // μ x = i} ≤ Fintype.card {x // μ x = β + i}) {u : n → S}
    (hu : (μ ⁻¹' {i}).indicator u = u) (hu0 : u ≠ 0) (hMu : M *ᵥ u = 0) :
    ∃ φ : n → S, φ ≠ 0 ∧ (μ ⁻¹' {β + i}).indicator φ = φ ∧ φ ᵥ* M = 0 := by
  classical
  replace hu (x) (hx : μ x ≠ i) : u x = 0 := by
    rw [← hu, Set.indicator_of_notMem (by rwa [Set.mem_preimage, Set.mem_singleton_iff])]
  let N : Matrix {x // μ x = β + i} {x // μ x = i} S := M.submatrix (↑) (↑)
  have hNu : (N *ᵥ fun x ↦ u x) = 0 := by
    ext x
    refine Eq.trans ?_ (congr_fun hMu x)
    simp only [mulVec, dotProduct, N, submatrix_apply]
    exact Fintype.sum_of_injective _ Subtype.val_injective _ (fun y ↦ M x y * u y)
      (fun y hy ↦ by rw [hu y (by simpa using hy), mul_zero]) fun _ ↦ rfl
  obtain ⟨φ, hφN, hφ⟩ : ∃ φ, φ ᵥ* N = 0 ∧ φ ≠ 0 := by
    by_contra! h
    have h0 := mulVec_injective_of_vecMul_injective hd
      ((injective_iff_map_eq_zero N.vecMulLinear).2 h) (hNu.trans (mulVec_zero N).symm)
    refine hu0 (funext fun x ↦ ?_)
    by_cases hx : μ x = i
    · exact congr_fun h0 ⟨x, hx⟩
    · exact hu x hx
  refine ⟨fun x ↦ if h : μ x = β + i then φ ⟨x, h⟩ else 0, fun h ↦ hφ ?_,
    Set.indicator_eq_self.2 fun x hx ↦ ?_, ?_⟩
  · ext x
    simpa [x.property] using congr_fun h x
  · by_contra h
    exact hx (dite_eq_right h)
  · ext y
    rw [Pi.zero_apply]
    by_cases hy : μ y = i
    · refine Eq.trans ?_ (congr_fun hφN ⟨y, hy⟩)
      simp only [vecMul, dotProduct, N, submatrix_apply]
      exact (Fintype.sum_of_injective _ Subtype.val_injective _ _
        (fun x hx ↦ by rw [dite_eq_right (by simpa using hx), zero_mul])
        fun x ↦ by rw [dite_eq_left x.property]).symm
    · refine Finset.sum_eq_zero fun x _ ↦ ?_
      beta_reduce
      split_ifs with hx
      · rw [mem_weightSubmodule.1 hM x y fun h ↦ hy ?_, mul_zero]
        exact add_left_cancel ((sub_eq_iff_eq_add.1 h).symm.trans hx)
      · rw [zero_mul]

/-- Let `p` be an additive map from the weights to `ℤ`. For `q ≠ 0`, conjugation by the diagonal
matrix with entries `q^(p (μ a))` scales a matrix of weight `β` by `q^(p β)`. -/
theorem diagonal_mul_mul_diagonal_of_mem_weightSubmodule {K : Type*} [Semifield K] {q : K}
    (hq : q ≠ 0) [AddCommGroup X] [Fintype n] [DecidableEq n] {μ : n → X} (p : X →+ ℤ) {β : X}
    {M : Matrix n n K} (hM : M ∈ weightSubmodule K μ β) :
    diagonal (fun a => q ^ p (μ a)) * M * diagonal (fun a => q ^ (-p (μ a))) = q ^ p β • M := by
  ext a b
  rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases h : M a b = 0
  · simp [h]
  · rw [mem_weightSubmodule_iff_eq_add.mp hM a b h, map_add, mul_right_comm, ← zpow_add₀ hq,
      add_neg_cancel_comm]

/-- Let the coordinates have degrees `d`. Homogeneous vectors `V`, the columns of a matrix, with
dual homogeneous linear forms `Ψ`, `Ψ * V = 1`, can be completed by homogeneous vectors `U` and
homogeneous linear forms `Φ` to a basis and its dual basis. -/
theorem exists_homogeneous_complement_of_mul_eq_one {K X ι : Type*} {n : Type v} [Field K]
    [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] {d : n → X} {d₀ : ι → X}
    {V : Matrix n ι K} {Ψ : Matrix ι n K} (hV : ∀ z s, d z ≠ d₀ s → V z s = 0)
    (hΨ : ∀ s z, d z ≠ d₀ s → Ψ s z = 0) (hΨV : Ψ * V = 1) :
    ∃ (κ : Type v) (_ : Fintype κ) (_ : DecidableEq κ) (d₁ : κ → X) (U : Matrix n κ K)
      (Φ : Matrix κ n K), (∀ z w, d z ≠ d₁ w → U z w = 0) ∧ (∀ w z, d z ≠ d₁ w → Φ w z = 0) ∧
        Ψ * U = 0 ∧ Φ * V = 0 ∧ Φ * U = 1 ∧ V * Ψ + U * Φ = 1 := by
  classical
  -- the projection `Q = 1 - V Ψ` along the span of `V` is homogeneous
  let Q : Matrix n n K := 1 - V * Ψ
  have hQ (a b : n) (hab : d a ≠ d b) : Q a b = 0 := by
    simp only [Q, Matrix.sub_apply]
    rw [one_apply_ne fun h ↦ hab (congrArg d h), zero_sub, neg_eq_zero, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases ha : d a = d₀ s
    · rw [hΨ s b fun hb ↦ hab (ha.trans hb.symm), mul_zero]
    · rw [hV a s ha, zero_mul]
  have hΨQ : Ψ * Q = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hΨV, Matrix.mul_one, Matrix.one_mul, sub_self]
  have hQV : Q * V = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hΨV, Matrix.mul_one, Matrix.one_mul, sub_self]
  have hQQ : IsIdempotentElem Q := .one_sub <| by
    rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc Ψ, hΨV, Matrix.one_mul]
  obtain ⟨κ, _, _, a, Φ, hUΦ, hΦU⟩ := exists_submatrix_mul_eq_of_isIdempotentElem hQQ
  have hUQ : Q.submatrix id a = Q * Q.submatrix id a := by
    rw [← congrArg (· * Q.submatrix id a) hUΦ, Matrix.mul_assoc, hΦU, Matrix.mul_one]
  have hΦQ : Φ = Φ * Q := by rw [← hUΦ, ← Matrix.mul_assoc, hΦU, Matrix.one_mul]
  have hΨU : Ψ * Q.submatrix id a = 0 := by rw [hUQ, ← Matrix.mul_assoc, hΨQ, Matrix.zero_mul]
  have hΦV : Φ * V = 0 := by rw [hΦQ, Matrix.mul_assoc, hQV, Matrix.mul_zero]
  have hVU : V * Ψ + Q.submatrix id a * Φ = 1 := by rw [hUΦ, add_sub_cancel]
  refine ⟨κ, inferInstance, inferInstance, d ∘ a, Q.submatrix id a, Φ, fun z w ↦ hQ z (a w),
    fun w z h ↦ ?_, hΨU, hΦV, hΦU, hVU⟩
  -- the matrix with rows `Ψ` and `Φ` is the inverse of the homogeneous matrix with columns `V`, `U`
  by_contra hw
  refine h (eq_of_mul_eq_one_of_mul_eq_one_of_apply_ne_zero (gm := d) (gn := Sum.elim d₀ (d ∘ a))
    (A := fromCols V (Q.submatrix id a)) (N := fromRows Ψ Φ) (j := .inr w) ?_ ?_ ?_ hw).symm
  · rintro z (s | w) hz
    · exact not_imp_comm.1 (hV z s) hz
    · exact not_imp_comm.1 (hQ z (a w)) hz
  · rw [fromCols_mul_fromRows, hVU]
  · rw [fromRows_mul_fromCols, hΨV, hΨU, hΦV, hΦU, fromBlocks_one]

end Matrix
