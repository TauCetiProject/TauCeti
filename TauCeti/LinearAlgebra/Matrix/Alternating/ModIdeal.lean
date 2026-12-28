/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IdealEntries
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# Matrices alternating modulo an ideal

A square matrix `N` over a commutative semiring is *alternating modulo an ideal* `I`
(`Matrix.IsAltMod`) when its diagonal entries and its symmetric sums `N i j + N j i` lie in `I`.
Then the quadratic expression `xᵀ N x` lies in `I` for every vector `x`
(`Matrix.IsAltMod.dotProduct_mulVec_mem`), and `Pᵀ N P` is again alternating modulo `I` for every
matrix `P`, square or not (`Matrix.IsAltMod.transpose_mul_mul`). Over a commutative ring the
converse holds (`Matrix.isAltMod_iff_forall_dotProduct_mulVec_mem`), and modulo `⊥` it says
exactly that the quadratic form `x ↦ xᵀ N x` vanishes (`Matrix.isAltMod_bot_iff`).

This is the condition that cuts the orthogonal group scheme of a quadratic form out of `GLₙ` in
every characteristic: `g` preserves the form with coefficient matrix `M` exactly when
`gᵀ M g - M` is alternating, which is weaker than `gᵀ M g = M` when `M` is not symmetric.

## Main declarations

* `Matrix.IsAltMod`: alternating modulo an ideal, with `Matrix.isAltMod_iff`,
  `Matrix.IsAltMod.of_mem`, `Matrix.IsAltMod.diag_mem` and `Matrix.IsAltMod.add_transpose_mem`.
* `Matrix.IsAltMod.sum_mul_mul_mem` and `Matrix.IsAltMod.dotProduct_mulVec_mem`: the quadratic
  expression of such a matrix lies in the ideal.
* `Matrix.isAltMod_iff_forall_dotProduct_mulVec_mem`: the converse, over a commutative ring.
* `Matrix.transpose_mul_mul_add_transpose`: framing `N ↦ Pᵀ N P` commutes with `N ↦ N + Nᵀ`.
* `Matrix.IsAltMod.transpose_mul_mul`: stability under framing `N ↦ Pᵀ N P`.
* `Matrix.IsAltMod.map`: stability under a ring morphism carrying the ideal into another.
* `Matrix.altRelationSet`: the diagonal entries and symmetric sums, which generate the smallest
  ideal modulo which the matrix is alternating (`Matrix.span_altRelationSet_le_iff`), with
  `Matrix.mem_altRelationSet_iff`, `Matrix.finite_altRelationSet`, `Matrix.image_altRelationSet`
  and `Matrix.IsAltMod.apply_mem_of_map`.
* `Matrix.formCoeff`: the linear map sending `N` to the coefficients of its quadratic form, with
  `Matrix.isAltMod_iff_forall_formCoeff_mem`: `N` is alternating modulo `I` exactly when these lie
  in `I`; `Matrix.formCoeff_eq_zero_iff` is the case `⊥`.
* `Matrix.isAltMod_bot_iff`: alternating modulo `⊥` means the quadratic form vanishes.
* `Matrix.isAltMod_bot_map_mk_iff`: alternating modulo `I` means alternating over the quotient ring.
* `Matrix.IsAltMod.exists_eq_add_sub_transpose`: a matrix alternating modulo `I` is the sum of a
  matrix with entries in `I` and a matrix `Z - Zᵀ`.
* `Matrix.IsAltMod.transpose_mul_add_transpose_mul`: a matrix carrying one quadratic form to another
  carries the polar Gram matrices to each other.
* `Matrix.mul_mul_transpose_apply_self`: congruence `x ↦ h * x * hᵀ` by any matrix `h` keeps the
  diagonal of an alternating matrix (`xᵀ = -x` with zero diagonal) zero.
-/

public section

open scoped Matrix

namespace Matrix

variable {ι κ S : Type*}

section CommSemiring

variable [CommSemiring S]

/-- A square matrix is **alternating modulo an ideal** `I` when its diagonal entries and its
symmetric sums `N i j + N j i` lie in `I`. For finite `ι` over a commutative ring this says that
`xᵀ N x ∈ I` for every vector `x` (`Matrix.isAltMod_iff_forall_dotProduct_mulVec_mem`). -/
def IsAltMod (I : Ideal S) (N : Matrix ι ι S) : Prop :=
  (∀ i, N i i ∈ I) ∧ ∀ i j, N i j + N j i ∈ I

/-- Unfolding `Matrix.IsAltMod`: the diagonal entries and the symmetric sums lie in the ideal. -/
theorem isAltMod_iff {I : Ideal S} {N : Matrix ι ι S} :
    IsAltMod I N ↔ (∀ i, N i i ∈ I) ∧ ∀ i j, N i j + N j i ∈ I :=
  Iff.rfl

/-- Framing commutes with symmetrization: the sum of `Pᵀ N P` and its transpose is
`Pᵀ (N + Nᵀ) P`, for any matrix `P`, square or not. -/
theorem transpose_mul_mul_add_transpose [Fintype ι] (N : Matrix ι ι S) (P : Matrix ι κ S) :
    Pᵀ * N * P + (Pᵀ * N * P)ᵀ = Pᵀ * (N + Nᵀ) * P := by
  simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

namespace IsAltMod

variable {I J : Ideal S} {N N' : Matrix ι ι S}

/-- A matrix whose diagonal entries and symmetric sums lie in `I` is alternating modulo `I`. -/
theorem of_mem (hdiag : ∀ i, N i i ∈ I) (hsum : ∀ i j, N i j + N j i ∈ I) : IsAltMod I N :=
  ⟨hdiag, hsum⟩

/-- The diagonal entries of a matrix alternating modulo `I` lie in `I`. -/
theorem diag_mem (hN : IsAltMod I N) (i : ι) : N i i ∈ I :=
  hN.1 i

/-- The symmetric sums `N i j + N j i` of a matrix alternating modulo `I` lie in `I`. -/
theorem add_transpose_mem (hN : IsAltMod I N) (i j : ι) : N i j + N j i ∈ I :=
  hN.2 i j

/-- The zero matrix is alternating modulo every ideal. -/
theorem zero : IsAltMod I (0 : Matrix ι ι S) :=
  of_mem (fun _ => by simp) fun _ _ => by simp

/-- The quadratic expression `Σᵢ Σⱼ aᵢ aⱼ Nᵢⱼ` of a matrix alternating modulo `I` lies in `I`. -/
theorem sum_mul_mul_mem [Fintype ι] (hN : IsAltMod I N) (a : ι → S) :
    ∑ i, ∑ j, a i * a j * N i j ∈ I := by
  classical
  suffices h : ∀ s : Finset ι, ∑ i ∈ s, ∑ j ∈ s, a i * a j * N i j ∈ I from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    -- Split off the row and the column of the new index `k`.
    have hsplit : ∑ i ∈ insert k s, ∑ j ∈ insert k s, a i * a j * N i j =
        a k * a k * N k k + ∑ j ∈ s, a k * a j * (N k j + N j k) +
          ∑ i ∈ s, ∑ j ∈ s, a i * a j * N i j := by
      simp only [Finset.sum_insert hk, Finset.sum_add_distrib, mul_add]
      have hcol : ∑ i ∈ s, a i * a k * N i k = ∑ j ∈ s, a k * a j * N j k :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hcol]
      ring
    rw [hsplit]
    exact add_mem (add_mem (I.mul_mem_left _ (hN.diag_mem k))
      (Ideal.sum_mem _ fun j _ => I.mul_mem_left _ (hN.add_transpose_mem k j))) ih

/-- The quadratic expression `xᵀ N x` of a matrix alternating modulo `I` lies in `I`. -/
theorem dotProduct_mulVec_mem [Fintype ι] (hN : IsAltMod I N) (x : ι → S) :
    x ⬝ᵥ (N *ᵥ x) ∈ I := by
  have hform : x ⬝ᵥ (N *ᵥ x) = ∑ i, ∑ j, x i * x j * N i j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  exact hform ▸ hN.sum_mul_mul_mem x

/-- A matrix alternating modulo `I` stays so when framed by any matrix, square or not:
`Pᵀ N P`. -/
theorem transpose_mul_mul [Fintype ι] (hN : IsAltMod I N) (P : Matrix ι κ S) :
    IsAltMod I (Pᵀ * N * P) := by
  refine of_mem (fun k => ?_) fun k l => ?_
  · -- The diagonal entry at `k` is the quadratic expression at the `k`-th column of `P`.
    convert hN.dotProduct_mulVec_mem (P.col k) using 1
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Matrix.col_apply]
  · rw [← transpose_apply (Pᵀ * N * P) k l, ← Matrix.add_apply, transpose_mul_mul_add_transpose]
    exact Matrix.mul_mul_apply_mem (fun i j => hN.add_transpose_mem i j) _ _ k l

/-- The sum of two matrices alternating modulo `I` is alternating modulo `I`. -/
theorem add (hN : IsAltMod I N) (hN' : IsAltMod I N') : IsAltMod I (N + N') :=
  of_mem (fun i => by simpa using add_mem (hN.diag_mem i) (hN'.diag_mem i))
    fun i j => by
      rw [Matrix.add_apply, Matrix.add_apply, add_add_add_comm]
      exact add_mem (hN.add_transpose_mem i j) (hN'.add_transpose_mem i j)

/-- A multiple `c • N` of a matrix alternating modulo `I` is alternating modulo `I`. -/
theorem smul (hN : IsAltMod I N) (c : S) : IsAltMod I (c • N) :=
  of_mem (fun i => by simpa using I.mul_mem_left c (hN.diag_mem i))
    fun i j => by
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_add]
      exact I.mul_mem_left c (hN.add_transpose_mem i j)

/-- Being alternating modulo an ideal is inherited by every larger ideal. -/
theorem mono (hIJ : I ≤ J) (hN : IsAltMod I N) : IsAltMod J N :=
  of_mem (fun i => hIJ (hN.diag_mem i)) fun i j => hIJ (hN.add_transpose_mem i j)

/-- A ring morphism carrying `I` into `J` carries matrices alternating modulo `I` to matrices
alternating modulo `J`. -/
theorem map {T F : Type*} [CommSemiring T] [FunLike F S T] [RingHomClass F S T] {J : Ideal T}
    (hN : IsAltMod I N) (f : F) (hIJ : I.map (f : S →+* T) ≤ J) : IsAltMod J (N.map f) :=
  of_mem (fun i => hIJ (Ideal.mem_map_of_mem (f : S →+* T) (hN.diag_mem i)))
    fun i j => by
      rw [Matrix.map_apply, Matrix.map_apply, ← map_add]
      exact hIJ (Ideal.mem_map_of_mem (f : S →+* T) (hN.add_transpose_mem i j))

end IsAltMod

/-- **The alternating relations** of a square matrix `N`: its diagonal entries `N i i` and its
symmetric sums `N i j + N j i`. They generate the smallest ideal modulo which `N` is alternating
(`Matrix.span_altRelationSet_le_iff`). -/
def altRelationSet (N : Matrix ι ι S) : Set S :=
  Set.range (fun i => N i i) ∪ Set.range fun ij : ι × ι => N ij.1 ij.2 + N ij.2 ij.1

/-- The alternating relations are the diagonal entries and the symmetric sums. -/
theorem altRelationSet_def (N : Matrix ι ι S) :
    N.altRelationSet =
      Set.range (fun i => N i i) ∪ Set.range fun ij : ι × ι => N ij.1 ij.2 + N ij.2 ij.1 := by
  rw [altRelationSet]

/-- An alternating relation of `N` is a diagonal entry `N i i` or a symmetric sum
`N i j + N j i`. -/
@[simp]
theorem mem_altRelationSet_iff {N : Matrix ι ι S} {x : S} :
    x ∈ N.altRelationSet ↔ (∃ i, N i i = x) ∨ ∃ i j, N i j + N j i = x := by
  rw [altRelationSet_def, Set.mem_union, Set.mem_range, Set.mem_range, Prod.exists]

/-- The set of alternating relations of a matrix with finitely many entries is finite. -/
theorem finite_altRelationSet [Finite ι] (N : Matrix ι ι S) : N.altRelationSet.Finite := by
  rw [altRelationSet_def]
  exact (Set.finite_range _).union (Set.finite_range _)

/-- The image of the alternating relations of `N` under a ring morphism `f` is the set of
alternating relations of `N.map f`. -/
theorem image_altRelationSet {T F : Type*} [CommSemiring T] [FunLike F S T]
    [RingHomClass F S T] (f : F) (N : Matrix ι ι S) :
    f '' N.altRelationSet = (N.map f).altRelationSet := by
  rw [altRelationSet_def, altRelationSet_def, Set.image_union, ← Set.range_comp,
    ← Set.range_comp]
  congr 1
  exact congrArg Set.range (funext fun ij => map_add f _ _)

/-- An ideal contains the alternating relations of `N` exactly when `N` is alternating modulo
it. -/
theorem span_altRelationSet_le_iff {I : Ideal S} {N : Matrix ι ι S} :
    Ideal.span N.altRelationSet ≤ I ↔ IsAltMod I N := by
  rw [Ideal.span_le]
  refine ⟨fun h => IsAltMod.of_mem (fun i => h (Or.inl ⟨i, rfl⟩))
    fun i j => h (Or.inr ⟨(i, j), rfl⟩), ?_⟩
  rintro h _ (⟨i, rfl⟩ | ⟨ij, rfl⟩)
  · exact h.diag_mem i
  · exact h.add_transpose_mem ij.1 ij.2

/-- A matrix is alternating modulo the ideal its alternating relations generate. -/
theorem isAltMod_span_altRelationSet (N : Matrix ι ι S) :
    IsAltMod (Ideal.span N.altRelationSet) N :=
  span_altRelationSet_le_iff.mp le_rfl

/-- If a ring morphism makes the image of `N` alternating modulo `J`, it carries every
alternating relation of `N` into `J`. -/
theorem IsAltMod.apply_mem_of_map {T F : Type*} [CommSemiring T] [FunLike F S T]
    [RingHomClass F S T] {f : F} {J : Ideal T} {N : Matrix ι ι S} (h : IsAltMod J (N.map f))
    {x : S} (hx : x ∈ N.altRelationSet) : f x ∈ J := by
  -- `N` is alternating modulo the preimage of `J`, which therefore contains every relation.
  have hcomap : IsAltMod (J.comap (f : S →+* T)) N :=
    IsAltMod.of_mem (fun i => Ideal.mem_comap.mpr (h.diag_mem i)) fun i j => by
      simpa only [Ideal.mem_comap, RingHom.coe_coe, Matrix.map_apply, map_add] using
        h.add_transpose_mem i j
  exact Ideal.mem_comap.mp (span_altRelationSet_le_iff.mpr hcomap (Ideal.subset_span hx))

section FormCoeff

variable [DecidableEq ι]

/-- The coefficients of the quadratic form `x ↦ xᵀ N x` of a square matrix `N`, as a linear map in
`N`: the entries `N i i`, and the sums `N i j + N j i` for `i ≠ j`. -/
def formCoeff : Matrix ι ι S →ₗ[S] ι × ι → S where
  toFun N p := if p.1 = p.2 then N p.1 p.1 else N p.1 p.2 + N p.2 p.1
  map_add' N N' := by
    ext p
    simp only [Matrix.add_apply, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c N := by
    ext p
    simp only [Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

/-- The coefficient of `N` at `(i, j)` is `N i i` if `i = j`, and `N i j + N j i` otherwise. -/
theorem formCoeff_apply (N : Matrix ι ι S) (p : ι × ι) :
    formCoeff N p = if p.1 = p.2 then N p.1 p.1 else N p.1 p.2 + N p.2 p.1 :=
  (rfl)

/-- A matrix is alternating modulo `I` exactly when the coefficients of its quadratic form lie in
`I`. -/
theorem isAltMod_iff_forall_formCoeff_mem {I : Ideal S} {N : Matrix ι ι S} :
    IsAltMod I N ↔ ∀ p, formCoeff N p ∈ I := by
  simp only [Prod.forall, formCoeff_apply]
  refine ⟨fun h i j ↦ ?_, fun h ↦ .of_mem (fun i ↦ by simpa using h i i) fun i j ↦ ?_⟩
  · split_ifs
    exacts [h.diag_mem i, h.add_transpose_mem i j]
  · by_cases hij : i = j
    · subst hij
      have hi : N i i ∈ I := by simpa using h i i
      exact add_mem hi hi
    · simpa [hij] using h i j

/-- The alternating matrices are the kernel of `Matrix.formCoeff`. -/
theorem formCoeff_eq_zero_iff {N : Matrix ι ι S} : formCoeff N = 0 ↔ IsAltMod ⊥ N := by
  simp only [isAltMod_iff_forall_formCoeff_mem, Ideal.mem_bot, funext_iff, Pi.zero_apply]

/-- The coefficients of the quadratic form are compatible with ring morphisms. -/
theorem formCoeff_map {T F : Type*} [CommSemiring T] [FunLike F S T] [RingHomClass F S T] (f : F)
    (N : Matrix ι ι S) : formCoeff (N.map f) = f ∘ formCoeff N := by
  ext p
  simp only [formCoeff_apply, map_apply, Function.comp_apply, apply_ite f, map_add]

end FormCoeff

end CommSemiring

section CommRing

variable [CommRing S]

/-- The negative of a matrix alternating modulo `I` is alternating modulo `I`. -/
theorem IsAltMod.neg {I : Ideal S} {N : Matrix ι ι S} (hN : IsAltMod I N) : IsAltMod I (-N) :=
  IsAltMod.of_mem (fun i => by simpa using neg_mem (hN.diag_mem i))
    fun i j => by
      rw [Matrix.neg_apply, Matrix.neg_apply, ← neg_add]
      exact neg_mem (hN.add_transpose_mem i j)

/-- A matrix is alternating modulo `I` exactly when its quadratic expression `xᵀ N x` lies in `I`
for every vector `x`. -/
theorem isAltMod_iff_forall_dotProduct_mulVec_mem [Fintype ι] {I : Ideal S}
    (N : Matrix ι ι S) : IsAltMod I N ↔ ∀ x : ι → S, x ⬝ᵥ (N *ᵥ x) ∈ I := by
  classical
  have hsingle (i j : ι) : (Pi.single i 1 : ι → S) ⬝ᵥ (N *ᵥ Pi.single j 1) = N i j := by
    simp
  refine ⟨fun h x => h.dotProduct_mulVec_mem x, fun h => IsAltMod.of_mem
    (fun i => hsingle i i ▸ h _) fun i j => ?_⟩
  -- Test on `eᵢ + eⱼ` and cancel the two diagonal terms.
  have hij := h (Pi.single i 1 + Pi.single j 1)
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsingle] at hij
  have hsum : N i j + N j i = (N i i + N j i + (N i j + N j j)) - N i i - N j j := by ring
  rw [hsum]
  exact sub_mem (sub_mem hij (hsingle i i ▸ h _)) (hsingle j j ▸ h _)

/-- A matrix is alternating modulo `⊥` exactly when its quadratic form `x ↦ xᵀ N x` vanishes. -/
theorem isAltMod_bot_iff [Fintype ι] (N : Matrix ι ι S) :
    IsAltMod ⊥ N ↔ ∀ x : ι → S, x ⬝ᵥ (N *ᵥ x) = 0 := by
  simp only [isAltMod_iff_forall_dotProduct_mulVec_mem, Ideal.mem_bot]

/-- A matrix `Z - Zᵀ` is alternating modulo every ideal. -/
theorem isAltMod_sub_transpose (I : Ideal S) (Z : Matrix ι ι S) : IsAltMod I (Z - Zᵀ) :=
  .of_mem (fun i ↦ by simp) fun i j ↦ by simp

/-- A difference of matrices alternating modulo `I` is alternating modulo `I`. -/
theorem IsAltMod.sub {I : Ideal S} {N N' : Matrix ι ι S} (hN : IsAltMod I N)
    (hN' : IsAltMod I N') : IsAltMod I (N - N') := by
  rw [sub_eq_add_neg]
  exact hN.add hN'.neg

/-- The image of a matrix in `S ⧸ I` is alternating exactly when the matrix is alternating modulo
`I`. -/
theorem isAltMod_bot_map_mk_iff {I : Ideal S} {N : Matrix ι ι S} :
    IsAltMod ⊥ (N.map (Ideal.Quotient.mk I)) ↔ IsAltMod I N := by
  simp only [isAltMod_iff, map_apply, ← map_add, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]

/-- **A matrix alternating modulo `I` is the sum of a matrix with entries in `I` and a matrix
`Z - Zᵀ`.** -/
theorem IsAltMod.exists_eq_add_sub_transpose [Finite ι] {I : Ideal S} {N : Matrix ι ι S}
    (hN : IsAltMod I N) :
    ∃ C Z : Matrix ι ι S, (∀ i j, C i j ∈ I) ∧ N = C + (Z - Zᵀ) := by
  classical
  have := Fintype.ofFinite ι
  -- Over `S ⧸ I` the matrix is the Gram matrix of an alternating form, so it is `Y - Yᵀ`; lift `Y`.
  have halt : (N.map (Ideal.Quotient.mk I)).toBilin'.IsAlt := fun x ↦ by
    rw [toBilin'_apply']
    exact (isAltMod_bot_iff _).mp (isAltMod_bot_map_mk_iff.mpr hN) x
  obtain ⟨Y, hY⟩ :=
    LinearMap.BilinForm.exists_toMatrix_eq_sub_transpose_of_isAlt (Pi.basisFun (S ⧸ I) ι) halt
  rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin'] at hY
  choose Z hZ using fun i j ↦ Ideal.Quotient.mk_surjective (Y i j)
  refine ⟨N - (of Z - (of Z)ᵀ), of Z, fun i j ↦ ?_, (sub_add_cancel _ _).symm⟩
  have h := congrFun₂ hY i j
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simpa [hZ, sub_eq_zero] using h

/-- If `W` carries the quadratic form of `M'` to that of `M`, it carries the polar Gram matrix
`M' + M'ᵀ` to `M + Mᵀ`. -/
theorem IsAltMod.transpose_mul_add_transpose_mul [Fintype ι] {M' : Matrix ι ι S}
    {M : Matrix κ κ S} {W : Matrix ι κ S} (h : IsAltMod ⊥ (Wᵀ * M' * W - M)) :
    Wᵀ * (M' + M'ᵀ) * W = M + Mᵀ := by
  rw [← transpose_mul_mul_add_transpose]
  ext i j
  have hij := h.add_transpose_mem i j
  rw [Matrix.add_apply, Matrix.add_apply, transpose_apply, transpose_apply]
  rw [Ideal.mem_bot, Matrix.sub_apply, Matrix.sub_apply] at hij
  linear_combination hij

/-- **Congruence preserves alternating matrices**: if `xᵀ = -x` and `x` has zero diagonal, then
`h * x * hᵀ` has zero diagonal, for any matrix `h`, square or not. This is the case `⊥` of
`Matrix.IsAltMod.transpose_mul_mul`. -/
theorem mul_mul_transpose_apply_self [Fintype ι] (h : Matrix κ ι S) {x : Matrix ι ι S}
    (hx : xᵀ = -x) (hx₀ : ∀ i, x i i = 0) (k : κ) : (h * x * hᵀ) k k = 0 := by
  have hx' : IsAltMod ⊥ x := isAltMod_iff.mpr ⟨fun i ↦ by simp [hx₀], fun i j ↦ by
    simpa [Ideal.mem_bot, add_eq_zero_iff_eq_neg] using congrFun (congrFun hx j) i⟩
  simpa [Ideal.mem_bot] using (hx'.transpose_mul_mul hᵀ).diag_mem k

end CommRing

end Matrix
