/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.CartanCompanion
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Basic
public import TauCeti.Data.List.Attach
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic

import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Mutation of matrices that are block diagonal along a map

Let `b : K → ι` and let `B : Matrix K K ℤ` vanish between distinct fibres of `b`, so that `B` is
block diagonal with diagonal blocks `B.submatrix val val` on the fibres `{i // b i = c}`. Matrix
mutation keeps `B` block diagonal along `b`, and each block mutates independently: restricting
`matrixMutationWord B w` to a fibre is mutating the block along the letters of `w` in that fibre
(`List.subtype`). Conversely, when only finitely many fibres are nonempty, mutation words on the
blocks assemble into a single mutation word.

Hence finite type reduces to the blocks: on a finite index type, `B.cartanCompanion` is of finite
type if and only if the Cartan companion of every block is, and some matrix in the mutation class
of `B` has a finite-type Cartan companion if and only if the index type is finite and the same
holds for every block. Two block-diagonal matrices whose blocks are pairwise related by mutation
and simultaneous relabelling, along an equivalence of the fibre indices, are themselves related by
mutation and simultaneous relabelling.

The connected components of the diagram of a skew-symmetrizable matrix are the motivating
example of such a map `b`; nothing here uses skew-symmetrizability.

## Main results

* `TauCeti.matrixMutationWord_apply_eq_zero_of_ne`: mutation keeps `B` block diagonal along `b`.
* `TauCeti.submatrix_matrixMutationWord_fiber`: restricting a mutated matrix to a fibre is mutating
  the block along the restricted word.
* `TauCeti.exists_matrixMutationWord_forall_fiber`: mutation words on the blocks assemble into one
  mutation word.
* `TauCeti.isFiniteType_cartanCompanion_iff_forall_fiber` and
  `TauCeti.exists_isFiniteType_cartanCompanion_iff_finite_and_forall_fiber`: finite type reduces to
  the blocks.
* `TauCeti.exists_equiv_matrixMutationWord_eq_of_forall_fiber`: blockwise relabelled mutation
  equivalence gives relabelled mutation equivalence.
-/

public section

open Matrix

namespace TauCeti

variable {K ι : Type*} [DecidableEq K] {b : K → ι} {B : Matrix K K ℤ}

section Mutation

/-- Mutation keeps a matrix block diagonal along `b`. -/
theorem matrixMutation_apply_eq_zero_of_ne (hB : ∀ i j, b i ≠ b j → B i j = 0) (k : K) {i j : K}
    (hij : b i ≠ b j) : matrixMutation (Function.Embedding.refl K) B k i j = 0 := by
  obtain rfl | hik := eq_or_ne i k
  · exact (matrixMutation_apply_row (row := Function.Embedding.refl K) (B := B) j).trans
      (neg_eq_zero.mpr (hB _ _ hij))
  obtain rfl | hjk := eq_or_ne j k
  · rw [matrixMutation_apply_col, hB _ _ hij, neg_zero]
  by_cases hbk : b i = b k
  · rw [matrixMutation_apply_of_apply_row_eq_zero hjk (hB _ _ (hbk ▸ hij)), hB _ _ hij]
  · rw [matrixMutation_apply_of_apply_col_eq_zero hik (hB _ _ hbk), hB _ _ hij]

/-- Mutation words keep a matrix block diagonal along `b`. -/
theorem matrixMutationWord_apply_eq_zero_of_ne (hB : ∀ i j, b i ≠ b j → B i j = 0) (w : List K)
    {i j : K} (hij : b i ≠ b j) : matrixMutationWord (Function.Embedding.refl K) B w i j = 0 := by
  induction w generalizing B with
  | nil => exact (matrixMutationWord_nil _ B).symm ▸ hB _ _ hij
  | cons k w ih =>
    rw [matrixMutationWord_cons]
    exact ih fun _ _ ↦ matrixMutation_apply_eq_zero_of_ne hB k

/-- Mutating at `k` outside the fibre `c` does not change the block on that fibre. -/
private theorem submatrix_matrixMutation_fiber_of_ne (hB : ∀ i j, b i ≠ b j → B i j = 0)
    {c : ι} {k : K} (hk : b k ≠ c) :
    (matrixMutation (Function.Embedding.refl K) B k).submatrix
        (Subtype.val : {i // b i = c} → K) (Subtype.val : {i // b i = c} → K) =
      B.submatrix (Subtype.val : {i // b i = c} → K) (Subtype.val : {i // b i = c} → K) := by
  ext i j
  have hik : i.val ≠ k := fun h ↦ hk (h ▸ i.property)
  exact matrixMutation_apply_of_apply_col_eq_zero hik
    (hB _ _ fun h ↦ hk (h ▸ i.property)) j.val

/-- **Mutating a block-diagonal matrix mutates each block.** Restricting
`matrixMutationWord B w` to the fibre `c` is mutating the block on that fibre along the letters
of `w` lying in it. -/
theorem submatrix_matrixMutationWord_fiber [DecidableEq ι] (hB : ∀ i j, b i ≠ b j → B i j = 0)
    (c : ι) (w : List K) :
    (matrixMutationWord (Function.Embedding.refl K) B w).submatrix
        (Subtype.val : {i // b i = c} → K) Subtype.val =
      matrixMutationWord (Function.Embedding.refl _) (B.submatrix Subtype.val Subtype.val)
        (w.subtype (b · = c)) := by
  induction w generalizing B with
  | nil => simp
  | cons k w ih =>
    rw [matrixMutationWord_cons, ih fun _ _ ↦ matrixMutation_apply_eq_zero_of_ne hB k,
      List.subtype_cons]
    split_ifs with hk
    · rw [matrixMutationWord_cons, matrixMutation_submatrix (row := Function.Embedding.refl K)
        (row' := Function.Embedding.refl _) (f := Subtype.val) (g := Subtype.val)
        Subtype.val_injective (fun _ ↦ rfl) B ⟨k, hk⟩]
    · rw [submatrix_matrixMutation_fiber_of_ne hB hk]

omit [DecidableEq K] in
/-- Restricting to the fibre `τ j` the concatenation of words lying in distinct fibres `τ j'`
keeps exactly the word in the fibre `τ j`. -/
private theorem subtype_flatMap_unattach [DecidableEq ι] {J : Type*} [DecidableEq J]
    {τ : J → ι} (hτ : Function.Injective τ) (wC : ∀ j, List {i // b i = τ j}) (j : J)
    (l : List J) (hl : l.Nodup) :
    (l.flatMap fun a ↦ (wC a).unattach).subtype (b · = τ j) = if j ∈ l then wC j else [] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.subtype_append, ih hl.2]
    obtain rfl | hne := eq_or_ne a j
    · simp [hl.1]
    · rw [List.subtype_unattach_eq_nil fun x hx h ↦ hne (hτ (hx.symm.trans h))]
      simp [Ne.symm hne]

/-- **Assembling mutation words on the blocks.** If only finitely many fibres of `b` are
nonempty, then mutation words `wC j` on the blocks of `B` on distinct fibres `τ j` are realized
simultaneously by a single mutation word on `K`. -/
theorem exists_matrixMutationWord_forall_fiber (hB : ∀ i j, b i ≠ b j → B i j = 0)
    (hb : (Set.range b).Finite) {J : Type*} {τ : J → ι} (hτ : Function.Injective τ)
    (wC : ∀ j, List {i // b i = τ j}) :
    ∃ w : List K, ∀ j,
      (matrixMutationWord (Function.Embedding.refl K) B w).submatrix
          (Subtype.val : {i // b i = τ j} → K) Subtype.val =
        matrixMutationWord (Function.Embedding.refl _) (B.submatrix Subtype.val Subtype.val)
          (wC j) := by
  classical
  have hfin : (τ ⁻¹' Set.range b).Finite := hb.preimage hτ.injOn
  refine ⟨hfin.toFinset.toList.flatMap fun j ↦ (wC j).unattach, fun j ↦ ?_⟩
  rw [submatrix_matrixMutationWord_fiber hB,
    subtype_flatMap_unattach hτ wC j _ (Finset.nodup_toList _)]
  split_ifs with hj
  · rfl
  · -- The fibre `τ j` is empty, so both sides are matrices on an empty index type.
    have : IsEmpty {i // b i = τ j} := ⟨fun i ↦ hj (by simpa using ⟨i.val, i.property⟩)⟩
    exact Subsingleton.elim _ _

end Mutation

section FiniteType

/-- On a finite index type, the Cartan companion of a matrix that is block diagonal along `b` is
of finite type iff the Cartan companion of every block is. -/
theorem isFiniteType_cartanCompanion_iff_forall_fiber [Finite K]
    (hB : ∀ i j, b i ≠ b j → B i j = 0) :
    IsFiniteType B.cartanCompanion ↔
      ∀ c, IsFiniteType (B.submatrix (Subtype.val : {i // b i = c} → K)
        Subtype.val).cartanCompanion := by
  refine ⟨fun hft c ↦ ?_, fun hftC ↦ ?_⟩
  · rw [cartanCompanion_submatrix _ Subtype.val_injective]
    exact hft.submatrix Subtype.val_injective
  choose dC hdC_pos hpdC using fun c ↦ (hftC c).exists_symmetrizer
  refine isFiniteType_of B.cartanCompanion_apply_self
    (fun _ _ hij ↦ B.cartanCompanion_nonpos_of_ne hij) (d := fun i ↦ dC (b i) ⟨i, rfl⟩)
    (fun i ↦ hdC_pos _ _) (posDef_of_forall_fiber b (fun i j hij ↦ ?_) fun c ↦ ?_)
  · have hne : i ≠ j := fun h ↦ hij (congrArg b h)
    simp [cartanCompanion_apply_of_ne _ hne, hB i j hij]
  · convert hpdC c using 1
    ext ⟨i, hi⟩ ⟨j, hj⟩
    subst hi
    simp [cartanCompanion_submatrix _ Subtype.val_injective]

/-- Some matrix in the mutation class of a matrix that is block diagonal along `b` has a
finite-type Cartan companion iff the index type is finite and, for every block, some matrix in its
mutation class has a finite-type Cartan companion. -/
theorem exists_isFiniteType_cartanCompanion_iff_finite_and_forall_fiber
    (hB : ∀ i j, b i ≠ b j → B i j = 0) :
    (∃ w : List K, IsFiniteType
        (matrixMutationWord (Function.Embedding.refl K) B w).cartanCompanion) ↔
      Finite K ∧ ∀ c, ∃ wC : List {i // b i = c}, IsFiniteType
        (matrixMutationWord (Function.Embedding.refl _)
          (B.submatrix Subtype.val Subtype.val) wC).cartanCompanion := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    have : Finite K := hw.finite
    refine ⟨‹_›, fun c ↦ ⟨w.subtype (b · = c), ?_⟩⟩
    rw [← submatrix_matrixMutationWord_fiber hB, cartanCompanion_submatrix _ Subtype.val_injective]
    exact hw.submatrix Subtype.val_injective
  · rintro ⟨_, hwC⟩
    choose wC hwC using hwC
    obtain ⟨w, hw⟩ := exists_matrixMutationWord_forall_fiber hB (Set.finite_range b)
      Function.injective_id wC
    refine ⟨w, (isFiniteType_cartanCompanion_iff_forall_fiber
      (B := matrixMutationWord (Function.Embedding.refl K) B w)
      fun _ _ ↦ matrixMutationWord_apply_eq_zero_of_ne hB w).mpr fun c ↦ ?_⟩
    convert hwC c using 2
    exact hw c

end FiniteType

section Relabelling

variable {K₂ ι₂ : Type*} [DecidableEq K₂] {b₂ : K₂ → ι₂} {B₂ : Matrix K₂ K₂ ℤ}

omit [DecidableEq K] in
/-- **Blockwise relabelled mutation equivalence.** Let `B` and `B₂` be block diagonal along `b`
and `b₂`, with finitely many nonempty fibres of `b₂`. If an equivalence `σ` of the fibre indices,
equivalences `e c` of the fibres and mutation words `wC c` relate every block of `B` to the
corresponding block of `B₂` by mutation and simultaneous relabelling, then `B` is a simultaneous
relabelling of a mutation of `B₂`. -/
theorem exists_equiv_matrixMutationWord_eq_of_forall_fiber (hB : ∀ i j, b i ≠ b j → B i j = 0)
    (hB₂ : ∀ i j, b₂ i ≠ b₂ j → B₂ i j = 0) (hb₂ : (Set.range b₂).Finite) (σ : ι ≃ ι₂)
    (e : ∀ c, {i // b i = c} ≃ {j // b₂ j = σ c}) (wC : ∀ c, List {j // b₂ j = σ c})
    (hC : ∀ c, B.submatrix Subtype.val Subtype.val =
      (matrixMutationWord (Function.Embedding.refl _) (B₂.submatrix Subtype.val Subtype.val)
        (wC c)).submatrix (e c) (e c)) :
    ∃ (e' : K ≃ K₂) (w : List K₂),
      B = (matrixMutationWord (Function.Embedding.refl K₂) B₂ w).submatrix e' e' := by
  obtain ⟨w, hw⟩ := exists_matrixMutationWord_forall_fiber hB₂ hb₂ σ.injective wC
  let e' : K ≃ K₂ := (Equiv.sigmaFiberEquiv b).symm.trans
    ((Equiv.sigmaCongr σ e).trans (Equiv.sigmaFiberEquiv b₂))
  -- `e'` sends `x` in the fibre `c` to the image of `x` under `e c`.
  have he' (x : K) {c : ι} (hx : b x = c) : e' x = (e c ⟨x, hx⟩ : K₂) := by
    subst hx
    rfl
  have hb₂e' (x : K) : b₂ (e' x) = σ (b x) := by rw [he' x rfl]; exact (e _ _).property
  refine ⟨e', w, Matrix.ext fun x y ↦ ?_⟩
  rw [submatrix_apply]
  by_cases hxy : b x = b y
  · have h := congrFun₂ (hC (b x)) ⟨x, rfl⟩ ⟨y, hxy.symm⟩
    rw [← hw (b x)] at h
    simpa [he' x rfl, he' y hxy.symm] using h
  · rw [hB _ _ hxy, matrixMutationWord_apply_eq_zero_of_ne hB₂ w]
    rw [hb₂e', hb₂e']
    exact σ.injective.ne hxy

end Relabelling

end TauCeti
