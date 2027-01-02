/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Algebra.Lie.Presentation.Serre
import TauCeti.Algebra.Lie.Matrix.Diagonal
import TauCeti.Algebra.Lie.Sl2.WeightString
import TauCeti.LinearAlgebra.Matrix.WeightSupport

/-!
# Chevalley generators from a minuscule weight table

A minuscule weight table for a generalized Cartan matrix determines a representation of the
Serre presentation of that matrix: each weight pairs with every simple coroot to `-1`, `0` or `1`,
the simple reflections permute the weights, and the raising operator at a node moves a weight whose
coordinate is `-1` to its reflection and kills every other weight, the lowering operator dually.
Every nonzero entry of the resulting matrices is `1`, so the representation needs no structure
constants. The main application is to minuscule representations of simple Lie algebras, which are
determined by such tables. Nothing here needs the diagram to be simply laced: the spin
representation of type `B` and the standard representation of type `C` are minuscule as well.

This file packages that data as `TauCeti.MinusculeWeightTable` and builds from it the three
families of integral matrices, proves they are an `sl₂` triple at each node admitting a weight with
coordinate `-1` and that they satisfy the Serre relations, and lifts them to a representation of
the Serre presentation. A type-specific carrier
then supplies only its weight table and reads the whole construction off.

The Cartan matrix is only required to be a generalized Cartan matrix: diagonal entries `2`,
nonpositive off-diagonal entries, and `CM i j = 0` exactly when `CM j i = 0`. It follows the
convention of `Matrix.ToLieAlgebra`, in which `⁅hᵢ, eⱼ⁆ = CM i j • eⱼ`, so `CM i j` is the pairing
of the `j`-th simple root with the `i`-th simple coroot. The coordinates are pairings with simple
coroots, so the reflection equation reads `wt (s_i a) j = wt a j - wt a i * CM j i`.

## Main declarations

* `TauCeti.MinusculeWeightTable`: the weight-table data and the conditions on it, with
  `TauCeti.MinusculeWeightTable.ext` reducing equality of tables to equality of their Cartan
  matrices and their weights.
* `TauCeti.MinusculeWeightTable.Symmetry`: compatible permutations of the simple nodes and weight
  indices, with derived equivariance laws for reflections and Chevalley generators, and
  `TauCeti.MinusculeWeightTable.Symmetry.rootPerm` the permutation it induces on the positive and
  negative simple-root indices.
* `TauCeti.MinusculeWeightTable.signedRootIndex`: the positive or negative simple-root index at a
  node, selected by a sign.
* `TauCeti.MinusculeWeightTable.negWeights`: the table with every weight negated, which exchanges
  the raising and lowering matrices (`negWeights_raisingMatrix`, `negWeights_loweringMatrix`).
* `TauCeti.MinusculeWeightTable.signed`: selects the original or negated table (`signed_true`,
  `signed_false`), with the same Cartan matrix and simple reflections, the selected raising and
  lowering matrices, and a negative weight at each node where the original table has one.
* `TauCeti.MinusculeWeightTable.raisingMatrix`, `loweringMatrix` and `cartanGeneratorMatrix`: the
  integral Chevalley generators the table names.
* `TauCeti.MinusculeWeightTable.serreRepresentation`: the representation of the Serre presentation
  they define.

## Main results

* `TauCeti.MinusculeWeightTable.raisingMatrix_apply`, `loweringMatrix_apply` and
  `cartanGeneratorMatrix_apply`: their entry formulas.
* `TauCeti.MinusculeWeightTable.raisingMatrix_apply_eq_zero_of_weight_sub_ne` and
  `loweringMatrix_apply_eq_zero_of_weight_sub_ne`: the raising and lowering matrices vanish off the
  entries whose weight difference is the positive or negative simple root;
  `raisingMatrix_map_apply_eq_zero_of_weight_sub_ne` and
  `raisingMatrix_mul_raisingMatrix_apply_eq_zero_of_weight_sub_ne_add` are the one-coordinate
  forms over any ring, for a raising matrix and for a product of two.
* `TauCeti.MinusculeWeightTable.one_add_smul_raisingMatrix_map_injective` and
  `one_add_smul_loweringMatrix_map_injective`: the matrices `1 + u • Eᵢ` and `1 + u • Fᵢ` are
  injective in `u` at a node where some weight has coordinate `-1` or `1`.
* `TauCeti.MinusculeWeightTable.raisingMatrix_map_mulVec_reflection` and
  `loweringMatrix_map_mulVec_reflection`: at the reflection of a weight of coordinate `-1` or `1`,
  the raising or lowering matrix applied to a vector reads off that vector at the weight.
* `TauCeti.MinusculeWeightTable.simpleWeyl_map_mulVec`: the simple Weyl word
  `(1 + eᵢ) (1 - fᵢ) (1 + eᵢ)` acts by a signed simple reflection over any coefficient ring.
* `TauCeti.MinusculeWeightTable.simpleWeyl_map_commute_of_cartanMatrix_eq_zero`: these words
  commute at orthogonal nodes.
* `TauCeti.MinusculeWeightTable.simpleWeyl_map_braid_of_cartanMatrix_eq_neg_one`: these words
  satisfy the length-three braid relation when both Cartan entries are `-1`.
* `TauCeti.MinusculeWeightTable.raisingMatrix_pow_two` and `loweringMatrix_pow_two`: the raising
  and lowering matrices square to zero.
* `TauCeti.MinusculeWeightTable.isSl2Triple`: the three matrices at a node are an `sl₂` triple when
  some weight has coordinate `-1` at that node.
* `TauCeti.MinusculeWeightTable.isSerreSystem`: they satisfy the Serre relations.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §13.4, for the
  minuscule-orbit description of these representations.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, for the numbering conventions.
-/

public section

open scoped Matrix

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **A minuscule weight table for a generalized Cartan matrix.** The weights are recorded in
simple-coroot coordinates, so `weight a i` is the pairing of the `a`-th weight with the `i`-th
simple coroot, and the simple reflection at `i` acts on the table by `reflection i`. -/
structure MinusculeWeightTable (B ι : Type*) where
  /-- The Cartan matrix, with the root index second: `cartanMatrix i j` is the pairing of the
  `j`-th simple root with the `i`-th simple coroot. -/
  cartanMatrix : Matrix B B ℤ
  /-- The weights, in simple-coroot coordinates. -/
  weight : ι → B → ℤ
  /-- The permutation of the table induced by the `i`-th simple reflection. -/
  reflection : B → ι → ι
  /-- The Cartan matrix has diagonal entries `2`. -/
  cartanMatrix_diag : ∀ i, cartanMatrix i i = 2
  /-- The off-diagonal entries of the Cartan matrix are nonpositive. -/
  cartanMatrix_offDiag_nonpos : ∀ i j, i ≠ j → cartanMatrix i j ≤ 0
  /-- An entry of the Cartan matrix vanishes exactly when its transpose entry does. -/
  cartanMatrix_zero_comm : ∀ i j, cartanMatrix i j = 0 ↔ cartanMatrix j i = 0
  /-- Minusculeness: every coordinate of every weight is `-1`, `0` or `1`. -/
  weight_eq_neg_one_or_eq_zero_or_eq_one :
    ∀ a i, weight a i = -1 ∨ weight a i = 0 ∨ weight a i = 1
  /-- The reflection equation `wt (s_i a) j = wt a j - wt a i * CM j i`. -/
  weight_reflection :
    ∀ i a j, weight (reflection i a) j = weight a j - weight a i * cartanMatrix j i
  /-- Distinct indices name distinct weights. -/
  weight_injective : Function.Injective weight

namespace MinusculeWeightTable

variable {B ι : Type*} (T : MinusculeWeightTable B ι)

/-! ## Extensionality -/

/-- **A minuscule weight table is determined by its Cartan matrix and its weights.** The simple
reflections are determined by them through the reflection equation, the weights being injective,
and the remaining fields are proofs. -/
@[ext]
theorem ext {T₁ T₂ : MinusculeWeightTable B ι} (hcartan : T₁.cartanMatrix = T₂.cartanMatrix)
    (hweight : T₁.weight = T₂.weight) : T₁ = T₂ := by
  have hreflection : T₁.reflection = T₂.reflection := by
    funext i a
    apply T₁.weight_injective
    funext j
    rw [T₁.weight_reflection i a j, hweight, hcartan, ← T₂.weight_reflection i a j]
  obtain ⟨cartan₁, weight₁, reflection₁, _, _, _, _, _, _⟩ := T₁
  obtain ⟨cartan₂, weight₂, reflection₂, _, _, _, _, _, _⟩ := T₂
  simp only at hcartan hweight hreflection
  subst hcartan
  subst hweight
  subst hreflection
  rfl

/-! ## Symmetries -/

/-- **A symmetry of a minuscule weight table.** It consists of compatible permutations of the
simple nodes and the weight indices which preserve the Cartan matrix and the weight coordinates.
The reflection permutations and Chevalley-generator matrices are then equivariant automatically. -/
structure Symmetry where
  /-- The induced permutation of the simple nodes. -/
  nodePerm : Equiv.Perm B
  /-- The induced permutation of the weight indices. -/
  indexPerm : Equiv.Perm ι
  /-- The weight coordinates are equivariant for the two permutations. -/
  weight_apply : ∀ a i, T.weight (indexPerm a) (nodePerm i) = T.weight a i
  /-- The node permutation preserves the Cartan matrix. -/
  cartanMatrix_apply :
    ∀ i j, T.cartanMatrix (nodePerm i) (nodePerm j) = T.cartanMatrix i j

namespace Symmetry

/-- Two symmetries of a minuscule weight table are equal when their node and weight-index
permutations are equal. -/
@[ext]
theorem ext {S R : T.Symmetry} (hnode : S.nodePerm = R.nodePerm)
    (hindex : S.indexPerm = R.indexPerm) : S = R := by
  cases S
  cases R
  cases hnode
  cases hindex
  rfl

/-- A symmetry is determined by its pair of node and weight-index permutations. -/
theorem permPair_injective :
    Function.Injective (fun S : T.Symmetry => (S.nodePerm, S.indexPerm)) := by
  intro S R h
  exact Symmetry.ext (T := T) (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The identity symmetry of a minuscule weight table. -/
def identity : T.Symmetry where
  nodePerm := 1
  indexPerm := 1
  weight_apply := by simp
  cartanMatrix_apply := by simp

/-- The composite of two symmetries of a minuscule weight table. -/
def comp (S R : T.Symmetry) : T.Symmetry where
  nodePerm := S.nodePerm * R.nodePerm
  indexPerm := S.indexPerm * R.indexPerm
  weight_apply a i := by
    simp only [Equiv.Perm.mul_apply]
    rw [S.weight_apply, R.weight_apply]
  cartanMatrix_apply i j := by
    simp only [Equiv.Perm.mul_apply]
    rw [S.cartanMatrix_apply, R.cartanMatrix_apply]

/-- The inverse of a symmetry of a minuscule weight table. -/
def inverse (S : T.Symmetry) : T.Symmetry where
  nodePerm := S.nodePerm⁻¹
  indexPerm := S.indexPerm⁻¹
  weight_apply a i := by
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
      (S.weight_apply (S.indexPerm.symm a) (S.nodePerm.symm i)).symm
  cartanMatrix_apply i j := by
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
      (S.cartanMatrix_apply (S.nodePerm.symm i) (S.nodePerm.symm j)).symm

instance instOne : One T.Symmetry := ⟨identity T⟩
instance instMul : Mul T.Symmetry := ⟨comp T⟩
instance instInv : Inv T.Symmetry := ⟨inverse T⟩

@[simp]
theorem one_nodePerm : (1 : T.Symmetry).nodePerm = 1 :=
  (rfl)

@[simp]
theorem one_indexPerm : (1 : T.Symmetry).indexPerm = 1 :=
  (rfl)

@[simp]
theorem mul_nodePerm (S R : T.Symmetry) : (S * R).nodePerm = S.nodePerm * R.nodePerm :=
  (rfl)

@[simp]
theorem mul_indexPerm (S R : T.Symmetry) : (S * R).indexPerm = S.indexPerm * R.indexPerm :=
  (rfl)

@[simp]
theorem inv_nodePerm (S : T.Symmetry) : S⁻¹.nodePerm = S.nodePerm⁻¹ :=
  (rfl)

@[simp]
theorem inv_indexPerm (S : T.Symmetry) : S⁻¹.indexPerm = S.indexPerm⁻¹ :=
  (rfl)

/-- The symmetries of a minuscule weight table form a group under simultaneous composition of
their node and weight-index permutations. -/
instance : Group T.Symmetry where
  mul_assoc S R U := by
    apply permPair_injective (T := T)
    exact Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul S := permPair_injective (T := T) (by simp)
  mul_one S := permPair_injective (T := T) (by simp)
  inv_mul_cancel S := permPair_injective (T := T) (by simp)

variable (S : T.Symmetry)

/-- A symmetry of a minuscule weight table intertwines its simple reflections. -/
@[simp]
theorem reflection_apply (i : B) (a : ι) :
    T.reflection (S.nodePerm i) (S.indexPerm a) = S.indexPerm (T.reflection i a) := by
  apply T.weight_injective
  funext j
  rw [← S.nodePerm.apply_symm_apply j, T.weight_reflection, S.weight_apply,
    S.weight_apply, S.cartanMatrix_apply, S.weight_apply, T.weight_reflection]

section RootPerm

variable {T}

/-- The permutation of the positive and negative simple-root indices induced by a table symmetry:
its node permutation on both copies. -/
def rootPerm : Equiv.Perm (B ⊕ B) :=
  Equiv.Perm.sumCongr S.nodePerm S.nodePerm

@[simp]
theorem rootPerm_inl (i : B) : S.rootPerm (.inl i) = .inl (S.nodePerm i) :=
  (rfl)

@[simp]
theorem rootPerm_inr (i : B) : S.rootPerm (.inr i) = .inr (S.nodePerm i) :=
  (rfl)

@[simp]
theorem rootPerm_one : (1 : T.Symmetry).rootPerm = 1 := by
  rw [rootPerm, one_nodePerm, Equiv.Perm.sumCongr_one]

@[simp]
theorem rootPerm_mul (R : T.Symmetry) : (S * R).rootPerm = S.rootPerm * R.rootPerm := by
  rw [rootPerm, rootPerm, rootPerm, mul_nodePerm, Equiv.Perm.sumCongr_mul]

@[simp]
theorem rootPerm_pow (m : ℕ) : (S ^ m).rootPerm = S.rootPerm ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, rootPerm_one]
  | succ m ih => rw [pow_succ, pow_succ, rootPerm_mul, ih]

end RootPerm

end Symmetry

/-! ## Signed simple-root indices -/

/-- The index of a signed simple root among the positive and negative simple-root indices
`B ⊕ B`: `.inl i` for the positive sign `true` and `.inr i` for the negative sign `false`. -/
def signedRootIndex (positive : Bool) (i : B) : B ⊕ B :=
  if positive then .inl i else .inr i

@[simp]
theorem signedRootIndex_true (i : B) : signedRootIndex true i = .inl i :=
  (rfl)

@[simp]
theorem signedRootIndex_false (i : B) : signedRootIndex false i = .inr i :=
  (rfl)

/-! ## The negated table -/

/-- **The negated table**: every weight negated, with the same Cartan matrix and the same simple
reflections. Its raising matrices are the lowering matrices of the original table and conversely
(`negWeights_raisingMatrix`, `negWeights_loweringMatrix`), so it describes the negative simple-root
subgroups of a carrier in the language of the positive ones. -/
def negWeights : MinusculeWeightTable B ι where
  cartanMatrix := T.cartanMatrix
  weight a := -T.weight a
  reflection := T.reflection
  cartanMatrix_diag := T.cartanMatrix_diag
  cartanMatrix_offDiag_nonpos := T.cartanMatrix_offDiag_nonpos
  cartanMatrix_zero_comm := T.cartanMatrix_zero_comm
  weight_eq_neg_one_or_eq_zero_or_eq_one a i := by
    rcases T.weight_eq_neg_one_or_eq_zero_or_eq_one a i with h | h | h
    · exact Or.inr (Or.inr (by simpa using congrArg Neg.neg h))
    · exact Or.inr (Or.inl (by simpa using congrArg Neg.neg h))
    · exact Or.inl (by simpa using congrArg Neg.neg h)
  weight_reflection i a j := by
    dsimp
    rw [T.weight_reflection]
    ring
  weight_injective := fun a b h ↦ T.weight_injective (neg_injective h)

/-- Weight negation preserves the Cartan matrix. -/
@[simp]
theorem negWeights_cartanMatrix : T.negWeights.cartanMatrix = T.cartanMatrix :=
  (rfl)

/-- The weights of the negated table are the negatives of the original weights. -/
@[simp]
theorem negWeights_weight (a : ι) : T.negWeights.weight a = -T.weight a :=
  (rfl)

/-- Weight negation preserves the simple reflections. -/
@[simp]
theorem negWeights_reflection : T.negWeights.reflection = T.reflection :=
  (rfl)

/-- The original table for a positive sign, and its negated table for a negative sign. -/
def signed (positive : Bool) : MinusculeWeightTable B ι :=
  if positive then T else T.negWeights

/-- The positive sign selects the original table. -/
@[simp]
theorem signed_true : T.signed true = T :=
  (rfl)

/-- The negative sign selects the negated table. -/
@[simp]
theorem signed_false : T.signed false = T.negWeights :=
  (rfl)

/-- Selecting a sign preserves the Cartan matrix. -/
@[simp]
theorem signed_cartanMatrix (positive : Bool) :
    (T.signed positive).cartanMatrix = T.cartanMatrix := by
  cases positive <;> simp

/-- The signed table has the original weights or their negatives. -/
@[simp]
theorem signed_weight (positive : Bool) (a : ι) :
    (T.signed positive).weight a = if positive then T.weight a else -T.weight a := by
  cases positive <;> simp

/-- Selecting a sign preserves the simple reflections. -/
@[simp]
theorem signed_reflection (positive : Bool) :
    (T.signed positive).reflection = T.reflection := by
  cases positive <;> simp

/-! ## The reflected weights -/

/-- A simple reflection negates the corresponding simple-coroot coordinate. -/
@[simp]
theorem weight_reflection_self (i : B) (a : ι) :
    T.weight (T.reflection i a) i = -T.weight a i := by
  rw [T.weight_reflection, T.cartanMatrix_diag]
  ring

/-- A simple reflection is an involution on the table. -/
@[simp]
theorem reflection_apply_apply (i : B) (a : ι) : T.reflection i (T.reflection i a) = a := by
  apply T.weight_injective
  funext j
  rw [T.weight_reflection i (T.reflection i a) j, T.weight_reflection i a j,
    T.weight_reflection_self]
  ring

/-- A negative weight at a node gives a negative weight there in either signed table. -/
theorem exists_signed_weight_eq_neg_one (positive : Bool) (i : B)
    (h : ∃ a, T.weight a i = -1) : ∃ a, (T.signed positive).weight a i = -1 := by
  obtain ⟨a, ha⟩ := h
  cases positive with
  | false =>
    refine ⟨T.reflection i a, ?_⟩
    simp [ha]
  | true => exact ⟨a, by rwa [signed_true]⟩

/-- A simple reflection is an involutive map of the weight table. -/
theorem reflection_involutive (i : B) : Function.Involutive (T.reflection i) :=
  T.reflection_apply_apply i

/-- A simple reflection fixes exactly the weights whose coordinate at its node is zero. -/
@[simp]
theorem reflection_eq_self_iff (i : B) (a : ι) : T.reflection i a = a ↔ T.weight a i = 0 := by
  constructor
  · intro h
    have hw := T.weight_reflection_self i a
    rw [h] at hw
    omega
  · intro ha
    apply T.weight_injective
    funext j
    simp [T.weight_reflection, ha]

/-- A reflection at a node orthogonal to `j` leaves the `j`-th coordinate alone. -/
theorem weight_reflection_of_cartanMatrix_eq_zero (i j : B) (a : ι)
    (hij : T.cartanMatrix i j = 0) :
    T.weight (T.reflection i a) j = T.weight a j := by
  rw [T.weight_reflection, (T.cartanMatrix_zero_comm i j).mp hij]
  ring

/-- Reflections at two orthogonal nodes commute on the table. -/
theorem reflection_comm_of_cartanMatrix_eq_zero (i j : B) (a : ι)
    (hij : T.cartanMatrix i j = 0) :
    T.reflection i (T.reflection j a) = T.reflection j (T.reflection i a) := by
  have hji : T.cartanMatrix j i = 0 := (T.cartanMatrix_zero_comm i j).mp hij
  apply T.weight_injective
  funext k
  rw [T.weight_reflection i (T.reflection j a) k, T.weight_reflection j (T.reflection i a) k,
    T.weight_reflection j a i, T.weight_reflection i a j, T.weight_reflection j a k,
    T.weight_reflection i a k, hij, hji]
  ring

/-! ## The raising and lowering targets -/

/-- The target of the `i`-th raising operator on a weight-basis vector, when nonzero. -/
private def raisingTarget (i : B) (a : ι) : Option ι :=
  if T.weight a i = -1 then some (T.reflection i a) else none

/-- The target of the `i`-th lowering operator on a weight-basis vector, when nonzero. -/
private def loweringTarget (i : B) (a : ι) : Option ι :=
  if T.weight a i = 1 then some (T.reflection i a) else none

/-- Simple reflection restricted to the weights on which the raising operator is nonzero. -/
private def raisingPEquiv (i : B) : ι ≃. ι where
  toFun := T.raisingTarget i
  invFun := T.loweringTarget i
  inv a b := by
    have h :
        (T.weight b i = 1 ∧ T.reflection i b = a) ↔
          (T.weight a i = -1 ∧ T.reflection i a = b) := by
      constructor
      · rintro ⟨hb, rfl⟩
        exact ⟨by rw [T.weight_reflection_self]; omega, T.reflection_apply_apply i b⟩
      · rintro ⟨ha, rfl⟩
        exact ⟨by rw [T.weight_reflection_self]; omega, T.reflection_apply_apply i a⟩
    simpa [raisingTarget, loweringTarget] using h

@[simp]
private theorem raisingTarget_eq_some_iff (i : B) (a b : ι) :
    T.raisingTarget i a = some b ↔ T.weight a i = -1 ∧ b = T.reflection i a := by
  simp [raisingTarget, eq_comm]

@[simp]
private theorem loweringTarget_eq_some_iff (i : B) (a b : ι) :
    T.loweringTarget i a = some b ↔ T.weight a i = 1 ∧ b = T.reflection i a := by
  simp [loweringTarget, eq_comm]

private theorem raisingTarget_bind_loweringTarget_of_cartan_eq_zero (i j : B)
    (hij : T.cartanMatrix i j = 0) (a : ι) :
    (T.loweringTarget j a).bind (T.raisingTarget i) =
      (T.raisingTarget i a).bind (T.loweringTarget j) := by
  have hji : T.cartanMatrix j i = 0 := (T.cartanMatrix_zero_comm i j).mp hij
  by_cases hi : T.weight a i = -1
  · by_cases hj : T.weight a j = 1
    · simp [raisingTarget, loweringTarget, hi, hj,
        T.weight_reflection_of_cartanMatrix_eq_zero i j a hij,
        T.weight_reflection_of_cartanMatrix_eq_zero j i a hji,
        T.reflection_comm_of_cartanMatrix_eq_zero i j a hij]
    · simp [raisingTarget, loweringTarget, hi, hj,
        T.weight_reflection_of_cartanMatrix_eq_zero i j a hij]
  · by_cases hj : T.weight a j = 1
    · simp [raisingTarget, loweringTarget, hi, hj,
        T.weight_reflection_of_cartanMatrix_eq_zero j i a hji]
    · simp [raisingTarget, loweringTarget, hi, hj]

private theorem raisingTarget_bind_loweringTarget_of_cartan_neg (i j : B) (hne : i ≠ j)
    (hij : T.cartanMatrix i j < 0) (a : ι) :
    (T.loweringTarget j a).bind (T.raisingTarget i) =
      (T.raisingTarget i a).bind (T.loweringTarget j) := by
  have hi_lower : -1 ≤ T.weight a i := by
    rcases T.weight_eq_neg_one_or_eq_zero_or_eq_one a i with hi | hi | hi <;> omega
  have hj_upper : T.weight a j ≤ 1 := by
    rcases T.weight_eq_neg_one_or_eq_zero_or_eq_one a j with hj | hj | hj <;> omega
  have hji : T.cartanMatrix j i < 0 :=
    (T.cartanMatrix_offDiag_nonpos j i hne.symm).lt_of_ne
      (mt (T.cartanMatrix_zero_comm i j).mpr hij.ne)
  have hleft : (T.loweringTarget j a).bind (T.raisingTarget i) = none := by
    by_cases hj : T.weight a j = 1
    · have href : T.weight (T.reflection j a) i ≠ -1 := by
        rw [T.weight_reflection, hj]
        omega
      simp [loweringTarget, raisingTarget, hj, href]
    · simp [loweringTarget, hj]
  have hright : (T.raisingTarget i a).bind (T.loweringTarget j) = none := by
    by_cases hi : T.weight a i = -1
    · have href : T.weight (T.reflection i a) j ≠ 1 := by
        rw [T.weight_reflection, hi]
        omega
      simp [raisingTarget, loweringTarget, hi, href]
    · simp [raisingTarget, hi]
  rw [hleft, hright]

private theorem raisingTarget_bind_loweringTarget_of_ne (i j : B) (hij : i ≠ j) (a : ι) :
    (T.loweringTarget j a).bind (T.raisingTarget i) =
      (T.raisingTarget i a).bind (T.loweringTarget j) := by
  rcases (T.cartanMatrix_offDiag_nonpos i j hij).eq_or_lt with hA | hA
  · exact T.raisingTarget_bind_loweringTarget_of_cartan_eq_zero i j hA a
  · exact T.raisingTarget_bind_loweringTarget_of_cartan_neg i j hij hA a

/-! ## The Chevalley generators -/

variable [DecidableEq ι]

/-- The raising matrix of the `i`-th simple root on the integral weight basis. -/
def raisingMatrix (i : B) : Matrix ι ι ℤ :=
  (T.raisingPEquiv i).symm.toMatrix

/-- The lowering matrix of the `i`-th simple root on the integral weight basis. -/
def loweringMatrix (i : B) : Matrix ι ι ℤ :=
  (T.raisingPEquiv i).toMatrix

/-- The diagonal matrix of the `i`-th simple coroot on the integral weight basis. -/
def cartanGeneratorMatrix (i : B) : Matrix ι ι ℤ :=
  Matrix.diagonal (fun b ↦ T.weight b i)

/-- The entry formula for a simple raising matrix. -/
@[simp]
theorem raisingMatrix_apply (i : B) (a b : ι) :
    T.raisingMatrix i a b =
      if T.weight b i = -1 ∧ a = T.reflection i b then 1 else 0 := by
  rw [raisingMatrix, PEquiv.toMatrix_apply]
  refine if_congr ?_ rfl rfl
  rw [PEquiv.mem_iff_mem]
  simp [raisingPEquiv, raisingTarget, eq_comm]

/-- The entry formula for a simple lowering matrix. -/
@[simp]
theorem loweringMatrix_apply (i : B) (a b : ι) :
    T.loweringMatrix i a b =
      if T.weight b i = 1 ∧ a = T.reflection i b then 1 else 0 := by
  rw [loweringMatrix, PEquiv.toMatrix_apply]
  refine if_congr ?_ rfl rfl
  rw [← PEquiv.mem_iff_mem]
  simp only [raisingPEquiv, PEquiv.symm]
  simp [loweringTarget, eq_comm]

/-- The raising matrix of the negated table is the lowering matrix of the original table. -/
@[simp]
theorem negWeights_raisingMatrix (i : B) : T.negWeights.raisingMatrix i = T.loweringMatrix i := by
  ext a b
  simp only [raisingMatrix_apply, loweringMatrix_apply, negWeights_weight, negWeights_reflection,
    Pi.neg_apply, neg_eq_iff_eq_neg, neg_neg]

/-- The lowering matrix of the negated table is the raising matrix of the original table. -/
@[simp]
theorem negWeights_loweringMatrix (i : B) : T.negWeights.loweringMatrix i = T.raisingMatrix i := by
  ext a b
  simp only [raisingMatrix_apply, loweringMatrix_apply, negWeights_weight, negWeights_reflection,
    Pi.neg_apply, neg_eq_iff_eq_neg]

/-- The signed table selects the raising or lowering matrix at the signed root index. -/
@[simp]
theorem signed_raisingMatrix (positive : Bool) (i : B) :
    (T.signed positive).raisingMatrix i =
      Sum.elim T.raisingMatrix T.loweringMatrix (signedRootIndex positive i) := by
  cases positive <;> simp

/-- The signed table selects the lowering or raising matrix at the signed root index. -/
@[simp]
theorem signed_loweringMatrix (positive : Bool) (i : B) :
    (T.signed positive).loweringMatrix i =
      Sum.elim T.loweringMatrix T.raisingMatrix (signedRootIndex positive i) := by
  cases positive <;> simp

/-- A raising matrix vanishes off the entries whose weight difference is its simple root, the
`i`-th column of the Cartan matrix. -/
theorem raisingMatrix_apply_eq_zero_of_weight_sub_ne (i : B) (a b : ι)
    (h : T.weight a - T.weight b ≠ fun j ↦ T.cartanMatrix j i) :
    T.raisingMatrix i a b = 0 := by
  rw [raisingMatrix_apply, ite_eq_right_iff]
  rintro ⟨hb, rfl⟩
  refine absurd ?_ h
  ext j
  rw [Pi.sub_apply, T.weight_reflection, hb]
  ring

/-- A lowering matrix vanishes off the entries whose weight difference is its negative simple
root, the negated `i`-th column of the Cartan matrix. -/
theorem loweringMatrix_apply_eq_zero_of_weight_sub_ne (i : B) (a b : ι)
    (h : T.weight a - T.weight b ≠ -fun j ↦ T.cartanMatrix j i) :
    T.loweringMatrix i a b = 0 := by
  rw [loweringMatrix_apply, ite_eq_right_iff]
  rintro ⟨hb, rfl⟩
  refine absurd ?_ h
  ext j
  rw [Pi.sub_apply, Pi.neg_apply, T.weight_reflection, hb]
  ring

/-- A raising matrix cast into any additive group with one vanishes off the entries whose weight
difference at a node `k` is the Cartan entry `cartanMatrix k i`, the `k`-th coordinate of the
`i`-th simple root. -/
theorem raisingMatrix_map_apply_eq_zero_of_weight_sub_ne {R : Type*} [AddGroupWithOne R]
    (i k : B) (a b : ι)
    (h : T.weight a k - T.weight b k ≠ T.cartanMatrix k i) :
    ((T.raisingMatrix i).map (Int.cast : ℤ → R)) a b = 0 := by
  rw [Matrix.map_apply, T.raisingMatrix_apply_eq_zero_of_weight_sub_ne i a b
    (fun he ↦ h (congrFun he k)), Int.cast_zero]

/-- The column of a raising matrix cast into any additive group with one is the reflected
coordinate vector exactly at a raising edge, and otherwise is zero. -/
@[simp]
theorem raisingMatrix_map_col {R : Type*} [AddGroupWithOne R]
    (i : B) (a : ι) :
    ((T.raisingMatrix i).map (Int.cast : ℤ → R)).col a =
      if T.weight a i = -1 then Pi.single (T.reflection i a) 1 else 0 := by
  ext b
  simp [Matrix.col_apply, Pi.single_apply, ite_and, ite_apply]

/-- The column of a lowering matrix cast into any additive group with one is the reflected
coordinate vector exactly at a lowering edge, and otherwise is zero. -/
@[simp]
theorem loweringMatrix_map_col {R : Type*} [AddGroupWithOne R]
    (i : B) (a : ι) :
    ((T.loweringMatrix i).map (Int.cast : ℤ → R)).col a =
      if T.weight a i = 1 then Pi.single (T.reflection i a) 1 else 0 := by
  ext b
  simp [Matrix.col_apply, Pi.single_apply, ite_and, ite_apply]

/-- **Raising root-group matrices are injective in their parameter** at a node where some weight
has coordinate `-1`: the matrix `1 + u • Eᵢ`, over any ring, has entry `u` at `(sᵢ b, b)` for such
a weight `b`. -/
theorem one_add_smul_raisingMatrix_map_injective {R : Type*} [Ring R] (i : B)
    (h : ∃ b, T.weight b i = -1) :
    Function.Injective fun u : R ↦ 1 + u • (T.raisingMatrix i).map (Int.cast : ℤ → R) := by
  obtain ⟨b, hb⟩ := h
  have hne : T.reflection i b ≠ b := by
    rw [Ne, reflection_eq_self_iff, hb]
    decide
  -- The entry of `1 + u • Eᵢ` at the raising edge `(sᵢ b, b)` is `u`.
  have hentry (u : R) :
      (1 + u • (T.raisingMatrix i).map (Int.cast : ℤ → R)) (T.reflection i b) b = u := by
    rw [Matrix.add_apply, Matrix.one_apply_ne hne, Matrix.smul_apply, Matrix.map_apply,
      raisingMatrix_apply, ite_eq_left ⟨hb, rfl⟩, Int.cast_one, smul_eq_mul, mul_one, zero_add]
  intro u v huv
  rw [← hentry u, ← hentry v]
  exact congrFun (congrFun huv _) b

/-- **Lowering root-group matrices are injective in their parameter** at a node where some weight
has coordinate `1`; this is the raising form for the negated table. -/
theorem one_add_smul_loweringMatrix_map_injective {R : Type*} [Ring R] (i : B)
    (h : ∃ b, T.weight b i = 1) :
    Function.Injective fun u : R ↦ 1 + u • (T.loweringMatrix i).map (Int.cast : ℤ → R) := by
  obtain ⟨b, hb⟩ := h
  rw [← negWeights_raisingMatrix]
  exact T.negWeights.one_add_smul_raisingMatrix_map_injective i
    ⟨b, by rw [negWeights_weight, Pi.neg_apply, hb]⟩

/-- Multiplying a matrix with any rows on the right by a raising matrix, over any not necessarily
associative ring: the column `b` of `M * Eᵢ` is the column `sᵢ b` of `M` when `wt b i = -1`, and
zero otherwise. -/
theorem mul_raisingMatrix_map_apply [Fintype ι] {m R : Type*} [NonAssocRing R] (i : B)
    (M : Matrix m ι R) (a : m) (b : ι) :
    (M * (T.raisingMatrix i).map (Int.cast : ℤ → R)) a b =
      if T.weight b i = -1 then M a (T.reflection i b) else 0 := by
  by_cases hb : T.weight b i = -1
  all_goals simp [Matrix.mul_apply, hb]

/-- The product of two raising matrices cast into any not necessarily associative ring vanishes
off the entries whose weight difference at a node `k` is the sum
`cartanMatrix k i + cartanMatrix k j` of the `k`-th coordinates of the two simple roots. -/
theorem raisingMatrix_mul_raisingMatrix_apply_eq_zero_of_weight_sub_ne_add [Fintype ι] {R : Type*}
    [NonAssocRing R] (i j k : B) (a b : ι)
    (h : T.weight a k - T.weight b k ≠ T.cartanMatrix k i + T.cartanMatrix k j) :
    ((T.raisingMatrix i).map (Int.cast : ℤ → R) *
      (T.raisingMatrix j).map (Int.cast : ℤ → R)) a b = 0 :=
  Matrix.mul_apply_eq_zero_of_sub_ne_add (fun a ↦ T.weight a k) _ _ _ _
    (T.raisingMatrix_map_apply_eq_zero_of_weight_sub_ne i k)
    (T.raisingMatrix_map_apply_eq_zero_of_weight_sub_ne j k) a b h

private theorem matrix_map_row_reflection {R : Type*} [AddGroupWithOne R]
    (i : B) (c : ℤ) (M : Matrix ι ι ℤ)
    (hM : ∀ a b, M a b = if T.weight b i = c ∧ a = T.reflection i b then 1 else 0)
    (a : ι) (ha : T.weight a i = c) :
    (M.map (Int.cast : ℤ → R)).row (T.reflection i a) = Pi.single a 1 := by
  funext b
  by_cases hb : b = a
  · subst b
    simp [Matrix.row_apply, hM, ha]
  · have hs := (T.reflection_involutive i).injective.ne (Ne.symm hb)
    simp [Matrix.row_apply, hM, hs, hb]

/-- At the reflection of a weight of coordinate `-1`, a raising matrix applied to a vector reads
off the coordinate of that vector at the weight. -/
theorem raisingMatrix_map_mulVec_reflection [Fintype ι] {R : Type*} [NonAssocRing R]
    (i : B) (a : ι) (ha : T.weight a i = -1) (v : ι → R) :
    ((T.raisingMatrix i).map (Int.cast : ℤ → R) *ᵥ v) (T.reflection i a) = v a := by
  rw [Matrix.mulVec_apply,
    T.matrix_map_row_reflection i (-1) _ (T.raisingMatrix_apply i) a ha,
    single_one_dotProduct]

/-- At the reflection of a weight of coordinate `1`, a lowering matrix applied to a vector reads
off the coordinate of that vector at the weight. -/
theorem loweringMatrix_map_mulVec_reflection [Fintype ι] {R : Type*} [NonAssocRing R]
    (i : B) (a : ι) (ha : T.weight a i = 1) (v : ι → R) :
    ((T.loweringMatrix i).map (Int.cast : ℤ → R) *ᵥ v) (T.reflection i a) = v a := by
  rw [Matrix.mulVec_apply,
    T.matrix_map_row_reflection i 1 _ (T.loweringMatrix_apply i) a ha,
    single_one_dotProduct]

private theorem matrix_map_mulVec [Fintype ι] {R : Type*} [NonAssocRing R]
    (i : B) (c : ℤ) (M : Matrix ι ι ℤ)
    (hM : ∀ a b, M a b = if T.weight b i = c ∧ a = T.reflection i b then 1 else 0)
    (v : ι → R) (a : ι) :
    (M.map (Int.cast : ℤ → R) *ᵥ v) a =
      if -T.weight a i = c then v (T.reflection i a) else 0 := by
  classical
  by_cases h : -T.weight a i = c
  · have hr := T.matrix_map_row_reflection (R := R) i c M hM (T.reflection i a)
      (by simpa only [T.weight_reflection_self] using h)
    rw [T.reflection_apply_apply] at hr
    rw [Matrix.mulVec_apply, hr, single_one_dotProduct, ite_eq_left h]
  · have hr : (M.map (Int.cast : ℤ → R)).row a = 0 := by
      funext b
      by_cases hab : a = T.reflection i b
      · subst a
        simp only [T.weight_reflection_self, neg_neg] at h
        simp [Matrix.row_apply, hM, h]
      · simp [Matrix.row_apply, hM, hab]
    rw [Matrix.mulVec_apply, hr, zero_dotProduct, ite_eq_right h]

/-- The Weyl word formed from the raising and lowering matrices acts by the simple reflection,
with a minus sign in rows of coroot coordinate `-1`, over any coefficient ring. -/
theorem simpleWeyl_map_mulVec [Fintype ι] {R : Type*} [Ring R]
    (i : B) (v : ι → R) (a : ι) :
    (((1 + (T.raisingMatrix i).map (Int.cast : ℤ → R)) *
        (1 - (T.loweringMatrix i).map (Int.cast : ℤ → R)) *
        (1 + (T.raisingMatrix i).map (Int.cast : ℤ → R))) *ᵥ v) a =
      (if T.weight a i = -1 then -1 else 1) * v (T.reflection i a) := by
  simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply,
    T.matrix_map_mulVec i (-1) _ (T.raisingMatrix_apply i),
    T.matrix_map_mulVec i 1 _ (T.loweringMatrix_apply i),
    T.weight_reflection_self, T.reflection_apply_apply]
  rcases T.weight_eq_neg_one_or_eq_zero_or_eq_one a i with h | h | h
  · simp [h]
  · have hs : T.reflection i a = a := (T.reflection_eq_self_iff i a).mpr h
    simp [h, hs]
  · simp [h]

/-- Weyl words at orthogonal nodes of a minuscule weight table commute over any coefficient
ring. -/
theorem simpleWeyl_map_commute_of_cartanMatrix_eq_zero [Fintype ι] {R : Type*} [Ring R]
    (i j : B) (hij : T.cartanMatrix i j = 0) :
    Commute
      ((1 + (T.raisingMatrix i).map (Int.cast : ℤ → R)) *
        (1 - (T.loweringMatrix i).map (Int.cast : ℤ → R)) *
        (1 + (T.raisingMatrix i).map (Int.cast : ℤ → R)))
      ((1 + (T.raisingMatrix j).map (Int.cast : ℤ → R)) *
        (1 - (T.loweringMatrix j).map (Int.cast : ℤ → R)) *
        (1 + (T.raisingMatrix j).map (Int.cast : ℤ → R))) := by
  have hji := (T.cartanMatrix_zero_comm i j).mp hij
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  funext a
  conv_lhs => rw [← Matrix.mulVec_mulVec]
  conv_rhs => rw [← Matrix.mulVec_mulVec]
  simp only [T.simpleWeyl_map_mulVec,
    T.weight_reflection_of_cartanMatrix_eq_zero i j a hij,
    T.weight_reflection_of_cartanMatrix_eq_zero j i a hji,
    T.reflection_comm_of_cartanMatrix_eq_zero i j a hij]
  by_cases hi : T.weight a i = -1 <;> by_cases hj : T.weight a j = -1 <;>
    simp [hi, hj]

/-- Weyl words of a minuscule weight table satisfy the length-three braid relation when both
Cartan entries are `-1`, over any coefficient ring. -/
theorem simpleWeyl_map_braid_of_cartanMatrix_eq_neg_one [Fintype ι] {R : Type*} [Ring R]
    (i j : B) (hij : T.cartanMatrix i j = -1) (hji : T.cartanMatrix j i = -1) :
    ((1 + (T.raisingMatrix i).map (Int.cast : ℤ → R)) *
        (1 - (T.loweringMatrix i).map (Int.cast : ℤ → R)) *
        (1 + (T.raisingMatrix i).map (Int.cast : ℤ → R))) *
      ((1 + (T.raisingMatrix j).map (Int.cast : ℤ → R)) *
        (1 - (T.loweringMatrix j).map (Int.cast : ℤ → R)) *
        (1 + (T.raisingMatrix j).map (Int.cast : ℤ → R))) *
      ((1 + (T.raisingMatrix i).map (Int.cast : ℤ → R)) *
        (1 - (T.loweringMatrix i).map (Int.cast : ℤ → R)) *
        (1 + (T.raisingMatrix i).map (Int.cast : ℤ → R))) =
      ((1 + (T.raisingMatrix j).map (Int.cast : ℤ → R)) *
        (1 - (T.loweringMatrix j).map (Int.cast : ℤ → R)) *
        (1 + (T.raisingMatrix j).map (Int.cast : ℤ → R))) *
      ((1 + (T.raisingMatrix i).map (Int.cast : ℤ → R)) *
        (1 - (T.loweringMatrix i).map (Int.cast : ℤ → R)) *
        (1 + (T.raisingMatrix i).map (Int.cast : ℤ → R))) *
      ((1 + (T.raisingMatrix j).map (Int.cast : ℤ → R)) *
        (1 - (T.loweringMatrix j).map (Int.cast : ℤ → R)) *
        (1 + (T.raisingMatrix j).map (Int.cast : ℤ → R))) := by
  have href (a : ι) :
      T.reflection i (T.reflection j (T.reflection i a)) =
        T.reflection j (T.reflection i (T.reflection j a)) := by
    apply T.weight_injective
    funext k
    simp only [T.weight_reflection, T.cartanMatrix_diag, hij, hji]
    ring
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  funext a
  have hsum := T.weight_eq_neg_one_or_eq_zero_or_eq_one (T.reflection i a) j
  simp only [T.weight_reflection, hji, mul_neg_one, sub_neg_eq_add] at hsum
  conv_lhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [T.simpleWeyl_map_mulVec, href,
    T.weight_reflection, T.cartanMatrix_diag, hij, hji]
  -- `hsum` excludes the cases where both coordinates are nonzero with the same sign.
  rcases T.weight_eq_neg_one_or_eq_zero_or_eq_one a i with hi | hi | hi <;>
    rcases T.weight_eq_neg_one_or_eq_zero_or_eq_one a j with hj | hj | hj <;>
    norm_num [hi, hj] at hsum <;> norm_num [hi, hj]

/-- The entry formula for a simple Cartan generator matrix. -/
@[simp]
theorem cartanGeneratorMatrix_apply (i : B) (a b : ι) :
    T.cartanGeneratorMatrix i a b = if a = b then T.weight b i else 0 := by
  rw [cartanGeneratorMatrix, Matrix.diagonal_apply]
  split_ifs with h
  · subst b
    rfl
  · rfl

/-- The simple Cartan generator matrices are diagonal. -/
@[simp]
theorem isDiag_cartanGeneratorMatrix (i : B) : (T.cartanGeneratorMatrix i).IsDiag := by
  rw [cartanGeneratorMatrix]
  exact Matrix.isDiag_diagonal _

namespace Symmetry

variable (S : T.Symmetry)

/-- A table symmetry carries each raising matrix to the matrix at the image node, entrywise along
the weight-index permutation. -/
theorem raisingMatrix_apply (i : B) (a b : ι) :
    T.raisingMatrix (S.nodePerm i) (S.indexPerm a) (S.indexPerm b) =
      T.raisingMatrix i a b := by
  simp only [T.raisingMatrix_apply, S.weight_apply, S.reflection_apply,
    Equiv.apply_eq_iff_eq]

/-- A table symmetry carries each lowering matrix to the matrix at the image node, entrywise along
the weight-index permutation. -/
theorem loweringMatrix_apply (i : B) (a b : ι) :
    T.loweringMatrix (S.nodePerm i) (S.indexPerm a) (S.indexPerm b) =
      T.loweringMatrix i a b := by
  simp only [T.loweringMatrix_apply, S.weight_apply, S.reflection_apply,
    Equiv.apply_eq_iff_eq]

/-- A table symmetry carries each Cartan-generator matrix to the matrix at the image node,
entrywise along the weight-index permutation. -/
theorem cartanGeneratorMatrix_apply (i : B) (a b : ι) :
    T.cartanGeneratorMatrix (S.nodePerm i) (S.indexPerm a) (S.indexPerm b) =
      T.cartanGeneratorMatrix i a b := by
  simp only [T.cartanGeneratorMatrix_apply, S.weight_apply, Equiv.apply_eq_iff_eq]

/-- Reindexing a raising matrix by a table symmetry gives the raising matrix at the original
node. -/
@[simp]
theorem raisingMatrix_submatrix (i : B) :
    (T.raisingMatrix (S.nodePerm i)).submatrix S.indexPerm S.indexPerm =
      T.raisingMatrix i := by
  ext a b
  exact Symmetry.raisingMatrix_apply (T := T) S i a b

/-- Reindexing a lowering matrix by a table symmetry gives the lowering matrix at the original
node. -/
@[simp]
theorem loweringMatrix_submatrix (i : B) :
    (T.loweringMatrix (S.nodePerm i)).submatrix S.indexPerm S.indexPerm =
      T.loweringMatrix i := by
  ext a b
  exact Symmetry.loweringMatrix_apply (T := T) S i a b

/-- Reindexing a Cartan-generator matrix by a table symmetry gives the Cartan-generator matrix at
the original node. -/
@[simp]
theorem cartanGeneratorMatrix_submatrix (i : B) :
    (T.cartanGeneratorMatrix (S.nodePerm i)).submatrix S.indexPerm S.indexPerm =
      T.cartanGeneratorMatrix i := by
  ext a b
  exact Symmetry.cartanGeneratorMatrix_apply (T := T) S i a b

end Symmetry

/-! ## The Serre relations -/

variable [Fintype ι]

/-- **The raising matrix at each node squares to zero.** The raising operator carries a weight of
coordinate `-1` to its reflection, whose coordinate is `1`, and kills every weight of coordinate
`1`, so two raising steps never compose. -/
@[simp]
theorem raisingMatrix_pow_two (i : B) : T.raisingMatrix i ^ 2 = 0 := by
  ext a b
  simp only [pow_two, Matrix.mul_apply, T.raisingMatrix_apply, Matrix.zero_apply]
  by_cases hb : T.weight b i = -1
  · simp [hb, T.weight_reflection_self]
  · simp [hb]

/-- **The lowering matrix at each node squares to zero**, dually to the raising matrix. -/
@[simp]
theorem loweringMatrix_pow_two (i : B) : T.loweringMatrix i ^ 2 = 0 := by
  ext a b
  simp only [pow_two, Matrix.mul_apply, T.loweringMatrix_apply, Matrix.zero_apply]
  by_cases hb : T.weight b i = 1
  · simp [hb, T.weight_reflection_self]
  · simp [hb]

/-- The raising matrix cast into any ring squares to zero. -/
@[simp]
theorem raisingMatrix_map_mul_self {R : Type*} [Ring R] (i : B) :
    (T.raisingMatrix i).map (Int.cast : ℤ → R) * (T.raisingMatrix i).map (Int.cast : ℤ → R) =
      0 := by
  have h := congrArg (RingHom.mapMatrix (Int.castRingHom R)) (T.raisingMatrix_pow_two i)
  rw [map_pow, map_zero] at h
  simpa only [RingHom.mapMatrix_apply, Int.coe_castRingHom, pow_two] using h

/-- The lowering matrix cast into any ring squares to zero. -/
@[simp]
theorem loweringMatrix_map_mul_self {R : Type*} [Ring R] (i : B) :
    (T.loweringMatrix i).map (Int.cast : ℤ → R) * (T.loweringMatrix i).map (Int.cast : ℤ → R) =
      0 := by
  have h := congrArg (RingHom.mapMatrix (Int.castRingHom R)) (T.loweringMatrix_pow_two i)
  rw [map_pow, map_zero] at h
  simpa only [RingHom.mapMatrix_apply, Int.coe_castRingHom, pow_two] using h



private theorem lie_raisingMatrix_loweringMatrix_of_ne (i j : B) (hij : i ≠ j) :
    ⁅T.raisingMatrix i, T.loweringMatrix j⁆ = 0 := by
  rw [Ring.lie_def, raisingMatrix, loweringMatrix, ← PEquiv.toMatrix_trans,
    ← PEquiv.toMatrix_trans]
  have hcomp :
      (T.raisingPEquiv i).symm.trans (T.raisingPEquiv j) =
        (T.raisingPEquiv j).trans (T.raisingPEquiv i).symm := by
    apply PEquiv.ext
    intro a
    exact T.raisingTarget_bind_loweringTarget_of_ne j i hij.symm a
  rw [hcomp, sub_self]

private theorem lie_raisingMatrix_loweringMatrix_self (i : B) :
    ⁅T.raisingMatrix i, T.loweringMatrix i⁆ = T.cartanGeneratorMatrix i := by
  ext a b
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, T.raisingMatrix_apply,
    T.loweringMatrix_apply, mul_ite, mul_one, mul_zero, cartanGeneratorMatrix,
    Matrix.diagonal_apply]
  rcases T.weight_eq_neg_one_or_eq_zero_or_eq_one b i with h | h | h
  all_goals simp [h, T.weight_reflection_self, T.reflection_apply_apply]
  all_goals by_cases hab : a = b <;> simp_all

private theorem lie_cartanGeneratorMatrix_eq_smul_of_apply (i j : B) (M : Matrix ι ι ℤ) (s : ℤ)
    (hM : ∀ a b, M a b = if T.weight b j = s ∧ a = T.reflection j b then 1 else 0) :
    ⁅T.cartanGeneratorMatrix i, M⁆ = (-s * T.cartanMatrix i j) • M := by
  ext a b
  rw [(T.isDiag_cartanGeneratorMatrix i).lie_apply, hM a b, Matrix.smul_apply, hM a b]
  simp only [T.cartanGeneratorMatrix_apply, ite_true]
  split_ifs with h
  · obtain ⟨hb, rfl⟩ := h
    rw [T.weight_reflection, hb]
    simp
  · simp

private theorem lie_cartanGeneratorMatrix_raisingMatrix (i j : B) :
    ⁅T.cartanGeneratorMatrix i, T.raisingMatrix j⁆ = T.cartanMatrix i j • T.raisingMatrix j := by
  simpa using T.lie_cartanGeneratorMatrix_eq_smul_of_apply i j (T.raisingMatrix j) (-1)
    (T.raisingMatrix_apply j)

private theorem lie_cartanGeneratorMatrix_loweringMatrix (i j : B) :
    ⁅T.cartanGeneratorMatrix i, T.loweringMatrix j⁆ =
      -(T.cartanMatrix i j • T.loweringMatrix j) := by
  simpa using T.lie_cartanGeneratorMatrix_eq_smul_of_apply i j (T.loweringMatrix j) 1
    (T.loweringMatrix_apply j)

omit [Fintype ι] in
private theorem cartanGeneratorMatrix_ne_zero (i : B) (hi : ∃ a, T.weight a i = -1) :
    T.cartanGeneratorMatrix i ≠ 0 := by
  intro hzero
  obtain ⟨a, ha⟩ := hi
  have h := congrFun (congrFun hzero a) a
  simp only [T.cartanGeneratorMatrix_apply, ite_true, Matrix.zero_apply] at h
  omega

/-- **At a node carrying a weight of coordinate `-1`, the three integral matrices of the table
form an `sl₂` triple.** The hypothesis is what makes the Cartan generator nonzero; at a node whose
coordinates all vanish the three matrices are zero, and `IsSl2Triple` asks its `h` to be nonzero. -/
theorem isSl2Triple (i : B) (hi : ∃ a, T.weight a i = -1) :
    _root_.IsSl2Triple (T.cartanGeneratorMatrix i) (T.raisingMatrix i) (T.loweringMatrix i) where
  h_ne_zero := T.cartanGeneratorMatrix_ne_zero i hi
  lie_e_f := T.lie_raisingMatrix_loweringMatrix_self i
  lie_h_e_nsmul := by
    rw [T.lie_cartanGeneratorMatrix_raisingMatrix, T.cartanMatrix_diag]
    simp
  lie_h_f_nsmul := by
    rw [T.lie_cartanGeneratorMatrix_loweringMatrix, T.cartanMatrix_diag]
    simp

omit [Fintype ι] in
/-- **A node no weight is negative at carries the zero raising matrix.** -/
theorem raisingMatrix_eq_zero (i : B) (hi : ¬ ∃ a, T.weight a i = -1) :
    T.raisingMatrix i = 0 := by
  ext a b
  rw [T.raisingMatrix_apply, Matrix.zero_apply, ite_eq_right_iff]
  exact fun hb => absurd ⟨b, hb.1⟩ hi

omit [Fintype ι] in
/-- **A node no weight is negative at carries the zero lowering matrix**, a weight of coordinate
`1` reflecting to one of coordinate `-1`. -/
theorem loweringMatrix_eq_zero (i : B) (hi : ¬ ∃ a, T.weight a i = -1) :
    T.loweringMatrix i = 0 := by
  ext a b
  rw [T.loweringMatrix_apply, Matrix.zero_apply, ite_eq_right_iff]
  refine fun hb => absurd ⟨T.reflection i b, ?_⟩ hi
  rw [T.weight_reflection_self, hb.1]

/-- **The integral matrices of a minuscule weight table satisfy the Serre relations of its Cartan
matrix.** -/
theorem isSerreSystem :
    TauCeti.IsSerreSystem ℤ T.cartanMatrix T.cartanGeneratorMatrix T.raisingMatrix
      T.loweringMatrix where
  lie_H_H := fun _ _ ↦ (Matrix.commute_diagonal _ _).lie_eq
  lie_E_F_self := T.lie_raisingMatrix_loweringMatrix_self
  lie_E_F_of_ne := T.lie_raisingMatrix_loweringMatrix_of_ne
  lie_H_E := T.lie_cartanGeneratorMatrix_raisingMatrix
  lie_H_F := T.lie_cartanGeneratorMatrix_loweringMatrix
  ad_pow_lie_E_E i j := by
    by_cases hi : ∃ a, T.weight a i = -1
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · exact TauCeti.ad_pow_lie_eq_zero_of_isSl2Triple_of_lie_h_eq_smul_of_lie_f_eq_zero
          (T.isSl2Triple i hi) (T.lie_cartanGeneratorMatrix_raisingMatrix i j)
          (by rw [← lie_skew, T.lie_raisingMatrix_loweringMatrix_of_ne j i hij.symm, neg_zero])
    · rw [T.raisingMatrix_eq_zero i hi]
      simp
  ad_pow_lie_F_F i j := by
    by_cases hi : ∃ a, T.weight a i = -1
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · exact TauCeti.ad_pow_lie_eq_zero_of_isSl2Triple_of_lie_h_eq_smul_of_lie_f_eq_zero
          (T.isSl2Triple i hi).symm
          (by
            rw [neg_lie, T.lie_cartanGeneratorMatrix_loweringMatrix i j, neg_neg]
            simp only [Int.cast_id])
          (T.lie_raisingMatrix_loweringMatrix_of_ne i j hij)
    · rw [T.loweringMatrix_eq_zero i hi]
      simp

variable [DecidableEq B]

/-- The integral representation of the Serre presentation named by a minuscule weight table. -/
noncomputable def serreRepresentation :
    Matrix.ToLieAlgebra ℤ T.cartanMatrix →ₗ⁅ℤ⁆ Matrix ι ι ℤ :=
  TauCeti.serreLift T.isSerreSystem

/-- The representation sends a Cartan generator to its diagonal weight matrix. -/
@[simp]
theorem serreRepresentation_serreH (i : B) :
    T.serreRepresentation (TauCeti.serreH ℤ T.cartanMatrix i) = T.cartanGeneratorMatrix i :=
  TauCeti.serreLift_serreH T.isSerreSystem i

/-- The representation sends a positive generator to its raising matrix. -/
@[simp]
theorem serreRepresentation_serreE (i : B) :
    T.serreRepresentation (TauCeti.serreE ℤ T.cartanMatrix i) = T.raisingMatrix i :=
  TauCeti.serreLift_serreE T.isSerreSystem i

/-- The representation sends a negative generator to its lowering matrix. -/
@[simp]
theorem serreRepresentation_serreF (i : B) :
    T.serreRepresentation (TauCeti.serreF ℤ T.cartanMatrix i) = T.loweringMatrix i :=
  TauCeti.serreLift_serreF T.isSerreSystem i

end MinusculeWeightTable

end TauCeti
