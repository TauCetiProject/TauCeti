/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Equivariant
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.Data.Setoid.Finite
public import TauCeti.GroupTheory.Perm.Basic
public import TauCeti.RepresentationTheory.FunLeft

/-!
# Permutation-equivariant linear layers on tensors

An order-`k` tensor over a semiring is a function on `k`-tuples of labels in `Fin n`.
The representation `TauCeti.tensorPerm` relabels every coordinate by the same permutation `σ`.
At a tuple `a`, the relabelled tensor has value `x (σ.symm ∘ a)` (`TauCeti.tensorPerm_apply`).
Relabelling sends the coordinate vector at `a` to the one at `σ ∘ a` (`TauCeti.tensorPerm_single`).

Over a commutative semiring, `TauCeti.equivariantMaps` is the submodule of linear maps
between tensors of orders `k` and `l` that intertwine these operators
(`LinearMap.mem_equivariantMaps`). By
`LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_comp`, a matrix
represents such a map exactly when its entries are constant on each orbit of pairs
of output and input tuples. Thus one coefficient per orbit specifies the layer.

The orbit of a pair `(a, b)` of input and output tuples is determined by its *equality pattern*
`Setoid.ker (Fin.append a b)`, the set partition of `Fin (k + l)` into the classes on which the
concatenated tuple is constant (`Equiv.Perm.ker_append_comp`,
`TauCeti.exists_perm_of_ker_append_eq`). The patterns that occur are exactly the set partitions
with at most `n` blocks (`TauCeti.exists_ker_append_eq_iff_card_quotient_le`). The
*pattern map* `TauCeti.patternMap` of a set partition `γ` has matrix entry `1` at the pairs of
pattern `γ` and `0` elsewhere (`Setoid.toMatrix'_patternMap_apply`). The pattern maps of the set
partitions with at most `n` blocks form a basis `TauCeti.patternBasis` of
`TauCeti.equivariantMaps` (`TauCeti.exists_basis_patternMap`), over every commutative semiring.
The coordinate of a layer at `γ` is its matrix entry at any pair of pattern `γ`
(`TauCeti.patternBasis_repr_apply`). So over a commutative semiring with the strong rank
condition, for instance a field, the dimension is the number of those partitions
(`TauCeti.finrank_equivariantMaps_eq_card`).

## References

* H. Maron, H. Ben-Hamu, N. Shamir and Y. Lipman, *Invariant and equivariant graph networks*,
  ICLR 2019, Proposition 1 (arXiv:1812.09902v2, p. 4). We give the entrywise criterion
  for arbitrary input and output orders over a commutative semiring. Their Proposition 2 and
  Theorem 1 (p. 5) treat invariant layers and equivariant layers of equal order `k → k`; the
  general `k → l` case is stated in the introduction (p. 2) and sketched at the end of Section 3
  (p. 7). Each indexes the basis by all set partitions of the index set (of `Fin (2 * k)`, or of
  `Fin (k + l)`); this is correct only when that set has at most `n` elements, since a partition
  with more than `n` blocks is the pattern of no pair and its pattern map is zero.
-/

public section

namespace TauCeti

section

variable (K : Type*) [Semiring K] (n k : ℕ) (σ : Equiv.Perm (Fin n))

/-- The representation of label permutations on order-`k` tensors by inverse translation. -/
def tensorPerm : Representation K (Equiv.Perm (Fin n)) ((Fin k → Fin n) → K) :=
  (Representation.trivial K (Equiv.Perm (Fin n)) K).funLeft (Fin k → Fin n)

/-- Relabelling by `σ` is the domain action of its inverse on tensor functions. -/
theorem tensorPerm_apply_eq_smul (x : (Fin k → Fin n) → K) :
    tensorPerm K n k σ x = DomMulAct.mk σ.symm • x := by
  funext a
  rw [tensorPerm, Representation.funLeft_trivial_apply, DomMulAct.smul_apply,
    Equiv.symm_apply_apply, Equiv.Perm.inv_def]

/-- Evaluation of a relabelled tensor at a tuple. -/
@[simp]
theorem tensorPerm_apply (x : (Fin k → Fin n) → K) (a : Fin k → Fin n) :
    tensorPerm K n k σ x a = x (σ.symm ∘ a) := by
  simp only [tensorPerm_apply_eq_smul, DomMulAct.smul_apply, Equiv.symm_apply_apply,
    Pi.smul_def, Equiv.Perm.smul_def, Function.comp_def]

/-- Relabelling sends a tensor supported at `a` to the corresponding tensor at `σ ∘ a`. -/
-- Simplify the single before evaluating the resulting tensor at a tuple.
@[simp↓]
theorem tensorPerm_single (a : Fin k → Fin n) (c : K) :
    tensorPerm K n k σ (Pi.single a c) = Pi.single (σ ∘ a) c := by
  funext b
  simpa [tensorPerm_apply, Equiv.arrowCongr] using
    congrFun (Pi.single_comp_equiv (Equiv.arrowCongr (Equiv.refl (Fin k)) σ.symm) a c) b

end

/-- The submodule of linear maps from order-`k` to order-`l` tensors that commute with
every relabelling of `Fin n`, using the domain action on tensor functions. -/
def equivariantMaps (K : Type*) [CommSemiring K] (n k l : ℕ) :
    Submodule K (((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) :=
  equivariantLinearMaps K (DomMulAct (Equiv.Perm (Fin n))) K _ _

end TauCeti

open TauCeti

namespace LinearMap

variable {K : Type*} [CommSemiring K] {n k l : ℕ}
  (T : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K))

/-- A tensor layer is equivariant when it intertwines the input and output permutations. -/
@[simp]
theorem mem_equivariantMaps :
    T ∈ equivariantMaps K n k l ↔
      ∀ σ, T ∘ₗ tensorPerm K n k σ = tensorPerm K n l σ ∘ₗ T := by
  rw [equivariantMaps, mem_equivariantLinearMaps, DomMulAct.mk.surjective.forall,
    Equiv.symm_bijective.surjective.forall]
  simp only [LinearMap.ext_iff, comp_apply, tensorPerm_apply_eq_smul]

/-- A linear tensor layer is equivariant exactly when simultaneous relabelling of the
output and input tuples leaves each matrix entry unchanged. -/
theorem mem_equivariantMaps_iff_forall_toMatrix'_apply_comp :
    T ∈ equivariantMaps K n k l ↔
      ∀ (σ : Equiv.Perm (Fin n)) (b : Fin l → Fin n) (a : Fin k → Fin n),
        toMatrix' T (σ ∘ b) (σ ∘ a) = toMatrix' T b a := by
  rw [T.mem_equivariantMaps]
  refine forall_congr' fun σ ↦ ?_
  -- Compare the two composites at row `σ ∘ b` and column `a`.
  rw [← toMatrix'.injective.eq_iff, ← Matrix.ext_iff, σ.surjective.comp_left.forall]
  simp [← Function.comp_assoc]

end LinearMap

namespace Equiv.Perm

/-- Relabelling both tuples by the same permutation does not change their equality pattern. -/
@[simp]
theorem ker_append_comp {α : Type*} {k l : ℕ} (σ : Equiv.Perm α) (a : Fin k → α)
    (b : Fin l → α) : Setoid.ker (Fin.append (σ ∘ a) (σ ∘ b)) = Setoid.ker (Fin.append a b) :=
  (exists_perm_comp_eq_iff_ker_eq.mp ⟨σ, Fin.comp_append σ a b⟩).symm

end Equiv.Perm

namespace TauCeti

/-- Two pairs of tuples with the same equality pattern differ by one relabelling. -/
theorem exists_perm_of_ker_append_eq {α : Type*} {k l : ℕ} {a a' : Fin k → α}
    {b b' : Fin l → α} (h : Setoid.ker (Fin.append a b) = Setoid.ker (Fin.append a' b')) :
    ∃ σ : Equiv.Perm α, σ ∘ a = a' ∧ σ ∘ b = b' := by
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_iff_ker_eq.mpr h
  rw [Fin.comp_append, Fin.append_inj] at hσ
  exact ⟨σ, hσ⟩

section Pattern

variable (K : Type*) [CommSemiring K] (n k l : ℕ)

open scoped Classical in
/-- The *pattern map* of a set partition `γ` of `Fin (k + l)`: the linear map from order-`k` to
order-`l` tensors whose matrix entry at output tuple `b` and input tuple `a` is `1` when the
equality pattern `Setoid.ker (Fin.append a b)` of the pair is `γ`, and `0` otherwise. -/
noncomputable def patternMap (γ : Setoid (Fin (k + l))) :
    ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K) :=
  (Matrix.of fun b a ↦ if Setoid.ker (Fin.append a b) = γ then 1 else 0).mulVecLin

variable {K n k l}

/-- The equality pattern of a pair of tuples with values in `Fin n` has at most `n` blocks, and
every set partition with at most `n` blocks is such a pattern. -/
theorem exists_ker_append_eq_iff_card_quotient_le {γ : Setoid (Fin (k + l))} :
    (∃ (a : Fin k → Fin n) (b : Fin l → Fin n), Setoid.ker (Fin.append a b) = γ) ↔
      Nat.card (Quotient γ) ≤ n := by
  rw [← Nat.card_fin n, ← Setoid.exists_ker_eq_iff_card_quotient_le, Nat.card_fin,
    (Fin.appendEquiv k l).surjective.exists, Prod.exists]
  rfl

end Pattern

end TauCeti

namespace Setoid

variable {K : Type*} [CommSemiring K] {n k l : ℕ}

/-- The matrix entry of a pattern map. -/
theorem toMatrix'_patternMap_apply (γ : Setoid (Fin (k + l))) (b : Fin l → Fin n)
    (a : Fin k → Fin n) [Decidable (ker (Fin.append a b) = γ)] :
    LinearMap.toMatrix' (patternMap K n k l γ) b a =
      if ker (Fin.append a b) = γ then 1 else 0 := by
  rw [patternMap, Matrix.toMatrix'_mulVecLin, Matrix.of_apply]
  congr

/-- A pattern map sums the input tensor over the input tuples whose pattern with `b` is `γ`. -/
theorem patternMap_apply [DecidableEq (Setoid (Fin (k + l)))] (γ : Setoid (Fin (k + l)))
    (x : (Fin k → Fin n) → K) (b : Fin l → Fin n) :
    patternMap K n k l γ x b = ∑ a with ker (Fin.append a b) = γ, x a := by
  rw [← LinearMap.toMatrix'_mulVec, Matrix.mulVec, dotProduct, Finset.sum_filter]
  simp_rw [toMatrix'_patternMap_apply, ite_mul, one_mul, zero_mul]

/-- Pattern maps are equivariant. -/
theorem patternMap_mem_equivariantMaps (γ : Setoid (Fin (k + l))) :
    patternMap K n k l γ ∈ equivariantMaps K n k l := by
  classical
  rw [LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_comp]
  intro σ b a
  simp only [toMatrix'_patternMap_apply, Equiv.Perm.ker_append_comp]

end Setoid

namespace TauCeti

section Pattern

variable {K : Type*} [CommSemiring K] {n k l : ℕ}

variable (n) in
/-- The equality pattern of a pair of tuples, as a set partition with at most `n` blocks. -/
private def pairPattern (a : Fin k → Fin n) (b : Fin l → Fin n) :
    {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} :=
  ⟨Setoid.ker (Fin.append a b), exists_ker_append_eq_iff_card_quotient_le.mp ⟨a, b, rfl⟩⟩

private theorem pairPattern_comp (σ : Equiv.Perm (Fin n)) (a : Fin k → Fin n)
    (b : Fin l → Fin n) : pairPattern n (σ ∘ a) (σ ∘ b) = pairPattern n a b :=
  Subtype.ext (σ.ker_append_comp a b)

private theorem surjective_pairPattern :
    Function.Surjective fun p : (Fin l → Fin n) × (Fin k → Fin n) ↦ pairPattern n p.2 p.1 :=
  fun γ ↦ by
    obtain ⟨a, b, hab⟩ := exists_ker_append_eq_iff_card_quotient_le.mpr γ.property
    exact ⟨(b, a), Subtype.ext hab⟩

variable (K n k l) in
/-- The equivariant layer whose matrix entry at `(b, a)` is the coefficient that `c` gives to the
equality pattern of `(a, b)`: precomposition with the pattern of a pair, read as a matrix. -/
private noncomputable def ofPatternCoeffs :
    ({γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} → K) →ₗ[K]
      equivariantMaps K n k l :=
  LinearMap.codRestrict _ (Matrix.toLin'.toLinearMap ∘ₗ (Matrix.ofLinearEquiv K).toLinearMap ∘ₗ
      (LinearEquiv.curry K K _ _).toLinearMap ∘ₗ
      LinearMap.funLeft K K fun p : (Fin l → Fin n) × (Fin k → Fin n) ↦ pairPattern n p.2 p.1)
    fun c ↦ by
      rw [LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_comp]
      intro σ b a
      simp [LinearMap.funLeft_apply, pairPattern_comp]

private theorem toMatrix'_ofPatternCoeffs_apply
    (c : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} → K) (b : Fin l → Fin n)
    (a : Fin k → Fin n) :
    LinearMap.toMatrix' (ofPatternCoeffs K n k l c : ((Fin k → Fin n) → K) →ₗ[K] _) b a =
      c (pairPattern n a b) := by
  simp [ofPatternCoeffs, LinearMap.funLeft_apply]

private theorem bijective_ofPatternCoeffs : Function.Bijective (ofPatternCoeffs K n k l) := by
  constructor
  · -- Precomposition with the surjective pattern map is injective.
    refine fun c d h ↦ LinearMap.funLeft_injective_of_surjective K K _ surjective_pairPattern ?_
    exact Function.curry_injective (by simpa [ofPatternCoeffs] using congrArg Subtype.val h)
  · -- Read the coefficients of an equivariant layer off one pair per pattern.
    rintro ⟨T, hT⟩
    rw [LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_comp] at hT
    choose a b hab using fun γ : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} ↦
      exists_ker_append_eq_iff_card_quotient_le.mpr γ.property
    refine ⟨fun γ ↦ LinearMap.toMatrix' T (b γ) (a γ),
      Subtype.ext (LinearMap.toMatrix'.injective (Matrix.ext fun b' a' ↦ ?_))⟩
    rw [toMatrix'_ofPatternCoeffs_apply]
    obtain ⟨σ, ha, hb⟩ := exists_perm_of_ker_append_eq (hab (pairPattern n a' b'))
    have := hT σ (b (pairPattern n a' b')) (a (pairPattern n a' b'))
    rw [ha, hb] at this
    exact this.symm

variable (K n k l) in
/-- The *pattern basis* of the permutation-equivariant linear maps from order-`k` to order-`l`
tensors over `Fin n`: it is indexed by the set partitions of `Fin (k + l)` with at most `n`
blocks, and its vector at `γ` is the pattern map of `γ` (`TauCeti.patternBasis_apply`). -/
noncomputable def patternBasis :
    Module.Basis {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} K
      (equivariantMaps K n k l) :=
  .ofEquivFun (LinearEquiv.ofBijective _ bijective_ofPatternCoeffs).symm

/-- The vectors of the pattern basis are the pattern maps. -/
@[simp]
theorem patternBasis_apply (γ : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n}) :
    (patternBasis K n k l γ : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) =
      patternMap K n k l γ := by
  classical
  refine LinearMap.toMatrix'.injective (Matrix.ext fun b a ↦ ?_)
  simp only [patternBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm,
    LinearEquiv.ofBijective_apply]
  rw [toMatrix'_ofPatternCoeffs_apply, Setoid.toMatrix'_patternMap_apply, Pi.single_apply,
    pairPattern]
  exact if_congr Subtype.ext_iff rfl rfl

/-- The coordinate of an equivariant layer at a pattern `γ` is its matrix entry at any pair of
tuples with equality pattern `γ`. -/
theorem patternBasis_repr_apply (T : equivariantMaps K n k l)
    {γ : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n}} {a : Fin k → Fin n}
    {b : Fin l → Fin n} (h : Setoid.ker (Fin.append a b) = γ) :
    (patternBasis K n k l).repr T γ = LinearMap.toMatrix' (T : _ →ₗ[K] _) b a := by
  rw [patternBasis, Module.Basis.ofEquivFun_repr_apply]
  conv_rhs => rw [← (LinearEquiv.ofBijective _ bijective_ofPatternCoeffs).apply_symm_apply T]
  rw [LinearEquiv.ofBijective_apply, toMatrix'_ofPatternCoeffs_apply,
    show pairPattern n a b = γ from Subtype.ext h]

variable (K n k l) in
/-- **Pattern basis of equivariant tensor layers.** The pattern maps of the set partitions of
`Fin (k + l)` with at most `n` blocks form a basis of the linear maps from order-`k` to order-`l`
tensors over `Fin n` that commute with every permutation of `Fin n`. -/
theorem exists_basis_patternMap :
    ∃ v : Module.Basis {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} K
        (equivariantMaps K n k l),
      ∀ γ, (v γ : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) = patternMap K n k l γ :=
  ⟨patternBasis K n k l, patternBasis_apply⟩

variable (K n k l) in
/-- The dimension of the equivariant layers from order-`k` to order-`l` tensors over `Fin n` is the
number of set partitions of `Fin (k + l)` with at most `n` blocks. -/
theorem finrank_equivariantMaps_eq_card [StrongRankCondition K] :
    Module.finrank K (equivariantMaps K n k l) =
      Nat.card {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} :=
  Module.finrank_eq_nat_card_basis (patternBasis K n k l)

end Pattern

end TauCeti
