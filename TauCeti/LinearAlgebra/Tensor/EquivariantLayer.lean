/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Equivariant
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.Data.Setoid.Finite
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Setoid.Ker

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

The orbit of a pair `(a, b)` of an input and an output tuple is determined by its equality pattern
`Setoid.ker (Fin.append a b)`, the equivalence relation on the `k + l` positions identifying two
positions carrying the same label
(`LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq`), and the patterns that
occur are the equivalence relations with at most `n` classes. The pattern map
`TauCeti.patternMap K n k l γ` has matrix the indicator of the pairs with pattern `γ`. The pattern
maps of the equivalence relations on `Fin (k + l)` with at most `n` classes form a basis of the
equivariant layers, `TauCeti.patternBasis`, and the coordinate of a layer at a pattern is its
matrix entry at any pair with that pattern (`TauCeti.patternBasis_repr_apply`). A pattern with
more than `n` classes has pattern map zero (`TauCeti.patternMap_eq_zero_of_lt_card`), so the
dimension is the number of equivalence relations with at most `n` classes, not the Bell number
`B(k + l)` when `n < k + l`.

## References

* H. Maron, H. Ben-Hamu, N. Shamir and Y. Lipman, *Invariant and equivariant graph networks*,
  ICLR 2019, Proposition 1 (arXiv:1812.09902v2, p. 4). We give the entrywise criterion
  for arbitrary input and output orders over a commutative semiring.
* Maron, Ben-Hamu, Shamir and Lipman, *op. cit.*, Proposition 2 (p. 5) and Theorem 1 (p. 5): the
  basis of equality-pattern maps. They index it by all partitions of the `k + l` positions, which
  is correct only when `k + l ≤ n`; here the index set is the partitions with at most `n` blocks,
  for every `n` and over every commutative semiring.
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

namespace LinearMap

variable {K : Type*} [CommSemiring K] {n k l : ℕ}
  (T : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K))

/-- A tensor layer is equivariant exactly when each matrix entry depends only on the equality
pattern `Setoid.ker (Fin.append a b)` of the input tuple `a` followed by the output tuple `b`. -/
theorem mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq :
    T ∈ equivariantMaps K n k l ↔
      ∀ (a a' : Fin k → Fin n) (b b' : Fin l → Fin n),
        Setoid.ker (Fin.append a b) = Setoid.ker (Fin.append a' b') →
          toMatrix' T b a = toMatrix' T b' a' := by
  rw [T.mem_equivariantMaps_iff_forall_toMatrix'_apply_comp]
  refine ⟨fun hT a a' b b' h ↦ ?_, fun hT σ b a ↦ hT _ _ _ _ ?_⟩
  · -- Equal patterns are related by a permutation of the labels.
    obtain ⟨σ, hσ⟩ := Setoid.ker_eq_ker_iff_exists_perm_comp_eq.1 h
    rw [Fin.comp_append] at hσ
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
      ((Fin.appendEquiv k l).injective (a₁ := (σ ∘ a, σ ∘ b)) (a₂ := (a', b')) hσ)
    exact (hT σ b a).symm
  · rw [← Fin.comp_append]
    exact Setoid.ker_comp_of_injective σ.injective _

end LinearMap

namespace TauCeti

section Pattern

variable (K : Type*) [CommSemiring K] (n k l : ℕ)

open Classical in
/-- The pattern map of an equivalence relation `γ` on `Fin (k + l)`: the linear map from
order-`k` to order-`l` tensors whose matrix entry at output tuple `b` and input tuple `a` is `1`
when the equality pattern `Setoid.ker (Fin.append a b)` of the pair is `γ`, and `0` otherwise. -/
noncomputable def patternMap (γ : Setoid (Fin (k + l))) :
    ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K) :=
  (Matrix.of fun b a ↦ if Setoid.ker (Fin.append a b) = γ then (1 : K) else 0).mulVecLin

variable {K n k l}

open Classical in
/-- The matrix of a pattern map is the indicator of the pairs with the given equality pattern. -/
theorem toMatrix'_patternMap (γ : Setoid (Fin (k + l))) (b : Fin l → Fin n)
    (a : Fin k → Fin n) :
    LinearMap.toMatrix' (patternMap K n k l γ) b a =
      if Setoid.ker (Fin.append a b) = γ then 1 else 0 := by
  rw [patternMap, Matrix.toMatrix'_mulVecLin, Matrix.of_apply]

open Classical in
/-- A pattern map sums the input tensor over the input tuples whose pattern with the output tuple
is the given one. -/
theorem patternMap_apply (γ : Setoid (Fin (k + l))) (x : (Fin k → Fin n) → K)
    (b : Fin l → Fin n) :
    patternMap K n k l γ x b = ∑ a with Setoid.ker (Fin.append a b) = γ, x a := by
  simp [patternMap, Matrix.mulVec, dotProduct, Finset.sum_filter]

open Classical in
/-- A pattern map sends the tensor supported at the input tuple `a` to the tensor supported at the
output tuples `b` whose pattern with `a` is the given one. -/
@[simp]
theorem patternMap_single (γ : Setoid (Fin (k + l))) (a : Fin k → Fin n) (c : K)
    (b : Fin l → Fin n) :
    patternMap K n k l γ (Pi.single a c) b = if Setoid.ker (Fin.append a b) = γ then c else 0 := by
  rw [patternMap_apply, Finset.sum_filter, Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [ha'])
    (by simp)]
  simp

/-- Every pattern map is equivariant. -/
theorem patternMap_mem_equivariantMaps (γ : Setoid (Fin (k + l))) :
    patternMap K n k l γ ∈ equivariantMaps K n k l := by
  rw [LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq]
  intro a a' b b' h
  rw [toMatrix'_patternMap, toMatrix'_patternMap, h]

/-- The equality pattern of a pair of tuples with labels in `Fin n` has at most `n` classes. -/
private theorem card_quotient_ker_append_le (a : Fin k → Fin n) (b : Fin l → Fin n) :
    Nat.card (Quotient (Setoid.ker (Fin.append a b))) ≤ n :=
  (Setoid.card_quotient_ker_le _).trans_eq (Nat.card_fin n)

/-- A pattern with more than `n` classes is the pattern of no pair of tuples with labels in
`Fin n`, so its pattern map vanishes. -/
theorem patternMap_eq_zero_of_lt_card {γ : Setoid (Fin (k + l))}
    (hγ : n < Nat.card (Quotient γ)) : patternMap K n k l γ = 0 := by
  refine LinearMap.toMatrix'.injective (Matrix.ext fun b a ↦ ?_)
  have h : Setoid.ker (Fin.append a b) ≠ γ := by
    rintro rfl
    exact hγ.not_ge (card_quotient_ker_append_le a b)
  simp only [toMatrix'_patternMap, h, ↓reduceIte, map_zero, Matrix.zero_apply]

section Basis

/-- Every equivalence relation on `Fin (k + l)` with at most `n` classes is the equality pattern
of a pair of tuples with labels in `Fin n`. -/
private theorem exists_ker_append_eq
    (γ : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n}) :
    ∃ p : (Fin k → Fin n) × (Fin l → Fin n), Setoid.ker (Fin.append p.1 p.2) = γ.val := by
  obtain ⟨c, hc⟩ :=
    (Setoid.exists_ker_eq_iff_card_quotient_le (β := Fin n) γ.val).2
      (γ.property.trans_eq (Nat.card_fin n).symm)
  exact ⟨(fun i ↦ c (Fin.castAdd l i), fun i ↦ c (Fin.natAdd k i)), by
    rwa [Fin.append_castAdd_natAdd]⟩

variable (K n k l)

/-- The coordinates of an equivariant tensor layer: its matrix entry at one pair of tuples with
each equality pattern. -/
private noncomputable def patternCoords :
    equivariantMaps K n k l ≃ₗ[K]
      ({γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} → K) where
  toFun T γ := LinearMap.toMatrix' (T : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K))
    (exists_ker_append_eq γ).choose.2 (exists_ker_append_eq γ).choose.1
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun f := ⟨Matrix.mulVecLin (Matrix.of fun b a ↦
      f ⟨Setoid.ker (Fin.append a b), card_quotient_ker_append_le a b⟩), by
    rw [LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq]
    intro a a' b b' h
    simp only [Matrix.toMatrix'_mulVecLin, Matrix.of_apply, h]⟩
  left_inv T := by
    refine Subtype.ext (LinearMap.toMatrix'.injective (Matrix.ext fun b a ↦ ?_))
    rw [Matrix.toMatrix'_mulVecLin, Matrix.of_apply]
    exact (LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq _).1 T.property
      _ _ _ _ (exists_ker_append_eq _).choose_spec
  right_inv f := funext fun γ ↦ by
    simp only [Matrix.toMatrix'_mulVecLin, Matrix.of_apply]
    exact congrArg f (Subtype.ext (exists_ker_append_eq γ).choose_spec)

/-- **The pattern basis.** The pattern maps of the equivalence relations on `Fin (k + l)` with at
most `n` classes form a basis of the linear maps from order-`k` to order-`l` tensors that commute
with every relabelling of `Fin n` (`TauCeti.patternBasis_apply`). The coordinate at a pattern is
the matrix entry at any pair of tuples with that pattern (`TauCeti.patternBasis_repr_apply`). -/
noncomputable def patternBasis :
    Module.Basis {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} K
      (equivariantMaps K n k l) :=
  .ofEquivFun (patternCoords K n k l)

variable {K n k l}

/-- The pattern basis vector at a pattern is its pattern map. -/
@[simp]
theorem patternBasis_apply (γ : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n}) :
    (patternBasis K n k l γ : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) =
      patternMap K n k l γ := by
  classical
  refine LinearMap.toMatrix'.injective (Matrix.ext fun b a ↦ ?_)
  rw [toMatrix'_patternMap]
  simp [patternBasis, patternCoords, Pi.single_apply, Subtype.ext_iff]

/-- The coordinate of an equivariant tensor layer at a pattern is its matrix entry at any pair of
tuples with that pattern. -/
theorem patternBasis_repr_apply (T : equivariantMaps K n k l)
    (γ : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n}) {a : Fin k → Fin n}
    {b : Fin l → Fin n} (h : Setoid.ker (Fin.append a b) = γ) :
    (patternBasis K n k l).repr T γ =
      LinearMap.toMatrix' (T : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) b a := by
  rw [patternBasis, Module.Basis.ofEquivFun_repr_apply]
  exact (LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq _).1 T.property
    _ _ _ _ ((exists_ker_append_eq γ).choose_spec.trans h.symm)

variable (K n k l)

/-- **Pattern basis of equivariant tensor layers** (Maron–Ben-Hamu–Shamir–Lipman, Prop. 2, with
the index set corrected). The pattern maps of the equivalence relations on `Fin (k + l)` with at
most `n` classes lie in `TauCeti.equivariantMaps K n k l` and form a basis of it. -/
theorem exists_basis_patternMap :
    ∃ B : Module.Basis {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} K
        (equivariantMaps K n k l),
      ∀ γ, (B γ : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) = patternMap K n k l γ :=
  ⟨patternBasis K n k l, patternBasis_apply⟩

end Basis

end Pattern

end TauCeti
