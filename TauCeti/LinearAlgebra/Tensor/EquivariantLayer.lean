/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Equivariant
public import TauCeti.Data.Setoid.Finite
public import TauCeti.RepresentationTheory.FunLeft
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Setoid.Basic
import TauCeti.GroupTheory.Perm.Basic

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

The orbit of a pair `(a, b)` of an input and an output tuple is recorded by its *equality
pattern* `Setoid.ker (Fin.append a b)`, the set partition of `Fin (k + l)` into the positions
carrying the same label. Two pairs lie in one orbit exactly when their patterns agree, so a
layer is equivariant exactly when its matrix entries are constant on each equality pattern
(`LinearMap.mem_equivariantMaps_iff_forall_ker_append_eq`); the patterns that occur are the
set partitions with at most `n` blocks. The *pattern map* `TauCeti.patternMap` of a set partition
`γ` has matrix entry `1` at the pairs with pattern `γ` and `0` elsewhere. The pattern maps of the
set partitions with at most `n` blocks form a basis of the equivariant layers,
`TauCeti.patternBasis` (`TauCeti.coe_patternBasis`), whose coordinates are matrix entries
(`TauCeti.patternBasis_repr_apply`); the pattern maps of the other partitions vanish
(`TauCeti.patternMap_eq_zero`).

## References

* H. Maron, H. Ben-Hamu, N. Shamir and Y. Lipman, *Invariant and equivariant graph networks*,
  ICLR 2019, Proposition 1 (arXiv:1812.09902v2, p. 4). We give the entrywise criterion
  for arbitrary input and output orders over a commutative semiring. The pattern basis is their
  Proposition 2 and Theorem 1 (p. 5), with the index set corrected: they index the basis by all
  set partitions of `Fin (k + l)`, which is right only when `k + l ≤ n`; in general only the
  partitions with at most `n` blocks occur as equality patterns. For `n = 1` and `k = l = 1` the
  equivariant layers form a line, while `Fin 2` has two set partitions.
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

namespace TauCeti

/-! ### The pattern basis -/

section Pattern

variable {n k l : ℕ}

/-- Relabelling a pair of tuples by one permutation does not change its equality pattern. -/
private theorem ker_append_perm_comp (σ : Equiv.Perm (Fin n)) (a : Fin k → Fin n)
    (b : Fin l → Fin n) :
    Setoid.ker (Fin.append (σ ∘ a) (σ ∘ b)) = Setoid.ker (Fin.append a b) := by
  rw [← Fin.comp_append, σ.injective.setoidKer_comp]

/-- An equality pattern of a tuple of labels in `Fin n` has at most `n` blocks. -/
private theorem card_quotient_ker_le_of_fin {m : ℕ} (c : Fin m → Fin n) :
    Nat.card (Quotient (Setoid.ker c)) ≤ n :=
  (Setoid.card_quotient_ker_le c).trans_eq (Nat.card_fin n)

end Pattern

section PatternMap

variable (K : Type*) [CommSemiring K] (n k l : ℕ)

open scoped Classical in
/-- The *pattern map* of a set partition `γ` of `Fin (k + l)`: the linear map from order-`k` to
order-`l` tensors whose matrix entry at the output tuple `b` and the input tuple `a` is `1` when
the equality pattern `Setoid.ker (Fin.append a b)` of the pair is `γ`, and `0` otherwise. -/
noncomputable def patternMap (γ : Setoid (Fin (k + l))) :
    ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K) :=
  Matrix.mulVecLin (Matrix.of fun b a ↦ if Setoid.ker (Fin.append a b) = γ then 1 else 0)

end PatternMap

end TauCeti

namespace Setoid

variable {K : Type*} [CommSemiring K] {n k l : ℕ}

open TauCeti

open scoped Classical in
/-- The matrix entry of a pattern map is the indicator of the equality pattern. -/
@[simp high]
theorem toMatrix'_patternMap (γ : Setoid (Fin (k + l))) (b : Fin l → Fin n) (a : Fin k → Fin n) :
    LinearMap.toMatrix' (patternMap K n k l γ) b a =
      if Setoid.ker (Fin.append a b) = γ then 1 else 0 := by
  simp [patternMap]

open scoped Classical in
/-- The pattern map of `γ` sums its input over the tuples forming the pattern `γ` with the output
tuple. -/
theorem patternMap_apply (γ : Setoid (Fin (k + l))) (x : (Fin k → Fin n) → K)
    (b : Fin l → Fin n) :
    patternMap K n k l γ x b = ∑ a with Setoid.ker (Fin.append a b) = γ, x a := by
  simp [patternMap, Matrix.mulVec, dotProduct, Finset.sum_filter]

/-- Every pattern map is equivariant. -/
@[simp high]
theorem patternMap_mem_equivariantMaps (γ : Setoid (Fin (k + l))) :
    patternMap K n k l γ ∈ equivariantMaps K n k l := by
  rw [LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_comp]
  intro σ b a
  rw [toMatrix'_patternMap, toMatrix'_patternMap, ker_append_perm_comp]

end Setoid

namespace TauCeti

section PatternMap

variable {K : Type*} [CommSemiring K] {n k l : ℕ}

/-- The pattern map of a set partition with more than `n` blocks is zero: no pair of tuples of
labels in `Fin n` has this equality pattern. -/
theorem patternMap_eq_zero {γ : Setoid (Fin (k + l))} (h : n < Nat.card (Quotient γ)) :
    patternMap K n k l γ = 0 := by
  classical
  apply LinearMap.toMatrix'.injective
  ext b a
  rw [Setoid.toMatrix'_patternMap, map_zero, Matrix.zero_apply, ite_eq_right_iff]
  rintro rfl
  exact absurd (card_quotient_ker_le_of_fin _) h.not_ge

end PatternMap

end TauCeti

namespace LinearMap

variable {K : Type*} [CommSemiring K] {n k l : ℕ}
  (T : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K))

/-- A linear tensor layer is equivariant exactly when each matrix entry depends only on the
equality pattern of its output and input tuples. -/
theorem mem_equivariantMaps_iff_forall_ker_append_eq :
    T ∈ equivariantMaps K n k l ↔
      ∀ (a a' : Fin k → Fin n) (b b' : Fin l → Fin n),
        Setoid.ker (Fin.append a b) = Setoid.ker (Fin.append a' b') →
          toMatrix' T b a = toMatrix' T b' a' := by
  rw [T.mem_equivariantMaps_iff_forall_toMatrix'_apply_comp]
  refine ⟨fun hT a a' b b' h ↦ ?_, fun hT σ b a ↦ hT _ _ _ _ (ker_append_perm_comp σ a b)⟩
  -- Pairs with the same equality pattern are related by a relabelling `σ`.
  obtain ⟨σ, -, hσ⟩ := exists_perm_apply_eq_of_eq_iff (fun _ : Fin n ↦ ())
    (a := Fin.append a b) (b := Fin.append a' b')
    (fun i j ↦ by rw [← Setoid.ker_def, h, Setoid.ker_def]) fun _ ↦ rfl
  obtain ⟨rfl, rfl⟩ := Fin.append_inj.1 ((Fin.comp_append σ a b).symm.trans (funext hσ))
  exact (hT σ b a).symm

end LinearMap

namespace TauCeti

section PatternBasis

variable {K : Type*} [CommSemiring K] {n k l : ℕ}

/-- A set partition with at most `n` blocks is the equality pattern of a tuple of labels. -/
private theorem exists_ker_eq_of_card_quotient_le
    (γ : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n}) :
    ∃ c : Fin (k + l) → Fin n, Setoid.ker c = γ.val :=
  (Setoid.exists_ker_eq_iff_card_quotient_le γ.val).2 (γ.property.trans_eq (Nat.card_fin n).symm)

/-- A tuple of labels whose equality pattern is a given set partition with at most `n` blocks. -/
private noncomputable def patternTuple
    (γ : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n}) : Fin (k + l) → Fin n :=
  (exists_ker_eq_of_card_quotient_le γ).choose

/-- The pair of tuples read off `patternTuple γ` has equality pattern `γ`. -/
private theorem ker_append_patternTuple
    (γ : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n}) :
    Setoid.ker (Fin.append (fun i ↦ patternTuple γ (Fin.castAdd l i))
      (fun j ↦ patternTuple γ (Fin.natAdd k j))) = γ.val := by
  rw [Fin.append_castAdd_natAdd]
  exact (exists_ker_eq_of_card_quotient_le γ).choose_spec

variable (K n k l) in
/-- An equivariant layer is determined by one matrix entry for each equality pattern, and these
entries can be prescribed freely. -/
private noncomputable def equivariantMapsEquivFun :
    equivariantMaps K n k l ≃ₗ[K]
      ({γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} → K) where
  toFun T γ := LinearMap.toMatrix' (T : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K))
    (fun j ↦ patternTuple γ (Fin.natAdd k j)) (fun i ↦ patternTuple γ (Fin.castAdd l i))
  map_add' T T' := by
    ext
    simp
  map_smul' c T := by
    ext
    simp
  invFun c := ⟨Matrix.mulVecLin (Matrix.of fun b a ↦
      c ⟨Setoid.ker (Fin.append a b), card_quotient_ker_le_of_fin (Fin.append a b)⟩), by
    rw [LinearMap.mem_equivariantMaps_iff_forall_ker_append_eq]
    intro a a' b b' h
    simp only [Matrix.toMatrix'_mulVecLin, Matrix.of_apply, h]⟩
  left_inv T := by
    refine Subtype.ext <| LinearMap.toMatrix'.injective <| Matrix.ext fun b a ↦ ?_
    simp only [Matrix.toMatrix'_mulVecLin, Matrix.of_apply]
    exact (LinearMap.mem_equivariantMaps_iff_forall_ker_append_eq _).1 T.property _ _ _ _
      (ker_append_patternTuple _)
  right_inv c := by
    funext γ
    simp only [Matrix.toMatrix'_mulVecLin, Matrix.of_apply]
    exact congrArg c (Subtype.ext (ker_append_patternTuple γ))

variable (K n k l) in
/-- **The pattern basis.** The pattern maps of the set partitions of `Fin (k + l)` with at most
`n` blocks form a basis of the equivariant linear maps from order-`k` to order-`l` tensors over
`Fin n` (`TauCeti.coe_patternBasis`). -/
noncomputable def patternBasis :
    Module.Basis {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} K
      (equivariantMaps K n k l) :=
  .ofEquivFun (equivariantMapsEquivFun K n k l)

/-- The vector of the pattern basis at a set partition is its pattern map. -/
@[simp]
theorem coe_patternBasis (γ : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n}) :
    (patternBasis K n k l γ : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) =
      patternMap K n k l γ := by
  classical
  apply LinearMap.toMatrix'.injective
  ext b a
  rw [patternBasis, Module.Basis.coe_ofEquivFun, Setoid.toMatrix'_patternMap]
  simp [equivariantMapsEquivFun, Pi.single_apply, Subtype.ext_iff]

/-- The coordinate of an equivariant layer at a set partition `γ` in the pattern basis is its
matrix entry at any output tuple `b` and input tuple `a` whose equality pattern is `γ`. -/
theorem patternBasis_repr_apply (T : equivariantMaps K n k l)
    (γ : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n}) {a : Fin k → Fin n}
    {b : Fin l → Fin n} (h : Setoid.ker (Fin.append a b) = γ) :
    (patternBasis K n k l).repr T γ =
      LinearMap.toMatrix' (T : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) b a := by
  rw [patternBasis, Module.Basis.ofEquivFun_repr_apply]
  exact (LinearMap.mem_equivariantMaps_iff_forall_ker_append_eq _).1 T.property _ _ _ _
    ((ker_append_patternTuple γ).trans h.symm)

end PatternBasis

end TauCeti
