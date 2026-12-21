/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Equivariant
public import TauCeti.RepresentationTheory.FunLeft
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Setoid.Finite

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

The orbits are classified by equality patterns. The pattern of an input tuple `a` and an output
tuple `b` is the set partition `Setoid.ker (Fin.append a b)` of `Fin (k + l)`, and two pairs lie in
one orbit exactly when their patterns agree
(`LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq`). A partition is the
pattern of some pair exactly when it has at most `n` blocks (`TauCeti.exists_ker_append_eq_iff`).
The pattern map `TauCeti.patternMap K n k l γ` has matrix entry `1` at the pairs with pattern `γ`
and `0` elsewhere. It is equivariant, and it vanishes when `γ` has more than `n` blocks
(`TauCeti.patternMap_eq_zero_iff`). The pattern maps of the partitions with at most `n` blocks
form the basis `TauCeti.patternBasis` of the equivariant maps (`TauCeti.coe_patternBasis`), and
the coordinates of a layer in it are its matrix entries (`TauCeti.patternBasis_repr_apply`).

## References

* H. Maron, H. Ben-Hamu, N. Shamir and Y. Lipman, *Invariant and equivariant graph networks*,
  ICLR 2019, Proposition 1 (arXiv:1812.09902v2, p. 4). We give the entrywise criterion
  for arbitrary input and output orders over a commutative semiring.
* The same paper, Proposition 2 and Theorem 1 (p. 5), for the basis of equality-pattern maps.
  They index it by all partitions of `Fin (k + l)`, which is correct only for `k + l ≤ n`; here
  the index set is the partitions with at most `n` blocks, for every `n`.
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

/-- The pair of an input tuple `a` and an output tuple `b` realizes a set partition `γ` of
`Fin (k + l)` as its equality pattern exactly when `γ` has at most `n` blocks. -/
theorem exists_ker_append_eq_iff {n k l : ℕ} {γ : Setoid (Fin (k + l))} :
    (∃ (a : Fin k → Fin n) (b : Fin l → Fin n), Setoid.ker (Fin.append a b) = γ) ↔
      Nat.card (Quotient γ) ≤ n := by
  have h := Setoid.exists_ker_eq_iff_card_quotient_le (β := Fin n) (r := γ)
  rw [Nat.card_fin] at h
  rw [← h]
  refine ⟨fun ⟨a, b, h⟩ ↦ ⟨Fin.append a b, h⟩, fun ⟨c, h⟩ ↦
    ⟨fun i ↦ c (Fin.castAdd l i), fun i ↦ c (Fin.natAdd k i), ?_⟩⟩
  rwa [Fin.append_castAdd_natAdd]

/-- Relabelling both tuples by the same permutation does not change their equality pattern. -/
@[simp]
theorem ker_append_comp_perm {n k l : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin k → Fin n)
    (b : Fin l → Fin n) :
    Setoid.ker (Fin.append (σ ∘ a) (σ ∘ b)) = Setoid.ker (Fin.append a b) := by
  rw [← Fin.comp_append, eq_comm, Setoid.ker_eq_ker_iff_exists_perm_comp_eq]
  exact ⟨σ, rfl⟩

open Classical in
/-- The *pattern map* of a set partition `γ` of `Fin (k + l)`: the linear map from order-`k` to
order-`l` tensors whose matrix entry at an output tuple `b` and an input tuple `a` is `1` when
the equality pattern `Setoid.ker (Fin.append a b)` of the pair is `γ`, and `0` otherwise. -/
noncomputable def patternMap (K : Type*) [CommSemiring K] (n k l : ℕ)
    (γ : Setoid (Fin (k + l))) : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K) :=
  Matrix.mulVecLin (.of fun b a ↦ if Setoid.ker (Fin.append a b) = γ then 1 else 0)

end TauCeti

namespace LinearMap

variable {K : Type*} [CommSemiring K] {n k l : ℕ}

/-- The matrix entries of a pattern map are the indicator of the pairs with pattern `γ`. -/
theorem toMatrix'_patternMap (γ : Setoid (Fin (k + l))) (b : Fin l → Fin n)
    (a : Fin k → Fin n) [Decidable (Setoid.ker (Fin.append a b) = γ)] :
    toMatrix' (patternMap K n k l γ) b a = if Setoid.ker (Fin.append a b) = γ then 1 else 0 := by
  rw [patternMap, Matrix.toMatrix'_mulVecLin, Matrix.of_apply]
  congr

end LinearMap

namespace TauCeti

variable {K : Type*} [CommSemiring K] {n k l : ℕ}

/-- The value of a pattern map at an output tuple `b` is the sum of the input tensor over the
input tuples `a` for which the pair has equality pattern `γ`. -/
theorem patternMap_apply (γ : Setoid (Fin (k + l))) (x : (Fin k → Fin n) → K)
    (b : Fin l → Fin n) [DecidablePred fun a : Fin k → Fin n ↦ Setoid.ker (Fin.append a b) = γ] :
    patternMap K n k l γ x b = ∑ a with Setoid.ker (Fin.append a b) = γ, x a := by
  rw [patternMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.of_apply]
  split_ifs <;> simp_all

end TauCeti

namespace LinearMap

variable {K : Type*} [CommSemiring K] {n k l : ℕ}

/-- A linear tensor layer is equivariant exactly when each of its matrix entries depends only on
the equality pattern of the pair of output and input tuples. -/
theorem mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq
    (T : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) :
    T ∈ equivariantMaps K n k l ↔
      ∀ (a a' : Fin k → Fin n) (b b' : Fin l → Fin n),
        Setoid.ker (Fin.append a b) = Setoid.ker (Fin.append a' b') →
          toMatrix' T b a = toMatrix' T b' a' := by
  rw [T.mem_equivariantMaps_iff_forall_toMatrix'_apply_comp]
  refine ⟨fun hT a a' b b' h ↦ ?_, fun hT σ b a ↦ hT _ _ _ _ (ker_append_comp_perm σ a b)⟩
  obtain ⟨σ, hσ⟩ := Setoid.ker_eq_ker_iff_exists_perm_comp_eq.mp h
  rw [Fin.comp_append] at hσ
  -- Read off the two halves of the appended tuples.
  have ha : σ ∘ a = a' := funext fun i ↦ by
    simpa using congrFun hσ (Fin.castAdd l i)
  have hb : σ ∘ b = b' := funext fun i ↦ by
    simpa using congrFun hσ (Fin.natAdd k i)
  rw [← ha, ← hb, hT]

end LinearMap

namespace TauCeti

variable {K : Type*} [CommSemiring K] {n k l : ℕ}

/-- Every pattern map is an equivariant tensor layer. -/
theorem patternMap_mem_equivariantMaps (γ : Setoid (Fin (k + l))) :
    patternMap K n k l γ ∈ equivariantMaps K n k l := by
  classical
  rw [LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq]
  intro a a' b b' h
  simp only [LinearMap.toMatrix'_patternMap, h]

/-- The pattern map of a partition with more than `n` blocks is zero: no pair of tuples with
values in `Fin n` has that equality pattern. -/
theorem patternMap_eq_zero_of_lt {γ : Setoid (Fin (k + l))} (h : n < Nat.card (Quotient γ)) :
    patternMap K n k l γ = 0 := by
  classical
  refine LinearMap.toMatrix'.injective (Matrix.ext fun b a ↦ ?_)
  rw [LinearMap.toMatrix'_patternMap, map_zero, Matrix.zero_apply, ite_eq_right_iff]
  exact fun hab ↦ (h.not_ge (exists_ker_append_eq_iff.mp ⟨a, b, hab⟩)).elim

/-- Over a nontrivial semiring, the pattern map of `γ` vanishes exactly when `γ` has more than
`n` blocks. -/
theorem patternMap_eq_zero_iff [Nontrivial K] {γ : Setoid (Fin (k + l))} :
    patternMap K n k l γ = 0 ↔ n < Nat.card (Quotient γ) := by
  classical
  refine ⟨fun h ↦ not_le.mp fun hγ ↦ ?_, patternMap_eq_zero_of_lt⟩
  obtain ⟨a, b, hab⟩ := exists_ker_append_eq_iff.mpr hγ
  have := congrArg (fun T ↦ LinearMap.toMatrix' T b a) h
  simp only [LinearMap.toMatrix'_patternMap, hab, ↓reduceIte, map_zero, Matrix.zero_apply] at this
  exact one_ne_zero this

section PatternBasis

/-- The equality pattern of a pair of an input and an output tuple, as a partition with at
most `n` blocks. -/
private def pairPattern (p : (Fin k → Fin n) × (Fin l → Fin n)) :
    {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} :=
  ⟨Setoid.ker (Fin.append p.1 p.2), exists_ker_append_eq_iff.mp ⟨p.1, p.2, rfl⟩⟩

private theorem coe_pairPattern (p : (Fin k → Fin n) × (Fin l → Fin n)) :
    (pairPattern p : Setoid (Fin (k + l))) = Setoid.ker (Fin.append p.1 p.2) :=
  rfl

private theorem pairPattern_surjective :
    Function.Surjective (pairPattern (n := n) (k := k) (l := l)) := fun γ ↦
  let ⟨a, b, h⟩ := exists_ker_append_eq_iff.mpr γ.property
  ⟨(a, b), Subtype.ext h⟩

/-- A pair of tuples realizing a partition with at most `n` blocks. -/
private noncomputable def patternRep :
    {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} →
      (Fin k → Fin n) × (Fin l → Fin n) :=
  Function.surjInv pairPattern_surjective

private theorem ker_append_patternRep
    (γ : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n}) :
    Setoid.ker (Fin.append (patternRep γ).1 (patternRep γ).2) = γ :=
  congrArg Subtype.val (Function.surjInv_eq pairPattern_surjective γ)

/-- The layer whose matrix entry at a pair of tuples is the value of `f` at their equality
pattern. -/
private noncomputable def patternLayer
    (f : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} → K) :
    ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K) :=
  Matrix.mulVecLin (.of fun b a ↦ f (pairPattern (a, b)))

private theorem toMatrix'_patternLayer
    (f : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} → K) (b : Fin l → Fin n)
    (a : Fin k → Fin n) :
    LinearMap.toMatrix' (patternLayer f) b a = f (pairPattern (a, b)) := by
  rw [patternLayer, Matrix.toMatrix'_mulVecLin, Matrix.of_apply]

private theorem patternLayer_mem_equivariantMaps
    (f : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} → K) :
    patternLayer f ∈ equivariantMaps K n k l := by
  rw [LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq]
  intro a a' b b' h
  rw [toMatrix'_patternLayer, toMatrix'_patternLayer]
  exact congrArg f (Subtype.ext h)

/-- An equivariant tensor layer is determined by one coefficient per partition of `Fin (k + l)`
with at most `n` blocks: its matrix entry at any pair of tuples with that equality pattern. -/
private noncomputable def patternCoordEquiv :
    equivariantMaps K n k l ≃ₗ[K]
      ({γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} → K) where
  toFun T γ := LinearMap.toMatrix' (T : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K))
    (patternRep γ).2 (patternRep γ).1
  map_add' T T' := by
    ext γ
    simp
  map_smul' c T := by
    ext γ
    simp
  invFun f := ⟨patternLayer f, patternLayer_mem_equivariantMaps f⟩
  left_inv T := by
    refine Subtype.ext (LinearMap.toMatrix'.injective (Matrix.ext fun b a ↦ ?_))
    dsimp only
    rw [toMatrix'_patternLayer]
    exact (LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq _).mp T.property
      _ _ _ _ (ker_append_patternRep _)
  right_inv f := by
    ext γ
    dsimp only
    rw [toMatrix'_patternLayer]
    exact congrArg f (Subtype.ext (ker_append_patternRep γ))

private theorem coe_patternCoordEquiv_symm_apply
    (f : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} → K) :
    ((patternCoordEquiv.symm f : equivariantMaps K n k l) :
      ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) = patternLayer f :=
  rfl

private theorem patternCoordEquiv_apply_pairPattern (T : equivariantMaps K n k l)
    (a : Fin k → Fin n) (b : Fin l → Fin n) :
    patternCoordEquiv T (pairPattern (a, b)) =
      LinearMap.toMatrix' (T : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) b a :=
  (LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq _).mp T.property
    _ _ _ _ (ker_append_patternRep _)

variable (K n k l)

/-- **The pattern basis** of the permutation-equivariant linear maps from order-`k` to order-`l`
tensors over `Fin n`. It is indexed by the set partitions of `Fin (k + l)` with at most `n`
blocks, and its member at `γ` is the pattern map of `γ` (`TauCeti.coe_patternBasis`). -/
noncomputable def patternBasis :
    Module.Basis {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} K
      (equivariantMaps K n k l) :=
  .ofEquivFun patternCoordEquiv

/-- The member of the pattern basis at a partition `γ` is the pattern map of `γ`. -/
@[simp]
theorem coe_patternBasis (γ : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n}) :
    (patternBasis K n k l γ : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) =
      patternMap K n k l γ := by
  classical
  refine LinearMap.toMatrix'.injective (Matrix.ext fun b a ↦ ?_)
  simp only [patternBasis, Module.Basis.coe_ofEquivFun, coe_patternCoordEquiv_symm_apply,
    toMatrix'_patternLayer, LinearMap.toMatrix'_patternMap, Pi.single_apply, Subtype.ext_iff,
    coe_pairPattern]

/-- The coordinate of an equivariant layer `T` in the pattern basis at the equality pattern of a
pair of tuples is the matrix entry of `T` at that pair. -/
@[simp]
theorem patternBasis_repr_apply (T : equivariantMaps K n k l) (a : Fin k → Fin n)
    (b : Fin l → Fin n) :
    (patternBasis K n k l).repr T
        ⟨Setoid.ker (Fin.append a b), exists_ker_append_eq_iff.mp ⟨a, b, rfl⟩⟩ =
      LinearMap.toMatrix' (T : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) b a :=
  patternCoordEquiv_apply_pairPattern T a b

end PatternBasis

end TauCeti
