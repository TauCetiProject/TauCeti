/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import TauCeti.Algebra.Module.LinearMap.Equivariant
public import TauCeti.Data.Fin.Tuple.Setoid
public import TauCeti.RepresentationTheory.FunLeft
import TauCeti.Combinatorics.Enumerative.Stirling.Bell
import TauCeti.Combinatorics.Enumerative.Stirling.Setoid
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.Matrix.Permutation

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
For order-one tensors, that is vectors indexed by `Fin n`, there are at most two orbits: the
equivariant layers are those whose matrix has one entry on the diagonal and one off it
(`LinearMap.mem_equivariantMaps_one_one_iff`), the layers of Deep Sets.

The orbits are classified by equality patterns. The pattern of an input tuple `a` and an output
tuple `b` is the set partition `Setoid.ker (Fin.append a b)` of `Fin (k + l)`, and two pairs lie in
one orbit exactly when their patterns agree (`Setoid.ker_eq_ker_iff_exists_perm_comp_eq`). So a
matrix represents an equivariant layer exactly when its entries depend only on the pattern
(`LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq`). A partition is the
pattern of some pair exactly when it has at most `n` blocks (`TauCeti.exists_ker_append_eq_iff`,
`TauCeti.pairPattern`). The pattern map `TauCeti.patternMap K n k l γ` has matrix entry `1` at the
pairs with pattern `γ` and `0` elsewhere. It is equivariant, and it vanishes when `γ` has more than
`n` blocks (`TauCeti.patternMap_eq_zero_of_lt`); over a nontrivial semiring it vanishes only then
(`TauCeti.patternMap_eq_zero_iff`). The pattern maps of the partitions with at most `n` blocks
form the basis `TauCeti.patternBasis` of the equivariant maps (`TauCeti.coe_patternBasis`), and
the coordinates of a layer in it are its matrix entries (`TauCeti.patternBasis_repr_apply`).
In particular all the pattern maps together span the equivariant maps
(`TauCeti.span_range_patternMap`).

Counting the basis gives the dimension. Over any commutative semiring with the strong rank
condition (every field, every nontrivial commutative ring), the equivariant maps are free of rank
`∑_{j ≤ n} S(k + l, j)`, a truncated row sum of Stirling numbers of the second kind
(`TauCeti.finrank_equivariantMaps`). This is the Bell number `B(k + l)` exactly when `k + l ≤ n`
(`TauCeti.finrank_equivariantMaps_eq_bell_iff`). For `n < k + l` the partitions with more than `n`
blocks give zero pattern maps, and the rank is smaller (`TauCeti.finrank_equivariantMaps_lt_bell`).

## References

* H. Maron, H. Ben-Hamu, N. Shamir and Y. Lipman, *Invariant and equivariant graph networks*,
  ICLR 2019, Proposition 1 (arXiv:1812.09902v2, p. 4). We give the entrywise criterion
  for arbitrary input and output orders over a commutative semiring.
* The same paper, Proposition 2 and Theorem 1 (p. 5), for the basis of equality-pattern maps.
  They index it by all partitions of `Fin (k + l)`, which is correct only for `k + l ≤ n`; here
  the index set is the partitions with at most `n` blocks, for every `n`. Accordingly, their
  dimension `B(k + l)` (p. 2 and Theorem 1) holds only for `k + l ≤ n`.
* M. Zaheer, S. Kottur, S. Ravanbakhsh, B. Póczos, R. Salakhutdinov, A. Smola, *Deep sets*,
  NIPS 2017, arXiv:1703.06114v3, Lemma 3 (p. 2).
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

/-- A linear tensor layer is equivariant exactly when each of its matrix entries depends only on
the equality pattern of the pair of output and input tuples. -/
theorem mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq :
    T ∈ equivariantMaps K n k l ↔
      ∀ (a a' : Fin k → Fin n) (b b' : Fin l → Fin n),
        Setoid.ker (Fin.append a b) = Setoid.ker (Fin.append a' b') →
          toMatrix' T b a = toMatrix' T b' a' := by
  rw [T.mem_equivariantMaps_iff_forall_toMatrix'_apply_comp]
  refine ⟨fun hT a a' b b' h ↦ ?_, fun hT σ b a ↦ hT _ _ _ _ (σ.injective.ker_append_comp a b)⟩
  obtain ⟨σ, hσ⟩ := Setoid.ker_eq_ker_iff_exists_perm_comp_eq.mp h
  rw [Fin.comp_append] at hσ
  obtain ⟨rfl, rfl⟩ := Fin.append_inj.mp hσ
  exact (hT σ b a).symm

/-- **Equivariant layers on vectors** (Zaheer et al., Lemma 3). A linear map between order-one
tensors over `Fin n` commutes with every relabelling of `Fin n` exactly when its matrix has a
single entry `c` on the diagonal and a single entry `d` off it, that is, when it is
`x ↦ (b ↦ c x b + d Σ_(a ≠ b) x a)`. -/
theorem mem_equivariantMaps_one_one_iff
    (T : ((Fin 1 → Fin n) → K) →ₗ[K] ((Fin 1 → Fin n) → K)) :
    T ∈ equivariantMaps K n 1 1 ↔
      ∃ c d : K, toMatrix' T = Matrix.of fun b a ↦ if b = a then c else d := by
  -- Read the matrix on `Fin n` through the bijection `Fin 1 → Fin n ≃ Fin n`.
  let e := Equiv.funUnique (Fin 1) (Fin n)
  have he (σ : Equiv.Perm (Fin n)) (i : Fin n) : σ ∘ e.symm i = e.symm (σ i) := by
    ext; simp [e]
  rw [mem_equivariantMaps_iff_forall_toMatrix'_apply_comp]
  trans ∀ σ : Equiv.Perm (Fin n), Commute (Matrix.reindex e e (toMatrix' T)) (σ.permMatrix K)
  · refine forall_congr' fun σ ↦ ?_
    simp only [Matrix.commute_permMatrix_iff, Matrix.reindex_apply, Matrix.submatrix_apply,
      e.symm.surjective.forall, he]
  rw [Matrix.forall_commute_permMatrix_iff]
  refine exists₂_congr fun c d ↦ ?_
  rw [← Equiv.eq_symm_apply]
  congr!
  ext b a
  simp [e.injective.eq_iff]

end LinearMap

namespace TauCeti

open Classical in
/-- The *pattern map* of a set partition `γ` of `Fin (k + l)`: the linear map from order-`k` to
order-`l` tensors whose matrix entry at an output tuple `b` and an input tuple `a` is `1` when
the equality pattern `Setoid.ker (Fin.append a b)` of the pair is `γ`, and `0` otherwise. -/
noncomputable def patternMap (K : Type*) [CommSemiring K] (n k l : ℕ)
    (γ : Setoid (Fin (k + l))) : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K) :=
  Matrix.mulVecLin (.of fun b a ↦ if Setoid.ker (Fin.append a b) = γ then 1 else 0)

end TauCeti

namespace Setoid

variable {K : Type*} [CommSemiring K] {n k l : ℕ}

/-- The matrix entries of a pattern map are the indicator of the pairs with pattern `γ`. -/
-- Fire before the generic `LinearMap.toMatrix'_apply`, which evaluates at a single.
@[simp high]
theorem toMatrix'_patternMap (γ : Setoid (Fin (k + l))) (b : Fin l → Fin n)
    (a : Fin k → Fin n) [Decidable (Setoid.ker (Fin.append a b) = γ)] :
    LinearMap.toMatrix' (patternMap K n k l γ) b a =
      if Setoid.ker (Fin.append a b) = γ then 1 else 0 := by
  rw [patternMap, Matrix.toMatrix'_mulVecLin, Matrix.of_apply]
  congr

/-- The value of a pattern map at an output tuple `b` is the sum of the input tensor over the
input tuples `a` for which the pair has equality pattern `γ`. -/
theorem patternMap_apply (γ : Setoid (Fin (k + l))) (x : (Fin k → Fin n) → K)
    (b : Fin l → Fin n) [DecidablePred fun a : Fin k → Fin n ↦ Setoid.ker (Fin.append a b) = γ] :
    patternMap K n k l γ x b = ∑ a with Setoid.ker (Fin.append a b) = γ, x a := by
  rw [patternMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.of_apply]
  split_ifs <;> simp_all

/-- Every pattern map is an equivariant tensor layer. -/
-- Fire before `LinearMap.mem_equivariantMaps` unfolds the membership.
@[simp high]
theorem patternMap_mem_equivariantMaps (γ : Setoid (Fin (k + l))) :
    patternMap K n k l γ ∈ equivariantMaps K n k l := by
  classical
  rw [LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq]
  intro a a' b b' h
  simp only [toMatrix'_patternMap, h]

end Setoid

namespace TauCeti

variable {K : Type*} [CommSemiring K] {n k l : ℕ}

/-- The pattern map of a partition with more than `n` blocks is zero: no pair of tuples with
values in `Fin n` has that equality pattern. -/
theorem patternMap_eq_zero_of_lt {γ : Setoid (Fin (k + l))} (h : n < Nat.card (Quotient γ)) :
    patternMap K n k l γ = 0 := by
  classical
  refine LinearMap.toMatrix'.injective (Matrix.ext fun b a ↦ ?_)
  rw [Setoid.toMatrix'_patternMap, map_zero, Matrix.zero_apply, ite_eq_right_iff]
  exact fun hab ↦ (h.not_ge (exists_ker_append_eq_iff.mp ⟨a, b, hab⟩)).elim

/-- Over a nontrivial semiring, the pattern map of `γ` vanishes exactly when `γ` has more than
`n` blocks. -/
@[simp]
theorem patternMap_eq_zero_iff [Nontrivial K] {γ : Setoid (Fin (k + l))} :
    patternMap K n k l γ = 0 ↔ n < Nat.card (Quotient γ) := by
  classical
  refine ⟨fun h ↦ not_le.mp fun hγ ↦ ?_, patternMap_eq_zero_of_lt⟩
  obtain ⟨a, b, hab⟩ := exists_ker_append_eq_iff.mpr hγ
  have := congrArg (fun T ↦ LinearMap.toMatrix' T b a) h
  simp only [Setoid.toMatrix'_patternMap, hab, ↓reduceIte, map_zero, Matrix.zero_apply] at this
  exact one_ne_zero this

section PatternBasis

/-- A pair of tuples realizing a partition with at most `n` blocks. -/
private noncomputable def patternRep :
    {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} →
      (Fin k → Fin n) × (Fin l → Fin n) :=
  Function.surjInv pairPattern_surjective

private theorem ker_append_patternRep
    (γ : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n}) :
    Setoid.ker (Fin.append (patternRep γ).1 (patternRep γ).2) = γ :=
  (coe_pairPattern _ _).symm.trans
    (congrArg Subtype.val (Function.surjInv_eq pairPattern_surjective γ))

/-- The layer whose matrix entry at a pair of tuples is the value of `f` at their equality
pattern. -/
private noncomputable def patternLayer
    (f : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} → K) :
    ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K) :=
  Matrix.mulVecLin (.of fun b a ↦ f (pairPattern a b))

private theorem toMatrix'_patternLayer
    (f : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} → K) (b : Fin l → Fin n)
    (a : Fin k → Fin n) :
    LinearMap.toMatrix' (patternLayer f) b a = f (pairPattern a b) := by
  rw [patternLayer, Matrix.toMatrix'_mulVecLin, Matrix.of_apply]

private theorem patternLayer_mem_equivariantMaps
    (f : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} → K) :
    patternLayer f ∈ equivariantMaps K n k l := by
  rw [LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq]
  intro a a' b b' h
  rw [toMatrix'_patternLayer, toMatrix'_patternLayer]
  exact congrArg f (Subtype.ext (by rw [coe_pairPattern, coe_pairPattern, h]))

/-- The matrix entry of an equivariant layer at the chosen representative of the pattern of a pair
of tuples is its entry at that pair. -/
private theorem toMatrix'_patternRep_pairPattern (T : equivariantMaps K n k l)
    (a : Fin k → Fin n) (b : Fin l → Fin n) :
    LinearMap.toMatrix' (T : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K))
        (patternRep (pairPattern a b)).2 (patternRep (pairPattern a b)).1 =
      LinearMap.toMatrix' (T : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) b a :=
  (LinearMap.mem_equivariantMaps_iff_forall_toMatrix'_apply_eq_of_ker_eq _).mp T.property
    _ _ _ _ ((ker_append_patternRep _).trans (coe_pairPattern a b))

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
    exact toMatrix'_patternRep_pairPattern T a b
  right_inv f := by
    ext γ
    dsimp only
    rw [toMatrix'_patternLayer]
    exact congrArg f (Subtype.ext ((coe_pairPattern _ _).trans (ker_append_patternRep γ)))

private theorem coe_patternCoordEquiv_symm_apply
    (f : {γ : Setoid (Fin (k + l)) // Nat.card (Quotient γ) ≤ n} → K) :
    ((patternCoordEquiv.symm f : equivariantMaps K n k l) :
      ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) = patternLayer f :=
  rfl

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
    toMatrix'_patternLayer, Setoid.toMatrix'_patternMap, Pi.single_apply, Subtype.ext_iff,
    coe_pairPattern]

/-- The coordinate of an equivariant layer `T` in the pattern basis at the equality pattern of a
pair of tuples is the matrix entry of `T` at that pair. -/
@[simp]
theorem patternBasis_repr_apply (T : equivariantMaps K n k l) (a : Fin k → Fin n)
    (b : Fin l → Fin n) :
    (patternBasis K n k l).repr T (pairPattern a b) =
      LinearMap.toMatrix' (T : ((Fin k → Fin n) → K) →ₗ[K] ((Fin l → Fin n) → K)) b a := by
  rw [patternBasis, Module.Basis.ofEquivFun_repr_apply]
  exact toMatrix'_patternRep_pairPattern T a b

/-- The pattern maps span the equivariant tensor layers. The pattern maps of partitions with more
than `n` blocks are zero (`TauCeti.patternMap_eq_zero_of_lt`), so the others, which form the
pattern basis, already span. -/
theorem span_range_patternMap :
    Submodule.span K (Set.range (patternMap K n k l)) = equivariantMaps K n k l := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun T hT ↦ ?_
  · rintro _ ⟨γ, rfl⟩
    exact Setoid.patternMap_mem_equivariantMaps γ
  · have h := (Submodule.apply_mem_span_image_iff_mem_span
      (equivariantMaps K n k l).injective_subtype).mpr ((patternBasis K n k l).mem_span ⟨T, hT⟩)
    rw [← Set.range_comp] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨γ, rfl⟩
    exact ⟨γ, (coe_patternBasis K n k l γ).symm⟩

end PatternBasis

section Dimension

variable (K n k l)

/-- The equivariant tensor layers form a free module: the pattern basis is a basis. -/
instance : Module.Free K (equivariantMaps K n k l) :=
  .of_basis (patternBasis K n k l)

/-- The equivariant tensor layers form a finitely generated module: the pattern basis is
finite. -/
instance : Module.Finite K (equivariantMaps K n k l) :=
  .of_basis (patternBasis K n k l)

/-- **The dimension of the equivariant tensor layers** (Maron, Ben-Hamu, Shamir and Lipman,
p. 2 and Theorem 1, corrected): the permutation-equivariant linear maps from order-`k` to
order-`l` tensors over `Fin n` have dimension `∑_{j ≤ n} S(k + l, j)`, the number of set
partitions of `Fin (k + l)` with at most `n` blocks. -/
theorem finrank_equivariantMaps [StrongRankCondition K] :
    Module.finrank K (equivariantMaps K n k l) =
      ∑ j ∈ Finset.range (n + 1), Nat.stirlingSecond (k + l) j := by
  rw [Module.finrank_eq_nat_card_basis (patternBasis K n k l),
    Setoid.card_subtype_card_quotient_le_eq_sum_stirlingSecond, Nat.card_fin]

/-- For `n < k + l` the rank of the permutation-equivariant layers from order-`k` to order-`l`
tensors over `Fin n` is less than the Bell number `B(k + l)`: the partitions of `Fin (k + l)` into
more than `n` blocks are not equality patterns of tuples with values in `Fin n`. -/
theorem finrank_equivariantMaps_lt_bell [StrongRankCondition K] (h : n < k + l) :
    Module.finrank K (equivariantMaps K n k l) < Nat.bell (k + l) := by
  rw [finrank_equivariantMaps]
  exact Nat.sum_range_stirlingSecond_lt_bell h

/-- The dimension of the equivariant tensor layers is the Bell number `B(k + l)`, the value
claimed by Maron, Ben-Hamu, Shamir and Lipman for every `n`, exactly when `k + l ≤ n`. -/
theorem finrank_equivariantMaps_eq_bell_iff [StrongRankCondition K] :
    Module.finrank K (equivariantMaps K n k l) = Nat.bell (k + l) ↔ k + l ≤ n := by
  rw [finrank_equivariantMaps, Nat.sum_range_stirlingSecond_eq_bell_iff]

end Dimension

end TauCeti
