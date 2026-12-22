/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.Equivariant
public import TauCeti.RepresentationTheory.FunLeft
import TauCeti.LinearAlgebra.Matrix.PermCommutant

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

## References

* H. Maron, H. Ben-Hamu, N. Shamir and Y. Lipman, *Invariant and equivariant graph networks*,
  ICLR 2019, Proposition 1 (arXiv:1812.09902v2, p. 4). We give the entrywise criterion
  for arbitrary input and output orders over a commutative semiring.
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
  trans ∀ σ : Equiv.Perm (Fin n),
    (Matrix.reindex e e (toMatrix' T)).submatrix σ σ = Matrix.reindex e e (toMatrix' T)
  · refine forall_congr' fun σ ↦ ?_
    simp only [← Matrix.ext_iff, Matrix.submatrix_apply, Matrix.reindex_apply,
      e.symm.surjective.forall, he]
  rw [Matrix.forall_submatrix_perm_eq_iff]
  refine exists₂_congr fun c d ↦ ?_
  rw [← Equiv.eq_symm_apply]
  congr!
  ext b a
  simp [e.injective.eq_iff]

end LinearMap
