/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.Algebra.CharP.Two
public import TauCeti.Algebra.Homology.DG.Ungraded
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Fin.StrictMono
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Matrix.Update
import TauCeti.LinearAlgebra.Multilinear.Comp.Split
import TauCeti.LinearAlgebra.Multilinear.ContractNth
import TauCeti.LinearAlgebra.Multilinear.Family
import TauCeti.LinearAlgebra.Pi.Prod

/-!
# Ungraded `A∞` right modules over a differential algebra

Let `(A, d)` be an algebra with a linear map `d`, thought of as an ungraded differential algebra
(`TauCeti.IsUngradedDGAlgebra`). An **ungraded `A∞` right module** over it is a module `M` with
operations `m_{n+1} : M ⊗ A^{⊗ n} → M` for every `n ≥ 0`, here
`act n : MultilinearMap (RingHom.id R) (Fin n → A) (M →ₗ[R]
M)`, satisfying for every `m` and `a₁, …, aₙ` the
relation

`∑_{i + j = n} m_{j+1}(m_{i+1}(m, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`
`  + ∑_l m_{n+1}(m, a₁, …, d aₗ, …, aₙ) + ∑_l m_n(m, a₁, …, aₗ aₗ₊₁, …, aₙ) = 0`

(`TauCeti.UngradedAInfinityRightModule`). Over a ring of characteristic two these are the `A∞`
relations of a right module over the differential algebra `A`: every Koszul sign is `±1`, hence
`1`. They are the type `A` modules of bordered Heegaard Floer homology over `𝔽₂`, such as the
module `CFA` of a bordered three-manifold. Tau Ceti's `A∞` right modules
(`TauCeti.AInfinityRightModule`) are `ℤ`-graded with operations of degree `1 - n`, which an ungraded
differential cannot carry, for the reason recorded in `TauCeti.Algebra.Homology.DG.Ungraded`.
Each of the three kinds of terms of the relation is multilinear in the algebra inputs
(`TauCeti.ungradedStasheffCompMultilinear`, `TauCeti.ungradedStasheffDiffMultilinear`,
`TauCeti.ungradedStasheffMulMultilinear`), so an identity between relations can be checked on
tuples drawn from spanning sets.

A differential right module (`TauCeti.IsUngradedDGRightModule`) is an `A∞` module whose
operations `m_{n+1}` vanish for `n ≥ 2`, over a ring of characteristic two
(`TauCeti.IsUngradedDGRightModule.toUngradedAInfinityRightModule`).

Two constructions are developed, together with strict units.

* **Twisting.** For a Maurer–Cartan element `β`, that is `d β + β * β = 0`, the
  **twisted differential** `∂^β = ∑ₙ m_{n+1}(·, β, …, β)`
  (`TauCeti.UngradedAInfinityRightModule.twistedDifferential`) squares to zero over a ring of
  characteristic two, provided the operations vanish from some arity on when fed elements of a set
  containing `β` and `β * β`
  (`TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential`). Summing the
  relations over all lengths, the composite terms assemble into `∂^β ∘ ∂^β`, while the
  differential term `m_{n+1}(…, d β, …)` cancels the product term `m_{n+1}(…, β * β, …)` coming from
  length `n + 1`. For an arbitrary `β` the two combine into the curvature `d β + β * β`, and
  `∂^β ∘ ∂^β` is the sum of the operations with the curvature inserted once
  (`TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential_eq_sum`).
* **Matrices.** The row vectors `X → M`, for a finite type `X`, form an `A∞` module over the
  matrix algebra `Matrix X X A` with the entrywise differential
  (`TauCeti.UngradedAInfinityRightModule.matrix`): `m_{n+1}(φ, F₁, …, Fₙ)` has `z`-component the
  sum, over the paths `x₀ → x₁ → ⋯ → xₙ = z` in `X`, of `m_{n+1}(φ x₀, F₁ x₀ x₁, …, Fₙ xₙ₋₁ xₙ)`
  (`TauCeti.UngradedAInfinityRightModule.matrixAct`). The composite terms concatenate paths and the
  product terms insert a vertex into a path. These path sums make sense for any family of
  multilinear maps (`TauCeti.ungradedMatrixAct`), and the terms of the relations of the path sums
  are the sums over paths of the terms of the relations of the family
  (`TauCeti.ungradedStasheffComp_ungradedMatrixAct`,
  `TauCeti.ungradedStasheffDiff_ungradedMatrixAct`,
  `TauCeti.ungradedStasheffMul_ungradedMatrixAct`), which also gives the matrix bimodule of an
  `A∞` bimodule. If no matrix has an entry into the range of an
  embedding `Y → X` from outside it, the components of the operations on that range are those of
  the matrix module of `Y` (`TauCeti.UngradedAInfinityRightModule.matrixAct_apply_of_injective`);
  if no matrix has an entry out of the range, the same holds on row vectors supported on the range
  (`TauCeti.UngradedAInfinityRightModule.matrixAct_apply_of_injective_of_forall_notMem_range`).
  For block upper-triangular matrices on `X ⊕ Y`, paths never return from `Y` to `X`; this
  restricts the operations to `X` and to `Y`
  (`TauCeti.UngradedAInfinityRightModule.matrixAct_apply_inl`,
  `TauCeti.UngradedAInfinityRightModule.matrixAct_sumElim_zero_apply_inr`). These restrictions hold
  for the path sums `TauCeti.ungradedMatrixAct` of any multilinear family
  (`TauCeti.ungradedMatrixAct_apply_of_injective`, `TauCeti.ungradedMatrixAct_apply_inl`,
  `TauCeti.ungradedMatrixAct_eq_zero_and_eq_zero_of_fromBlocks_eq_zero`), such as the operations
  of an `A∞` bimodule with fixed left inputs. A path from `X` to `Y` crosses the off-diagonal
  block exactly once
  (`TauCeti.UngradedAInfinityRightModule.sum_matrixAct_update_fromBlocks_apply_inr`). On a product
  `Y × X`, a path is a path in `X` together with one in `Y`, so the matrix module of `Y × X` is
  the matrix module over `X` of the matrix module of `Y`
  (`TauCeti.UngradedAInfinityRightModule.matrixAct_prod_apply`).

* **Strict units.** A module is strictly unital for a family `ι` of elements of the algebra
  (`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital`) when its operations `m_{n+1}`,
  `n ≥ 2`, vanish on every tuple containing some `ι s`. If moreover `d (ι s) = 0`, the relation
  with last input `ι s` reduces to
  `m₂(m_{n+1}(m, a₁, …, aₙ), ι s) = m_{n+1}(m, a₁, …, aₙ ι s)`
  (`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_act`), and that of length one to
  `m₂(m₁ m, ι s) = m₁ (m₂(m, ι s))`. So `m₂(·, ι s)` is a projection when `ι s` is idempotent, and
  twisting by `β` with `β * ι s = β` preserves its fixed points. The matrix module of a strictly
  unital module is strictly unital for the diagonal matrices of units
  (`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.matrix`). Along a matrix `β`, the
  `z`-component of the twisted differential is fixed by `m₂(·, ι s)` as soon as `ι s` is a right
  unit for the column `z` of `β` and fixes the `z`-component of the input; see
  `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_matrix_twistedDifferential_apply`.
* **Submodules.** A submodule preserved by every operation is again an `A∞` right module with the
  restricted operations (`TauCeti.UngradedAInfinityRightModule.restrict`), strictly unital when the
  module is. This is how the box tensor product over the idempotents arises from the box tensor
  product on all row vectors.

Twisting the matrix module by the coefficient matrix of a type `D` structure gives the box tensor
product of bordered Heegaard Floer homology; see `TauCeti.LowDimTopology.Bordered.TypeA.Basic`.

## Main definitions

* `TauCeti.UngradedAInfinityRightModule`: an ungraded `A∞` right module.
* `TauCeti.ungradedStasheffCompMultilinear`, `TauCeti.ungradedStasheffDiffMultilinear`,
  `TauCeti.ungradedStasheffMulMultilinear`: the terms of the `A∞` relations as multilinear maps
  in the algebra inputs.
* `TauCeti.UngradedAInfinityRightModule.restrict`: the restriction to a submodule preserved by the
  operations.
* `TauCeti.UngradedAInfinityRightModule.twistedDifferential`: the differential twisted by an
  element of the algebra.
* `TauCeti.ungradedMatrixAct`: the sums of a multilinear map along the paths of matrices.
* `TauCeti.UngradedAInfinityRightModule.matrixAct` and
  `TauCeti.UngradedAInfinityRightModule.matrix`: the `A∞` module of row vectors over the matrix
  algebra.
* `TauCeti.IsUngradedDGRightModule.toUngradedAInfinityRightModule`: a differential right module as
  an `A∞` module.
* `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital`: strict unitality for a family of
  elements of the algebra.

## Main results

* `TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential_eq_sum`: the
  square of the twisted differential inserts the curvature once.
* `TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential`: the twisted
  differential of a Maurer–Cartan element squares to zero.
* `TauCeti.UngradedAInfinityRightModule.matrixAct_apply`: the components of the matrix operations
  are sums over paths.
* `TauCeti.UngradedAInfinityRightModule.matrixAct_eq_zero_of_act_eq_zero` and
  `TauCeti.UngradedAInfinityRightModule.matrixAct_eq_zero_of_lt`: the matrix operations vanish
  when those of `M` do, and along matrices whose nonzero entries strictly increase a bounded
  height.
* `TauCeti.UngradedAInfinityRightModule.matrixAct_apply_of_injective` and
  `TauCeti.UngradedAInfinityRightModule.matrixAct_apply_of_injective_of_forall_notMem_range`: the
  matrix operations restrict along an embedding whose range no path enters, respectively leaves.
* `TauCeti.UngradedAInfinityRightModule.sum_matrixAct_update_fromBlocks_apply_inr`: along block
  upper-triangular matrices, paths from `X` to `Y` see the off-diagonal block exactly once.
* `TauCeti.UngradedAInfinityRightModule.matrixAct_prod_apply`: the matrix module of `Y × X` is
  the matrix module over `X` of the matrix module of `Y`.
* `TauCeti.UngradedAInfinityRightModule.twistedDifferential_prod_apply`,
  `TauCeti.UngradedAInfinityRightModule.twistedDifferential_matrix_matrix_apply` and
  `TauCeti.UngradedAInfinityRightModule.twistedDifferential_reindex_apply`: twisted differentials
  of matrix modules over a product, in both directions, and along a bijection of the indices.
* `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_act`: a unit acting on the output
  of an operation multiplies its last input.
* `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_twistedDifferential` and
  `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_matrix_twistedDifferential_apply`:
  twisting preserves the summands of the units.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (`A∞` modules over `𝔽₂`, their strict unitality, and the box tensor product).
* B. Keller, *Introduction to A-infinity algebras and modules*, Homology Homotopy Appl. **3**
  (2001), 1–35, Section 4 (`A∞` modules).
-/

public section

open Finset MulOpposite

namespace TauCeti

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]

/-! ### The relations -/

section Stasheff

variable (act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M))

/-- The **composite terms** of the `A∞` relation of length `n`:
`∑_{i + j = n} m_{j+1}(m_{i+1}(m, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`, where `act i` is `m_{i+1}`. -/
noncomputable def ungradedStasheffComp (n : ℕ) (a : Fin n → A) (m : M) : M :=
  ∑ k : Fin (n + 1), act (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
    (act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m)

theorem ungradedStasheffComp_def (n : ℕ) (a : Fin n → A) (m : M) :
    ungradedStasheffComp act n a m =
      ∑ k : Fin (n + 1), act (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
        (act k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) :=
  (rfl)

end Stasheff

/-! The differential and product terms make sense for a family of multilinear maps with values in
any module `V`. For values in `M →ₗ[R] M` they are those of the `A∞` relations of a module, for
values in `M →ₗ[R] N` those of the relations of a morphism
(`TauCeti.UngradedAInfinityRightModuleHom`), and for matrix values those of the structure relations
of a type `DA` bimodule (`TauCeti.TypeDAStructure`). -/

section StasheffTerms

variable {V : Type*} [AddCommGroup V] [Module R V]
  (act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V)

/-- The **differential terms** of the `A∞` relation of length `n`:
`∑_l m_{n+1}(·, a₁, …, d aₗ, …, aₙ)`. -/
noncomputable def ungradedStasheffDiff (d : A →ₗ[R] A) (n : ℕ) (a : Fin n → A) : V :=
  ∑ l : Fin n, act n (Function.update a l (d (a l)))

theorem ungradedStasheffDiff_def (d : A →ₗ[R] A) (n : ℕ) (a : Fin n → A) :
    ungradedStasheffDiff act d n a = ∑ l : Fin n, act n (Function.update a l (d (a l))) :=
  (rfl)

/-- The **product terms** of the `A∞` relation of length `n`:
`∑_l m_n(·, a₁, …, aₗ aₗ₊₁, …, aₙ)`, over the `n - 1` adjacent pairs. -/
noncomputable def ungradedStasheffMul : (n : ℕ) → (Fin n → A) → V
  | 0, _ => 0
  | n + 1, a => ∑ l : Fin n, act n (Fin.contractNth l.castSucc (· * ·) a)

@[simp]
theorem ungradedStasheffMul_zero (a : Fin 0 → A) : ungradedStasheffMul act 0 a = 0 :=
  (rfl)

theorem ungradedStasheffMul_succ (n : ℕ) (a : Fin (n + 1) → A) :
    ungradedStasheffMul act (n + 1) a = ∑ l : Fin n, act n (Fin.contractNth l.castSucc (· * ·) a) :=
  (rfl)

/-- The differential terms of a sum of families are the sums of their differential terms. -/
theorem ungradedStasheffDiff_add
    (act' : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V)
    (d : A →ₗ[R] A) (n : ℕ) (a : Fin n → A) :
    ungradedStasheffDiff (fun k => act k + act' k) d n a =
      ungradedStasheffDiff act d n a + ungradedStasheffDiff act' d n a := by
  simp [ungradedStasheffDiff_def, Finset.sum_add_distrib]

/-- The product terms of a sum of families are the sums of their product terms. -/
theorem ungradedStasheffMul_add
    (act' : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V)
    (n : ℕ) (a : Fin n → A) :
    ungradedStasheffMul (fun k => act k + act' k) n a =
      ungradedStasheffMul act n a + ungradedStasheffMul act' n a := by
  cases n with
  | zero => simp
  | succ n => simp [ungradedStasheffMul_succ, Finset.sum_add_distrib]

/-- The product terms of a family composed with a linear map are the images of its product terms. -/
theorem ungradedStasheffMul_compMultilinearMap {W : Type*} [AddCommGroup W] [Module R W]
    (L : V →ₗ[R] W) (n : ℕ) (a : Fin n → A) :
    ungradedStasheffMul (fun k => L.compMultilinearMap (act k)) n a =
      L (ungradedStasheffMul act n a) := by
  cases n with
  | zero => simp
  | succ n => simp [ungradedStasheffMul_succ]

/-- The product terms of two tuples of equal lengths with equal entries agree. -/
theorem ungradedStasheffMul_congr {m n : ℕ} (h : m = n) {b : Fin m → A} {a : Fin n → A}
    (hab : ∀ l, b l = a (Fin.cast h l)) :
    ungradedStasheffMul act m b = ungradedStasheffMul act n a := by
  subst h
  congr 1
  exact funext hab

end StasheffTerms

section StasheffTermsApply

variable {N : Type*} [AddCommGroup N] [Module R N]
  (act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] N))

theorem ungradedStasheffDiff_apply (d : A →ₗ[R] A) (n : ℕ) (a : Fin n → A) (m : M) :
    ungradedStasheffDiff act d n a m = ∑ l : Fin n, act n (Function.update a l (d (a l))) m :=
  LinearMap.sum_apply _ _ _

theorem ungradedStasheffMul_zero_apply (a : Fin 0 → A) (m : M) :
    ungradedStasheffMul act 0 a m = 0 :=
  (rfl)

theorem ungradedStasheffMul_succ_apply (n : ℕ) (a : Fin (n + 1) → A) (m : M) :
    ungradedStasheffMul act (n + 1) a m =
      ∑ l : Fin n, act n (Fin.contractNth l.castSucc (· * ·) a) m :=
  LinearMap.sum_apply _ _ _

/-- Evaluated at a module input `m`, the differential terms of `act` are the differential terms
of any family `g` that agrees with `act` evaluated at `m`. -/
theorem ungradedStasheffDiff_apply_eq_of_apply_eq
    (g : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) N) {m : M}
    (hg : ∀ k a, act k a m = g k a) (d : A →ₗ[R] A) (n : ℕ) (a : Fin n → A) :
    ungradedStasheffDiff act d n a m = ungradedStasheffDiff g d n a := by
  rw [ungradedStasheffDiff_apply, ungradedStasheffDiff_def]
  simp only [hg]

/-- Evaluated at a module input `m`, the product terms of `act` are the product terms of any
family `g` that agrees with `act` evaluated at `m`. -/
theorem ungradedStasheffMul_apply_eq_of_apply_eq
    (g : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) N) {m : M}
    (hg : ∀ k a, act k a m = g k a) (n : ℕ) (a : Fin n → A) :
    ungradedStasheffMul act n a m = ungradedStasheffMul g n a := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ungradedStasheffMul_succ_apply, ungradedStasheffMul_succ]
    simp only [hg]

end StasheffTermsApply

/-! ### The relations as multilinear maps -/

section StasheffMultilinear

variable (act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M))

/-- The **composite terms** of the `A∞` relation of length `n`,
`∑_{i + j = n} m_{j+1}(m_{i+1}(·, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)`, as a multilinear map in the algebra
inputs (`TauCeti.ungradedStasheffCompMultilinear_apply`). -/
noncomputable def ungradedStasheffCompMultilinear (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M) :=
  ∑ k : Fin (n + 1), (act (n - k)).compSplit (act k) (by omega)

@[simp]
theorem ungradedStasheffCompMultilinear_apply (n : ℕ) (a : Fin n → A) (m : M) :
    ungradedStasheffCompMultilinear act n a m = ungradedStasheffComp act n a m := by
  simp only [ungradedStasheffCompMultilinear, _root_.sum_apply, LinearMap.sum_apply,
    MultilinearMap.compSplit_apply, ungradedStasheffComp_def]

end StasheffMultilinear

/-! The differential and product terms are multilinear for a family with values in any module
`V`: in `M →ₗ[R] N` for the relations of a morphism (`TauCeti.UngradedAInfinityRightModuleHom`),
and in matrices for the structure relations of a type `DA` bimodule (`TauCeti.TypeDAStructure`). -/

section StasheffTermsMultilinear

variable {V : Type*} [AddCommGroup V] [Module R V]
  (act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V)
  (d : A →ₗ[R] A)

/-- The **differential terms** of the `A∞` relation of length `n`,
`∑_l m_{n+1}(·, a₁, …, d aₗ, …, aₙ)`, as a multilinear map in the algebra inputs
(`TauCeti.ungradedStasheffDiffMultilinear_apply`). -/
noncomputable def ungradedStasheffDiffMultilinear (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V :=
  ∑ l : Fin n, (act n).compLinearMap (Function.update (fun _ => LinearMap.id) l d)

@[simp]
theorem ungradedStasheffDiffMultilinear_apply (n : ℕ) (a : Fin n → A) :
    ungradedStasheffDiffMultilinear act d n a = ungradedStasheffDiff act d n a := by
  simp only [ungradedStasheffDiffMultilinear, _root_.sum_apply,
    MultilinearMap.compLinearMap_apply, ungradedStasheffDiff_def]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  funext i
  by_cases h : i = l
  · subst h; simp
  · simp [h]

/-- The **product terms** of the `A∞` relation of length `n`,
`∑_l m_n(·, a₁, …, aₗ aₗ₊₁, …, aₙ)`, as a multilinear map in the algebra inputs
(`TauCeti.ungradedStasheffMulMultilinear_apply`). -/
noncomputable def ungradedStasheffMulMultilinear : (n : ℕ) →
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V
  | 0 => 0
  | n + 1 => ∑ l : Fin n, (act n).compContractNth l

@[simp]
theorem ungradedStasheffMulMultilinear_apply (n : ℕ) (a : Fin n → A) :
    ungradedStasheffMulMultilinear act n a = ungradedStasheffMul act n a := by
  cases n with
  | zero => simp [ungradedStasheffMulMultilinear]
  | succ n => simp [ungradedStasheffMulMultilinear, ungradedStasheffMul_succ, _root_.sum_apply]

end StasheffTermsMultilinear

/-! ### Sums over paths of a matrix algebra -/

section MatrixPath

variable (X : Type*) [Fintype X] [DecidableEq X] {M' M'' : Type*} [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M'']

/-- **Summing along paths.** A multilinear map `f : A^{⊗ n} → Hom(M, M')` gives the multilinear
map `Matrix X X A^{⊗ n} → Hom(X → M, X → M')` sending `F₁, …, Fₙ` and a row vector `φ : X → M` to
the row vector whose `z`-component is the sum, over the paths `x₀ → x₁ → ⋯ → xₙ = z` in `X`, of
`f(F₁ x₀ x₁, …, Fₙ xₙ₋₁ xₙ)(φ x₀)` (`TauCeti.ungradedMatrixAct_apply`). It is linear in `f`.
Applied to the operations of an `A∞` module it gives the operations of its matrix module
(`TauCeti.UngradedAInfinityRightModule.matrixAct`), applied to those of an `A∞` bimodule, the
operations of its matrix bimodule, and applied to the components of a morphism of `A∞` bimodules,
those of the morphism of matrix bimodules. -/
noncomputable def ungradedMatrixAct (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M') →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin n => Matrix X X A) ((X → M) →ₗ[R] X → M') where
  toFun f := ∑ x : Fin (n + 1) → X,
    (LinearMap.llcomp R (X → M) M' (X → M') (LinearMap.single R (fun _ => M') (x (Fin.last n))) ∘ₗ
      LinearMap.lcomp R M' (LinearMap.proj (x 0))).compMultilinearMap
      (f.compLinearMap fun l => Matrix.entryLinearMap R A (x l.castSucc) (x l.succ))
  map_add' f g := by
    ext F φ : 2
    simp [sum_add_distrib]
  map_smul' c f := by
    ext F φ : 2
    simp [smul_sum]

/-- The `z`-component of the path sum of `f` at `F₁, …, Fₙ` and `φ` is the sum over the paths
`x₀ → ⋯ → xₙ = z` of `f(F₁ x₀ x₁, …, Fₙ xₙ₋₁ xₙ)(φ x₀)`. -/
theorem ungradedMatrixAct_apply (n : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    (F : Fin n → Matrix X X A) (φ : X → M) (z : X) :
    ungradedMatrixAct X n f F φ z = ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then f (fun l => F l (x l.castSucc) (x l.succ)) (φ (x 0)) else 0 := by
  simp only [ungradedMatrixAct, LinearMap.coe_mk, AddHom.coe_mk, _root_.sum_apply,
    LinearMap.sum_apply, Finset.sum_apply, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.lcomp_apply, LinearMap.llcomp_apply, LinearMap.coe_single, LinearMap.coe_proj,
    Function.eval, Matrix.entryLinearMap_apply, Pi.single_apply, eq_comm]

/-- **Composing path sums.** The `z`-component of the path sum of `g` at `G₁, …, Gⱼ` applied to
the path sum of `f` at `F₁, …, Fᵢ` and `φ` is the sum over the paths `w₀ → ⋯ → wᵢ₊ⱼ = z` of
`g(G₁ wᵢ wᵢ₊₁, …)(f(F₁ w₀ w₁, …)(φ w₀))`. -/
theorem ungradedMatrixAct_ungradedMatrixAct_apply {i j n : ℕ} (h : i + j = n)
    (g : MultilinearMap (RingHom.id R) (fun _ : Fin j => A) (M' →ₗ[R] M''))
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin i => A) (M →ₗ[R] M'))
    (G : Fin j → Matrix X X A) (F : Fin i → Matrix X X A) (φ : X → M) (z : X) :
    ungradedMatrixAct X j g G (ungradedMatrixAct X i f F φ) z = ∑ w : Fin (n + 1) → X,
      if w (Fin.last n) = z then
        g (fun l => G l (w ⟨i + l, by have := l.isLt; omega⟩)
          (w ⟨i + l + 1, by have := l.isLt; omega⟩))
          (f (fun l => F l (w ⟨l, by have := l.isLt; omega⟩)
            (w ⟨l + 1, by have := l.isLt; omega⟩)) (φ (w 0)))
      else 0 := by
  simp only [ungradedMatrixAct_apply]
  exact MultilinearMap.sum_ite_apply_sum_ite_eq_sum h g f G F φ z

section Comp

variable (act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M))

/-- The composite terms of the path sums of a family are sums over paths of its composite
terms. -/
theorem ungradedStasheffComp_ungradedMatrixAct (n : ℕ) (F : Fin n → Matrix X X A) (φ : X → M)
    (z : X) :
    ungradedStasheffComp (fun k => ungradedMatrixAct X k (act k)) n F φ z =
      ∑ x : Fin (n + 1) → X, if x (Fin.last n) = z then
        ungradedStasheffComp act n (fun l => F l (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  simp only [ungradedStasheffComp, Finset.sum_apply]
  rw [sum_congr rfl fun k _ => ungradedMatrixAct_ungradedMatrixAct_apply X
    (Nat.add_sub_of_le (Nat.lt_succ_iff.mp k.isLt)) _ _ _ _ φ z, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rfl
  · simp

end Comp

variable (act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))

/-- The differential terms of the path sums of a family, for the entrywise differential, are sums
over paths of its differential terms. -/
theorem ungradedStasheffDiff_ungradedMatrixAct (d : A →ₗ[R] A) (n : ℕ) (F : Fin n → Matrix X X A)
    (φ : X → M) (z : X) :
    ungradedStasheffDiff (fun k => ungradedMatrixAct X k (act k))
        (d.mapMatrix : Matrix X X A →ₗ[R] Matrix X X A) n F φ z =
      ∑ x : Fin (n + 1) → X, if x (Fin.last n) = z then
        ungradedStasheffDiff act d n (fun l => F l (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  simp only [ungradedStasheffDiff_apply, Finset.sum_apply, ungradedMatrixAct_apply,
    Matrix.update_apply_path, LinearMap.mapMatrix_apply, Matrix.map_apply]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- The product terms of the path sums of a family are sums over paths of its product terms: a
product `Fₗ Fₗ₊₁` of matrices sums over the intermediate vertex of the path. -/
theorem ungradedStasheffMul_ungradedMatrixAct (n : ℕ) (F : Fin n → Matrix X X A) (φ : X → M)
    (z : X) :
    ungradedStasheffMul (fun k => ungradedMatrixAct X k (act k)) n F φ z =
      ∑ x : Fin (n + 1) → X, if x (Fin.last n) = z then
        ungradedStasheffMul act n (fun l => F l (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [ungradedStasheffMul_succ_apply, Finset.sum_apply, ungradedMatrixAct_apply]
    have hR (w : Fin (n + 2) → X) :
        (if w (Fin.last (n + 1)) = z then ∑ l : Fin n,
          act n (Fin.contractNth l.castSucc (· * ·) fun k => F k (w k.castSucc) (w k.succ))
            (φ (w 0)) else 0) =
        ∑ l : Fin n, if w (Fin.last (n + 1)) = z then
          act n (Fin.contractNth l.castSucc (· * ·) fun k => F k (w k.castSucc) (w k.succ))
            (φ (w 0)) else 0 := by
      split_ifs <;> simp
    rw [sum_congr rfl fun w _ => hR w]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    refine Eq.trans ?_ (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => X) l.succ.castSucc) _ _
      fun _ => rfl)
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have hp₀ : l.succ.castSucc ≠ 0 := by simp [Fin.ext_iff]
    have hpl : l.succ.castSucc ≠ Fin.last (n + 1) := (Fin.castSucc_lt_last _).ne
    simp only [Fin.insertNthEquiv_apply, Fin.contractNth_castSucc_insertNth_succ_castSucc (f := F),
      Fin.insertNth_apply_zero_of_ne_zero hp₀, Fin.insertNth_apply_last_of_ne_last hpl]
    split_ifs
    · have hx : (fun k => Fin.contractNth l.castSucc (· * ·) F k (x k.castSucc) (x k.succ)) =
          Function.update (fun k => F (l.succ.succAbove k) (x k.castSucc) (x k.succ)) l
            (∑ v, F l.castSucc (x l.castSucc) v * F l.succ v (x l.succ)) := by
        funext k
        rcases eq_or_ne k l with rfl | hk
        · rw [Function.update_self, Fin.contractNth_apply_of_eq _ _ _ _ rfl, Matrix.mul_apply]
        · rw [Function.update_of_ne hk]
          rcases hk.lt_or_gt with h | h
          · rw [Fin.contractNth_apply_of_lt _ _ _ _ h,
              Fin.succAbove_of_castSucc_lt _ _ (by simpa using h.le)]
          · rw [Fin.contractNth_apply_of_gt _ _ _ _ h,
              Fin.succAbove_of_le_castSucc _ _ (by simpa using h)]
      conv_lhs => rw [hx]
      rw [MultilinearMap.map_update_sum, LinearMap.sum_apply]
    · simp

/-- **Path sums along height-increasing matrices vanish.** If a height `h` on `X` strictly
increases along every nonzero entry of each of `F₁, …, Fₙ`, and `n` exceeds every height, then the
path sum of `f` at `F₁, …, Fₙ` is zero: every path `x₀ → ⋯ → xₙ` meets a zero entry. -/
theorem ungradedMatrixAct_eq_zero_of_lt (h : X → ℕ) {n : ℕ} (hn : univ.sup h < n)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M'))
    {F : Fin n → Matrix X X A} (hF : ∀ l x y, F l x y ≠ 0 → h x < h y) :
    ungradedMatrixAct X n f F = 0 := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  simp only [ungradedMatrixAct_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine sum_eq_zero fun x _ => ?_
  -- Some entry along the path `x` vanishes, since the height cannot increase `n` times.
  obtain ⟨l, hl⟩ : ∃ l : Fin n, F l (x l.castSucc) (x l.succ) = 0 := by
    by_contra hne
    push Not at hne
    have hx : StrictMono (h ∘ x) := Fin.strictMono_iff_lt_succ.mpr fun l => hF l _ _ (hne l)
    exact hn.not_ge hx.le_univ_sup_nat
  rw [f.map_coord_zero l hl, LinearMap.zero_apply, ite_self]

end MatrixPath

/-! ### Path sums along block upper-triangular matrices -/

section MatrixPathBlock

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **Restricting path sums along an embedding.** Let `e : Y → X` be injective, and suppose that
no matrix `Fᵢ` on `X` has a nonzero entry into the range of `e` from outside it. Then no path
ending in the range of `e` leaves it, so the components at the points `e z` of the path sum of `f`
at `F₁, …, Fₙ` and `φ` are those of the path sum of `f` over `Y` at `φ ∘ e`, along the matrices
`Pᵢ` that the `Fᵢ` restrict to. -/
theorem ungradedMatrixAct_apply_of_injective {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M)) {e : Y → X}
    (he : Function.Injective e)
    (F : Fin n → Matrix X X A) (P : Fin n → Matrix Y Y A)
    (hP : ∀ l a b, F l (e a) (e b) = P l a b)
    (hF : ∀ l a b, a ∉ Set.range e → F l a (e b) = 0) (φ : X → M) (z : Y) :
    ungradedMatrixAct X n f F φ (e z) = ungradedMatrixAct Y n f P (φ ∘ e) z := by
  rw [ungradedMatrixAct_apply, ungradedMatrixAct_apply]
  refine (Fintype.sum_of_injective (fun y => e ∘ y)
    (fun y y' h => funext fun k => he (congrFun h k)) _ _ (fun x hx => ?_)
    fun y => by simp [he.eq_iff, hP]).symm
  split_ifs with hz
  · -- A path ending in the range of `e` and leaving it steps into the range from outside.
    obtain ⟨l, hl⟩ : ∃ l : Fin n, F l (x l.castSucc) (x l.succ) = 0 := by
      by_contra! hne
      have hmem (k : Fin (n + 1)) : x k ∈ Set.range e := by
        induction k using Fin.reverseInduction with
        | last => exact ⟨z, hz.symm⟩
        | cast k ih =>
          by_contra hk
          obtain ⟨b, hb⟩ := ih
          exact hne k (by rw [← hb]; exact hF k _ b hk)
      exact hx ⟨fun k => (hmem k).choose, funext fun k => (hmem k).choose_spec⟩
    rw [f.map_coord_zero l hl, LinearMap.zero_apply]
  · rfl

/-- **Restricting path sums along an embedding, on supported row vectors.** Let `e : Y → X` be
injective, and suppose that no matrix `Fᵢ` on `X` has a nonzero entry from the range of `e` to
outside it. Then a path starting in the range of `e` stays there, so on a row vector `φ` vanishing
outside the range of `e`, the components at the points `e z` of the path sum of `f` at
`F₁, …, Fₙ` and `φ` are those of the path sum of `f` over `Y` at `φ ∘ e`, along the matrices `Pᵢ`
that the `Fᵢ` restrict to. -/
theorem ungradedMatrixAct_apply_of_injective_of_forall_notMem_range {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M)) {e : Y → X}
    (he : Function.Injective e) (F : Fin n → Matrix X X A) (P : Fin n → Matrix Y Y A)
    (hP : ∀ l a b, F l (e a) (e b) = P l a b)
    (hF : ∀ l a b, b ∉ Set.range e → F l (e a) b = 0) {φ : X → M}
    (hφ : ∀ a, a ∉ Set.range e → φ a = 0) (z : Y) :
    ungradedMatrixAct X n f F φ (e z) = ungradedMatrixAct Y n f P (φ ∘ e) z := by
  rw [ungradedMatrixAct_apply, ungradedMatrixAct_apply]
  refine (Fintype.sum_of_injective (fun y => e ∘ y)
    (fun y y' h => funext fun k => he (congrFun h k)) _ _ (fun x hx => ?_)
    fun y => by simp [he.eq_iff, hP]).symm
  split_ifs with hz
  · by_cases hx0 : x 0 ∈ Set.range e
    swap
    · rw [hφ _ hx0, map_zero]
    -- A path starting in the range of `e` and leaving it steps out of the range.
    obtain ⟨l, hl⟩ : ∃ l : Fin n, F l (x l.castSucc) (x l.succ) = 0 := by
      by_contra! hne
      have hmem (k : Fin (n + 1)) : x k ∈ Set.range e := by
        induction k using Fin.induction with
        | zero => exact hx0
        | succ k ih =>
          by_contra hk
          obtain ⟨a, ha⟩ := ih
          exact hne k (by rw [← ha]; exact hF k a _ hk)
      exact hx ⟨fun k => (hmem k).choose, funext fun k => (hmem k).choose_spec⟩
    rw [f.map_coord_zero l hl, LinearMap.zero_apply]
  · rfl

/-- **Restricting path sums to the first summand.** If no matrix `Fᵢ` on `X ⊕ Y` has a
nonzero entry from `Y` to `X`, then no path ending in `X` passes through `Y`, so the
`X`-components of the path sum of `f` at `F₁, …, Fₙ` and `φ` are those of the path sum of `f`
over `X` at the `X`-components of `φ` and the `X × X` blocks of the `Fᵢ`. -/
theorem ungradedMatrixAct_apply_inl {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M))
    (F : Fin n → Matrix (X ⊕ Y) (X ⊕ Y) A)
    (hF : ∀ l a b, F l (Sum.inr a) (Sum.inl b) = 0) (φ : X ⊕ Y → M) (z : X) :
    ungradedMatrixAct (X ⊕ Y) n f F φ (Sum.inl z) =
      ungradedMatrixAct X n f (fun l => (F l).toBlocks₁₁) (φ ∘ Sum.inl) z :=
  ungradedMatrixAct_apply_of_injective f Sum.inl_injective F _ (fun _ _ _ => rfl)
    (fun l a b ha => by
      rcases a with a | a
      · exact absurd ⟨a, rfl⟩ ha
      · exact hF l a b) φ z

/-- **Restricting path sums to the second summand.** If no matrix `Fᵢ` on `X ⊕ Y` has a
nonzero entry from `Y` to `X`, then a path starting in `Y` stays in `Y`, so on row vectors
supported on `Y` the `Y`-components of the path sum of `f` at `F₁, …, Fₙ` are those of the path
sum of `f` over `Y` along the `Y × Y` blocks of the `Fᵢ`. -/
theorem ungradedMatrixAct_sumElim_zero_apply_inr {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M))
    (F : Fin n → Matrix (X ⊕ Y) (X ⊕ Y) A)
    (hF : ∀ l a b, F l (Sum.inr a) (Sum.inl b) = 0) (ψ : Y → M) (z : Y) :
    ungradedMatrixAct (X ⊕ Y) n f F (Sum.elim 0 ψ) (Sum.inr z) =
      ungradedMatrixAct Y n f (fun l => (F l).toBlocks₂₂) ψ z :=
  ungradedMatrixAct_apply_of_injective_of_forall_notMem_range f Sum.inr_injective F _
    (fun _ _ _ => rfl)
    (fun l a b hb => by
      rcases b with b | b
      · exact hF l a b
      · exact absurd ⟨b, rfl⟩ hb)
    (fun a ha => by
      rcases a with a | a
      · rfl
      · exact absurd ⟨a, rfl⟩ ha) z

/-- **Path sums along the diagonal blocks.** If the path sum of `f` along the block
upper-triangular matrix `fromBlocks δ G 0 δ'` on `X ⊕ Y` vanishes, so do its path sums along `δ`
over `X` and along `δ'` over `Y`: they are its components at `X` on row vectors supported on `X`,
and at `Y` on row vectors supported on `Y`. -/
theorem ungradedMatrixAct_eq_zero_and_eq_zero_of_fromBlocks_eq_zero {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M)) {δ : Matrix X X A}
    {δ' : Matrix Y Y A} {G : Matrix X Y A}
    (h : ungradedMatrixAct (X ⊕ Y) n f (fun _ => Matrix.fromBlocks δ G 0 δ') = 0) :
    ungradedMatrixAct X n f (fun _ => δ) = 0 ∧ ungradedMatrixAct Y n f (fun _ => δ') = 0 := by
  refine ⟨LinearMap.ext fun φ => funext fun z => ?_, LinearMap.ext fun ψ => funext fun z => ?_⟩
  · have h' := ungradedMatrixAct_apply_inl f (fun _ => Matrix.fromBlocks δ G 0 δ')
      (fun _ _ _ => by simp) (Sum.elim φ 0) z
    simp only [h, Matrix.toBlocks_fromBlocks₁₁, Sum.elim_comp_inl] at h'
    simpa using h'.symm
  · have h' := ungradedMatrixAct_sumElim_zero_apply_inr f (fun _ => Matrix.fromBlocks δ G 0 δ')
      (fun _ _ _ => by simp) ψ z
    simp only [h, Matrix.toBlocks_fromBlocks₂₂] at h'
    simpa using h'.symm

/-- **Inserting an off-diagonal block.** Let `δ` and `δ'` be matrices on `X` and `Y`, and `F`
and `G` matrices from `X` to `Y`. On row vectors supported on `X`, the `Y`-components of the path
sum of `f` at `C_G, …, C_G` for the block upper-triangular matrix `C_G = fromBlocks δ G 0 δ'` are
the sum, over the slots `l`, of the path sums of `f` at `C_F, …, C_F, fromBlocks 0 G 0 0, C_F, …,
C_F` with `fromBlocks 0 G 0 0` in slot `l`: a path from `X` to `Y` steps from `X` to `Y` exactly
once, through an entry of `G`, while its other steps see only `δ` and `δ'`. -/
theorem sum_ungradedMatrixAct_update_fromBlocks_apply_inr {n : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M)) (δ : Matrix X X A)
    (δ' : Matrix Y Y A) (F G : Matrix X Y A) (φ : X → M) (z : Y) :
    ∑ l : Fin n, ungradedMatrixAct (X ⊕ Y) n f
        (Function.update (fun _ => Matrix.fromBlocks δ F 0 δ') l (Matrix.fromBlocks 0 G 0 0))
        (Sum.elim φ 0) (Sum.inr z) =
      ungradedMatrixAct (X ⊕ Y) n f (fun _ => Matrix.fromBlocks δ G 0 δ') (Sum.elim φ 0)
        (Sum.inr z) := by
  set C : Matrix (X ⊕ Y) (X ⊕ Y) A := Matrix.fromBlocks δ F 0 δ'
  set E : Matrix (X ⊕ Y) (X ⊕ Y) A := Matrix.fromBlocks 0 G 0 0
  simp only [ungradedMatrixAct_apply, Matrix.update_apply_path]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hz
  swap
  · simp
  rcases hx0 : x 0 with a | b
  swap
  · simp
  by_cases hback : ∃ l : Fin n, (x l.castSucc).isRight ∧ (x l.succ).isLeft
  · -- A step from `Y` back to `X` sees a zero entry of every matrix involved.
    obtain ⟨l, h₁, h₂⟩ := hback
    obtain ⟨b, hb⟩ := Sum.isRight_iff.mp h₁
    obtain ⟨a', ha'⟩ := Sum.isLeft_iff.mp h₂
    rw [f.map_coord_zero l (by simp [hb, ha']), LinearMap.zero_apply]
    refine sum_eq_zero fun l' _ => ?_
    rw [f.map_coord_zero l ?_, LinearMap.zero_apply]
    rcases eq_or_ne l l' with rfl | hne
    · simp [E, hb, ha']
    · simp [Function.update_of_ne hne, C, hb, ha']
  push Not at hback
  obtain ⟨l₀, ⟨h₁, h₂⟩, huniq⟩ := Fin.existsUnique_isLeft_castSucc_and_isRight_succ x
    (by simp [hx0]) (by simp [hz]) fun l h => by
      by_contra h'
      exact hback l h (by simpa using h')
  -- Away from the crossing `l₀` the entries of `C_F`, `C_G` and `E` are the diagonal blocks.
  have hoff (l : Fin n) (hl : l ≠ l₀) :
      E (x l.castSucc) (x l.succ) = 0 ∧
        C (x l.castSucc) (x l.succ) = Matrix.fromBlocks δ G 0 δ' (x l.castSucc) (x l.succ) := by
    rcases hxl : x l.castSucc with a | b <;> rcases hxs : x l.succ with a' | b'
    · simp [E, C]
    · exact absurd (huniq l ⟨by simp [hxl], by simp [hxs]⟩) hl
    · simp [E, C]
    · simp [E, C]
  rw [sum_eq_single l₀ (fun l _ hl => by
      rw [f.map_coord_zero l (by rw [Function.update_self]; exact (hoff l hl).1),
        LinearMap.zero_apply]) (by simp)]
  congr 2
  funext t
  rcases eq_or_ne t l₀ with rfl | ht
  · obtain ⟨a, ha⟩ := Sum.isLeft_iff.mp h₁
    obtain ⟨b, hb⟩ := Sum.isRight_iff.mp h₂
    simp [E, ha, hb]
  · rw [Function.update_of_ne ht, (hoff t ht).2]


end MatrixPathBlock

/-- An **ungraded `A∞` right module** over the algebra `A` with differential `d`. The operation
`act n` is `m_{n+1} : M ⊗ A^{⊗ n} → M`, multilinear in the algebra inputs and linear in the module
input, and the operations satisfy the `A∞` relation of every length `n`: the composite terms
`TauCeti.ungradedStasheffComp`, the differential terms `TauCeti.ungradedStasheffDiff` and the
product terms `TauCeti.ungradedStasheffMul` sum to zero. No sign appears: over a ring of
characteristic two these are the `A∞` relations, and no characteristic is imposed by the
definition itself. The relation of length zero says that `m₁ = act 0` squares to zero. -/
@[ext]
structure UngradedAInfinityRightModule (d : A →ₗ[R] A) (M : Type*) [AddCommGroup M]
    [Module R M] where
  /-- The operation `m_{n+1}`, with `n` algebra inputs. -/
  act : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M)
  /-- The `A∞` relation of length `n`. -/
  stasheff (n : ℕ) (a : Fin n → A) (m : M) :
    ungradedStasheffComp act n a m + ungradedStasheffDiff act d n a m +
      ungradedStasheffMul act n a m = 0

namespace UngradedAInfinityRightModule

variable {d : A →ₗ[R] A} (Mm : UngradedAInfinityRightModule d M)

/-- The operation `m₁` squares to zero: the relation of length zero. -/
@[simp]
theorem act_zero_act_zero (a b : Fin 0 → A) (m : M) : Mm.act 0 a (Mm.act 0 b m) = 0 := by
  have h := Mm.stasheff 0 a m
  rw [ungradedStasheffComp, Fin.sum_univ_one] at h
  simp only [ungradedStasheffDiff_apply, Fin.sum_univ_zero, ungradedStasheffMul_zero_apply,
    add_zero] at h
  convert h using 2
  · exact congrArg (Mm.act 0) (Subsingleton.elim _ _)
  · exact congrArg (fun c => Mm.act 0 c m) (Subsingleton.elim _ _)

/-- The operation `m₁` squares to zero, as a linear map, so it has a homology. -/
@[simp]
theorem act_zero_comp_act_zero (a b : Fin 0 → A) : Mm.act 0 a ∘ₗ Mm.act 0 b = 0 :=
  LinearMap.ext (Mm.act_zero_act_zero a b)

/-! ### Submodules preserved by the operations -/

section Restrict

variable (P : Submodule R M) (hP : ∀ n (a : Fin n → A), ∀ m ∈ P, Mm.act n a m ∈ P)

/-- **The restriction of an `A∞` module to a submodule** `P` preserved by every operation: the
operations of `M`, restricted to `P`, satisfy the relations of `M` on the elements of `P`. -/
noncomputable def restrict : UngradedAInfinityRightModule d P where
  act n :=
    { toFun a := (Mm.act n a).restrict (hP n a)
      map_update_add' a l x y := LinearMap.ext fun m => Subtype.ext (by simp)
      map_update_smul' a l c x := LinearMap.ext fun m => Subtype.ext (by simp) }
  stasheff n a m := Subtype.ext <| by
    cases n with
    | zero => simp [ungradedStasheffComp_def, ungradedStasheffDiff_apply]
    | succ n =>
      simpa [ungradedStasheffComp_def, ungradedStasheffDiff_apply,
        ungradedStasheffMul_succ_apply] using Mm.stasheff (n + 1) a m

/-- The operations of the restriction of `M` to `P` are those of `M`. -/
@[simp]
theorem coe_restrict_act_apply (n : ℕ) (a : Fin n → A) (m : P) :
    ((Mm.restrict P hP).act n a m : M) = Mm.act n a m :=
  (rfl)

end Restrict

/-! ### Twisting by a Maurer–Cartan element -/

/-- The **twisted differential** `∂^β = ∑ₙ m_{n+1}(·, β, …, β)` of an element `β` of the algebra.
It is a finite sum when the operations `m_{n+1}(·, β, …, β)` vanish for large `n`
(`TauCeti.UngradedAInfinityRightModule.twistedDifferential_eq_sum`); otherwise this `finsum` is
`0` by convention. -/
noncomputable def twistedDifferential (β : A) : M →ₗ[R] M :=
  ∑ᶠ n, Mm.act n fun _ => β

theorem twistedDifferential_def (β : A) :
    Mm.twistedDifferential β = ∑ᶠ n, Mm.act n fun _ => β :=
  (rfl)

/-- When `m_{n+1}(·, β, …, β)` vanishes for `n ≥ K`, the twisted differential is the sum of the
first `K` operations. -/
theorem twistedDifferential_eq_sum {β : A} {K : ℕ}
    (h : ∀ n, K ≤ n → (Mm.act n fun _ => β) = 0) :
    Mm.twistedDifferential β = ∑ n ∈ range K, Mm.act n fun _ => β := by
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  rw [Function.mem_support] at hn
  simpa using not_le.mp (mt (h n) hn)

/-- **Transporting twisted differentials along a linear equivalence.** If a linear equivalence
`e : M ≃ₗ[R] M'` carries each operation `m_{n+1}(·, β, …, β)` of `Mm` to the operation
`m_{n+1}(·, β', …, β')` of a module `Mm'`, possibly over another algebra, then it carries the
twisted differential `∂^β` to `∂^{β'}`. The sums correspond term by term, finite or not. -/
theorem twistedDifferential_eq_arrowCongr {A' M' : Type*} [Ring A'] [Algebra R A']
    [AddCommGroup M'] [Module R M'] {d' : A' →ₗ[R] A'} (Mm' : UngradedAInfinityRightModule d' M')
    (e : M ≃ₗ[R] M') {β : A} {β' : A'}
    (h : ∀ n, (Mm'.act n fun _ => β') = LinearEquiv.arrowCongr e e (Mm.act n fun _ => β)) :
    Mm'.twistedDifferential β' = LinearEquiv.arrowCongr e e (Mm.twistedDifferential β) := by
  simp only [twistedDifferential_def, h]
  exact ((LinearEquiv.arrowCongr e e).toAddEquiv.map_finsum _).symm

/-- The `A∞` relations of length at most `N` along a constant tuple `β`, over a ring of
characteristic two, summed: the differential terms of length `n` and the product terms of length
`n + 1` combine into insertions of the curvature `d β + β * β`, and the composite terms add up to
these insertions together with the differential terms of length `N`. -/
private theorem sum_sum_act_act_const [CharP R 2] (β : A) (N : ℕ) (m : M) :
    ∑ n ∈ range (N + 1), ∑ k ∈ range (n + 1),
        Mm.act (n - k) (fun _ => β) (Mm.act k (fun _ => β) m) =
      ∑ n ∈ range N, ∑ l : Fin n, Mm.act n (Function.update (fun _ => β) l (d β + β * β)) m +
        ∑ l : Fin N, Mm.act N (Function.update (fun _ => β) l (d β)) m := by
  set D : ℕ → M := fun n => ∑ l : Fin n, Mm.act n (Function.update (fun _ => β) l (d β)) m
    with hD
  set P : ℕ → M := fun n => ∑ l : Fin n, Mm.act n (Function.update (fun _ => β) l (β * β)) m
    with hP
  have h := Finset.sum_eq_zero (s := range (N + 1)) fun n _ => Mm.stasheff n (fun _ => β) m
  rw [sum_add_distrib, sum_add_distrib, sum_range_succ' (fun n =>
    ungradedStasheffMul Mm.act n (fun _ => β) m), sum_range_succ (fun n =>
    ungradedStasheffDiff Mm.act d n (fun _ => β) m)] at h
  have hcomp (n : ℕ) : ungradedStasheffComp Mm.act n (fun _ => β) m =
      ∑ k ∈ range (n + 1), Mm.act (n - k) (fun _ => β) (Mm.act k (fun _ => β) m) :=
    Fin.sum_univ_eq_sum_range (fun k => Mm.act (n - k) (fun _ => β) (Mm.act k (fun _ => β) m))
      (n + 1)
  have hdiff (n : ℕ) : ungradedStasheffDiff Mm.act d n (fun _ => β) m = D n := by
    simp only [ungradedStasheffDiff_apply, hD]
  have hmul (n : ℕ) : ungradedStasheffMul Mm.act (n + 1) (fun _ => β) m = P n := by
    simp only [ungradedStasheffMul_succ_apply, Fin.contractNth_castSucc_const, hP]
  have hDP : ∑ n ∈ range N, ∑ l : Fin n,
      Mm.act n (Function.update (fun _ => β) l (d β + β * β)) m =
        ∑ n ∈ range N, D n + ∑ n ∈ range N, P n := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [hD, hP, ← sum_add_distrib, MultilinearMap.map_update_add, LinearMap.add_apply]
  simp only [hcomp, hdiff, hmul, ungradedStasheffMul_zero_apply, add_zero] at h
  rw [hDP]
  refine (add_eq_zero_iff_eq_of_charTwo R).mp ?_
  rw [← h]
  abel

/-- **The square of the twisted differential is the insertion of the curvature.** Over a ring of
characteristic two, suppose that `m_{n+1}` vanishes for `n ≥ K` on every tuple of elements of a set
`U` containing `β`, `d β` and the curvature `d β + β * β`. Then `∂^β ∘ ∂^β` is the sum, over
`n < K` and the `n` slots, of `m_{n+1}(·, β, …, β, d β + β * β, β, …, β)`, the curvature inserted
once. In particular `∂^β` squares to zero when `β` is a Maurer–Cartan element
(`TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential`). -/
theorem twistedDifferential_twistedDifferential_eq_sum [CharP R 2] {β : A} {U : Set A}
    (hβU : β ∈ U) (hdβU : d β ∈ U) (hcU : d β + β * β ∈ U) {K : ℕ}
    (hU : ∀ n, K ≤ n → ∀ u : Fin n → A, (∀ l, u l ∈ U) → Mm.act n u = 0) (m : M) :
    Mm.twistedDifferential β (Mm.twistedDifferential β m) =
      ∑ n ∈ range K, ∑ l : Fin n, Mm.act n (Function.update (fun _ => β) l (d β + β * β)) m := by
  have hupd {n : ℕ} (l : Fin n) {c : A} (hc : c ∈ U) (t : Fin n) :
      Function.update (fun _ => β) l c t ∈ U := by
    by_cases ht : t = l
    · subst ht; simpa using hc
    · simpa [Function.update_of_ne ht] using hβU
  have hc : ∀ n, K ≤ n → (Mm.act n fun _ => β) = 0 := fun n hn => hU n hn _ fun _ => hβU
  set f : ℕ → ℕ → M := fun i j => Mm.act j (fun _ => β) (Mm.act i (fun _ => β) m) with hf
  -- The relations of length at most `2 K` leave the curvature insertions of length less than
  -- `K`, and the differential terms of length `2 K`, which vanish.
  have hrel : ∑ n ∈ range (2 * K + 1), ∑ k ∈ range (n + 1), f k (n - k) =
      ∑ n ∈ range K, ∑ l : Fin n, Mm.act n (Function.update (fun _ => β) l (d β + β * β)) m := by
    have hlast : ∑ l : Fin (2 * K),
        Mm.act (2 * K) (Function.update (fun _ => β) l (d β)) m = 0 :=
      sum_eq_zero fun l _ => by rw [hU _ (by omega) _ (hupd l hdβU), LinearMap.zero_apply]
    rw [Mm.sum_sum_act_act_const, hlast, add_zero]
    refine (sum_subset (range_subset_range.mpr (by omega)) fun n _ hn => ?_).symm
    exact sum_eq_zero fun l _ => by
      rw [hU n (by simpa using hn) _ (hupd l hcU), LinearMap.zero_apply]
  have hfi (i j : ℕ) (hi : K ≤ i) : f i j = 0 := by simp [hf, hc i hi]
  have hfj (i j : ℕ) (hj : K ≤ j) : f i j = 0 := by simp [hf, hc j hj]
  rw [Mm.twistedDifferential_eq_sum hc]
  simp only [LinearMap.sum_apply, map_sum]
  -- `∂^β ∘ ∂^β` is the sum of the composite terms of all lengths at most `2 K`.
  calc _ = ∑ i ∈ range K, ∑ j ∈ range K, f i j := rfl
    _ = _ := by rw [← sum_range_triangle_two_mul_add_one K f hfi hfj, hrel]

/-- **The twisted differential squares to zero.** Let `β` be a Maurer–Cartan element,
`d β + β * β = 0`, over a ring of characteristic two, and suppose that `m_{n+1}` vanishes for
`n ≥ K` on every tuple of elements of a set `U` containing `β` and `β * β`. Then
`∂^β ∘ ∂^β = 0`. For `U` the whole algebra this is the case of a module whose operations vanish
from some arity on. -/
theorem twistedDifferential_twistedDifferential [CharP R 2] {β : A} (hβ : d β + β * β = 0)
    {U : Set A} (hβU : β ∈ U) (hββU : β * β ∈ U) {K : ℕ}
    (hU : ∀ n, K ≤ n → ∀ u : Fin n → A, (∀ l, u l ∈ U) → Mm.act n u = 0) (m : M) :
    Mm.twistedDifferential β (Mm.twistedDifferential β m) = 0 := by
  -- A tuple with a zero entry is killed by multilinearity, so `0` may join `U`.
  have hU' : ∀ n, K ≤ n → ∀ u : Fin n → A, (∀ l, u l ∈ insert 0 U) → Mm.act n u = 0 := by
    intro n hn u hu
    by_cases h0 : ∃ l, u l = 0
    · obtain ⟨l, hl⟩ := h0
      exact (Mm.act n).map_coord_zero l hl
    · push Not at h0
      exact hU n hn u fun l => (hu l).resolve_left (h0 l)
  have hdβ : d β = β * β := (add_eq_zero_iff_eq_of_charTwo R).mp hβ
  rw [Mm.twistedDifferential_twistedDifferential_eq_sum (Set.mem_insert_of_mem _ hβU)
    (hdβ ▸ Set.mem_insert_of_mem _ hββU) (hβ ▸ Set.mem_insert _ _) hU' m, hβ]
  simp

/-! ### Strict units -/

section StrictUnit

variable {S : Type*} {ι : S → A}

/-- An ungraded `A∞` right module is **strictly unital** for a family `ι` of elements of the
algebra, typically its idempotents, when every operation `m_{n+1}`, `n ≥ 2`, vanishes as soon as
one of its algebra inputs is some `ι s`. The binary operation `m₂(·, ι s)` is not prescribed: over
a ring of idempotents it is the action of `ι s`, a projection onto a summand of `M`
(`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_act_one`). -/
def IsStrictlyUnital (ι : S → A) : Prop :=
  ∀ n, 2 ≤ n → ∀ (a : Fin n → A) (i : Fin n) (s : S), a i = ι s → Mm.act n a = 0

/-- The defining property of a strictly unital module, for proving strict unitality without
unfolding the definition. -/
theorem isStrictlyUnital_iff : Mm.IsStrictlyUnital ι ↔
    ∀ n, 2 ≤ n → ∀ (a : Fin n → A) (i : Fin n) (s : S), a i = ι s → Mm.act n a = 0 :=
  Iff.rfl

variable {Mm}

/-- A strictly unital module's operations of arity at least three vanish on a unit input. -/
theorem IsStrictlyUnital.act_eq_zero (hMm : Mm.IsStrictlyUnital ι) {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → A} {i : Fin n} {s : S} (hi : a i = ι s) : Mm.act n a = 0 :=
  hMm n hn a i s hi

variable (Mm) in
/-- **`m₁` commutes with the action of a cycle.** Over a ring of characteristic two, if `d e = 0`
then `m₂(m₁ m, e) = m₁ (m₂(m, e))`: this is the relation of length one. -/
theorem act_one_act_zero [CharP R 2] {e : A} (he : d e = 0) (a : Fin 0 → A) (m : M) :
    Mm.act 1 (fun _ => e) (Mm.act 0 a m) = Mm.act 0 a (Mm.act 1 (fun _ => e) m) := by
  have h := Mm.stasheff 1 (fun _ => e) m
  rw [ungradedStasheffComp, ungradedStasheffDiff_apply, ungradedStasheffMul_succ_apply,
    Fin.sum_univ_succ, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero] at h
  rw [(Mm.act 1).map_coord_zero 0 (by simp [he]), LinearMap.zero_apply, add_zero] at h
  obtain rfl : a = fun _ => e := Subsingleton.elim _ _
  exact (add_eq_zero_iff_eq_of_charTwo R).mp h

/-- **The action of a unit on the output of an operation.** For a strictly unital module over a
ring of characteristic two, with `d (ι s) = 0`,
`m₂(m_{n+2}(m, a₁, …, aₙ₊₁), ι s) = m_{n+2}(m, a₁, …, aₙ₊₁ ι s)`. This is the relation of length
`n + 2` with inputs `a₁, …, aₙ₊₁, ι s`: every other term has `ι s` among the inputs of an operation
of arity at least three. -/
theorem IsStrictlyUnital.act_one_act [CharP R 2] (hMm : Mm.IsStrictlyUnital ι) {s : S}
    (hs : d (ι s) = 0) {n : ℕ} (a : Fin (n + 1) → A) (m : M) :
    Mm.act 1 (fun _ => ι s) (Mm.act (n + 1) a m) =
      Mm.act (n + 1) (Function.update a (Fin.last n) (a (Fin.last n) * ι s)) m := by
  set b : Fin (n + 2) → A := Fin.snoc a (ι s) with hb
  have hbl : b (Fin.last (n + 1)) = ι s := by simp [hb]
  have hbc (l : Fin (n + 1)) : b l.castSucc = a l := by simp [hb]
  have h := Mm.stasheff (n + 2) b m
  -- Among the composite terms only `m₂(m_{n+2}(m, a), ι s)` survives.
  have hcomp : ungradedStasheffComp Mm.act (n + 2) b m =
      Mm.act 1 (fun _ => ι s) (Mm.act (n + 1) a m) := by
    rw [ungradedStasheffComp, Finset.sum_eq_single (⟨n + 1, by omega⟩ : Fin (n + 3))]
    · rw [multilinearFamily_congr Mm.act
          (h := (by simp : n + 2 - ((⟨n + 1, by omega⟩ : Fin (n + 3)) : ℕ) = 1))
          (a := fun _ => ι s) (fun l => by
            have hl := l.isLt
            simp only [Fin.val_mk] at hl
            rw [← hbl]; congr 1; ext; simp; omega),
        multilinearFamily_congr Mm.act
          (h := (rfl : ((⟨n + 1, by omega⟩ : Fin (n + 3)) : ℕ) = n + 1)) (a := a)
          (fun l => by rw [← hbc]; rfl)]
    · intro k _ hk
      have hk' : (k : ℕ) ≠ n + 1 := fun h => hk (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hk' with hlt | hgt
      · rw [hMm.act_eq_zero (i := ⟨n + 1 - k, by omega⟩) (s := s) (by omega)
          (by rw [← hbl]; congr 1; ext; simp; omega), LinearMap.zero_apply]
      · rw [hMm.act_eq_zero (n := k) (i := ⟨n + 1, by omega⟩) (s := s) (by omega)
          (by rw [← hbl]; congr 1), LinearMap.zero_apply, map_zero]
    · simp
  -- The differential terms vanish: `d (ι s) = 0`, and the unit remains in the other terms.
  have hdiff : ungradedStasheffDiff Mm.act d (n + 2) b m = 0 := by
    rw [ungradedStasheffDiff_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l = Fin.last (n + 1)
    · subst hl
      rw [(Mm.act (n + 2)).map_coord_zero (Fin.last (n + 1)) (by simp [hbl, hs]),
        LinearMap.zero_apply]
    · rw [hMm.act_eq_zero (i := Fin.last (n + 1)) (s := s) (by omega)
        (by rw [Function.update_of_ne (Ne.symm hl), hbl]), LinearMap.zero_apply]
  -- Among the product terms only the product `aₙ₊₁ * ι s` of the last two inputs survives.
  have hmul : ungradedStasheffMul Mm.act (n + 2) b m =
      Mm.act (n + 1) (Function.update a (Fin.last n) (a (Fin.last n) * ι s)) m := by
    rw [ungradedStasheffMul_succ_apply, Finset.sum_eq_single (Fin.last n)]
    · congr 2
      funext k
      by_cases hk : k = Fin.last n
      · subst hk
        rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Function.update_self, hbc, Fin.succ_last,
          hbl]
      · have hk' : (k : ℕ) < n := Fin.val_lt_last hk
        rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using hk'), hbc,
          Function.update_of_ne hk]
    · intro l _ hl
      have hl' : (l : ℕ) < n := Fin.val_lt_last hl
      rw [hMm.act_eq_zero (i := Fin.last n) (s := s) (by omega)
        (by rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using hl'), Fin.succ_last, hbl]),
        LinearMap.zero_apply]
    · simp
  rw [hcomp, hdiff, hmul, add_zero] at h
  exact (add_eq_zero_iff_eq_of_charTwo R).mp h

/-- For a strictly unital module over a ring of characteristic two, the action
`m₂(·, ι s)` of an idempotent cycle `ι s` is a projection. -/
theorem IsStrictlyUnital.act_one_act_one [CharP R 2] (hMm : Mm.IsStrictlyUnital ι) {s : S}
    (hs : d (ι s) = 0) (hss : IsIdempotentElem (ι s)) (m : M) :
    Mm.act 1 (fun _ => ι s) (Mm.act 1 (fun _ => ι s) m) = Mm.act 1 (fun _ => ι s) m := by
  rw [hMm.act_one_act hs (n := 0), hss.eq]
  congr 2
  funext l
  rw [Fin.fin_one_eq_zero l]
  simp

/-- **Twisting preserves the summand of a unit.** For a strictly unital module over a ring of
characteristic two, with `d (ι s) = 0`, if `β * ι s = β` and `m₂(m, ι s) = m`, then also
`m₂(∂^β m, ι s) = ∂^β m`. -/
theorem IsStrictlyUnital.act_one_twistedDifferential [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    {s : S} (hs : d (ι s) = 0) {β : A} (hβ : β * ι s = β) {m : M}
    (hm : Mm.act 1 (fun _ => ι s) m = m) :
    Mm.act 1 (fun _ => ι s) (Mm.twistedDifferential β m) = Mm.twistedDifferential β m := by
  rw [twistedDifferential_def]
  by_cases hfin : (Function.support fun n => Mm.act n fun _ => β).Finite
  · rw [finsum_eq_sum _ hfin, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    cases n with
    | zero => rw [Mm.act_one_act_zero hs, hm]
    | succ n => rw [hMm.act_one_act hs, hβ, Function.update_eq_self]
  · rw [finsum_of_infinite_support hfin, LinearMap.zero_apply, map_zero]

/-- The restriction of a strictly unital module to a submodule is strictly unital. -/
theorem IsStrictlyUnital.restrict (hMm : Mm.IsStrictlyUnital ι) (P : Submodule R M)
    (hP : ∀ n (a : Fin n → A), ∀ m ∈ P, Mm.act n a m ∈ P) :
    (Mm.restrict P hP).IsStrictlyUnital ι := fun _ hn _ _ _ hi =>
  LinearMap.ext fun _ => Subtype.ext (by simp [hMm.act_eq_zero hn hi])

end StrictUnit

/-! ### The module of row vectors over the matrix algebra -/

section Matrix

variable (X : Type*) [Fintype X] [DecidableEq X]

/-- The operations of the **matrix module**: `m_{n+1}(φ, F₁, …, Fₙ)` sends a row vector
`φ : X → M` to the row vector whose `z`-component is the sum, over the paths
`x₀ → x₁ → ⋯ → xₙ = z` in `X`, of `m_{n+1}(φ x₀, F₁ x₀ x₁, …, Fₙ xₙ₋₁ xₙ)`
(`TauCeti.UngradedAInfinityRightModule.matrixAct_apply`): the path sums
`TauCeti.ungradedMatrixAct` of the operations of `M`. -/
noncomputable def matrixAct (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n => Matrix X X A) ((X → M) →ₗ[R] X → M) :=
  ungradedMatrixAct X n (Mm.act n)

theorem matrixAct_def (n : ℕ) : Mm.matrixAct X n = ungradedMatrixAct X n (Mm.act n) :=
  (rfl)

/-- The `z`-component of `m_{n+1}(φ, F₁, …, Fₙ)` in the matrix module is the sum over the paths
`x₀ → ⋯ → xₙ = z` of `m_{n+1}(φ x₀, F₁ x₀ x₁, …, Fₙ xₙ₋₁ xₙ)`. -/
theorem matrixAct_apply (n : ℕ) (F : Fin n → Matrix X X A) (φ : X → M) (z : X) :
    Mm.matrixAct X n F φ z = ∑ x : Fin (n + 1) → X,
      if x (Fin.last n) = z then Mm.act n (fun l => F l (x l.castSucc) (x l.succ)) (φ (x 0))
      else 0 :=
  ungradedMatrixAct_apply X n (Mm.act n) F φ z

/-- The `z`-component of `m_{n+1}(φ, F₁, …, Fₙ)` in the matrix module, for a row vector `φ`
concentrated at `x₀`, is the sum over the paths `x₀ → ⋯ → xₙ = z` of
`m_{n+1}(φ x₀, F₁ x₀ x₁, …, Fₙ xₙ₋₁ xₙ)`. -/
theorem matrixAct_single_apply (n : ℕ) (F : Fin n → Matrix X X A) (x₀ : X) (φ : M) (z : X) :
    Mm.matrixAct X n F (Pi.single x₀ φ) z = ∑ x : Fin (n + 1) → X,
      if x 0 = x₀ ∧ x (Fin.last n) = z then Mm.act n (fun l => F l (x l.castSucc) (x l.succ)) φ
      else 0 := by
  rw [matrixAct_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx0 : x 0 = x₀ <;> simp [hx0]

/-- If the operation `m_{n+1}` of `M` vanishes, so does that of the matrix module. -/
theorem matrixAct_eq_zero_of_act_eq_zero {n : ℕ} (h : Mm.act n = 0) : Mm.matrixAct X n = 0 := by
  refine MultilinearMap.ext fun F => LinearMap.ext fun φ => funext fun z => ?_
  simp [Mm.matrixAct_apply, h]

/-- **Operations of the matrix module along height-increasing matrices vanish.** If a height
`h` on `X` strictly increases along every nonzero entry of each of `F₁, …, Fₙ`, and `n` exceeds
every height, then `m_{n+1}(·, F₁, …, Fₙ) = 0`. -/
theorem matrixAct_eq_zero_of_lt (h : X → ℕ) {n : ℕ} (hn : univ.sup h < n)
    {F : Fin n → Matrix X X A} (hF : ∀ l x y, F l x y ≠ 0 → h x < h y) :
    Mm.matrixAct X n F = 0 :=
  ungradedMatrixAct_eq_zero_of_lt X h hn (Mm.act n) hF

/-- **Composing operations of the matrix module.** The `z`-component of
`m_{j+1}(m_{i+1}(φ, F₁, …, Fᵢ), G₁, …, Gⱼ)` is the sum over the paths `w₀ → ⋯ → wᵢ₊ⱼ = z` of
`m_{j+1}(m_{i+1}(φ w₀, F₁ w₀ w₁, …), G₁ wᵢ wᵢ₊₁, …)`. -/
theorem matrixAct_matrixAct_apply {i j n : ℕ} (h : i + j = n) (G : Fin j → Matrix X X A)
    (F : Fin i → Matrix X X A) (φ : X → M) (z : X) :
    Mm.matrixAct X j G (Mm.matrixAct X i F φ) z = ∑ w : Fin (n + 1) → X,
      if w (Fin.last n) = z then
        Mm.act j (fun l => G l (w ⟨i + l, by have := l.isLt; omega⟩)
          (w ⟨i + l + 1, by have := l.isLt; omega⟩))
          (Mm.act i (fun l => F l (w ⟨l, by have := l.isLt; omega⟩)
            (w ⟨l + 1, by have := l.isLt; omega⟩)) (φ (w 0)))
      else 0 :=
  ungradedMatrixAct_ungradedMatrixAct_apply X h (Mm.act j) (Mm.act i) G F φ z

/-- The **matrix module**: the row vectors `X → M` form an ungraded `A∞` right module over the
matrix algebra `Matrix X X A`, with the entrywise differential and the operations
`TauCeti.UngradedAInfinityRightModule.matrixAct`. -/
noncomputable def matrix :
    UngradedAInfinityRightModule (d.mapMatrix : Matrix X X A →ₗ[R] Matrix X X A) (X → M) where
  act := Mm.matrixAct X
  stasheff n F φ := by
    funext z
    rw [Pi.add_apply, Pi.add_apply, Pi.zero_apply, funext (Mm.matrixAct_def X),
      ungradedStasheffComp_ungradedMatrixAct, ungradedStasheffDiff_ungradedMatrixAct,
      ungradedStasheffMul_ungradedMatrixAct, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_eq_zero fun x _ => ?_
    split_ifs
    · exact Mm.stasheff n _ _
    · simp

@[simp]
theorem matrix_act : (Mm.matrix X).act = Mm.matrixAct X :=
  (rfl)

/-- The operation `m₁` of the matrix module acts componentwise. -/
theorem matrixAct_zero_apply (F : Fin 0 → Matrix X X A) (φ : X → M) (z : X) :
    Mm.matrixAct X 0 F φ z = Mm.act 0 (fun l => l.elim0) (φ z) := by
  rw [matrixAct_apply, Fintype.sum_eq_single (fun _ => z) fun x hx => ite_eq_right fun h =>
    hx (funext fun t => by rw [Fin.fin_one_eq_zero t]; exact h), ite_eq_left rfl]
  exact congrArg (fun t => Mm.act 0 t (φ z)) (Subsingleton.elim _ _)

/-- The `z`-component of the operation `m₂(φ, F)` of the matrix module is
`∑ x, m₂(φ x, F x z)`. -/
theorem matrixAct_one_apply (F : Matrix X X A) (φ : X → M) (z : X) :
    Mm.matrixAct X 1 (fun _ => F) φ z = ∑ x, Mm.act 1 (fun _ => F x z) (φ x) := by
  rw [matrixAct_apply, Fintype.sum_finTwoArrow]
  simp only [Fin.last, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.castSucc_zero,
    Fin.succ_zero_eq_one, Fin.fin_one_eq_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The operation `m₂` of the matrix module along a diagonal matrix acts componentwise. -/
theorem matrixAct_one_diagonal_apply (v : X → A) (φ : X → M) (z : X) :
    Mm.matrixAct X 1 (fun _ => Matrix.diagonal v) φ z = Mm.act 1 (fun _ => v z) (φ z) := by
  rw [matrixAct_one_apply, Fintype.sum_eq_single z fun x hx => by
    rw [Matrix.diagonal_apply_ne _ hx, (Mm.act 1).map_coord_zero 0 rfl, LinearMap.zero_apply],
    Matrix.diagonal_apply_eq]

variable {S : Type*} {ι : S → A} {Mm}

/-- **The matrix module of a strictly unital module is strictly unital** for the diagonal
matrices of units. -/
theorem IsStrictlyUnital.matrix (hMm : Mm.IsStrictlyUnital ι) :
    (Mm.matrix X).IsStrictlyUnital fun e : X → S => Matrix.diagonal fun x => ι (e x) := by
  refine (isStrictlyUnital_iff _).2 fun n hn F i e hFi => ?_
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [matrix_act, matrixAct_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs
  · by_cases hx : x i.castSucc = x i.succ
    · rw [hMm.act_eq_zero hn (i := i) (s := e (x i.castSucc)) (by simp [hFi, ← hx]),
        LinearMap.zero_apply]
    · rw [(Mm.act n).map_coord_zero i (by simp [hFi, Matrix.diagonal_apply_ne _ hx]),
        LinearMap.zero_apply]
  · rfl

/-- **Twisting the matrix module preserves the summands of the units.** For a strictly unital
module over a ring of characteristic two, let the unit `ι s` be a cycle and a right unit for the
column `z` of `β`, `β y z * ι s = β y z`. If `m₂(φ z, ι s) = φ z`, then also the `z`-component of
`∂^β φ` is fixed by `m₂(·, ι s)`: the term of length zero commutes with `m₂(·, ι s)` by
`TauCeti.UngradedAInfinityRightModule.act_one_act_zero`, and along every path ending at `z` the
others are fixed by `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_act`. -/
theorem IsStrictlyUnital.act_one_matrix_twistedDifferential_apply [CharP R 2]
    (hMm : Mm.IsStrictlyUnital ι) {s : S} (hs : d (ι s) = 0) {β : Matrix X X A} {z : X}
    (hβ : ∀ y, β y z * ι s = β y z) {φ : X → M} (hφ : Mm.act 1 (fun _ => ι s) (φ z) = φ z) :
    Mm.act 1 (fun _ => ι s) ((Mm.matrix X).twistedDifferential β φ z) =
      (Mm.matrix X).twistedDifferential β φ z := by
  rw [twistedDifferential_def]
  by_cases hfin : (Function.support fun n => (Mm.matrix X).act n fun _ => β).Finite
  · rw [finsum_eq_sum _ hfin, LinearMap.sum_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [matrix_act, matrixAct_apply, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · cases n with
      | zero =>
        rw [Fin.last_zero] at hx
        subst hx
        rw [Mm.act_one_act_zero hs, hφ]
      | succ n =>
        have h := hβ (x (Fin.last n).castSucc)
        rw [← hx, ← Fin.succ_last] at h
        rw [hMm.act_one_act hs, h, Function.update_eq_self]
    · exact map_zero _
  · rw [finsum_of_infinite_support hfin, LinearMap.zero_apply, Pi.zero_apply, map_zero]

end Matrix

/-! ### Block upper-triangular matrices -/

section Block

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **Restricting the matrix module along an embedding.** Let `e : Y → X` be injective, and
suppose that no matrix `Fᵢ` on `X` has a nonzero entry into the range of `e` from outside it. Then
no path ending in the range of `e` leaves it, so the components of `m_{n+1}(φ, F₁, …, Fₙ)` at the
points `e z` are those of the operation of the matrix module of `Y` on `φ ∘ e`, along the matrices
`Pᵢ` that the `Fᵢ` restrict to. -/
theorem matrixAct_apply_of_injective {n : ℕ} {e : Y → X} (he : Function.Injective e)
    (F : Fin n → Matrix X X A) (P : Fin n → Matrix Y Y A)
    (hP : ∀ l a b, F l (e a) (e b) = P l a b)
    (hF : ∀ l a b, a ∉ Set.range e → F l a (e b) = 0) (φ : X → M) (z : Y) :
    Mm.matrixAct X n F φ (e z) = Mm.matrixAct Y n P (φ ∘ e) z :=
  ungradedMatrixAct_apply_of_injective (Mm.act n) he F P hP hF φ z

/-- **Restricting the matrix module along an embedding, on supported row vectors.** Let
`e : Y → X` be injective, and suppose that no matrix `Fᵢ` on `X` has a nonzero entry from the range
of `e` to outside it. Then a path starting in the range of `e` stays there, so on a row vector `φ`
vanishing outside the range of `e`, the components of `m_{n+1}(φ, F₁, …, Fₙ)` at the points `e z`
are those of the operation of the matrix module of `Y` on `φ ∘ e`, along the matrices `Pᵢ` that
the `Fᵢ` restrict to. -/
theorem matrixAct_apply_of_injective_of_forall_notMem_range {n : ℕ} {e : Y → X}
    (he : Function.Injective e) (F : Fin n → Matrix X X A) (P : Fin n → Matrix Y Y A)
    (hP : ∀ l a b, F l (e a) (e b) = P l a b)
    (hF : ∀ l a b, b ∉ Set.range e → F l (e a) b = 0) {φ : X → M}
    (hφ : ∀ a, a ∉ Set.range e → φ a = 0) (z : Y) :
    Mm.matrixAct X n F φ (e z) = Mm.matrixAct Y n P (φ ∘ e) z :=
  ungradedMatrixAct_apply_of_injective_of_forall_notMem_range (Mm.act n) he F P hP hF hφ z

/-- **Restricting the matrix module to the first summand.** If no matrix `Fᵢ` on `X ⊕ Y` has a
nonzero entry from `Y` to `X`, then no path ending in `X` passes through `Y`, so the
`X`-components of `m_{n+1}(φ, F₁, …, Fₙ)` are those of the operation of the matrix module of `X`
on the `X`-components of `φ` and the `X × X` blocks of the `Fᵢ`. -/
theorem matrixAct_apply_inl {n : ℕ} (F : Fin n → Matrix (X ⊕ Y) (X ⊕ Y) A)
    (hF : ∀ l a b, F l (Sum.inr a) (Sum.inl b) = 0) (φ : X ⊕ Y → M) (z : X) :
    Mm.matrixAct (X ⊕ Y) n F φ (Sum.inl z) =
      Mm.matrixAct X n (fun l => (F l).toBlocks₁₁) (φ ∘ Sum.inl) z :=
  ungradedMatrixAct_apply_inl (Mm.act n) F hF φ z

/-- **Restricting the matrix module to the second summand.** If no matrix `Fᵢ` on `X ⊕ Y` has a
nonzero entry from `Y` to `X`, then a path starting in `Y` stays in `Y`, so on row vectors
supported on `Y` the `Y`-components of `m_{n+1}(·, F₁, …, Fₙ)` are those of the operation of the
matrix module of `Y` along the `Y × Y` blocks of the `Fᵢ`. -/
theorem matrixAct_sumElim_zero_apply_inr {n : ℕ} (F : Fin n → Matrix (X ⊕ Y) (X ⊕ Y) A)
    (hF : ∀ l a b, F l (Sum.inr a) (Sum.inl b) = 0) (ψ : Y → M) (z : Y) :
    Mm.matrixAct (X ⊕ Y) n F (Sum.elim 0 ψ) (Sum.inr z) =
      Mm.matrixAct Y n (fun l => (F l).toBlocks₂₂) ψ z :=
  ungradedMatrixAct_sumElim_zero_apply_inr (Mm.act n) F hF ψ z

/-- **Inserting an off-diagonal block.** On row vectors supported on `X`, the `Y`-components of
`m_{n+1}(·, C_G, …, C_G)` for `C_G = fromBlocks δ G 0 δ'` are the sum, over the slots `l`, of
`m_{n+1}(·, C_F, …, C_F, fromBlocks 0 G 0 0, C_F, …, C_F)` with `fromBlocks 0 G 0 0` in slot `l`
(`TauCeti.sum_ungradedMatrixAct_update_fromBlocks_apply_inr`). -/
theorem sum_matrixAct_update_fromBlocks_apply_inr {n : ℕ} (δ : Matrix X X A) (δ' : Matrix Y Y A)
    (F G : Matrix X Y A) (φ : X → M) (z : Y) :
    ∑ l : Fin n, Mm.matrixAct (X ⊕ Y) n
        (Function.update (fun _ => Matrix.fromBlocks δ F 0 δ') l (Matrix.fromBlocks 0 G 0 0))
        (Sum.elim φ 0) (Sum.inr z) =
      Mm.matrixAct (X ⊕ Y) n (fun _ => Matrix.fromBlocks δ G 0 δ') (Sum.elim φ 0) (Sum.inr z) :=
  sum_ungradedMatrixAct_update_fromBlocks_apply_inr (Mm.act n) δ δ' F G φ z

/-- **The matrix module of a product.** Row vectors on `Y × X` are row vectors on `X` with entries
row vectors on `Y`, and matrices on `Y × X` are matrices on `X` with entries matrices on `Y`: a
path in `Y × X` is a path in `X` together with a path in `Y`. So the operations of the matrix
module of `Y × X` are those of the matrix module over `X` of the matrix module of `Y`. -/
theorem matrixAct_prod_apply {n : ℕ} (F : Fin n → Matrix (Y × X) (Y × X) A) (φ : Y × X → M)
    (y : Y) (z : X) :
    Mm.matrixAct (Y × X) n F φ (y, z) =
      (Mm.matrix Y).matrixAct X n (fun l => Matrix.of fun x x' => (F l).submatrix (·, x) (·, x'))
        (fun x y => φ (y, x)) z y := by
  rw [(Mm.matrix Y).matrixAct_apply, Mm.matrixAct_apply (Y × X), Finset.sum_apply,
    ← (Equiv.arrowProdEquivProdArrow _ (fun _ => Y) (fun _ => X)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · rw [matrix_act, matrixAct_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [Equiv.arrowProdEquivProdArrow, hv, Prod.ext_iff]
  · refine Finset.sum_eq_zero fun u _ => ?_
    simp [Equiv.arrowProdEquivProdArrow, hv, Prod.ext_iff]

/-- **Twisted differentials of the matrix module of a product.** The differential of the matrix
module of `Y × X` twisted by a matrix `Γ` on `Y × X` is the differential of the matrix module over
`X` of the matrix module of `Y`, twisted by `Γ` read as a matrix on `X` with entries matrices on
`Y`. The operations of the two modules correspond (`matrixAct_prod_apply`), so their sums do too,
finite or not. -/
theorem twistedDifferential_prod_apply (Γ : Matrix (Y × X) (Y × X) A) (φ : Y × X → M) (y : Y)
    (z : X) :
    (Mm.matrix (Y × X)).twistedDifferential Γ φ (y, z) =
      ((Mm.matrix Y).matrix X).twistedDifferential
        (Matrix.of fun x x' => Γ.submatrix (·, x) (·, x')) (fun x y => φ (y, x)) z y := by
  -- The identification of the row vectors, `φ ↦ fun x y => φ (y, x)`.
  let e := LinearEquiv.curryProdComm R M X Y
  have he (ψ : Y × X → M) : e ψ = fun x y => ψ (y, x) := LinearEquiv.curryProdComm_apply ψ
  have he' (ψ : X → Y → M) : e.symm ψ = fun p => ψ p.2 p.1 :=
    LinearEquiv.curryProdComm_symm_apply ψ
  have hact (n : ℕ) : (((Mm.matrix Y).matrix X).act n fun _ =>
      Matrix.of fun x x' => Γ.submatrix (·, x) (·, x')) =
      LinearEquiv.arrowCongr e e ((Mm.matrix (Y × X)).act n fun _ => Γ) := by
    refine LinearMap.ext fun ψ => funext fun x => funext fun y => ?_
    rw [LinearEquiv.arrowCongr_apply, he, matrix_act, matrix_act]
    simp only [matrixAct_prod_apply, he']
  rw [(Mm.matrix (Y × X)).twistedDifferential_eq_arrowCongr _ e hact,
    LinearEquiv.arrowCongr_apply, ← he, LinearEquiv.symm_apply_apply, he]

/-- **Twisted differentials of iterated matrix modules.** The differential of the matrix module
over `X` of the matrix module of `Y`, twisted by a matrix `Γ` on `X` with entries matrices on `Y`,
is the differential of the matrix module of `Y × X` twisted by `Γ` read as a matrix on `Y × X`.
This is `twistedDifferential_prod_apply` read backwards. -/
theorem twistedDifferential_matrix_matrix_apply (Γ : Matrix X X (Matrix Y Y A)) (φ : X → Y → M)
    (z : X) (y : Y) :
    ((Mm.matrix Y).matrix X).twistedDifferential Γ φ z y =
      (Mm.matrix (Y × X)).twistedDifferential (Matrix.of fun p q => Γ p.2 q.2 p.1 q.1)
        (fun p => φ p.2 p.1) (y, z) := by
  -- Re-currying the uncurried matrix returns `Γ`; the row vector returns `φ` by eta.
  have hΓ : (Matrix.of fun x x' => (Matrix.of fun (p q : Y × X) => Γ p.2 q.2 p.1 q.1).submatrix
      (·, x) (·, x')) = Γ := by
    ext x x' a b
    simp
  rw [twistedDifferential_prod_apply, hΓ]

/-- **Twisted differentials of matrix modules along a bijection of the indices.** Relabelling the
indices of the matrix module by a bijection `e : X ≃ X'` carries the differential twisted by `Γ`
to the differential twisted by the relabelled matrix: a path in `X'` is the image of a path in
`X`. -/
theorem twistedDifferential_reindex_apply {X' : Type*} [Fintype X'] [DecidableEq X'] (e : X ≃ X')
    (Γ : Matrix X X A) (φ : X → M) (z : X) :
    (Mm.matrix X').twistedDifferential (Matrix.reindex e e Γ) (φ ∘ e.symm) (e z) =
      (Mm.matrix X).twistedDifferential Γ φ z := by
  -- The identification of the row vectors, `φ ↦ φ ∘ e.symm`.
  let f : (X → M) ≃ₗ[R] X' → M := LinearEquiv.funCongrLeft R M e.symm
  have hf (ψ : X → M) : f ψ = ψ ∘ e.symm := by
    ext
    simp [f]
  have hf' (ψ : X' → M) : f.symm ψ = ψ ∘ e := by
    ext
    simp [f]
  have hact (n : ℕ) : ((Mm.matrix X').act n fun _ => Matrix.reindex e e Γ) =
      LinearEquiv.arrowCongr f f ((Mm.matrix X).act n fun _ => Γ) := by
    refine LinearMap.ext fun ψ => funext fun z' => ?_
    obtain ⟨z, rfl⟩ := e.surjective z'
    rw [LinearEquiv.arrowCongr_apply, hf, Function.comp_apply, e.symm_apply_apply, matrix_act,
      matrix_act, Mm.matrixAct_apply_of_injective e.injective _ (fun _ => Γ) (fun _ a b => by
        simp) (fun _ a _ ha => absurd (e.surjective a) ha), hf']
  rw [(Mm.matrix X).twistedDifferential_eq_arrowCongr _ f hact, LinearEquiv.arrowCongr_apply,
    ← hf, LinearEquiv.symm_apply_apply, hf, Function.comp_apply, e.symm_apply_apply]

end Block

end UngradedAInfinityRightModule

/-! ### Differential modules as `A∞` modules -/

namespace IsUngradedDGRightModule

variable [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The operations of a differential right module: `m₁ = dM`, `m₂` is the right action and
`m_{n+1} = 0` for `n ≥ 2`. -/
private noncomputable def dgAct (dM : M →ₗ[R] M) :
    (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M →ₗ[R] M)
  | 0 => MultilinearMap.constOfIsEmpty (RingHom.id R) _ dM
  | 1 => MultilinearMap.ofSubsingleton (RingHom.id R) A (M →ₗ[R] M) 0
    ((Algebra.lsmul R R M).toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap)
  | _ + 2 => 0

private theorem dgAct_apply_of_eq_zero (dM : M →ₗ[R] M) {n : ℕ} (hn : n = 0) (a : Fin n → A)
    (m : M) : dgAct (R := R) dM n a m = dM m := by
  subst hn
  rfl

private theorem dgAct_apply_of_eq_one (dM : M →ₗ[R] M) {n : ℕ} (hn : n = 1) (a : Fin n → A)
    (m : M) : dgAct (R := R) dM n a m = op (a ⟨0, by omega⟩) • m := by
  subst hn
  rfl

private theorem dgAct_eq_zero_of_two_le (dM : M →ₗ[R] M) {n : ℕ} (hn : 2 ≤ n) :
    dgAct (R := R) (A := A) dM n = 0 := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rfl

private theorem dgAct_apply_of_two_le (dM : M →ₗ[R] M) {n : ℕ} (hn : 2 ≤ n) (a : Fin n → A)
    (m : M) : dgAct (R := R) dM n a m = 0 := by
  rw [dgAct_eq_zero_of_two_le dM hn]
  rfl

variable {d : A →ₗ[R] A} {dM : M →ₗ[R] M}

/-- **A differential right module is an `A∞` module**, over a ring of characteristic two: its
operations are `m₁ = dM`, the right action `m₂(m, a) = m * a` and `m_{n+1} = 0` for `n ≥ 2`.
The `A∞` relation of length one is the Leibniz rule, that of length two is associativity of the
action, and the others hold trivially. -/
noncomputable def toUngradedAInfinityRightModule [CharP R 2]
    (hM : IsUngradedDGRightModule d dM) : UngradedAInfinityRightModule d M where
  act := dgAct dM
  stasheff n a m := by
    have h2 (x : M) : x + x = 0 := add_self_eq_zero_of_charTwo R x
    match n with
    | 0 =>
      simp [ungradedStasheffComp, ungradedStasheffDiff_apply, dgAct_apply_of_eq_zero, hM.map_map]
    | 1 =>
      simp only [ungradedStasheffComp, ungradedStasheffDiff_apply, Fin.sum_univ_succ,
        Fin.sum_univ_zero, ungradedStasheffMul_succ_apply, dgAct_apply_of_eq_zero,
        dgAct_apply_of_eq_one, Fin.val_zero, Fin.val_succ, Nat.sub_zero, Nat.sub_self, add_zero,
        Fin.zero_eta, Function.update_self, hM.map_smul, Fin.isValue]
      calc _ = (op (a 0) • dM m + op (a 0) • dM m) + (op (d (a 0)) • m + op (d (a 0)) • m) := by
            abel
        _ = 0 := by rw [h2, h2, add_zero]
    | 2 =>
      have hmul : Fin.contractNth 0 (· * ·) a 0 = a 0 * a 1 := by
        rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.castSucc_zero, Fin.succ_zero_eq_one]
      simp only [ungradedStasheffComp, ungradedStasheffDiff_apply, Fin.sum_univ_succ,
        Fin.sum_univ_zero, ungradedStasheffMul_succ_apply, dgAct_apply_of_eq_zero,
        dgAct_apply_of_eq_one, Fin.val_zero, Fin.val_succ, Nat.sub_zero, Fin.isValue,
        dgAct_apply_of_two_le dM (le_refl 2), map_zero, add_zero, zero_add, Fin.zero_eta, hmul,
        Fin.castSucc_zero, Fin.mk_one]
      rw [op_mul, mul_smul, h2]
    | n + 3 =>
      have hcomp : ungradedStasheffComp (dgAct dM) (n + 3) a m = 0 := sum_eq_zero fun k _ => by
        rcases le_or_gt 2 (k : ℕ) with hk | hk
        · rw [dgAct_apply_of_two_le dM hk, map_zero]
        · exact dgAct_apply_of_two_le dM (by omega) _ _
      have hdiff : ungradedStasheffDiff (dgAct dM) d (n + 3) a m = 0 := by
        rw [ungradedStasheffDiff_apply]
        exact sum_eq_zero fun l _ => dgAct_apply_of_two_le dM (by omega) _ _
      have hmul : ungradedStasheffMul (dgAct dM) (n + 3) a m = 0 := by
        rw [ungradedStasheffMul_succ_apply]
        exact sum_eq_zero fun l _ => dgAct_apply_of_two_le dM (by omega) _ _
      rw [hcomp, hdiff, hmul, add_zero, add_zero]

/-- The operation `m₁` of a differential module viewed as an `A∞` module is its differential. -/
@[simp]
theorem toUngradedAInfinityRightModule_act_zero [CharP R 2] (hM : IsUngradedDGRightModule d dM)
    (a : Fin 0 → A) (m : M) : hM.toUngradedAInfinityRightModule.act 0 a m = dM m :=
  (rfl)

/-- The operation `m₂` of a differential module viewed as an `A∞` module is its right action. -/
@[simp]
theorem toUngradedAInfinityRightModule_act_one [CharP R 2] (hM : IsUngradedDGRightModule d dM)
    (a : Fin 1 → A) (m : M) : hM.toUngradedAInfinityRightModule.act 1 a m = op (a 0) • m :=
  (rfl)

/-- The operations `m_{n+1}`, `n ≥ 2`, of a differential module viewed as an `A∞` module vanish. -/
@[simp]
theorem toUngradedAInfinityRightModule_act_add_two [CharP R 2]
    (hM : IsUngradedDGRightModule d dM) (n : ℕ) :
    hM.toUngradedAInfinityRightModule.act (n + 2) = 0 :=
  (rfl)

/-- The operations `m_{k+1}` of a differential module viewed as an `A∞` module vanish from arity
`k = 2` on. -/
theorem toUngradedAInfinityRightModule_act_eq_zero_of_two_le [CharP R 2]
    (hM : IsUngradedDGRightModule d dM) {k : ℕ} (hk : 2 ≤ k) :
    hM.toUngradedAInfinityRightModule.act k = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact hM.toUngradedAInfinityRightModule_act_add_two n

/-- A differential module viewed as an `A∞` module is strictly unital for every family of
elements: its operations `m_{n+1}`, `n ≥ 2`, vanish. -/
theorem isStrictlyUnital_toUngradedAInfinityRightModule [CharP R 2]
    (hM : IsUngradedDGRightModule d dM) {S : Type*} (ι : S → A) :
    hM.toUngradedAInfinityRightModule.IsStrictlyUnital ι := by
  refine (UngradedAInfinityRightModule.isStrictlyUnital_iff _).2 fun n hn a _ _ _ => ?_
  rw [hM.toUngradedAInfinityRightModule_act_eq_zero_of_two_le hn, zero_apply]

end IsUngradedDGRightModule

end TauCeti
