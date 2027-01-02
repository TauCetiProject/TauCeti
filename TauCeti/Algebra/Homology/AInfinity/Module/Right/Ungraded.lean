/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.Algebra.CharP.Two
public import TauCeti.Algebra.Homology.DG.Ungraded
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Homology.AInfinity.Module.Right.DGAct
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Multilinear.Comp.Split
import TauCeti.LinearAlgebra.Multilinear.ContractNth
import TauCeti.LinearAlgebra.Multilinear.Family
import TauCeti.LinearAlgebra.Multilinear.Restrict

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

Twisting is developed, together with strict units and submodules. The matrix module of row
vectors over a matrix algebra is in
`TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded.Matrix`.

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
  If `d β` and `β * β` vanish separately then the square is zero in every characteristic for
  the given unsigned relations. This holds even for infinite support, where the `finsum`
  defining the differential is zero by convention.
* **Strict units.** A module is strictly unital for a family `ι` of elements of the algebra
  (`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital`) when its operations `m_{n+1}`,
  `n ≥ 2`, vanish on every tuple containing some `ι s`. If moreover `d (ι s) = 0`, the relation
  with last input `ι s` reduces to
  `m₂(m_{n+1}(m, a₁, …, aₙ), ι s) = m_{n+1}(m, a₁, …, aₙ ι s)`
  (`TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_act`), and that of length one to
  `m₂(m₁ m, ι s) = m₁ (m₂(m, ι s))`. So `m₂(·, ι s)` is a projection when `ι s` is idempotent, and
  twisting by `β` with `β * ι s = β` preserves its fixed points.
* **Submodules.** A submodule preserved by every operation is again an `A∞` right module with the
  restricted operations (`TauCeti.UngradedAInfinityRightModule.restrict`), strictly unital when the
  module is. This is how the box tensor product over the idempotents arises from the box tensor
  product on all row vectors.

## Main definitions

* `TauCeti.UngradedAInfinityRightModule`: an ungraded `A∞` right module.
* `TauCeti.ungradedStasheffCompMultilinear`, `TauCeti.ungradedStasheffDiffMultilinear`,
  `TauCeti.ungradedStasheffMulMultilinear`: the terms of the `A∞` relations as multilinear maps
  in the algebra inputs.
* `TauCeti.UngradedAInfinityRightModule.restrict`: the restriction to a submodule preserved by the
  operations.
* `TauCeti.UngradedAInfinityRightModule.twistedDifferential`: the differential twisted by an
  element of the algebra.
* `TauCeti.IsUngradedDGRightModule.toUngradedAInfinityRightModule`: a differential right module as
  an `A∞` module.
* `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital`: strict unitality for a family of
  elements of the algebra.

## Main results

* `TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential_add_sum_eq_zero`:
  a finite formula for the square, assuming a cutoff only on constant tuples.
* `TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential_eq_sum`: the
  square of the twisted differential inserts the curvature once.
* `TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential`: the twisted
  differential of a Maurer–Cartan element squares to zero.
* `twistedDifferential_twistedDifferential_of_d_eq_zero_of_mul_self_eq_zero` in the same namespace:
  the twist by a square-zero cycle squares to zero without any bound on the operations.
* `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_act`: a unit acting on the output
  of an operation multiplies its last input.
* `TauCeti.UngradedAInfinityRightModule.IsStrictlyUnital.act_one_twistedDifferential`: twisting
  preserves the summands of the units.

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

/-- **Naturality of the differential terms.** If the components with some algebra input of two
families, at module inputs `m'` and `m`, correspond under a linear map `q`, then so do their
differential terms. -/
theorem ungradedStasheffDiff_apply_eq_map_of_apply_eq_map {M' N' : Type*} [AddCommGroup M']
    [Module R M'] [AddCommGroup N'] [Module R N']
    (act' : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M' →ₗ[R] N'))
    (q : N →ₗ[R] N') {m : M} {m' : M'} (h : ∀ k ≠ 0, ∀ a : Fin k → A, act' k a m' = q (act k a m))
    (d : A →ₗ[R] A) (n : ℕ) (a : Fin n → A) :
    ungradedStasheffDiff act' d n a m' = q (ungradedStasheffDiff act d n a m) := by
  rw [ungradedStasheffDiff_apply, ungradedStasheffDiff_apply, map_sum]
  exact Finset.sum_congr rfl fun l _ => h n (by have := l.isLt; omega) _

/-- **Naturality of the product terms.** If the components with some algebra input of two
families, at module inputs `m'` and `m`, correspond under a linear map `q`, then so do their
product terms. -/
theorem ungradedStasheffMul_apply_eq_map_of_apply_eq_map {M' N' : Type*} [AddCommGroup M']
    [Module R M'] [AddCommGroup N'] [Module R N']
    (act' : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) (M' →ₗ[R] N'))
    (q : N →ₗ[R] N') {m : M} {m' : M'} (h : ∀ k ≠ 0, ∀ a : Fin k → A, act' k a m' = q (act k a m))
    (n : ℕ) (a : Fin n → A) :
    ungradedStasheffMul act' n a m' = q (ungradedStasheffMul act n a m) := by
  cases n with
  | zero => rw [ungradedStasheffMul_zero_apply, ungradedStasheffMul_zero_apply, map_zero]
  | succ n =>
    rw [ungradedStasheffMul_succ_apply, ungradedStasheffMul_succ_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ => h n (by have := l.isLt; omega) _

/-- A linear map `q` annihilates the differential and product terms of a family with `n` algebra
inputs at a module input `m` at which it annihilates the components with some algebra input, and at
least `n - 1` of them. -/
theorem map_add_ungradedStasheffDiff_add_ungradedStasheffMul_of_map_apply_eq_zero {N' : Type*}
    [AddCommGroup N'] [Module R N'] (q : N →ₗ[R] N') {m : M} {n : ℕ}
    (h : ∀ k ≠ 0, n ≤ k + 1 → ∀ a : Fin k → A, q (act k a m) = 0) (d : A →ₗ[R] A) (a : Fin n → A)
    (x : N) : q (x + ungradedStasheffDiff act d n a m + ungradedStasheffMul act n a m) = q x := by
  have hD : q (ungradedStasheffDiff act d n a m) = 0 := by
    rw [ungradedStasheffDiff_apply, map_sum]
    exact Finset.sum_eq_zero fun l _ => h n (by have := l.isLt; omega) (by omega) _
  have hM : q (ungradedStasheffMul act n a m) = 0 := by
    cases n with
    | zero => rw [ungradedStasheffMul_zero_apply, map_zero]
    | succ n =>
      rw [ungradedStasheffMul_succ_apply, map_sum]
      exact Finset.sum_eq_zero fun l _ => h n (by have := l.isLt; omega) le_rfl _
  rw [map_add, map_add, hD, hM, add_zero, add_zero]

/-- The differential and product terms of a family with `n` algebra inputs vanish at a module input
`m` at which its components with some algebra input, and at least `n - 1` of them, vanish. -/
theorem add_ungradedStasheffDiff_add_ungradedStasheffMul_of_apply_eq_zero {m : M} {n : ℕ}
    (h : ∀ k ≠ 0, n ≤ k + 1 → ∀ a : Fin k → A, act k a m = 0) (d : A →ₗ[R] A) (a : Fin n → A)
    (x : N) : x + ungradedStasheffDiff act d n a m + ungradedStasheffMul act n a m = x :=
  map_add_ungradedStasheffDiff_add_ungradedStasheffMul_of_map_apply_eq_zero act LinearMap.id h d a x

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

/-- The zero structure: every operation vanishes. Relations with values in it, or on it, have no
composite terms on that side. -/
@[no_expose] noncomputable instance : Zero (UngradedAInfinityRightModule d M) where
  zero :=
    { act := 0
      stasheff := fun n a m => by
        cases n <;> simp [ungradedStasheffComp_def, ungradedStasheffDiff_apply,
          ungradedStasheffMul_succ_apply] }

/-- The operations of the zero structure, as a family, are zero. -/
@[simp]
theorem zero_act : (0 : UngradedAInfinityRightModule d M).act = 0 :=
  (rfl)

/-! ### Submodules preserved by the operations -/

section Restrict

variable (P : Submodule R M) (hP : ∀ n (a : Fin n → A), ∀ m ∈ P, Mm.act n a m ∈ P)

/-- **The restriction of an `A∞` module to a submodule** `P` preserved by every operation: the
operations of `M`, restricted to `P`, satisfy the relations of `M` on the elements of `P`. -/
noncomputable def restrict : UngradedAInfinityRightModule d P where
  act n := (Mm.act n).restrictLinearMap (hP n)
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
  (Mm.act n).coe_restrictLinearMap_apply (hP n) a m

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

/-- In the sum of the relations of length at most `N`, the differential terms of length `n`
and product terms of length `n + 1` combine into insertions of the curvature `d β + β * β`.
Only the differential terms of length `N` remain unpaired. -/
private theorem sum_sum_act_act_const (β : A) (N : ℕ) (m : M) :
    (∑ n ∈ range (N + 1), ∑ k ∈ range (n + 1),
        Mm.act (n - k) (fun _ => β) (Mm.act k (fun _ => β) m)) +
      ((∑ n ∈ range N, ∑ l : Fin n, Mm.act n (Function.update (fun _ => β) l (d β + β * β)) m) +
        ∑ l : Fin N, Mm.act N (Function.update (fun _ => β) l (d β)) m) = 0 := by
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
  rw [hDP, ← h]
  abel

/-- Suppose `m_{n+1}(·, β, …, β)` vanishes for `n ≥ K`. Then the square of the twist, the
curvature insertions at lengths below `2 K` and the insertions of `d β` at length `2 K` sum to
zero in any characteristic. No cutoff on tuples containing a derivative or a product is
required. -/
theorem twistedDifferential_twistedDifferential_add_sum_eq_zero {β : A} {K : ℕ}
    (hc : ∀ n, K ≤ n → (Mm.act n fun _ => β) = 0) (m : M) :
    Mm.twistedDifferential β (Mm.twistedDifferential β m) +
      ((∑ n ∈ range (2 * K), ∑ l : Fin n,
        Mm.act n (Function.update (fun _ => β) l (d β + β * β)) m) +
        ∑ l : Fin (2 * K), Mm.act (2 * K) (Function.update (fun _ => β) l (d β)) m) = 0 := by
  let f (i j : ℕ) := Mm.act j (fun _ => β) (Mm.act i (fun _ => β) m)
  have hfi (i j : ℕ) (hi : K ≤ i) : f i j = 0 := by simp [f, hc i hi]
  have hfj (i j : ℕ) (hj : K ≤ j) : f i j = 0 := by simp [f, hc j hj]
  have h := Mm.sum_sum_act_act_const β (2 * K) m
  rw [sum_range_triangle_two_mul_add_one K f hfi hfj] at h
  simpa only [Mm.twistedDifferential_eq_sum hc, LinearMap.sum_apply, map_sum, f] using h

/-- If `d β = 0` and `β * β = 0`, then `∂^β ∘ ∂^β = 0` in any characteristic, with no arity
bound. If infinitely many of the maps `m_{n+1}(·, β, …, β)` are nonzero, `twistedDifferential`
is zero by the convention for `finsum`. -/
theorem twistedDifferential_twistedDifferential_of_d_eq_zero_of_mul_self_eq_zero {β : A}
    (hd : d β = 0) (hβ : β * β = 0) (m : M) :
    Mm.twistedDifferential β (Mm.twistedDifferential β m) = 0 := by
  by_cases hfin : (Function.support fun n => Mm.act n fun _ => β).Finite
  · obtain ⟨K, hK⟩ := hfin.bddAbove
    have hc (n : ℕ) (hn : K + 1 ≤ n) : (Mm.act n fun _ => β) = 0 := by
      by_contra h
      exact (Nat.not_le_of_lt hn) (hK (Function.mem_support.mpr h))
    simpa [hd, hβ] using Mm.twistedDifferential_twistedDifferential_add_sum_eq_zero hc m
  · rw [twistedDifferential_def, finsum_of_infinite_support hfin, LinearMap.zero_apply]

/-- **The square of the twisted differential is the insertion of the curvature.** Over a ring of
characteristic two, suppose that for `n ≥ K` the operation `m_{n+1}` vanishes on `n` copies of `β`,
also after replacing one of them by `d β` or by the curvature `d β + β * β`. Then `∂^β ∘ ∂^β` is the
sum, over `n < K` and the `n` slots, of `m_{n+1}(·, β, …, β, d β + β * β, β, …, β)`, the curvature
inserted once. In particular `∂^β` squares to zero when `β` is a Maurer–Cartan element
(`TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential`). -/
theorem twistedDifferential_twistedDifferential_eq_sum [CharP R 2] {β : A} {K : ℕ}
    (hβ : ∀ n, K ≤ n → (Mm.act n fun _ => β) = 0)
    (hd : ∀ n, K ≤ n → ∀ l : Fin n, Mm.act n (Function.update (fun _ => β) l (d β)) = 0)
    (hc : ∀ n, K ≤ n → ∀ l : Fin n, Mm.act n (Function.update (fun _ => β) l (d β + β * β)) = 0)
    (m : M) :
    Mm.twistedDifferential β (Mm.twistedDifferential β m) =
      ∑ n ∈ range K, ∑ l : Fin n, Mm.act n (Function.update (fun _ => β) l (d β + β * β)) m := by
  have hlast : ∑ l : Fin (2 * K),
      Mm.act (2 * K) (Function.update (fun _ => β) l (d β)) m = 0 :=
    sum_eq_zero fun l _ => by rw [hd _ (by omega), LinearMap.zero_apply]
  have h := Mm.twistedDifferential_twistedDifferential_add_sum_eq_zero hβ m
  rw [hlast, add_zero] at h
  refine ((add_eq_zero_iff_eq_of_charTwo R).mp h).trans ?_
  refine (sum_subset (range_subset_range.mpr (by omega)) fun n _ hn => ?_).symm
  exact sum_eq_zero fun l _ => by rw [hc n (by simpa using hn), LinearMap.zero_apply]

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
  have hupd {c : A} (hc : c ∈ insert 0 U) (n : ℕ) (hn : K ≤ n) (l : Fin n) :
      Mm.act n (Function.update (fun _ => β) l c) = 0 :=
    hU' n hn _ ((Function.forall_update_iff _ fun _ a => a ∈ insert 0 U).2
      ⟨hc, fun _ _ => Set.mem_insert_of_mem _ hβU⟩)
  rw [Mm.twistedDifferential_twistedDifferential_eq_sum (fun n hn => hU n hn _ fun _ => hβU)
    (hupd (hdβ ▸ Set.mem_insert_of_mem _ hββU)) (hupd (hβ ▸ Set.mem_insert _ _)) m, hβ]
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

end UngradedAInfinityRightModule

/-! ### Differential modules as `A∞` modules -/

variable [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]

namespace IsUngradedDGRightModule

open AInfinity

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
      rw [add_ungradedStasheffDiff_add_ungradedStasheffMul_of_apply_eq_zero (dgAct dM)
        fun k _ hk _ => dgAct_apply_of_two_le dM (by omega) _ _, hcomp]

/-- The operation `m₁` of a differential module viewed as an `A∞` module is its differential. -/
@[simp]
theorem toUngradedAInfinityRightModule_act_zero [CharP R 2] (hM : IsUngradedDGRightModule d dM)
    (a : Fin 0 → A) (m : M) : hM.toUngradedAInfinityRightModule.act 0 a m = dM m :=
  dgAct_apply_of_eq_zero dM rfl a m

/-- The operation `m₂` of a differential module viewed as an `A∞` module is its right action. -/
@[simp]
theorem toUngradedAInfinityRightModule_act_one [CharP R 2] (hM : IsUngradedDGRightModule d dM)
    (a : Fin 1 → A) (m : M) : hM.toUngradedAInfinityRightModule.act 1 a m = op (a 0) • m :=
  dgAct_apply_of_eq_one dM rfl a m

/-- The operations `m_{n+1}`, `n ≥ 2`, of a differential module viewed as an `A∞` module vanish. -/
@[simp]
theorem toUngradedAInfinityRightModule_act_add_two [CharP R 2]
    (hM : IsUngradedDGRightModule d dM) (n : ℕ) :
    hM.toUngradedAInfinityRightModule.act (n + 2) = 0 :=
  dgAct_eq_zero_of_two_le dM (by omega)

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
