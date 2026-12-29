/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic.Family

/-!
# Symplectic bases extending a prescribed Lagrangian basis

Every basis of a Lagrangian subspace of a finite-dimensional symplectic space extends to a
symplectic basis, with the original vectors at the `Sum.inl` positions. In particular, an
ordered basis adapted to a flag in the Lagrangian retains that flag after the extension.
This allows a triangularizing basis on an invariant Lagrangian to be used as the isotropic
half of symplectic coordinates.

The construction works in every characteristic. First extend the coordinate functionals of
the prescribed basis to the ambient space using Mathlib's `Subspace.dualLift`, then use
`LinearMap.BilinForm.toDual` to find dual partners. Correct the partners by a triangular
combination of the original vectors to make them isotropic. This correction is
`LinearMap.exists_dual_isotropic_family`, for `ε`-hermitian forms over a commutative ring whose
values `B x x` on the partners have the form `d + ε * σ d`. For an alternating form these values
are zero, so no division by two is needed.

The resulting family has Gram matrix `Matrix.J`, so it is a basis by
`LinearMap.BilinForm.linearIndependent_of_apply_eq_J` and dimension counting.

Our convention is Mathlib's `Matrix.J`: the dual vector pairs to `1` with its prescribed
partner, and the prescribed vector pairs to `-1` with its dual.

For a symmetric form over a ring in which `2` is invertible, dual partners of a countable isotropic
family can likewise be chosen isotropic (`LinearMap.BilinForm.IsSymm.exists_dual_isotropic_family`),
since each diagonal value is the sum of its two halves.

## References

* E. Artin, *Geometric Algebra* (1957), Theorem 3.7.
* J. S. Milne, *Algebraic Groups* (2017), §24.6 (symplectic groups and isotropic flags).
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module Submodule

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {ι : Type*} [Countable ι] [DecidableEq ι] {B : BilinForm R V}

/-- Dual partners of a countable isotropic family can be chosen isotropic, over any commutative
ring, changing each partner by an element of the span of the family. Here `B (f i) (e j) = δᵢⱼ`
fixes the signs to agree with `Matrix.J`. -/
theorem IsAlt.exists_dual_isotropic_family (hB : B.IsAlt) (e f : ι → V)
    (he : ∀ i j, B (e i) (e j) = 0)
    (hfe : ∀ i j, B (f i) (e j) = if i = j then 1 else 0) :
    ∃ f' : ι → V,
      (∀ i j, B (f' i) (e j) = if i = j then 1 else 0) ∧
      (∀ i j, B (f' i) (f' j) = 0) ∧
      (∀ i, f' i - f i ∈ span R (Set.range e)) :=
  LinearMap.exists_dual_isotropic_family (σ := .id R) (ε := -1) (fun x y ↦ by simp [hB.neg_eq])
    e f (fun i ↦ ⟨0, by simp [hB.self_eq_zero]⟩) he hfe

/-- Dual partners of a countable isotropic family can be chosen isotropic for a symmetric form,
over any commutative ring in which `2` is invertible: `B (f i) (e j) = δᵢⱼ` and
`B (f i) (f j) = 0`. Each partner changes only by an element of the span of the family. -/
theorem IsSymm.exists_dual_isotropic_family [Invertible (2 : R)] (hB : B.IsSymm) (e f : ι → V)
    (he : ∀ i j, B (e i) (e j) = 0)
    (hfe : ∀ i j, B (f i) (e j) = if i = j then 1 else 0) :
    ∃ f' : ι → V,
      (∀ i j, B (f' i) (e j) = if i = j then 1 else 0) ∧
      (∀ i j, B (f' i) (f' j) = 0) ∧
      (∀ i, f' i - f i ∈ span R (Set.range e)) :=
  LinearMap.exists_dual_isotropic_family (σ := .id R) (ε := 1) (fun x y ↦ by simp [hB.eq x y])
    e f (fun i ↦ ⟨⅟2 * B (f i) (f i), by simp [← add_mul]⟩) he hfe

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {B : BilinForm K V}

/-- A prescribed basis of an isotropic subspace of half the ambient dimension extends to a
symplectic basis. The original basis vectors occupy the `Sum.inl` positions, in their given
order; the result holds in characteristic two as well. -/
theorem IsAlt.exists_basis_toMatrix_eq_J_inl_eq_of_finrank
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {U : Submodule K V} (e : Basis ι K U)
    (hU : U ≤ B.orthogonal U) (hdim : Fintype.card ι + Fintype.card ι = finrank K V) :
    ∃ b : Basis (ι ⊕ ι) K V,
      toMatrix b B = Matrix.J ι K ∧ ∀ i, b (Sum.inl i) = (e i : V) := by
  classical
  let f (i : ι) : V := (B.toDual hnd).symm (Subspace.dualLift U (e.coord i))
  have hfe (i j : ι) : B (f i) (e j) = if i = j then 1 else 0 := by
    by_cases hij : i = j <;> simp [f, hij]
  have he (i j : ι) : B (e i) (e j) = 0 :=
    (mem_orthogonal_iff.mp (hU (e j).property)) (e i) (e i).property
  obtain ⟨f', hf'e, hf'f', -⟩ := hB.exists_dual_isotropic_family (fun i ↦ (e i : V)) f he hfe
  let d : ι ⊕ ι → V := Sum.elim (fun i ↦ (e i : V)) f'
  have hd (i j : ι ⊕ ι) : B (d i) (d j) = Matrix.J ι K i j := by
    rcases i with i | i <;> rcases j with j | j
    · simpa [d, Matrix.J, Matrix.fromBlocks] using he i j
    · simpa [d, Matrix.J, Matrix.fromBlocks, Matrix.one_apply, eq_comm]
        using (hB.neg_eq (f' j) (e i)).symm.trans (congrArg Neg.neg (hf'e j i))
    · simpa [d, Matrix.J, Matrix.fromBlocks, Matrix.one_apply] using hf'e i j
    · simpa [d, Matrix.J, Matrix.fromBlocks] using hf'f' i j
  have hli : LinearIndependent K d := B.linearIndependent_of_apply_eq_J hd
  have hcard : Fintype.card (ι ⊕ ι) = finrank K V := by
    simpa using hdim
  let b := basisOfLinearIndependentOfCardEqFinrank' d hli hcard
  have hb : ⇑b = d := coe_basisOfLinearIndependentOfCardEqFinrank' d hli hcard
  refine ⟨b, Matrix.ext fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [toMatrix_apply, hb, hd]
  · rw [hb]
    rfl

/-- Every prescribed basis of a Lagrangian subspace extends to a symplectic basis, with
the prescribed vectors as its isotropic half. A Lagrangian is expressed by `U = B.orthogonal U`;
no restriction on the characteristic or on the finite basis index type is needed. -/
theorem IsAlt.exists_basis_toMatrix_eq_J_inl_eq
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {U : Submodule K V} (e : Basis ι K U)
    (hU : U = B.orthogonal U) :
    ∃ b : Basis (ι ⊕ ι) K V,
      toMatrix b B = Matrix.J ι K ∧ ∀ i, b (Sum.inl i) = (e i : V) := by
  have hdim := finrank_add_finrank_orthogonal hB.isRefl U
  rw [orthogonal_top_eq_bot hnd, inf_bot_eq, finrank_bot, add_zero, ← hU,
    finrank_eq_card_basis e] at hdim
  exact hB.exists_basis_toMatrix_eq_J_inl_eq_of_finrank hnd e hU.le hdim

end Field

end LinearMap.BilinForm
