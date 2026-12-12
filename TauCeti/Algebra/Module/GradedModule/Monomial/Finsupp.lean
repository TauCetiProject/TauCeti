/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.LinearAlgebra.Graded.LinearMap

/-!
# Monomial gradings of free polynomial modules

For an index type `σ` and a degree `deg x k` of each chain `U ^ k x`, the free `R[U]`-module
`σ →₀ R[U]` carries the internal grading over `R` in which `U ^ k x` has degree `deg x k`
(`TauCeti.monomialGrading`): it is the grading of its `R`-basis of the chains `U ^ k x` by these
degrees. Gradings of Floer-type chain complexes over `𝔽₂[U]` are of this form, for example the
Maslov grading of `CF⁻`, the Alexander grading of the minus knot Floer complex, and the relative
and absolute gradings of lattice chains.

## Main definitions

* `TauCeti.monomialGradedPiece`: the span of the chains `U ^ k x` of a given degree.
* `TauCeti.monomialGrading`: the internal grading with these pieces.

## Main results

* `TauCeti.mem_monomialGradedPiece_iff`: a chain has degree `a` exactly when each of its terms
  `U ^ k x` has degree `a`.
* `TauCeti.finite_monomialGradedPiece`: a degree with finitely many chains `U ^ k x` has a finitely
  generated piece.
* `TauCeti.X_smul_mem_monomialGradedPiece`: `U` has degree `-d` when it lowers the degree of every
  chain `U ^ k x` by `d`.
* `TauCeti.isHomogeneous_monomialGradedPiece`: a map given by polynomial coefficients on the chains
  `U ^ k x` is homogeneous.
* `TauCeti.map_mem_of_forall_single_monomial_mem`: an additive map sends a homogeneous chain into a
  family of submodules once it does so on each chain `a U ^ k x`.
* `TauCeti.coeff_decompose_monomialGrading`: the degree-`a` component of a chain keeps its terms
  `U ^ k x` of degree `a`.
-/

public section

open Polynomial

namespace TauCeti

variable (R : Type*) [CommSemiring R] {σ ι : Type*} (deg : σ → ℕ → ι)

/-- The degree-`a` piece of the free `R[U]`-module on `σ` for a degree `deg x k` of each chain
`U ^ k x`: the `R`-span of the chains `U ^ k x` with `deg x k = a`. -/
noncomputable def monomialGradedPiece (a : ι) : Submodule R (σ →₀ R[X]) :=
  Submodule.span R
    (Finsupp.basis (fun _ : σ => basisMonomials R) '' {i | deg i.1 i.2 = a})

/-- The grading of the free `R[U]`-module on `σ` in which `U ^ k x` has degree `deg x k`: the
grading of its `R`-basis of the chains `U ^ k x` by these degrees. -/
noncomputable def monomialGrading [DecidableEq ι] : InternalGrading R (σ →₀ R[X]) ι where
  piece := monomialGradedPiece R deg
  isInternal := (Finsupp.basis fun _ : σ => basisMonomials R)
    |>.isInternal_span_image_fiber fun i => deg i.1 i.2

variable {R deg}

/-- The pieces of the monomial grading are spanned by the chains `U ^ k x` of each degree. -/
theorem monomialGradedPiece_eq_span :
    monomialGradedPiece R deg = fun a => Submodule.span R
      (Finsupp.basis (fun _ : σ => basisMonomials R) '' {i | deg i.1 i.2 = a}) :=
  (rfl)

@[simp]
theorem monomialGrading_piece [DecidableEq ι] :
    (monomialGrading R deg).piece = monomialGradedPiece R deg :=
  (rfl)

/-- A chain has degree `a` exactly when each of its terms `U ^ k x` has `deg x k = a`. -/
@[simp]
theorem mem_monomialGradedPiece_iff {a : ι} {c : σ →₀ R[X]} :
    c ∈ monomialGradedPiece R deg a ↔ ∀ x (k : ℕ), (c x).coeff k ≠ 0 → deg x k = a := by
  rw [monomialGradedPiece, Module.Basis.mem_span_image]
  simp [Set.subset_def, basisMonomials, Sigma.forall]

/-- **A degree with finitely many monomials has a finite piece.** If only finitely many chains
`U ^ k x` have degree `a`, the degree-`a` piece is a finitely generated `R`-module. -/
theorem finite_monomialGradedPiece {a : ι} (hfin : {xk : σ × ℕ | deg xk.1 xk.2 = a}.Finite) :
    Module.Finite R (monomialGradedPiece R deg a) :=
  Module.Finite.span_of_finite R
    ((hfin.preimage (Equiv.sigmaEquivProd σ ℕ).injective.injOn).image _)

/-- The chain `r U ^ k x` has degree `deg x k`. -/
theorem single_monomial_mem_monomialGradedPiece (x : σ) (k : ℕ) (r : R) :
    Finsupp.single x (monomial k r) ∈ monomialGradedPiece R deg (deg x k) := by
  classical
  rw [mem_monomialGradedPiece_iff]
  intro y j hj
  by_cases hy : y = x
  · subst hy
    simp only [Finsupp.single_eq_same, coeff_monomial_apply] at hj
    split_ifs at hj with hkj
    · rw [hkj]
    · exact (hj rfl).elim
  · simp [Finsupp.single_eq_of_ne hy] at hj

/-- The chain `U ^ k x` has degree `deg x k`. -/
theorem single_X_pow_mem_monomialGradedPiece (x : σ) (k : ℕ) :
    Finsupp.single x (X ^ k : R[X]) ∈ monomialGradedPiece R deg (deg x k) := by
  rw [X_pow_eq_monomial]
  exact single_monomial_mem_monomialGradedPiece x k 1

/-- **`U` has degree `-d`** when multiplying a monomial chain by `U` lowers its degree by `d`. -/
theorem X_smul_mem_monomialGradedPiece [AddGroup ι] {d : ι}
    (hdeg : ∀ x k, deg x (k + 1) = deg x k - d) {a : ι} {c : σ →₀ R[X]}
    (hc : c ∈ monomialGradedPiece R deg a) :
    (X : R[X]) • c ∈ monomialGradedPiece R deg (a - d) := by
  rw [mem_monomialGradedPiece_iff] at hc ⊢
  intro x k hk
  rw [Finsupp.smul_apply, smul_eq_mul, ← pow_one X, coeff_X_pow_mul'] at hk
  split_ifs at hk with h1
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [Nat.add_sub_cancel] at hk
    rw [hdeg, hc x j hk]
  · exact absurd rfl hk

/-- **A map given by coefficients `coef x y` is homogeneous of degree `d`** when every term `U ^ j`
of `coef x y` sends `U ^ k x` to `U ^ (k + j) y` of degree `deg x k + d`. -/
theorem isHomogeneous_monomialGradedPiece [Add ι] {d : ι}
    {f : (σ →₀ R[X]) →ₗ[R[X]] σ →₀ R[X]} (coef : σ → σ → R[X])
    (hf : ∀ x y a, f (Finsupp.single x a) y = a * coef x y)
    (hcoef : ∀ x y k j, (coef x y).coeff j ≠ 0 → deg y (k + j) = deg x k + d) :
    LinearMap.IsHomogeneous f (monomialGradedPiece R deg) (monomialGradedPiece R deg) d := by
  -- Check the degree on the basis `U ^ k x`, which spans the pieces.
  nth_rw 1 [monomialGradedPiece_eq_span]
  refine LinearMap.isHomogeneous_span_iff.2 ?_
  rintro a _ ⟨⟨x, k⟩, hi, rfl⟩
  rw [mem_monomialGradedPiece_iff]
  intro y j hj
  simp only [Finsupp.coe_basis, coe_basisMonomials, ← X_pow_eq_monomial, hf,
    coeff_X_pow_mul'] at hj
  split_ifs at hj with hkj
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkj
    rw [Nat.add_sub_cancel_left] at hj
    simp only [Set.mem_ofPred_eq] at hi
    rw [hcoef x y k i hj, hi]
  · exact absurd rfl hj

/-- An additive map out of the chains `σ →₀ R[U]` sends a chain into `S a` when every term
`U ^ k x` of the chain has degree `deg x k = a`, provided it sends each chain `r U ^ k x` into
`S (deg x k)`. -/
theorem map_mem_of_forall_single_monomial_mem {M : Type*} [AddCommMonoid M] [Module R M]
    (f : (σ →₀ R[X]) →+ M) (S : ι → Submodule R M)
    (hf : ∀ x k r, f (Finsupp.single x (monomial k r)) ∈ S (deg x k))
    {a : ι} {c : σ →₀ R[X]} (hc : ∀ x k, (c x).coeff k ≠ 0 → deg x k = a) :
    f c ∈ S a := by
  classical
  nth_rw 1 [← c.sum_single]
  rw [Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun x _ => ?_
  nth_rw 1 [← sum_monomial_eq (c x)]
  rw [Polynomial.sum, Finsupp.single_finsetSum, map_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [← hc x k (mem_support_iff.mp hk)]
  exact hf x k _

/-- **The homogeneous components of a chain.** The degree-`a` component of a chain `c` for the
monomial grading keeps the terms `U ^ k x` of `c` with `deg x k = a` and drops the others. -/
theorem coeff_decompose_monomialGrading [DecidableEq ι] (c : σ →₀ R[X]) (a : ι) (x : σ) (k : ℕ) :
    ((DirectSum.decompose (monomialGrading R deg).piece c a : σ →₀ R[X]) x).coeff k =
      if deg x k = a then (c x).coeff k else 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, Finsupp.add_apply,
      coeff_add, hc, hd]
    split_ifs <;> simp
  | single y p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Finsupp.single_add, DirectSum.decompose_add, DirectSum.add_apply,
        Submodule.coe_add, Finsupp.add_apply, coeff_add, hp, hq]
      split_ifs <;> simp
    | monomial j r =>
      have hm : Finsupp.single y (monomial j r) ∈ (monomialGrading R deg).piece (deg y j) :=
        single_monomial_mem_monomialGradedPiece y j r
      by_cases ha : deg y j = a
      · rw [DirectSum.decompose_of_mem_same _ (ha ▸ hm)]
        by_cases hy : y = x <;> by_cases hk : j = k <;> simp_all [coeff_monomial]
      · rw [DirectSum.decompose_of_mem_ne _ hm ha]
        by_cases hy : y = x <;> by_cases hk : j = k <;> simp_all [coeff_monomial]

end TauCeti
