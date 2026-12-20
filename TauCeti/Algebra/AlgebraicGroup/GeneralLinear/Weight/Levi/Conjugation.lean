/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Levi.Schur
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Subst
import TauCeti.Data.Matrix.Mul

/-!
# The block Schur map and conjugation by a Levi subgroup

A linear form `l` on the polynomials in the entries of the generic `n × n` matrix gives, in each
degree `d`, the matrix `blockSchurMap τ d l` on the `d`-th tensor power: `l` applied to the
entries of the Kronecker power of the generic block matrix of the labelling `τ`. This file
computes this matrix for a form defined on all polynomials.

* `TauCeti.GeneralLinear.blockSchurMap_comp_subtype_apply`: the entry `(a, b)` is `l` at the
  monomial `∏ k, X (a k, b k)` when `τ (a k) = τ (b k)` for all `k`, and zero otherwise.
* `TauCeti.GeneralLinear.blockSchurMap_comp_subtype_mulVec_single_eq_zero`: for weights `ρ` of the
  indices, the column of a basis tensor `b` only involves the values of `l` at the monomials whose
  column weight is the weight of `b`.
* `TauCeti.GeneralLinear.trace_blockSchurMap_comp_subtype`: the trace is `l` at the `d`-th power
  of the trace `∑ i, X (i, i)` of the generic matrix.
* `TauCeti.GeneralLinear.blockSchurMap_comp_mvPolynomialMatrixRep`: precomposing `l` with the
  conjugation `X ↦ g⁻¹ * X * g` by a Levi element `g`, the action of `(g, g)` in
  `TauCeti.mvPolynomialMatrixRep`, conjugates the matrix by the Kronecker power of `g`.

These are the trace and the transformation rule of the Schur-algebra operators `ψ♯` from which
the invariant average of `New.Average.exists_isAverage` is built, there for the transposed
generic block matrix (`New.Average.trace_dualOperator_monomial` and
`New.Average.dualOperator_conjSubst` in
`grh/src/New/UpperBound/ElementaryDivisors/InvariantAverage.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh),
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix MvPolynomial Matrix.GeneralLinearGroup

namespace TauCeti.GeneralLinear

noncomputable section

variable {n α R : Type*} [DecidableEq α] (τ : n → α) {d : ℕ}

section CommSemiring

variable [CommSemiring R]

/-- The generic block matrix of `τ` with entries in the polynomials in all matrix entries. -/
private def ambientGeneric : Matrix n n (MvPolynomial (n × n) R) :=
  (weightLeviPolynomialGenericMatrix R τ).map (rename Subtype.val)

private theorem ambientGeneric_apply (i j : n) :
    ambientGeneric (R := R) τ i j = if τ i = τ j then X (i, j) else 0 := by
  by_cases h : τ i = τ j <;> simp [ambientGeneric, h]

/-- The block Schur map of a form on all polynomials applies the form to the entries of the
Kronecker power of the generic block matrix. -/
private theorem blockSchurMap_comp_subtype (l : Module.Dual R (MvPolynomial (n × n) R)) :
    blockSchurMap τ d (l ∘ₗ (homogeneousSubmodule (n × n) R d).subtype) =
      ((ambientGeneric τ).kroneckerPower (Fin d)).map l := by
  ext a b
  simp [ambientGeneric, kroneckerPower_apply, map_prod]

/-- The entry `(a, b)` of the block Schur map of a form `l` on all polynomials is `l` at the
monomial `∏ k, X (a k, b k)` if each pair `(a k, b k)` lies in a block of `τ`, and zero
otherwise. -/
theorem blockSchurMap_comp_subtype_apply (l : Module.Dual R (MvPolynomial (n × n) R))
    (a b : Fin d → n) :
    blockSchurMap τ d (l ∘ₗ (homogeneousSubmodule (n × n) R d).subtype) a b =
      if ∀ k, τ (a k) = τ (b k) then l (monomial (∑ k, Finsupp.single (a k, b k) 1) 1)
      else 0 := by
  rw [blockSchurMap_comp_subtype, Matrix.map_apply, kroneckerPower_apply]
  simp only [ambientGeneric_apply]
  split_ifs with h
  · -- Each factor is a variable, which is by definition the monomial of a single exponent.
    rw [Finset.prod_congr rfl fun k _ ↦ ite_eq_left (h k), monomial_sum_one]
    simp only [X]
  · push Not at h
    obtain ⟨k, hk⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk), map_zero]

/-- Weigh the indices by `ρ`. The column of the basis tensor `b` of the block Schur map of a form
`l` on all polynomials only involves the values of `l` at the monomials whose column weight
`∑ γ (i, j) • ρ j` is the weight `∑ k, ρ (b k)` of `b`: it vanishes if `l` vanishes there. -/
theorem blockSchurMap_comp_subtype_mulVec_single_eq_zero [Fintype n] [DecidableEq n]
    {M : Type*} [AddCommMonoid M] (ρ : n → M) (l : Module.Dual R (MvPolynomial (n × n) R))
    {b : Fin d → n}
    (hl : ∀ γ : n × n →₀ ℕ, Finsupp.weight (fun ij : n × n ↦ ρ ij.2) γ = ∑ k, ρ (b k) →
      l (monomial γ 1) = 0) :
    blockSchurMap τ d (l ∘ₗ (homogeneousSubmodule (n × n) R d).subtype) *ᵥ Pi.single b 1 = 0 := by
  ext a
  rw [mulVec_single_one, col_apply, blockSchurMap_comp_subtype_apply, Pi.zero_apply]
  split_ifs
  · exact hl _ (by simp [map_sum, Finsupp.weight_single])
  · rfl

/-- The trace of the block Schur map of a form `l` on all polynomials is `l` at the `d`-th power of
the trace `∑ i, X (i, i)` of the generic matrix. -/
theorem trace_blockSchurMap_comp_subtype [Fintype n]
    (l : Module.Dual R (MvPolynomial (n × n) R)) :
    (blockSchurMap τ d (l ∘ₗ (homogeneousSubmodule (n × n) R d).subtype)).trace =
      l ((∑ i, X (i, i)) ^ d) := by
  have htrace : (ambientGeneric (R := R) τ).trace = ∑ i, X (i, i) := by
    simp [Matrix.trace, ambientGeneric_apply]
  rw [blockSchurMap_comp_subtype, ← AddMonoidHom.map_trace (f := l),
    kroneckerPower_eq_kroneckerPi, trace_kroneckerPi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, htrace]

end CommSemiring

section CommRing

variable [Fintype n] [DecidableEq n] [CommRing R]

/-- Conjugating the generic block matrix by a Levi element `g` is conjugation by the constant
matrix `g`: the entries outside the blocks stay zero. -/
private theorem ambientGeneric_map_mvPolynomialSubst {g : GL n R} (hg : g ∈ leviSubgroup τ R) :
    (ambientGeneric τ).map (mvPolynomialSubst (↑g⁻¹ : Matrix n n R) (g : Matrix n n R)) =
      (↑g⁻¹ : Matrix n n R).map C * ambientGeneric τ * (g : Matrix n n R).map C := by
  refine Matrix.ext fun i j ↦ ?_
  have key (s t : n) :
      (if τ i = τ j then (↑g⁻¹ : Matrix n n R) i s * (g : Matrix n n R) t j else 0) =
        if τ s = τ t then (↑g⁻¹ : Matrix n n R) i s * (g : Matrix n n R) t j else 0 := by
    have h₁ : τ i ≠ τ s → (↑g⁻¹ : Matrix n n R) i s = 0 :=
      (mem_leviSubgroup τ).1 (inv_mem hg) i s
    have h₂ : τ t ≠ τ j → (g : Matrix n n R) t j = 0 := (mem_leviSubgroup τ).1 hg t j
    by_cases his : τ i = τ s
    · by_cases htj : τ t = τ j
      · have hiff : τ i = τ j ↔ τ s = τ t := by rw [his, ← htj]
        exact if_congr hiff rfl rfl
      · rw [h₂ htj, mul_zero, ite_self, ite_self]
    · rw [h₁ his, zero_mul, ite_self, ite_self]
  calc (ambientGeneric τ).map (mvPolynomialSubst (↑g⁻¹ : Matrix n n R) (g : Matrix n n R)) i j
      = ∑ s, ∑ t, C (if τ i = τ j then (↑g⁻¹ : Matrix n n R) i s * (g : Matrix n n R) t j
          else 0) * X (s, t) := by
        by_cases hij : τ i = τ j
        · simp only [Matrix.map_apply, ambientGeneric_apply, hij, ite_true, mvPolynomialSubst_X,
            Matrix.mul_apply, mvPolynomialX_apply, Finset.sum_mul, map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          ring
        · simp [ambientGeneric_apply, hij]
    _ = ∑ s, ∑ t, C (if τ s = τ t then (↑g⁻¹ : Matrix n n R) i s * (g : Matrix n n R) t j
          else 0) * X (s, t) := by
        simp only [key]
    _ = _ := by
        simp only [Matrix.mul_apply, Matrix.map_apply, ambientGeneric_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        split_ifs <;> simp only [map_mul, map_zero, zero_mul, mul_zero]
        ring

/-- Precomposing a form with the conjugation `X ↦ g⁻¹ * X * g` by a Levi element `g`, the action
of `(g, g)` in `TauCeti.mvPolynomialMatrixRep`, conjugates its image under the block Schur map by
the Kronecker power of `g`. -/
theorem blockSchurMap_comp_mvPolynomialMatrixRep {g : GL n R} (hg : g ∈ leviSubgroup τ R)
    (l : Module.Dual R (MvPolynomial (n × n) R)) :
    blockSchurMap τ d (l ∘ₗ mvPolynomialMatrixRep R n (g, g) ∘ₗ
        (homogeneousSubmodule (n × n) R d).subtype) =
      (↑g⁻¹ : Matrix n n R).kroneckerPower (Fin d) *
        blockSchurMap τ d (l ∘ₗ (homogeneousSubmodule (n × n) R d).subtype) *
          (g : Matrix n n R).kroneckerPower (Fin d) := by
  rw [← LinearMap.comp_assoc, blockSchurMap_comp_subtype, blockSchurMap_comp_subtype]
  -- Conjugation commutes with the Kronecker power, and `l` commutes with constant sandwiches.
  calc ((ambientGeneric τ).kroneckerPower (Fin d)).map (l ∘ₗ mvPolynomialMatrixRep R n (g, g))
      = (((ambientGeneric τ).map
          (mvPolynomialSubst (↑g⁻¹ : Matrix n n R) (g : Matrix n n R))).kroneckerPower
            (Fin d)).map l := by
        rw [← map_kroneckerPower, Matrix.map_map]
        congr 1
        funext ψ
        simp only [LinearMap.coe_comp, Function.comp_apply, mvPolynomialMatrixRep_apply]
    _ = (((↑g⁻¹ : Matrix n n R).kroneckerPower (Fin d)).map (algebraMap R _) *
          (ambientGeneric τ).kroneckerPower (Fin d) *
            ((g : Matrix n n R).kroneckerPower (Fin d)).map (algebraMap R _)).map l := by
        rw [ambientGeneric_map_mvPolynomialSubst τ hg, kroneckerPower_mul, kroneckerPower_mul,
          map_kroneckerPower, map_kroneckerPower, MvPolynomial.algebraMap_eq]
    _ = _ := by
        rw [map_map_algebraMap_mul_mul_map_algebraMap]
        simp only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id]

end CommRing

end

end TauCeti.GeneralLinear
