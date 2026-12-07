/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Degree bounds for multivariate polynomials

A variable `Xᵢ` has total degree at most `1` over every commutative semiring. Mathlib's
`MvPolynomial.totalDegree_X` computes it exactly but needs a nontrivial semiring.

A ring homomorphism `f : R →+* S` applied to the coefficients of a multivariate polynomial `P`
can only remove monomials, so it does not raise any partial degree. This is the partial-degree
form of Mathlib's `MvPolynomial.degrees_map_le`.

Renaming the variables along an injective map preserves the total degree; Mathlib proves this
only for an equivalence (`MvPolynomial.totalDegree_renameEquiv`).

Every element in the `R`-linear span of a family `x : σ → S` in an `R`-algebra `S` is the value at
`x` of a polynomial over `R` of total degree at most `1`, obtained by replacing each generator `xᵢ`
with `Xᵢ`.

Substituting polynomials of total degree at most `D` for the variables occurring in a polynomial
`p`, possibly mapping its coefficients along a ring homomorphism, multiplies the total degree by at
most `D`. This bounds the degrees of polynomial expressions after a change of generators of a
finitely generated algebra.

## Main results

* `TauCeti.totalDegree_X_le`: `(X i).totalDegree ≤ 1`, over any commutative semiring.
* `MvPolynomial.degreeOf_map_le`: `degreeOf i (P.map f) ≤ degreeOf i P`.
* `MvPolynomial.totalDegree_rename_of_injective`: renaming the variables along an injective map
  preserves the total degree.
* `MvPolynomial.exists_totalDegree_le_one_aeval_eq_of_mem_span`: every
  `t ∈ Submodule.span R (Set.range x)` is `aeval x P` for some `P` with `P.totalDegree ≤ 1`.
* `MvPolynomial.totalDegree_eval₂_C_comp_le`: if every `f i` with `i ∈ p.vars` has total degree
  at most `D`, then `p.eval₂ (C.comp φ) f` has total degree at most `p.totalDegree * D`.
* `MvPolynomial.totalDegree_aeval_le`: the same bound for `aeval f p`.
* `MvPolynomial.totalDegree_det_le`: a determinant of polynomials of total degree at most `d` has
  total degree at most `d` times the size of the matrix.
-/

public section

namespace TauCeti

open MvPolynomial

/-- A variable has total degree at most `1`. Unlike Mathlib's `MvPolynomial.totalDegree_X`, this
needs no nontriviality assumption on `R`. -/
@[simp]
theorem totalDegree_X_le {σ R : Type*} [CommSemiring R] (i : σ) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [X]
  exact (totalDegree_monomial_le _ _).trans_eq (by simp)

end TauCeti

namespace MvPolynomial

/-- Mapping the coefficients of `P` does not raise its degree in `Xᵢ`. -/
theorem degreeOf_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial σ R) (i : σ) : (P.map f).degreeOf i ≤ P.degreeOf i :=
  degreeOf_le_iff.2 fun _ hs ↦ monomial_le_degreeOf i (support_map_subset f P hs)

/-- Renaming the variables along an injective map preserves the total degree. Mathlib's
`MvPolynomial.totalDegree_rename_le` gives one inequality for every map, and
`MvPolynomial.totalDegree_renameEquiv` the equality for an equivalence. -/
theorem totalDegree_rename_of_injective {σ τ R : Type*} [CommSemiring R] {f : σ → τ}
    (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (rename f p).totalDegree = p.totalDegree := by
  classical
  simp only [totalDegree, support_rename_of_injective hf, Finset.sup_image]
  exact Finset.sup_congr rfl fun d _ ↦ show (d.mapDomain f).sum (fun _ e ↦ e) = d.sum fun _ e ↦ e
    from Finsupp.sum_mapDomain_index (fun _ ↦ rfl) fun _ _ _ ↦ rfl

/-- Every element in the `R`-linear span of a family `x : σ → S` is the value at `x` of a
multivariate polynomial over `R` of total degree at most `1`. -/
theorem exists_totalDegree_le_one_aeval_eq_of_mem_span {σ R S : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra R S] {x : σ → S} {t : S}
    (ht : t ∈ Submodule.span R (Set.range x)) :
    ∃ P : MvPolynomial σ R, P.totalDegree ≤ 1 ∧ aeval x P = t := by
  induction ht using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨X i, TauCeti.totalDegree_X_le i, aeval_X x i⟩
  | zero => exact ⟨0, by simp, map_zero _⟩
  | add _ _ _ _ hp hq =>
    obtain ⟨P, hPd, rfl⟩ := hp
    obtain ⟨Q, hQd, rfl⟩ := hq
    exact ⟨P + Q, (totalDegree_add P Q).trans (max_le hPd hQd), map_add _ P Q⟩
  | smul c _ _ hp =>
    obtain ⟨P, hPd, rfl⟩ := hp
    exact ⟨c • P, (totalDegree_smul_le c P).trans hPd, map_smul _ c P⟩

/-- Substituting polynomials of total degree at most `D` for the variables of `p`, while mapping
the coefficients along a ring homomorphism `φ`, multiplies the total degree by at most `D`. Only
the variables that occur in `p` need to be bounded. -/
theorem totalDegree_eval₂_C_comp_le {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
    (p : MvPolynomial σ R) (φ : R →+* S) {f : σ → MvPolynomial τ S} {D : ℕ}
    (hf : ∀ i ∈ p.vars, (f i).totalDegree ≤ D) :
    (p.eval₂ (C.comp φ) f).totalDegree ≤ p.totalDegree * D := by
  rw [eval₂_eq]
  refine totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [RingHom.comp_apply, ← smul_eq_C_mul]
  refine (totalDegree_smul_le _ _).trans <| (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (f i ^ s i).totalDegree ≤ ∑ i ∈ s.support, s i * D :=
        Finset.sum_le_sum fun i hi ↦ (totalDegree_pow _ _).trans <|
          Nat.mul_le_mul_left _ <| hf i <| support_subset_vars_of_mem_support hs hi
    _ = (s.sum fun _ e ↦ e) * D := by
        simpa only [Finsupp.sum] using (Finsupp.sum_mul D s (f := fun _ e ↦ e)).symm
    _ ≤ p.totalDegree * D := Nat.mul_le_mul_right _ (le_totalDegree hs)

/-- Substituting polynomials of total degree at most `D` for the variables of `p` multiplies the
total degree by at most `D`. Only the variables that occur in `p` need to be bounded. -/
theorem totalDegree_aeval_le {σ τ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {f : σ → MvPolynomial τ S} {D : ℕ} (p : MvPolynomial σ R)
    (hf : ∀ i ∈ p.vars, (f i).totalDegree ≤ D) :
    (aeval f p).totalDegree ≤ p.totalDegree * D := by
  rw [aeval_def, IsScalarTower.algebraMap_eq R S (MvPolynomial τ S), algebraMap_eq]
  exact totalDegree_eval₂_C_comp_le p (algebraMap R S) hf

/-- The determinant of a square matrix of polynomials of total degree at most `d` has total
degree at most `d` times the size of the matrix. -/
theorem totalDegree_det_le {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι (MvPolynomial σ R)} {d : ℕ} (h : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun τ _ ↦ ?_)
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ i, (M (τ i) i).totalDegree ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ ↦ h _ _
    _ = Fintype.card ι * d := by simp

end MvPolynomial
