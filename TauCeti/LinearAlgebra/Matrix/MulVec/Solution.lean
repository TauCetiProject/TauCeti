/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Algebra.Ring.Regular
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Solutions of matrix-vector equations over ring extensions

This file establishes commutative-algebraic tools for solutions of matrix-vector equations
`U *ᵥ y = c • (algebraMap A B ∘ x)` over a tower of commutative rings `S → A → B` with an
intermediate `S`-subalgebra `SB ⊆ B`.

It also writes a matrix equation `M * g(X) - h(X) = Y`, where `g` and `h` are applied to the
entries, as the family of the equations `M *ᵥ g(x) - h(x) = y` for the columns. For instance, `g`
can be a Frobenius and `h` the identity or a restriction map.

## Main results

* `Matrix.mul_map_sub_map_eq_iff`: the equation `M * g(X) - h(X) = Y` holds if and only if it holds
  for every column.
* `TauCeti.exists_mulVec_eq_smul_of_map_mulVec`: Frobenius scalar-factor descent for
  `U *ᵥ y' = e • x'`.
* `TauCeti.exists_eq_smul_of_mem_subalgebra_of_smul_eq_smul`: `(z, p)`-saturation of the solution
  submodule when `p` becomes a unit in `SB` and `z` is coprime to `p` in `A`.
* `TauCeti.exists_spanning_matrix_of_mulVec_eq_smul` and
  `Module.Basis.exists_spanning_matrix_of_mulVec_eq_smul`: given an `S`-submodule `P ≤ d → A`
  spanned by `#d` solutions (in particular, a free submodule with a basis of rank at most `#d`),
  constructs a square matrix `Q` over `A` whose `S`-column span contains `P` together with a
  solution matrix `Z` over `SB` satisfying `U * Z = c • Q.map (algebraMap A B)`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` (`exists_mulVec_eq_smul_of_frobEnd`,
`exists_spanning_matrix`, and `exists_basis`), generalized from `A_inf`, `B⁺`, and `c.S` to
arbitrary commutative rings and subalgebras.
-/

public section

open Matrix Finset

/-- A matrix equation `M * g(X) - h(X) = Y`, where `g` and `h` are applied to the entries of `X`, is
the family of these equations for the columns of `X` and `Y`. -/
theorem Matrix.mul_map_sub_map_eq_iff {m n J R S : Type*} [Fintype n] [NonUnitalNonAssocRing S]
    {M : Matrix m n S} {X : Matrix n J R} {Y : Matrix m J S} {X' : Matrix m J R} {g h : R → S} :
    M * X.map g - X'.map h = Y ↔ ∀ j, M *ᵥ (g ∘ X.col j) - h ∘ X'.col j = Y.col j := by
  rw [← Matrix.col_inj, funext_iff]
  simp only [Matrix.col_sub, Pi.sub_apply, Matrix.col_mul_eq_mulVec_col, Matrix.col_map]

namespace TauCeti

section FrobeniusPreimage

/-- Frobenius scalar-factor descent: if `U *ᵥ (W *ᵥ x') = (e * t) • x'` and
`F *ᵥ (φ ∘ (W *ᵥ x')) = φ (e * t) • y`, where `F' * F = 1`, `φ` reflects `t`-divisibility
(`φ t ∣ φ b → t ∣ b`), and `t ∈ nonZeroDivisors B`, then there exists `y' : d → B` such that
`U *ᵥ y' = e • x'`. -/
theorem exists_mulVec_eq_smul_of_map_mulVec {d B : Type*} [Fintype d] [DecidableEq d] [CommRing B]
    {U W F F' : Matrix d d B} {φ : B →+* B} {e t : B} {x' y : d → B}
    (hW : U *ᵥ (W *ᵥ x') = (e * t) • x') (hF' : F' * F = 1)
    (hφ_dvd : ∀ b : B, φ t ∣ φ b → t ∣ b) (ht : t ∈ nonZeroDivisors B)
    (h_frob : F *ᵥ (φ ∘ (W *ᵥ x')) = φ (e * t) • y) :
    ∃ y' : d → B, U *ᵥ y' = e • x' := by
  have h_dvd (i : d) : ∃ q : B, (W *ᵥ x') i = t * q := by
    have h_mul := congrArg (fun a : d → B ↦ (F' *ᵥ a) i) h_frob
    rw [mulVec_mulVec, hF', one_mulVec, mulVec_smul, Function.comp_apply, map_mul] at h_mul
    exact hφ_dvd _ ⟨φ e * (F' *ᵥ y) i, by
      rw [h_mul]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring⟩
  choose y' hy' using h_dvd
  have hy'_vec : t • y' = W *ᵥ x' := funext fun i ↦ (hy' i).symm
  have h_vec : t • (U *ᵥ y') = t • (e • x') := by
    rw [← mulVec_smul, hy'_vec, hW, smul_smul, mul_comm]
  exact ⟨y', funext fun i ↦
    isLeftRegular_of_non_zero_divisor t (mem_nonZeroDivisors_iff_left.mp ht) (congrFun h_vec i)⟩

end FrobeniusPreimage

section SolutionSaturation

variable {d S A B : Type*} [Fintype d] [CommRing S] [CommRing A] [CommRing B]
  [Algebra S A] [Algebra A B] [Algebra S B]

/-- If `p : S` becomes a unit in `SB` and `z : S` is coprime to `p` in `A`, then a solution `x`
of `U *ᵥ y = c • (algebraMap A B ∘ x)` over `SB` with `z • x = p • x'` for some `x' : d → A`
satisfies `x = p • w` for a solution `w` over `SB`. -/
theorem exists_eq_smul_of_mem_subalgebra_of_smul_eq_smul [IsScalarTower S A B]
    {SB : Subalgebra S B} {U : Matrix d d B} {c : B} {z p : S} {u : B} (hu : u ∈ SB)
    (hup : u * algebraMap S B p = 1)
    (hcop : ∀ a b : A, algebraMap S A z * a = algebraMap S A p * b → algebraMap S A p ∣ a)
    {x x' : d → A} {y : d → SB}
    (hx : U *ᵥ (fun i ↦ (y i : B)) = c • (algebraMap A B ∘ x)) (hzp : z • x = p • x') :
    ∃ (w : d → A) (yw : d → SB),
      U *ᵥ (fun i ↦ (yw i : B)) = c • (algebraMap A B ∘ w) ∧ x = p • w := by
  have hdvd (i : d) : algebraMap S A p ∣ x i :=
    hcop (x i) (x' i) (by simpa [Algebra.smul_def] using congrFun hzp i)
  choose w hw using hdvd
  refine ⟨w, fun i ↦ ⟨u, hu⟩ * y i, ?_, funext fun i ↦ by rw [Pi.smul_apply, Algebra.smul_def, hw]⟩
  have h1 : U *ᵥ (fun i ↦ u * (y i : B)) = u • (U *ᵥ (fun i ↦ (y i : B))) := by
    simpa [Pi.smul_def] using mulVec_smul U u (fun i ↦ (y i : B))
  have hcoe : (fun i ↦ ((⟨u, hu⟩ * y i : SB) : B)) = fun i ↦ u * (y i : B) :=
    funext fun i ↦ Subalgebra.coe_mul SB ⟨u, hu⟩ (y i)
  rw [hcoe, h1, hx]
  funext i
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, hw i, map_mul,
    ← IsScalarTower.algebraMap_apply S A B]
  linear_combination (c * algebraMap A B (w i)) * hup

end SolutionSaturation

section SpanningMatrix

variable {d S A B : Type*} [Fintype d] [CommRing S] [CommRing A] [CommRing B]
  [Algebra S A] [Algebra A B] [Algebra S B]

/-- Given an `S`-submodule `P ≤ d → A` spanned by a family `q : d → P` whose elements solve
`U *ᵥ y = c • (algebraMap A B ∘ x)` over `SB`, there exist a square matrix `Q : Matrix d d A`
whose `S`-column span contains `P` and a matrix `Z : Matrix d d B` with entries in `SB` such that
`U * Z = c • Q.map (algebraMap A B)`. -/
theorem exists_spanning_matrix_of_mulVec_eq_smul {SB : Subalgebra S B} {U : Matrix d d B}
    {c : B} {P : Submodule S (d → A)} (q : d → P) (hspan : Submodule.span S (Set.range q) = ⊤)
    (hsol : ∀ j : d, ∃ y : d → SB,
      U *ᵥ (fun k ↦ (y k : B)) = c • (algebraMap A B ∘ (q j).val)) :
    ∃ (Q : Matrix d d A) (Z : Matrix d d B),
      (∀ i j : d, Z i j ∈ SB) ∧
      U * Z = c • Q.map (algebraMap A B) ∧
      ∀ x ∈ P, ∃ s : d → S, Q *ᵥ (algebraMap S A ∘ s) = x := by
  choose y hy using hsol
  refine ⟨(Matrix.of fun j ↦ (q j).val)ᵀ, (Matrix.of fun j i ↦ (y j i : B))ᵀ,
    fun i j ↦ (y j i).property, ?_, fun x hx ↦ ?_⟩
  · ext i j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hy j) i
  · have hmem : (⟨x, hx⟩ : P) ∈ Submodule.span S (Set.range q) := by rw [hspan]; trivial
    obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hmem
    refine ⟨s, funext fun k ↦ ?_⟩
    have hk := congrFun (congrArg Subtype.val hs) k
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Algebra.smul_def] at hk
    rw [← hk]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Function.comp_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Corollary of `exists_spanning_matrix_of_mulVec_eq_smul` for a free `S`-submodule `P ≤ d → A`
with a basis of rank at most `#d`. -/
theorem _root_.Module.Basis.exists_spanning_matrix_of_mulVec_eq_smul {κ : Type*}
    {SB : Subalgebra S B}
    {U : Matrix d d B} {c : B} {P : Submodule S (d → A)} (b : Module.Basis κ S P)
    (hrank : Module.rank S P ≤ Fintype.card d)
    (hsol : ∀ k : κ, ∃ y : d → SB, U *ᵥ (fun i ↦ (y i : B)) = c • (algebraMap A B ∘ (b k).val)) :
    ∃ (Q : Matrix d d A) (Z : Matrix d d B),
      (∀ i j : d, Z i j ∈ SB) ∧
      U * Z = c • Q.map (algebraMap A B) ∧
      ∀ x ∈ P, ∃ s : d → S, Q *ᵥ (algebraMap S A ∘ s) = x := by
  classical
  rcases subsingleton_or_nontrivial S with _ | _
  · have : Subsingleton A := RingHom.codomain_trivial (algebraMap S A)
    exact ⟨0, 0, fun _ _ ↦ zero_mem SB, by simp, fun x _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨e⟩ : Nonempty (κ ↪ d) := by
    rw [← Cardinal.lift_mk_le']
    have h1 := b.mk_eq_rank
    have h2 : Cardinal.lift (Module.rank S P) ≤ Cardinal.lift (Fintype.card d : Cardinal) :=
      Cardinal.lift_le.mpr hrank
    simpa [Cardinal.mk_fintype] using h1.le.trans h2
  let q : d → P := Function.extend e b 0
  have hq : q ∘ e = b := funext fun k ↦ e.injective.extend_apply b 0 k
  refine TauCeti.exists_spanning_matrix_of_mulVec_eq_smul q
    (eq_top_iff.mpr fun p _ ↦
      Submodule.span_mono (Set.range_comp_subset_range e q) (by rw [hq, b.span_eq]; trivial))
    fun j ↦ ?_
  by_cases hj : ∃ k : κ, e k = j
  · rcases hj with ⟨k, rfl⟩
    simpa [q, e.injective.extend_apply] using hsol k
  · refine ⟨0, ?_⟩
    ext i
    simp [q, Function.extend_apply' _ _ _ hj, Matrix.mulVec, dotProduct]

end SpanningMatrix

end TauCeti
