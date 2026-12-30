/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Cleaning.CommutingProjector
import TauCeti.Analysis.CStarAlgebra.Matrix.StarSubalgebra
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Data.Finset.Pi

/-!
# Adjacent-boundary enlargement for commuting-projector codes

This file proves an adjacent-boundary enlargement theorem
(`TauCeti.QuantumSpin.CommutingProjectorFamily.isCorrectable_union_of_separates`) and its external
boundary corollary (`CommutingProjectorFamily.isCorrectable_union_extBoundary`): if `A` and `B`
are disjoint erasure-correctable regions of a commuting-projector code and every projector
intersecting `A` is supported inside `A ∪ B`, then `A ∪ B` is erasure-correctable. The proof uses
`⋆`-subalgebra partial-isometry compression and bipartite no-cloning directly, without proving the
boundary-supported unitary factorization of the code projector in BPT Lemma 1 (the Disentangling
Lemma), which remains outstanding.

## References

* S. Bravyi, D. Poulin, B. Terhal, *Tradeoffs for reliable quantum information storage in 2D
  systems*, Phys. Rev. Lett. 104 (2010), 050503; arXiv:0909.5200v1, Corollary 1 and proof method of
  Lemma 1.
* S. Bravyi, M. B. Hastings, S. Michalakis, *Topological quantum order: stability under local
  perturbations*, J. Math. Phys. 51 (2010), 093512; arXiv:1001.0344v1, §2.3.
-/

public section

open Matrix
open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace TauCeti.QuantumSpin

namespace CommutingProjectorFamily

private theorem sum_matrix_single_diag_eq_one {α : Type*} [Fintype α] [DecidableEq α] :
    ∑ a : α, Matrix.single a a (1 : ℂ) = 1 := by
  ext x y; simp [Matrix.single_apply, Matrix.one_apply, ite_and]

private theorem matrix_eq_sum_single {α : Type*} [Fintype α] [DecidableEq α]
    (O : Matrix α α ℂ) : O = ∑ σ, ∑ τ, O σ τ • Matrix.single σ τ (1 : ℂ) := by
  ext σ τ; simp [Matrix.single_apply, ite_and]

section Global

variable {L S ι : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] [Fintype ι]
  {Λ : Finset L} {supp : ι → Finset L} (F : CommutingProjectorFamily Λ S supp)

/-! ### Adjacent-Boundary Enlargement via `⋆`-Subalgebra Compression -/

/-- On a bipartite system `A ∪ B ⊆ Λ`, extract the `B`-matrix slice of
`p : Matrix (↥(A ∪ B) → S) _ ℂ` indexed by configurations `σA, τA : ↥A → S`. -/
private def sliceB {A B : Finset L} (hd : Disjoint A B)
    (p : Matrix (↥(A ∪ B) → S) (↥(A ∪ B) → S) ℂ)
    (σA τA : ↥A → S) : Matrix (↥B → S) (↥B → S) ℂ :=
  fun σB τB => p (Equiv.piFinsetUnion (fun _ : L => S) hd (σA, σB))
                 (Equiv.piFinsetUnion (fun _ : L => S) hd (τA, τB))

private theorem inclusion_eq_sum_single_mul_sliceB {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) (p : Matrix (↥(A ∪ B) → S) (↥(A ∪ B) → S) ℂ) :
    inclusion (Finset.union_subset hA hB) p =
      ∑ σA, ∑ τA, inclusion hA (Matrix.single σA τA (1 : ℂ)) *
        inclusion hB (sliceB hd p σA τA) := by
  let e := Equiv.piFinsetUnion (fun _ : L => S) hd
  conv_lhs => rw [matrix_eq_sum_single p, map_sum]
  simp only [map_sum, map_smul]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σA _ => ?_
  calc ∑ σB, ∑ τ, p (e (σA, σB)) τ • inclusion (Finset.union_subset hA hB) (single (e (σA, σB)) τ 1)
      = ∑ σB, ∑ τA, ∑ τB, p (e (σA, σB)) (e (τA, τB)) •
          (inclusion hA (Matrix.single σA τA 1) * inclusion hB (Matrix.single σB τB 1)) := by
          refine Finset.sum_congr rfl fun σB _ => ?_
          rw [← e.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun τA _ => Finset.sum_congr rfl fun τB _ => ?_
          rw [inclusion_union_single hA hB hd]
          simp [e, Equiv.restrict₂_piFinsetUnion_left, Equiv.restrict₂_piFinsetUnion_right]
    _ = ∑ τA, inclusion hA (Matrix.single σA τA 1) * inclusion hB (sliceB hd p σA τA) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τA _ => ?_
          rw [matrix_eq_sum_single (sliceB hd p σA τA), map_sum, Matrix.mul_sum]
          refine Finset.sum_congr rfl fun σB _ => ?_
          rw [map_sum, Matrix.mul_sum]
          exact Finset.sum_congr rfl fun τB _ => by rw [map_smul, Matrix.mul_smul]; rfl

/-- A matrix `p_L` on `A ∪ B` commutes with `P_R` supported on `Λ \ A` iff every `B`-slice of
`p_L` commutes with `P_R`. -/
private theorem commute_sliceB_of_commute_inclusion {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) (pL : Matrix (↥(A ∪ B) → S) (↥(A ∪ B) → S) ℂ)
    {P_R : Matrix (Λ → S) (Λ → S) ℂ}
    (hPR_comm : ∀ O_A : Matrix (↥A → S) (↥A → S) ℂ, Commute (inclusion hA O_A) P_R)
    (hcomm : Commute (inclusion (Finset.union_subset hA hB) pL) P_R)
    (σA τA : ↥A → S) :
    Commute (inclusion hB (sliceB hd pL σA τA)) P_R := by
  have hsingle (a b : ↥A → S) :
      inclusion hA (Matrix.single a σA (1 : ℂ)) * inclusion (Finset.union_subset hA hB) pL *
        inclusion hA (Matrix.single τA b (1 : ℂ)) =
      inclusion hA (Matrix.single a b (1 : ℂ)) * inclusion hB (sliceB hd pL σA τA) := by
    rw [inclusion_eq_sum_single_mul_sliceB hA hB hd pL]
    simp only [Matrix.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
    rw [Finset.sum_eq_single σA]
    · rw [Finset.sum_eq_single τA]
      · rw [(commute_inclusion_inclusion hB hA hd.symm _ _).eq,
            ← Matrix.mul_assoc (inclusion hA (Matrix.single σA τA 1)),
            ← Matrix.mul_assoc (inclusion hA (Matrix.single a σA 1)),
            ← map_mul, ← map_mul, Matrix.single_mul_single_same, one_mul,
            Matrix.single_mul_single_same, one_mul]
      · intro τ' _ hτ'
        rw [(commute_inclusion_inclusion hB hA hd.symm _ _).eq,
            ← Matrix.mul_assoc (inclusion hA (Matrix.single σA τ' 1)),
            ← Matrix.mul_assoc (inclusion hA (Matrix.single a σA 1)),
            ← map_mul, ← map_mul, Matrix.single_mul_single_of_ne (1 : ℂ) σA τ' τA hτ' 1,
            Matrix.mul_zero, map_zero, Matrix.zero_mul]
      · simp
    · intro σ' _ hσ'
      refine Finset.sum_eq_zero fun τ' _ => ?_
      rw [(commute_inclusion_inclusion hB hA hd.symm _ _).eq,
          ← Matrix.mul_assoc (inclusion hA (Matrix.single σ' τ' 1)),
          ← Matrix.mul_assoc (inclusion hA (Matrix.single a σA 1)),
          ← map_mul, ← map_mul, ← Matrix.mul_assoc (Matrix.single a σA 1),
          Matrix.single_mul_single_of_ne (1 : ℂ) a σA σ' hσ'.symm 1,
          Matrix.zero_mul, map_zero, Matrix.zero_mul]
    · simp
  have hL : inclusion hB (sliceB hd pL σA τA) =
      ∑ a : ↥A → S, inclusion hA (Matrix.single a σA 1) * inclusion (Finset.union_subset hA hB) pL *
        inclusion hA (Matrix.single τA a 1) := by
    simp_rw [hsingle, ← Finset.sum_mul, ← map_sum, sum_matrix_single_diag_eq_one, map_one,
      Matrix.one_mul]
  rw [hL]
  exact Commute.sum_left _ _ _ fun a _ => ((hPR_comm _).mul_left hcomm).mul_left (hPR_comm _)

private theorem partialIsometry_mul_right {m : Type*} [Fintype m]
    {f : Matrix m m ℂ} (hf : IsStarProjection f)
    {k : ℕ} {v : Fin k → Matrix m m ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) (i : Fin k) :
    v i * f = v i := by
  have h0 : (v i * f - v i)ᴴ * (v i * f - v i) = 0 := by
    simp only [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc, show fᴴ = f from hf.isSelfAdjoint.star_eq]
    simp only [← Matrix.mul_assoc (v i)ᴴ (v i), hv_orth i i, ite_true,
      hf.isIdempotentElem.eq, sub_self]
  exact sub_eq_zero.1 (conjTranspose_mul_self_eq_zero.1 h0)

private theorem star_partialIsometry_mul_left {m : Type*} [Fintype m]
    {f : Matrix m m ℂ} (hf : IsStarProjection f)
    {k : ℕ} {v : Fin k → Matrix m m ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) (i : Fin k) :
    f * (v i)ᴴ = (v i)ᴴ := by
  simpa [conjTranspose_mul, show fᴴ = f from hf.isSelfAdjoint.star_eq] using
    congrArg conjTranspose (partialIsometry_mul_right hf hv_orth i)

private theorem partialIsometry_mul_central {m : Type*} [Fintype m]
    {f e : Matrix m m ℂ} (hf : IsStarProjection f) (he : IsStarProjection e) (hfe : f * e = f)
    {k : ℕ} {v : Fin k → Matrix m m ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) (i : Fin k) :
    v i * e = v i := by
  have hef : e * f = f := by
    simpa [conjTranspose_mul, show fᴴ = f from hf.isSelfAdjoint.star_eq,
      show eᴴ = e from he.isSelfAdjoint.star_eq] using congrArg conjTranspose hfe
  have h0 : (v i * e - v i)ᴴ * (v i * e - v i) = 0 := by
    simp only [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc, show eᴴ = e from he.isSelfAdjoint.star_eq]
    simp only [← Matrix.mul_assoc (v i)ᴴ (v i), hv_orth i i, ite_true, hfe, hef, sub_self]
  exact sub_eq_zero.1 (conjTranspose_mul_self_eq_zero.1 h0)

/-- The matrix-algebra embedding `ψ : Matrix ((↥A → S) × Fin k) _ ℂ → Matrix (Λ → S) _ ℂ` built
from a partial-isometry family `v : Fin k → Matrix (↥B → S) _ ℂ` with `(v i)ᴴ * v j = δ_{ij} f`. -/
private noncomputable def disentangleMap {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    {k : ℕ} (v : Fin k → Matrix (↥B → S) (↥B → S) ℂ) :
    Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ →ₗ[ℂ] Matrix (Λ → S) (Λ → S) ℂ where
  toFun M := ∑ σA, ∑ τA, ∑ i, ∑ j,
    M (σA, i) (τA, j) • (inclusion hA (Matrix.single σA τA (1 : ℂ)) * inclusion hB (v i * (v j)ᴴ))
  map_add' M N := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

private theorem disentangleMap_basis_mul {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B)
    {k : ℕ} {f : Matrix (↥B → S) (↥B → S) ℂ} (hf : IsStarProjection f)
    {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0)
    (σ₁ τ₁ σ₂ τ₂ : ↥A → S) (i₁ j₁ i₂ j₂ : Fin k) :
    (inclusion hA (Matrix.single σ₁ τ₁ (1 : ℂ)) * inclusion hB (v i₁ * (v j₁)ᴴ)) *
    (inclusion hA (Matrix.single σ₂ τ₂ (1 : ℂ)) * inclusion hB (v i₂ * (v j₂)ᴴ)) =
    if τ₁ = σ₂ ∧ j₁ = i₂ then
      inclusion hA (Matrix.single σ₁ τ₂ (1 : ℂ)) * inclusion hB (v i₁ * (v j₂)ᴴ)
    else 0 := by
  have hcomm := (commute_inclusion_inclusion hB hA hd.symm (v i₁ * (v j₁)ᴴ)
    (Matrix.single σ₂ τ₂ 1)).eq
  calc (inclusion hA (Matrix.single σ₁ τ₁ 1) * inclusion hB (v i₁ * (v j₁)ᴴ)) *
        (inclusion hA (Matrix.single σ₂ τ₂ 1) * inclusion hB (v i₂ * (v j₂)ᴴ))
      = inclusion hA (Matrix.single σ₁ τ₁ 1 * Matrix.single σ₂ τ₂ 1) *
        inclusion hB (v i₁ * ((v j₁)ᴴ * v i₂) * (v j₂)ᴴ) := by
          simp only [map_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (inclusion hB (v j₁)ᴴ) (inclusion hA _),
              (commute_inclusion_inclusion hB hA hd.symm _ _).eq,
              Matrix.mul_assoc (inclusion hA _),
              ← Matrix.mul_assoc (inclusion hB (v i₁)) (inclusion hA _),
              (commute_inclusion_inclusion hB hA hd.symm _ _).eq]
          simp only [Matrix.mul_assoc]
    _ = _ := by
          rw [hv_orth j₁ i₂]
          by_cases hτ : τ₁ = σ₂
          · subst hτ
            by_cases hj : j₁ = i₂
            · subst hj; simp [Matrix.single_mul_single_same, partialIsometry_mul_right hf hv_orth]
            · simp [hj]
          · simp [Matrix.single_mul_single_of_ne (1 : ℂ) σ₁ τ₁ σ₂ hτ 1, hτ]

private theorem disentangleMap_mul {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hd : Disjoint A B)
    {k : ℕ} {f : Matrix (↥B → S) (↥B → S) ℂ} (hf : IsStarProjection f)
    {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0)
    (M N : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ) :
    disentangleMap hA hB v (M * N) = disentangleMap hA hB v M * disentangleMap hA hB v N := by
  let Bmat (p q : (↥A → S) × Fin k) : Matrix (Λ → S) (Λ → S) ℂ :=
    inclusion hA (Matrix.single p.1 q.1 (1 : ℂ)) * inclusion hB (v p.2 * (v q.2)ᴴ)
  have hdef (X : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ) :
      disentangleMap hA hB v X = ∑ p, ∑ q, X p q • Bmat p q := by
    simp only [disentangleMap, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, Bmat]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
  rw [hdef (M * N), hdef M, hdef N]
  have hbm (p q r s : (↥A → S) × Fin k) : Bmat p q * Bmat r s = if q = r then Bmat p s else 0 := by
    change (inclusion hA (Matrix.single p.1 q.1 1) * inclusion hB (v p.2 * (v q.2)ᴴ)) *
        (inclusion hA (Matrix.single r.1 s.1 1) * inclusion hB (v r.2 * (v s.2)ᴴ)) = _
    rw [disentangleMap_basis_mul hA hB hd hf hv_orth p.1 q.1 r.1 s.1 p.2 q.2 r.2 s.2]
    by_cases h1 : q.1 = r.1 <;> by_cases h2 : q.2 = r.2 <;> simp [Prod.ext_iff, Bmat, h1, h2]
  symm
  calc (∑ p, ∑ q, M p q • Bmat p q) * (∑ r, ∑ s, N r s • Bmat r s)
      = ∑ p, ∑ q, ∑ r, ∑ s, (M p q * N r s) • (Bmat p q * Bmat r s) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ∑ p, ∑ q, ∑ s, (M p q * N q s) • Bmat p s :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
            rw [Finset.sum_eq_single q]
            · exact Finset.sum_congr rfl fun s _ => by rw [hbm, ite_eq_left rfl]
            · intro r _ hr
              exact Finset.sum_eq_zero fun s _ => by rw [hbm, ite_eq_right hr.symm, smul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
    _ = ∑ p, ∑ s, (∑ q, M p q * N q s) • Bmat p s :=
          Finset.sum_congr rfl fun p _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ => (Finset.sum_smul ..).symm
    _ = ∑ p, ∑ s, (M * N) p s • Bmat p s := rfl

private theorem disentangleMap_conjTranspose {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) {k : ℕ} (v : Fin k → Matrix (↥B → S) (↥B → S) ℂ)
    (M : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ) :
    (disentangleMap hA hB v M)ᴴ = disentangleMap hA hB v Mᴴ := by
  have hstar_inc {C : Finset L} (hC : C ⊆ Λ) (O : Matrix (↥C → S) (↥C → S) ℂ) :
      (inclusion hC O)ᴴ = inclusion hC Oᴴ := by
    rw [← star_eq_conjTranspose, ← star_eq_conjTranspose, map_star]
  simp only [disentangleMap, LinearMap.coe_mk, AddHom.coe_mk, conjTranspose_sum,
    conjTranspose_smul, conjTranspose_mul, conjTranspose_apply, hstar_inc,
    conjTranspose_single, star_one, conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τA _ => Finset.sum_congr rfl fun σA _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [(commute_inclusion_inclusion hB hA hd.symm _ _).eq]

private theorem disentangleMap_kronecker_one {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    {k : ℕ} (v : Fin k → Matrix (↥B → S) (↥B → S) ℂ) (O_A : Matrix (↥A → S) (↥A → S) ℂ) :
    disentangleMap hA hB v (O_A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      inclusion hA O_A * inclusion hB (∑ i, v i * (v i)ᴴ) := by
  simp only [disentangleMap, LinearMap.coe_mk, AddHom.coe_mk, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  conv_rhs => rw [matrix_eq_sum_single O_A, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σA _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τA _ => ?_
  rw [map_smul, Matrix.smul_mul, map_sum, Finset.mul_sum, Finset.smul_sum]

private theorem disentangleMap_one_kronecker {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    {k : ℕ} (v : Fin k → Matrix (↥B → S) (↥B → S) ℂ) (N : Matrix (Fin k) (Fin k) ℂ) :
    disentangleMap hA hB v ((1 : Matrix (↥A → S) (↥A → S) ℂ) ⊗ₖ N) =
      inclusion hB (∑ i, ∑ j, N i j • (v i * (v j)ᴴ)) := by
  simp only [disentangleMap, LinearMap.coe_mk, AddHom.coe_mk, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul]
  calc ∑ σA, ∑ τA, ∑ i, ∑ j,
        (if σA = τA then
          N i j • (inclusion hA (single σA τA 1) * inclusion hB (v i * (v j)ᴴ)) else 0)
      = ∑ σA, inclusion hA (Matrix.single σA σA 1) *
          inclusion hB (∑ i, ∑ j, N i j • (v i * (v j)ᴴ)) := by
          refine Finset.sum_congr rfl fun σA _ => ?_
          rw [Finset.sum_eq_single σA]
          · simp only [↓reduceIte, map_sum, Matrix.mul_sum, map_smul, Matrix.mul_smul]
          · intro τA _ hτA; simp [hτA.symm]
          · simp
    _ = inclusion hB (∑ i, ∑ j, N i j • (v i * (v j)ᴴ)) := by
          rw [← Finset.sum_mul, ← map_sum, sum_matrix_single_diag_eq_one, map_one, Matrix.one_mul]

private theorem disentangleMap_one {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    {k : ℕ} (v : Fin k → Matrix (↥B → S) (↥B → S) ℂ) :
    disentangleMap hA hB v 1 = inclusion hB (∑ i, v i * (v i)ᴴ) := by
  have h1 : (1 : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ) = 1 ⊗ₖ 1 := by
    ext ⟨σA, i⟩ ⟨τA, j⟩
    by_cases hσ : σA = τA <;> by_cases hi : i = j <;>
      simp [Matrix.one_apply, kroneckerMap_apply, hσ, hi]
  rw [h1, disentangleMap_one_kronecker]
  congr 1; simp [Matrix.one_apply]

/-- The `⋆`-subalgebra of `B`-operators whose embedding into `Λ` commutes with `P_R`. -/
private def commuteSubalgebra {B : Finset L} (hB : B ⊆ Λ) (P_R : Matrix (Λ → S) (Λ → S) ℂ)
    (hPR : IsSelfAdjoint P_R) : StarSubalgebra ℂ (Matrix (↥B → S) (↥B → S) ℂ) where
  carrier := {a | Commute (inclusion hB a) P_R}
  mul_mem' ha hb := by
    rw [Set.mem_ofPred_eq, map_mul]; exact ha.mul_left hb
  one_mem' := by rw [Set.mem_ofPred_eq, map_one]; exact Commute.one_left _
  add_mem' ha hb := by
    rw [Set.mem_ofPred_eq, map_add]; exact ha.add_left hb
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero]; exact Commute.zero_left _
  algebraMap_mem' c := by
    rw [Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    exact (Commute.one_left _).smul_left c
  star_mem' {a} ha := by
    rw [Set.mem_ofPred_eq, map_star, Commute, SemiconjBy]
    have := congrArg star ha.eq
    simpa [star_mul, hPR.star_eq] using this.symm

/-- Choose a minimal central projection `e` of `𝒜` with `inclusion hB e * P = P`. -/
private theorem exists_minimal_centralProj_mul_eq {B : Finset L} (hB : B ⊆ Λ)
    (𝒜 : StarSubalgebra ℂ (Matrix (↥B → S) (↥B → S) ℂ))
    {P : Matrix (Λ → S) (Λ → S) ℂ} (hP_proj : IsStarProjection P) (hP_ne : P ≠ 0)
    (hcent_comm_P : ∀ {e}, 𝒜.IsMinimalCentralProj e → Commute (inclusion hB e) P)
    (hcorrB : ∀ O_B : Matrix (↥B → S) (↥B → S) ℂ, ∃ c : ℂ, P * inclusion hB O_B * P = c • P) :
    ∃ e, 𝒜.IsMinimalCentralProj e ∧ inclusion hB e * P = P := by
  obtain ⟨r, es, hes, _, he_sum⟩ := 𝒜.exists_minimal_centralProj_sum_eq_one
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : Fin r, inclusion hB (es α₀) * P ≠ 0 := by
    by_contra hall; push Not at hall
    exact hP_ne (by
      calc P = inclusion hB 1 * P := by rw [map_one, Matrix.one_mul]
        _ = ∑ i, inclusion hB (es i) * P := by rw [← he_sum, map_sum, Finset.sum_mul]
        _ = 0 := Finset.sum_eq_zero fun i _ => hall i)
  refine ⟨es α₀, hes α₀, ?_⟩
  obtain ⟨c, hc⟩ := hcorrB (es α₀)
  have he_idem : inclusion hB (es α₀) * inclusion hB (es α₀) = inclusion hB (es α₀) := by
    rw [← map_mul, (hes α₀).2.1.isIdempotentElem.eq]
  have hce : inclusion hB (es α₀) * P = c • P := by
    calc inclusion hB (es α₀) * P
        = inclusion hB (es α₀) * (P * P) := by rw [hP_proj.isIdempotentElem.eq]
      _ = P * inclusion hB (es α₀) * P := by rw [← Matrix.mul_assoc, (hcent_comm_P (hes α₀)).eq]
      _ = c • P := hc
  have hc_idem : c * c = c := by
    have : (c * c - c) • P = 0 := by
      have h1 : (c * c) • P = c • P := by
        calc (c * c) • P = c • (c • P) := (smul_smul c c P).symm
          _ = c • (inclusion hB (es α₀) * P) := by rw [← hce]
          _ = inclusion hB (es α₀) * (c • P) := (Matrix.mul_smul _ _ _).symm
          _ = inclusion hB (es α₀) * (inclusion hB (es α₀) * P) := by rw [← hce]
          _ = (inclusion hB (es α₀) * inclusion hB (es α₀)) * P := (Matrix.mul_assoc _ _ _).symm
          _ = inclusion hB (es α₀) * P := by rw [he_idem]
          _ = c • P := hce
      rw [sub_smul]; exact sub_eq_zero.2 h1
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hP_ne)
  rcases mul_right_eq_self₀.1 hc_idem with hc1 | hc0
  · rw [hc1, one_smul] at hce; exact hce
  · exact (hα₀ (by rw [hce, hc0, zero_smul])).elim

/-- Sandwiching a single summand of `disentangleMap` isolates the `(σA, i), (τA, j)` entry. -/
private theorem disentangleMap_sandwich_term {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) {PR : Matrix (Λ → S) (Λ → S) ℂ}
    (hPR_commA : ∀ O_A : Matrix (↥A → S) (↥A → S) ℂ, Commute (inclusion hA O_A) PR)
    {k : ℕ} {f : Matrix (↥B → S) (↥B → S) ℂ} (hf : IsStarProjection f)
    {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0)
    (hv_comm_PR : ∀ i, Commute (inclusion hB (v i)) PR)
    (σA τA σ' τ' : ↥A → S) (i j i' j' : Fin k) :
    (inclusion hA (Matrix.single σA σA 1) * inclusion hB (v i)ᴴ) *
      (inclusion hA (Matrix.single σ' τ' 1) * inclusion hB (v i' * (v j')ᴴ) * PR) *
      (inclusion hA (Matrix.single τA τA 1) * inclusion hB (v j)) =
    if σ' = σA ∧ τ' = τA ∧ i' = i ∧ j' = j then
      inclusion hA (Matrix.single σA τA 1) * (inclusion hB f * PR) else 0 := by
  have hAB (X : Matrix (↥A → S) (↥A → S) ℂ) (Y : Matrix (↥B → S) (↥B → S) ℂ) :
      inclusion hB Y * inclusion hA X = inclusion hA X * inclusion hB Y :=
    (commute_inclusion_inclusion hB hA hd.symm Y X).eq
  have hmove : (inclusion hA (Matrix.single σA σA 1) * inclusion hB (v i)ᴴ) *
        (inclusion hA (Matrix.single σ' τ' 1) * inclusion hB (v i' * (v j')ᴴ) * PR) *
        (inclusion hA (Matrix.single τA τA 1) * inclusion hB (v j)) =
      inclusion hA (Matrix.single σA σA 1 * Matrix.single σ' τ' 1 * Matrix.single τA τA 1) *
        (inclusion hB ((v i)ᴴ * v i' * ((v j')ᴴ * v j)) * PR) := by
    simp only [map_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (inclusion hB (v i)ᴴ) (inclusion hA (Matrix.single σ' τ' 1)), hAB,
        Matrix.mul_assoc (inclusion hA (Matrix.single σ' τ' 1)),
        ← Matrix.mul_assoc PR (inclusion hA (Matrix.single τA τA 1)), (hPR_commA _).symm.eq,
        Matrix.mul_assoc (inclusion hA (Matrix.single τA τA 1)),
        ← Matrix.mul_assoc (inclusion hB (v j')ᴴ) (inclusion hA (Matrix.single τA τA 1)), hAB,
        Matrix.mul_assoc (inclusion hA (Matrix.single τA τA 1)),
        ← Matrix.mul_assoc (inclusion hB (v i')) (inclusion hA (Matrix.single τA τA 1)), hAB,
        Matrix.mul_assoc (inclusion hA (Matrix.single τA τA 1)),
        ← Matrix.mul_assoc (inclusion hB (v i)ᴴ) (inclusion hA (Matrix.single τA τA 1)), hAB]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (inclusion hB (v j')ᴴ) PR,
        Matrix.mul_assoc (inclusion hB (v j')ᴴ) PR, ← (hv_comm_PR j).eq]
  rw [hmove]
  by_cases hσ : σ' = σA
  · subst hσ; by_cases hτ : τ' = τA
    · subst hτ; by_cases hi : i' = i
      · subst hi; by_cases hj : j' = j
        · subst hj; simp [Matrix.single_mul_single_same, hv_orth, hf.isIdempotentElem.eq]
        · simp [hj, hv_orth]
      · simp [hi, hv_orth, Ne.symm hi]
    · simp [hτ, Matrix.single_mul_single_of_ne (1 : ℂ) σ' τ' τA hτ 1]
  · simp [hσ, Matrix.single_mul_single_of_ne (1 : ℂ) σA σA σ' (Ne.symm hσ) 1]

/-- Injectivity of `M ↦ disentangleMap hA hB v M * PR` when `inclusion hB f * PR ≠ 0`. -/
private theorem disentangleMap_mul_PR_eq_zero {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) {PR : Matrix (Λ → S) (Λ → S) ℂ}
    (hPR_commA : ∀ O_A : Matrix (↥A → S) (↥A → S) ℂ, Commute (inclusion hA O_A) PR)
    {k : ℕ} {f : Matrix (↥B → S) (↥B → S) ℂ} (hf : IsStarProjection f)
    {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0)
    (hv_comm_PR : ∀ i, Commute (inclusion hB (v i)) PR)
    (hf_PR_ne : inclusion hB f * PR ≠ 0)
    {M : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ}
    (hM : disentangleMap hA hB v M * PR = 0) : M = 0 := by
  ext ⟨σA, i⟩ ⟨τA, j⟩
  have hmul : M (σA, i) (τA, j) • (inclusion hA (single σA τA 1) * (inclusion hB f * PR)) = 0 := by
    have h0 := congrArg (fun X => (inclusion hA (Matrix.single σA σA 1) * inclusion hB (v i)ᴴ) * X *
        (inclusion hA (Matrix.single τA τA 1) * inclusion hB (v j))) hM
    simp only [Matrix.mul_zero, Matrix.zero_mul, disentangleMap, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      disentangleMap_sandwich_term hA hB hd hPR_commA hf hv_orth hv_comm_PR] at h0
    rw [Finset.sum_eq_single σA (fun _ _ hσ' => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hσ']) (by simp),
      Finset.sum_eq_single τA (fun _ _ hτ' => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [hτ']) (by simp),
      Finset.sum_eq_single i (fun _ _ hi' => Finset.sum_eq_zero fun _ _ => by simp [hi']) (by simp),
      Finset.sum_eq_single j (fun _ _ hj' => by simp [hj']) (by simp)] at h0
    simpa using h0
  by_contra hne
  have h0 : inclusion hA (Matrix.single σA τA 1) * (inclusion hB f * PR) = 0 :=
    (smul_eq_zero.1 hmul).resolve_left hne
  have hdiag (a : ↥A → S) : inclusion hA (Matrix.single a a 1) * (inclusion hB f * PR) = 0 := by
    have := congrArg (fun X => inclusion hA (Matrix.single a σA 1) * X *
        inclusion hA (Matrix.single τA a 1)) h0
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc] at this
    rw [← Matrix.mul_assoc (inclusion hB f) PR, Matrix.mul_assoc (inclusion hB f) PR,
        (hPR_commA _).symm.eq, ← Matrix.mul_assoc (inclusion hB f),
        (commute_inclusion_inclusion hB hA hd.symm f _).eq,
        Matrix.mul_assoc (inclusion hA (Matrix.single τA a 1)) (inclusion hB f) PR,
        ← mul_assoc (inclusion hA (single σA τA 1)) (inclusion hA (single τA a 1)),
        ← map_mul (inclusion hA) (Matrix.single σA τA 1),
        ← Matrix.mul_assoc (inclusion hA (Matrix.single a σA 1)) (inclusion hA _),
        ← map_mul (inclusion hA) (Matrix.single a σA 1),
        Matrix.single_mul_single_same, one_mul, Matrix.single_mul_single_same, one_mul] at this
    simpa only [Matrix.mul_assoc] using this
  exact hf_PR_ne (by
    calc inclusion hB f * PR = inclusion hA 1 * (inclusion hB f * PR) := by rw [map_one, one_mul]
      _ = ∑ a, inclusion hA (Matrix.single a a 1) * (inclusion hB f * PR) := by
            rw [← sum_matrix_single_diag_eq_one, map_sum, Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun a _ => hdiag a)

/-- Twirling `O_B` by partial isometries produces operators in the commutant of `𝒜`. -/
private theorem commute_twirl_𝒜 {B : Finset L}
    (𝒜 : StarSubalgebra ℂ (Matrix (↥B → S) (↥B → S) ℂ))
    {e f : Matrix (↥B → S) (↥B → S) ℂ}
    (he : 𝒜.IsMinimalCentralProj e) (hf : 𝒜.IsMinimalProj f) (hfe : f * e = f)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_mem : ∀ i, v i ∈ 𝒜) (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0)
    (hv_sum : ∑ i, v i * (v i)ᴴ = e)
    (O_B : Matrix (↥B → S) (↥B → S) ℂ) (i j : Fin k) {a : Matrix (↥B → S) (↥B → S) ℂ} (ha : a ∈ 𝒜) :
    Commute a (∑ l : Fin k, v l * ((v i)ᴴ * O_B * v j) * (v l)ᴴ) := by
  let X := (v i)ᴴ * O_B * v j
  let T := ∑ l : Fin k, v l * X * (v l)ᴴ
  have hvf (l : Fin k) : v l * f = v l := partialIsometry_mul_right hf.2.1 hv_orth l
  have hfvd (l : Fin k) : f * (v l)ᴴ = (v l)ᴴ := star_partialIsometry_mul_left hf.2.1 hv_orth l
  have hve (l : Fin k) : v l * e = v l := partialIsometry_mul_central hf.2.1 he.2.1 hfe hv_orth l
  have hev (l : Fin k) : e * v l = v l := by rw [(he.2.2.2.1 _ (hv_mem l)).eq, hve l]
  have hvde (l : Fin k) : (v l)ᴴ * e = (v l)ᴴ := by
    rw [show (v l)ᴴ = star (v l) from rfl, ← (he.2.2.2.1 _ (𝒜.star_mem' (hv_mem l))).eq]
    simpa [star_mul, he.2.1.isSelfAdjoint.star_eq] using congrArg star (hve l)
  have heT : e * T = T := by
    simp only [T, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp only [← mul_assoc, hev l]
  have hTe : T * e = T := by
    simp only [T, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by simp only [mul_assoc, hvde l]
  rw [Commute, SemiconjBy]
  calc a * T = (a * e) * T := by rw [mul_assoc]; conv_lhs => rw [← heT]
    _ = e * a * T := by rw [(he.2.2.2.1 a ha).symm.eq]
    _ = ∑ p, ∑ q, v p * ((v p)ᴴ * a * v q) * X * (v q)ᴴ := by
          rw [← hv_sum]; simp only [T, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ p, ∑ q, v p * X * ((v p)ᴴ * a * v q) * (v q)ᴴ :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
            obtain ⟨c, hc⟩ := 𝒜.exists_smul_eq_of_isMinimalProj hf
              (𝒜.mul_mem (𝒜.mul_mem (𝒜.star_mem' (hv_mem p)) ha) (hv_mem q))
            have hfix : (v p)ᴴ * a * v q = c • f := by
              rw [← hc, show star (v p) = (v p)ᴴ from rfl,
                show f * ((v p)ᴴ * a * v q) = (v p)ᴴ * a * v q by simp only [← mul_assoc, hfvd p],
                show ((v p)ᴴ * a * v q) * f = (v p)ᴴ * a * v q by simp only [mul_assoc, hvf q]]
            rw [hfix, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
              hvf p, mul_assoc (v p) X f, show X * f = X by simp only [X, mul_assoc, hvf j],
              Matrix.smul_mul]
    _ = T * (a * e) := by
          rw [← hv_sum]; simp only [T, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
    _ = T * a := by rw [(he.2.2.2.1 a ha).symm.eq, ← Matrix.mul_assoc, hTe]

/-- Expanding `e * M` in a partial-isometry basis of the block `e 𝒜`. -/
private theorem central_mul_sliceB_eq {B : Finset L}
    (𝒜 : StarSubalgebra ℂ (Matrix (↥B → S) (↥B → S) ℂ))
    {e f : Matrix (↥B → S) (↥B → S) ℂ} (he : 𝒜.IsMinimalCentralProj e) (hf : 𝒜.IsMinimalProj f)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) (hv_sum : ∑ i, v i * (v i)ᴴ = e)
    {M : Matrix (↥B → S) (↥B → S) ℂ} (hM : M ∈ 𝒜)
    {c : Fin k → Fin k → ℂ} (hc : ∀ i j, (v i)ᴴ * M * v j = c i j • f) :
    e * M = ∑ i, ∑ j, c i j • (v i * (v j)ᴴ) := by
  calc e * M = e * M * e := by
          rw [(he.2.2.2.1 _ hM).eq, mul_assoc, he.2.1.isIdempotentElem.eq, ← (he.2.2.2.1 _ hM).eq]
    _ = (∑ i, v i * (v i)ᴴ) * M * (∑ j, v j * (v j)ᴴ) := by rw [hv_sum]
    _ = ∑ i, ∑ j, v i * ((v i)ᴴ * M * v j) * (v j)ᴴ := by
          simp only [Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]; exact Finset.sum_comm
    _ = ∑ i, ∑ j, c i j • (v i * (v j)ᴴ) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [hc i j, Matrix.mul_smul, Matrix.smul_mul,
              partialIsometry_mul_right hf.2.1 hv_orth i]

/-- A matrix `pL'` whose `disentangleMap` image equals `inclusion hB e * PL` (mod `PR`) is a star
projection when `ψ(·) * PR` is injective. -/
private theorem isStarProjection_of_disentangleMap_eq {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) {PL PR : Matrix (Λ → S) (Λ → S) ℂ}
    (hPL : IsStarProjection PL)
    {e f : Matrix (↥B → S) (↥B → S) ℂ} (he : IsStarProjection e) (hf : IsStarProjection f)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0)
    (hcent_comm_PL : Commute (inclusion hB e) PL)
    (hψ_inj : ∀ {M}, disentangleMap hA hB v M * PR = 0 → M = 0)
    {pL' : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ}
    (hψ_pL' : disentangleMap hA hB v pL' = inclusion hB e * PL) :
    IsStarProjection pL' := by
  refine ⟨sub_eq_zero.1 (hψ_inj ?_), sub_eq_zero.1 (hψ_inj ?_)⟩
  · have hidem : (inclusion hB e * PL) * (inclusion hB e * PL) = inclusion hB e * PL := by
      calc (inclusion hB e * PL) * (inclusion hB e * PL)
          = inclusion hB e * (PL * inclusion hB e) * PL := by simp only [Matrix.mul_assoc]
        _ = (inclusion hB e * inclusion hB e) * (PL * PL) := by
              rw [hcent_comm_PL.symm.eq]; simp only [Matrix.mul_assoc]
        _ = inclusion hB e * PL := by
              rw [← map_mul, he.isIdempotentElem.eq, hPL.isIdempotentElem.eq]
    rw [map_sub, disentangleMap_mul hA hB hd hf hv_orth, Matrix.sub_mul, hψ_pL', hidem, sub_self]
  · rw [map_sub, star_eq_conjTranspose, ← disentangleMap_conjTranspose hA hB hd v, hψ_pL',
      Matrix.sub_mul, conjTranspose_mul, show PLᴴ = PL from hPL.isSelfAdjoint.star_eq,
      show (inclusion hB e)ᴴ = inclusion hB e by
        rw [← star_eq_conjTranspose, ← map_star, he.isSelfAdjoint.star_eq],
      hcent_comm_PL.symm.eq, sub_self]

/-- Evaluation of `disentangleMap` on a compressed projection `pL'`, its range dimension bound,
and its conjugation identity. -/
private theorem disentangle_compress_finrank_le_one {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    {PL PR : Matrix (Λ → S) (Λ → S) ℂ}
    {e : Matrix (↥B → S) (↥B → S) ℂ}
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_sum : ∑ i, v i * (v i)ᴴ = e)
    (he_P : inclusion hB e * (PL * PR) = PL * PR)
    (hψ_inj : ∀ {M}, disentangleMap hA hB v M * PR = 0 → M = 0)
    {pL' : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ} (hpL'_proj : IsStarProjection pL')
    (hψ_P : disentangleMap hA hB v pL' * PR = PL * PR)
    (hψ_conj : ∀ M, disentangleMap hA hB v (pL' * M * pL') * PR =
      (PL * PR) * disentangleMap hA hB v M * (PL * PR))
    (hcorrA : ∀ O_A, ∃ c : ℂ, (PL * PR) * inclusion hA O_A * (PL * PR) = c • (PL * PR))
    (hcorrB : ∀ O_B, ∃ c : ℂ, (PL * PR) * inclusion hB O_B * (PL * PR) = c • (PL * PR)) :
    Module.finrank ℂ (LinearMap.range pL'.mulVecLin) ≤ 1 := by
  refine Submodule.finrank_le_one_of_isDetectable_kronecker ?_ ?_
  · intro O_A; obtain ⟨c, hc⟩ := hcorrA O_A
    refine (isDetectable_range_iff hpL'_proj _).2 ⟨c, sub_eq_zero.1 (hψ_inj ?_)⟩
    rw [map_sub, map_smul, Matrix.sub_mul, Matrix.smul_mul, hψ_conj, hψ_P,
      disentangleMap_kronecker_one, hv_sum,
      show (PL * PR) * (inclusion hA O_A * inclusion hB e) * (PL * PR) =
        (PL * PR) * inclusion hA O_A * (inclusion hB e * (PL * PR)) by simp only [Matrix.mul_assoc],
      he_P, hc, sub_self]
  · intro N; obtain ⟨c, hc⟩ := hcorrB (∑ i, ∑ j, N i j • (v i * (v j)ᴴ))
    refine (isDetectable_range_iff hpL'_proj _).2 ⟨c, sub_eq_zero.1 (hψ_inj ?_)⟩
    rw [map_sub, map_smul, Matrix.sub_mul, Matrix.smul_mul, hψ_conj, hψ_P,
      disentangleMap_one_kronecker, hc, sub_self]

/-- Conjugation identity for `disentangleMap` with a compressed projection `pL'`. -/
private theorem disentangle_conj_eq {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hd : Disjoint A B)
    {PL PR : Matrix (Λ → S) (Λ → S) ℂ} (hPR : IsStarProjection PR) (hcomm_LR : Commute PL PR)
    {f : Matrix (↥B → S) (↥B → S) ℂ} (hf : IsStarProjection f)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0)
    (hψ_comm_PR : ∀ M, Commute (disentangleMap hA hB v M) PR)
    {pL' : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ}
    (hψ_P : disentangleMap hA hB v pL' * PR = PL * PR)
    (M : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ) :
    disentangleMap hA hB v (pL' * M * pL') * PR =
      (PL * PR) * disentangleMap hA hB v M * (PL * PR) := by
  have hPR_P : PR * (PL * PR) = PL * PR := by
    rw [← Matrix.mul_assoc, hcomm_LR.symm.eq, Matrix.mul_assoc, hPR.isIdempotentElem.eq]
  calc disentangleMap hA hB v (pL' * M * pL') * PR
      = disentangleMap hA hB v pL' * disentangleMap hA hB v M *
          (disentangleMap hA hB v pL' * PR) := by
          rw [disentangleMap_mul hA hB hd hf hv_orth, disentangleMap_mul hA hB hd hf hv_orth,
            mul_assoc]
    _ = disentangleMap hA hB v pL' * disentangleMap hA hB v M * (PR * (PL * PR)) := by
          rw [hψ_P, hPR_P]
    _ = (disentangleMap hA hB v pL' * PR) * disentangleMap hA hB v M * (PL * PR) := by
          simp only [mul_assoc]
          rw [← mul_assoc (disentangleMap hA hB v M) PR (PL * PR), (hψ_comm_PR M).eq, mul_assoc]
    _ = (PL * PR) * disentangleMap hA hB v M * (PL * PR) := by rw [hψ_P]

/-- Constructing `pL'` with `disentangleMap hA hB v pL' = inclusion hB e * inclusion pL`. -/
private theorem exists_disentangleMap_eq_central_mul {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) (pL : Matrix (↥(A ∪ B) → S) (↥(A ∪ B) → S) ℂ)
    {𝒜 : StarSubalgebra ℂ (Matrix (↥B → S) (↥B → S) ℂ)}
    (hslice_mem : ∀ σA τA, sliceB hd pL σA τA ∈ 𝒜)
    {e f : Matrix (↥B → S) (↥B → S) ℂ} (he : 𝒜.IsMinimalCentralProj e) (hf : 𝒜.IsMinimalProj f)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ} (hv_mem : ∀ i, v i ∈ 𝒜)
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) (hv_sum : ∑ i, v i * (v i)ᴴ = e) :
    ∃ pL' : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ,
      disentangleMap hA hB v pL' = inclusion hB e * inclusion (Finset.union_subset hA hB) pL := by
  have hcorner (σA τA : ↥A → S) (i j : Fin k) :
      ∃ c : ℂ, (v i)ᴴ * sliceB hd pL σA τA * v j = c • f := by
    obtain ⟨c, hc⟩ := 𝒜.exists_smul_eq_of_isMinimalProj hf
      (𝒜.mul_mem (𝒜.mul_mem (𝒜.star_mem' (hv_mem i)) (hslice_mem σA τA)) (hv_mem j))
    exact ⟨c, by
      have h1 : f * ((v i)ᴴ * sliceB hd pL σA τA * v j) = (v i)ᴴ * sliceB hd pL σA τA * v j := by
        simp only [← Matrix.mul_assoc, star_partialIsometry_mul_left hf.2.1 hv_orth i]
      have h2 : ((v i)ᴴ * sliceB hd pL σA τA * v j) * f = (v i)ᴴ * sliceB hd pL σA τA * v j := by
        simp only [Matrix.mul_assoc, partialIsometry_mul_right hf.2.1 hv_orth j]
      rw [← hc, show star (v i) = (v i)ᴴ from rfl, h1, h2]⟩
  choose cL hcL using hcorner
  refine ⟨fun p q => cL p.1 q.1 p.2 q.2, ?_⟩
  rw [inclusion_eq_sum_single_mul_sliceB hA hB hd pL, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun σA _ => by
    rw [Matrix.mul_sum]; refine Finset.sum_congr rfl fun τA _ => ?_
    rw [← Matrix.mul_assoc, (commute_inclusion_inclusion hB hA hd.symm e _).eq, Matrix.mul_assoc,
      ← map_mul, central_mul_sliceB_eq 𝒜 he hf hv_orth hv_sum (hslice_mem σA τA) (hcL σA τA),
      map_sum, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_sum, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Matrix.mul_smul]

/-- Given `PL = inclusion (A ∪ B) pL` and `PR` commuting with `A` and `PL`, `pL` compresses via
`disentangleMap` to a projection `pL'` on `(↥A → S) × Fin k` whose range has dimension `≤ 1`. -/
private theorem disentangle_compress_proj {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) {pL : Matrix (↥(A ∪ B) → S) (↥(A ∪ B) → S) ℂ} (hpL : IsStarProjection pL)
    {PR : Matrix (Λ → S) (Λ → S) ℂ} (hPR : IsStarProjection PR)
    (hcomm_LR : Commute (inclusion (Finset.union_subset hA hB) pL) PR)
    {𝒜 : StarSubalgebra ℂ (Matrix (↥B → S) (↥B → S) ℂ)}
    (hslice_mem : ∀ σA τA, sliceB hd pL σA τA ∈ 𝒜)
    {e f : Matrix (↥B → S) (↥B → S) ℂ} (he : 𝒜.IsMinimalCentralProj e) (hf : 𝒜.IsMinimalProj f)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_mem : ∀ i, v i ∈ 𝒜) (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0)
    (hv_sum : ∑ i, v i * (v i)ᴴ = e)
    (he_P : inclusion hB e * (inclusion (Finset.union_subset hA hB) pL * PR) =
      inclusion (Finset.union_subset hA hB) pL * PR)
    (hψ_comm_PR : ∀ M, Commute (disentangleMap hA hB v M) PR)
    (hψ_inj : ∀ {M}, disentangleMap hA hB v M * PR = 0 → M = 0)
    (hcent_comm_PL : Commute (inclusion hB e) (inclusion (Finset.union_subset hA hB) pL))
    (hcorrA : ∀ O_A, ∃ c : ℂ, (inclusion (Finset.union_subset hA hB) pL * PR) * inclusion hA O_A *
        (inclusion (Finset.union_subset hA hB) pL * PR) =
        c • (inclusion (Finset.union_subset hA hB) pL * PR))
    (hcorrB : ∀ O_B, ∃ c : ℂ, (inclusion (Finset.union_subset hA hB) pL * PR) * inclusion hB O_B *
        (inclusion (Finset.union_subset hA hB) pL * PR) =
        c • (inclusion (Finset.union_subset hA hB) pL * PR)) :
    ∃ pL' : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ,
      IsStarProjection pL' ∧
      disentangleMap hA hB v pL' * PR = inclusion (Finset.union_subset hA hB) pL * PR ∧
      (∀ M, disentangleMap hA hB v (pL' * M * pL') * PR =
        (inclusion (Finset.union_subset hA hB) pL * PR) * disentangleMap hA hB v M *
        (inclusion (Finset.union_subset hA hB) pL * PR)) ∧
      Module.finrank ℂ (LinearMap.range pL'.mulVecLin) ≤ 1 := by
  have hPL_proj : IsStarProjection (inclusion (Finset.union_subset hA hB) pL) :=
    ⟨by rw [IsIdempotentElem, ← map_mul, hpL.isIdempotentElem.eq],
     by rw [IsSelfAdjoint, ← map_star, hpL.isSelfAdjoint.star_eq]⟩
  obtain ⟨pL', hψ_pL'⟩ :=
    exists_disentangleMap_eq_central_mul hA hB hd pL hslice_mem he hf hv_mem hv_orth hv_sum
  have hψ_P : disentangleMap hA hB v pL' * PR = inclusion (Finset.union_subset hA hB) pL * PR := by
    rw [hψ_pL', Matrix.mul_assoc, he_P]
  have hpL'_proj := isStarProjection_of_disentangleMap_eq hA hB hd hPL_proj he.2.1 hf.2.1 hv_orth
    hcent_comm_PL hψ_inj hψ_pL'
  have hψ_conj := disentangle_conj_eq hA hB hd hPR hcomm_LR hf.2.1 hv_orth hψ_comm_PR hψ_P
  exact ⟨pL', hpL'_proj, hψ_P, hψ_conj,
    disentangle_compress_finrank_le_one hA hB hv_sum he_P hψ_inj hpL'_proj hψ_P hψ_conj
      hcorrA hcorrB⟩

/-- Nonvanishing of `inclusion hB f * PR` from `inclusion hB e * (PL * PR) = PL * PR ≠ 0`. -/
private theorem inclusion_minimal_mul_PR_ne_zero {B : Finset L} (hB : B ⊆ Λ)
    {PL PR : Matrix (Λ → S) (Λ → S) ℂ} (hP_ne : PL * PR ≠ 0)
    {𝒜 : StarSubalgebra ℂ (Matrix (↥B → S) (↥B → S) ℂ)}
    (h𝒜_comm_PR : ∀ a ∈ 𝒜, Commute (inclusion hB a) PR)
    {e f : Matrix (↥B → S) (↥B → S) ℂ} (hf : IsStarProjection f)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_mem : ∀ i, v i ∈ 𝒜) (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0)
    (hv_sum : ∑ i, v i * (v i)ᴴ = e)
    (he_comm_PL : Commute (inclusion hB e) PL)
    (he_P : inclusion hB e * (PL * PR) = PL * PR) :
    inclusion hB f * PR ≠ 0 := by
  intro h0
  have he_PR : inclusion hB e * PR = 0 := by
    rw [← hv_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hc : inclusion hB (v i)ᴴ * PR = PR * inclusion hB (v i)ᴴ := by
      simpa [star_eq_conjTranspose, map_star] using (h𝒜_comm_PR _ (𝒜.star_mem' (hv_mem i))).eq
    have hterm : inclusion hB (v i * (v i)ᴴ) * PR =
        inclusion hB (v i) * (inclusion hB f * PR) * inclusion hB (v i)ᴴ := by
      calc inclusion hB (v i * (v i)ᴴ) * PR
          = inclusion hB (v i * f) * (inclusion hB (v i)ᴴ * PR) := by
              rw [partialIsometry_mul_right hf hv_orth i]; simp [map_mul, Matrix.mul_assoc]
        _ = inclusion hB (v i) * (inclusion hB f * PR) * inclusion hB (v i)ᴴ := by
              rw [map_mul, hc]; simp only [Matrix.mul_assoc]
    rw [hterm, h0, Matrix.mul_zero, Matrix.zero_mul]
  exact hP_ne (by
    calc PL * PR = inclusion hB e * (PL * PR) := he_P.symm
      _ = PL * (inclusion hB e * PR) := by rw [← Matrix.mul_assoc, he_comm_PL.eq, Matrix.mul_assoc]
      _ = 0 := by rw [he_PR, Matrix.mul_zero])

/-- Expanding `inclusion hB (e * O_B * e)` into `ψ (1 ⊗ E_{ij})` times `𝒜`-commutant twirls. -/
private theorem inclusion_central_mul_ob_eq {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    {f e : Matrix (↥B → S) (↥B → S) ℂ} (hf : IsStarProjection f)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0)
    (hv_sum : ∑ i, v i * (v i)ᴴ = e) (O_B : Matrix (↥B → S) (↥B → S) ℂ) :
    inclusion hB e * inclusion hB O_B * inclusion hB e =
      ∑ i, ∑ j, disentangleMap hA hB v (1 ⊗ₖ Matrix.single i j (1 : ℂ)) *
        inclusion hB (∑ l : Fin k, v l * ((v i)ᴴ * O_B * v j) * (v l)ᴴ) := by
  have hψ_s (i j : Fin k) :
      disentangleMap hA hB v (1 ⊗ₖ Matrix.single i j (1 : ℂ)) = inclusion hB (v i * (v j)ᴴ) := by
    rw [disentangleMap_one_kronecker]; congr 1; simp [Matrix.single_apply, ite_and]
  simp_rw [hψ_s, ← map_mul, ← map_sum]; congr 1
  calc e * O_B * e = (∑ i, v i * (v i)ᴴ) * O_B * (∑ j, v j * (v j)ᴴ) := by rw [hv_sum]
    _ = ∑ i, ∑ j, v i * ((v i)ᴴ * O_B * v j) * (v j)ᴴ := by
          simp only [Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]; exact Finset.sum_comm
    _ = ∑ i, ∑ j, v i * (v j)ᴴ * (∑ l : Fin k, v l * ((v i)ᴴ * O_B * v j) * (v l)ᴴ) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            simp only [Matrix.mul_sum, Matrix.mul_assoc]
            rw [Finset.sum_eq_single j (fun l _ hl => by
                rw [← mul_assoc (v j)ᴴ (v l), hv_orth j l, ite_eq_right hl.symm]; simp) (by simp),
              ← Matrix.mul_assoc (v j)ᴴ (v j), hv_orth j j, ite_eq_left rfl,
              show f * ((v i)ᴴ * (O_B * (v j * (v j)ᴴ))) = (v i)ᴴ * (O_B * (v j * (v j)ᴴ)) by
                simp only [← Matrix.mul_assoc, star_partialIsometry_mul_left hf hv_orth i]]

omit [DecidableEq S] in
/-- Sandwiching `ψ (O_A ⊗ E_{ij}) * inclusion hB T` by `P = PL * PR` yields `cM * cT • P`. -/
private theorem disentangle_sandwich_term {PL PR X T : Matrix (Λ → S) (Λ → S) ℂ}
    (hPL : IsStarProjection PL) (hPR : IsStarProjection PR)
    (hcomm_LR : Commute PL PR) (hcomm_X_PR : Commute X PR) (hcomm_T_PL : Commute T PL)
    {cM cT : ℂ} (hM : (PL * PR) * X * (PL * PR) = cM • (PL * PR))
    (hT : (PL * PR) * T * (PL * PR) = cT • (PL * PR)) :
    (PL * PR) * (X * T) * (PL * PR) = (cM * cT) • (PL * PR) := by
  let P := PL * PR
  have hP_PL : P * PL = P := by
    calc P * PL = PL * (PL * PR) := by rw [Matrix.mul_assoc, hcomm_LR.symm.eq]
      _ = P := by rw [← Matrix.mul_assoc, hPL.isIdempotentElem.eq]
  have hP_PR : P * PR = P := by rw [Matrix.mul_assoc, hPR.isIdempotentElem.eq]
  calc P * (X * T) * P
      = P * X * (PL * (T * PR)) := by
          rw [Matrix.mul_assoc P, Matrix.mul_assoc X, show T * (PL * PR) = PL * (T * PR) by
            rw [← Matrix.mul_assoc, hcomm_T_PL.eq, Matrix.mul_assoc], ← Matrix.mul_assoc P]
    _ = (P * X * (PR * PL)) * (T * PR) := by
          rw [← Matrix.mul_assoc (P * X) PL, show P * X * PL = P * X * (PR * PL) by
            calc P * X * PL = (P * PR) * X * PL := by rw [hP_PR]
              _ = P * X * (PR * PL) := by
                    rw [mul_assoc P PR, hcomm_X_PR.symm.eq]; simp only [mul_assoc]]
    _ = (P * X * P) * (T * PR) := by rw [hcomm_LR.symm.eq]
    _ = cM • (P * (T * PR)) := by rw [hM, Matrix.smul_mul, Matrix.mul_assoc]
    _ = cM • (P * T * P) := by
          congr 1; calc P * (T * PR) = (P * PL) * (T * PR) := by rw [hP_PL]
            _ = P * T * P := by
                  rw [Matrix.mul_assoc P PL, ← Matrix.mul_assoc PL T, hcomm_T_PL.symm.eq]
                  simp only [Matrix.mul_assoc, P]
    _ = (cM * cT) • P := by rw [hT, smul_smul]

/-- Final expansion of `P * (inclusion hA O_A * inclusion hB O_B) * P` from the compressed
projection `pL'` and the commutant twirls `T i j`. -/
private theorem disentangle_prod_detectable {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) {PL PR : Matrix (Λ → S) (Λ → S) ℂ}
    (hPL : IsStarProjection PL) (hPR : IsStarProjection PR) (hcomm_LR : Commute PL PR)
    {e f : Matrix (↥B → S) (↥B → S) ℂ} (hf : IsStarProjection f)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) (hv_sum : ∑ i, v i * (v i)ᴴ = e)
    (he_P : inclusion hB e * (PL * PR) = PL * PR) (he_comm_P : Commute (inclusion hB e) (PL * PR))
    (hψ_comm_PR : ∀ M, Commute (disentangleMap hA hB v M) PR)
    {pL' : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ}
    (hψ_P : disentangleMap hA hB v pL' * PR = PL * PR)
    (hψ_conj : ∀ M, disentangleMap hA hB v (pL' * M * pL') * PR =
      (PL * PR) * disentangleMap hA hB v M * (PL * PR))
    (hdim_le : Module.finrank ℂ (LinearMap.range pL'.mulVecLin) ≤ 1)
    (hpL'_proj : IsStarProjection pL') (O_A : Matrix (↥A → S) (↥A → S) ℂ)
    (O_B : Matrix (↥B → S) (↥B → S) ℂ)
    (hcomm_T_PL : ∀ i j : Fin k,
      Commute (inclusion hB (∑ l : Fin k, v l * ((v i)ᴴ * O_B * v j) * (v l)ᴴ)) PL)
    (hcorrB : ∀ O_B', ∃ c : ℂ, (PL * PR) * inclusion hB O_B' * (PL * PR) = c • (PL * PR)) :
    ∃ c : ℂ, (PL * PR) * (inclusion hA O_A * inclusion hB O_B) * (PL * PR) = c • (PL * PR) := by
  let P := PL * PR; let ψ := disentangleMap hA hB v
  let T (i j : Fin k) := ∑ l : Fin k, v l * ((v i)ᴴ * O_B * v j) * (v l)ᴴ
  have hψ_mul := disentangleMap_mul hA hB hd hf hv_orth
  choose cM hcM using fun i j => (isDetectable_range_iff hpL'_proj _).1
    (Submodule.isDetectable_of_finrank_le_one hdim_le (O_A ⊗ₖ single i j (1 : ℂ)))
  choose cT hcT using fun i j => hcorrB (T i j)
  refine ⟨∑ i, ∑ j, cM i j * cT i j, ?_⟩
  have hO_absorb (i j : Fin k) : inclusion hA O_A * ψ (1 ⊗ₖ single i j 1) =
      ψ (O_A ⊗ₖ single i j 1) := by
    have h1 : inclusion hB e * ψ (1 ⊗ₖ single i j 1) = ψ (1 ⊗ₖ single i j 1) := by
      rw [← hv_sum, ← disentangleMap_one hA hB v, ← hψ_mul, one_mul]
    rw [← h1, ← mul_assoc, show inclusion hA O_A * inclusion hB e = ψ (O_A ⊗ₖ 1) by
        rw [disentangleMap_kronecker_one, hv_sum], ← hψ_mul, ← mul_kronecker_mul, mul_one, one_mul]
  have hL : P * inclusion hA O_A = P * inclusion hA O_A * inclusion hB e := by
    conv_lhs => rw [← (show P * inclusion hB e = P by rw [← he_comm_P.eq, he_P])]
    rw [mul_assoc P, (commute_inclusion_inclusion hB hA hd.symm _ _).eq, ← mul_assoc]
  have hR : inclusion hB O_B * P = inclusion hB O_B * (inclusion hB e * P) :=
    congrArg (inclusion hB O_B * ·) he_P.symm
  have hterm (i j : Fin k) :
      P * (ψ (O_A ⊗ₖ single i j 1) * inclusion hB (T i j)) * P = (cM i j * cT i j) • P :=
    disentangle_sandwich_term hPL hPR hcomm_LR (hψ_comm_PR _) (hcomm_T_PL i j)
      (by rw [← hψ_conj, hcM i j, map_smul, Matrix.smul_mul, hψ_P]) (hcT i j)
  calc P * (inclusion hA O_A * inclusion hB O_B) * P
      = P * (inclusion hA O_A * (inclusion hB e * inclusion hB O_B * inclusion hB e)) * P := by
          simp only [mul_assoc] at hL hR ⊢; rw [← hR, ← mul_assoc P, hL]; simp only [mul_assoc]
    _ = ∑ i, ∑ j, P * (ψ (O_A ⊗ₖ single i j 1) * inclusion hB (T i j)) * P := by
          rw [inclusion_central_mul_ob_eq hA hB hf hv_orth hv_sum O_B]
          simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc (inclusion hA O_A)]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hO_absorb]
    _ = (∑ i, ∑ j, cM i j * cT i j) • P := by simp_rw [hterm, ← Finset.sum_smul]

/-- Core compression step for adjacent-boundary enlargement: given `PL = inclusion (A ∪ B) pL` and
`PR` commuting with `A` and `PL`, every product `inclusion hA O_A * inclusion hB O_B` is detectable
on the range of `PL * PR`. -/
private theorem disentangle_core {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hd : Disjoint A B)
    {pL : Matrix (↥(A ∪ B) → S) (↥(A ∪ B) → S) ℂ} (hpL : IsStarProjection pL)
    {PR : Matrix (Λ → S) (Λ → S) ℂ} (hPR : IsStarProjection PR)
    (hPR_commA : ∀ O_A : Matrix (↥A → S) (↥A → S) ℂ, Commute (inclusion hA O_A) PR)
    (hcomm_LR : Commute (inclusion (Finset.union_subset hA hB) pL) PR)
    (hP_ne : inclusion (Finset.union_subset hA hB) pL * PR ≠ 0)
    (hcorrA : ∀ O_A, ∃ c : ℂ, (inclusion (Finset.union_subset hA hB) pL * PR) * inclusion hA O_A *
        (inclusion (Finset.union_subset hA hB) pL * PR) =
        c • (inclusion (Finset.union_subset hA hB) pL * PR))
    (hcorrB : ∀ O_B, ∃ c : ℂ, (inclusion (Finset.union_subset hA hB) pL * PR) * inclusion hB O_B *
        (inclusion (Finset.union_subset hA hB) pL * PR) =
        c • (inclusion (Finset.union_subset hA hB) pL * PR))
    (O_A : Matrix (↥A → S) (↥A → S) ℂ) (O_B : Matrix (↥B → S) (↥B → S) ℂ) :
    ∃ c : ℂ, (inclusion (Finset.union_subset hA hB) pL * PR) *
      (inclusion hA O_A * inclusion hB O_B) * (inclusion (Finset.union_subset hA hB) pL * PR) =
      c • (inclusion (Finset.union_subset hA hB) pL * PR) := by
  let PL := inclusion (Finset.union_subset hA hB) pL
  have hPL_proj : IsStarProjection PL :=
    ⟨by rw [IsIdempotentElem, ← map_mul, hpL.isIdempotentElem.eq],
     by rw [IsSelfAdjoint, ← map_star, hpL.isSelfAdjoint.star_eq]⟩
  have hP_proj : IsStarProjection (PL * PR) :=
    ⟨hPL_proj.isIdempotentElem.mul_of_commute hcomm_LR hPR.isIdempotentElem,
     by rw [IsSelfAdjoint, star_mul, hPL_proj.isSelfAdjoint.star_eq,
       hPR.isSelfAdjoint.star_eq, hcomm_LR.symm.eq]⟩
  let 𝒜 : StarSubalgebra ℂ (Matrix (↥B → S) (↥B → S) ℂ) :=
    StarAlgebra.adjoin ℂ (Set.range fun p : (↥A → S) × (↥A → S) => sliceB hd pL p.1 p.2)
  have hslice_mem (σA τA) : sliceB hd pL σA τA ∈ 𝒜 := StarAlgebra.subset_adjoin ℂ _ ⟨(σA, τA), rfl⟩
  have h𝒜_comm_PR : ∀ a ∈ 𝒜, Commute (inclusion hB a) PR := fun a ha =>
    (StarAlgebra.adjoin_le (S := commuteSubalgebra hB PR hPR.isSelfAdjoint) (by
      rintro _ ⟨⟨σA, τA⟩, rfl⟩
      exact commute_sliceB_of_commute_inclusion hA hB hd pL hPR_commA hcomm_LR σA τA)) ha
  have hcomm_𝒜_PL {x} (hx : ∀ a ∈ 𝒜, Commute x a) : Commute (inclusion hB x) PL := by
    rw [show PL = inclusion _ pL from rfl, inclusion_eq_sum_single_mul_sliceB hA hB hd pL]
    exact Commute.sum_right _ _ _ fun σA _ => Commute.sum_right _ _ _ fun τA _ =>
      (commute_inclusion_inclusion hB hA hd.symm x _).mul_right
        (by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, (hx _ (hslice_mem σA τA)).eq])
  obtain ⟨e, he, he_P⟩ := exists_minimal_centralProj_mul_eq hB 𝒜 hP_proj hP_ne
    (fun he => (hcomm_𝒜_PL he.2.2.2.1).mul_right (h𝒜_comm_PR _ he.1)) hcorrB
  obtain ⟨f, hf, hfe⟩ := 𝒜.exists_minimal_isStarProjection_le he.1 he.2.1 he.2.2.1
  obtain ⟨k, v, _, hv_mem, hv_orth, hv_sum⟩ :=
    𝒜.exists_partialIsometry_of_isMinimalCentralProj he hf hfe
  have hψ_comm_PR (M) : Commute (disentangleMap hA hB v M) PR :=
    Commute.sum_left _ _ _ fun _ _ => Commute.sum_left _ _ _ fun _ _ =>
      Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
        ((hPR_commA _).mul_left
          (h𝒜_comm_PR _ (𝒜.mul_mem (hv_mem i) (𝒜.star_mem' (hv_mem j))))).smul_left _
  have hψ_inj {M} (hM : disentangleMap hA hB v M * PR = 0) : M = 0 :=
    disentangleMap_mul_PR_eq_zero hA hB hd hPR_commA hf.2.1 hv_orth
      (fun i => h𝒜_comm_PR _ (hv_mem i))
      (inclusion_minimal_mul_PR_ne_zero hB hP_ne h𝒜_comm_PR hf.2.1 hv_mem hv_orth hv_sum
        (hcomm_𝒜_PL he.2.2.2.1) he_P) hM
  obtain ⟨pL', hpL'_proj, hψ_P, hψ_conj, hdim_le⟩ :=
    disentangle_compress_proj hA hB hd hpL hPR hcomm_LR hslice_mem he hf hv_mem hv_orth hv_sum
      he_P hψ_comm_PR hψ_inj (hcomm_𝒜_PL he.2.2.2.1) hcorrA hcorrB
  exact disentangle_prod_detectable hA hB hd hPL_proj hPR hcomm_LR hf.2.1 hv_orth hv_sum he_P
    ((hcomm_𝒜_PL he.2.2.2.1).mul_right (h𝒜_comm_PR _ he.1)) hψ_comm_PR hψ_P hψ_conj hdim_le
    hpL'_proj O_A O_B (fun i j => hcomm_𝒜_PL fun a ha =>
      (commute_twirl_𝒜 𝒜 he hf hfe hv_mem hv_orth hv_sum O_B i j ha).symm) hcorrB

/-- **Adjacent-boundary enlargement theorem** for commuting-projector codes: if `A` and `B` are
disjoint erasure-correctable regions and every projector overlapping `A` is supported inside
`A ∪ B`, then `A ∪ B` is erasure-correctable. This does not prove the boundary-supported unitary
factorization of BPT Lemma 1. -/
theorem isCorrectable_union_of_separates {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) (hsep : ∀ a, ¬ Disjoint (supp a) A → supp a ⊆ A ∪ B)
    (hcorrA : F.codeSpace.IsCorrectable (inclusion (S := S) (R := ℂ) hA))
    (hcorrB : F.codeSpace.IsCorrectable (inclusion (S := S) (R := ℂ) hB)) :
    F.codeSpace.IsCorrectable (inclusion (S := S) (R := ℂ) (Finset.union_subset hA hB)) := by
  by_cases hP0 : F.globalProj = 0
  · rw [isCorrectable_inclusion_iff]
    exact fun _ => (F.isDetectable_codeSpace_iff _).2 ⟨0, by simp [hP0]⟩
  rw [isCorrectable_inclusion_iff] at hcorrA hcorrB
  classical
  let sA : Finset ι := Finset.univ.filter fun a => ¬ Disjoint (supp a) A
  let sR : Finset ι := Finset.univ \ sA
  have hPeq : F.globalProj = F.subProj sA * F.subProj sR := by
    unfold globalProj
    have hu : (Finset.univ : Finset ι) = sA ∪ sR := by ext a; simp [sR]
    rw [hu, F.subProj_union_of_disjoint Finset.disjoint_sdiff]
  have hPR_comm (O_A : Matrix (↥A → S) (↥A → S) ℂ) : Commute (inclusion hA O_A) (F.subProj sR) :=
    (F.commute_subProj_inclusion hA (fun a ha => by
      simp only [sR, Finset.mem_sdiff, Finset.mem_univ, true_and, sA, Finset.mem_filter,
        not_not] at ha; exact ha) O_A).symm
  obtain ⟨pL, hpL, hpL_eq⟩ := F.exists_inclusion_subProj (Finset.union_subset hA hB)
    fun a ha => hsep a (Finset.mem_filter.1 ha).2
  have hP_eq' : F.globalProj = inclusion (Finset.union_subset hA hB) pL * F.subProj sR := by
    rw [hPeq, hpL_eq]
  refine isCorrectable_union_of_mul F.codeSpace hA hB hd fun O_A O_B =>
    (F.isDetectable_codeSpace_iff _).2 ?_
  rw [hP_eq']
  exact disentangle_core hA hB hd hpL (F.isStarProjection_subProj sR) hPR_comm
    (by rw [← hpL_eq]; exact F.commute_subProj sA sR) (by rw [← hP_eq']; exact hP0)
    (fun O => by rw [← hP_eq']; exact (F.isDetectable_codeSpace_iff _).1 (hcorrA O))
    (fun O => by rw [← hP_eq']; exact (F.isDetectable_codeSpace_iff _).1 (hcorrB O))
    O_A O_B

/-- External-boundary enlargement corollary: if `A` and its external boundary `extBoundary supp A`
are both erasure-correctable, then so is `A ∪ extBoundary supp A`. -/
theorem isCorrectable_union_extBoundary {A : Finset L} (hA : A ⊆ Λ)
    (hcorrA : F.codeSpace.IsCorrectable (inclusion (S := S) (R := ℂ) hA))
    (hcorrB : F.codeSpace.IsCorrectable
      (inclusion (S := S) (R := ℂ) (extBoundary_subset F.supp_subset A))) :
    F.codeSpace.IsCorrectable (inclusion (S := S) (R := ℂ)
      (Finset.union_subset hA (extBoundary_subset F.supp_subset A))) :=
  F.isCorrectable_union_of_separates hA (extBoundary_subset F.supp_subset A)
    (disjoint_extBoundary supp A)
    (fun _ h => supp_subset_union_extBoundary h) hcorrA hcorrB

end Global

end CommutingProjectorFamily

end TauCeti.QuantumSpin
