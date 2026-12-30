/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Cleaning.CommutingProjector
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Algebra.Star.Matrix.Units
import TauCeti.Algebra.Star.PartialIsometry
import TauCeti.Analysis.CStarAlgebra.Matrix.StarSubalgebra
import TauCeti.Data.Finset.Pi
import TauCeti.Data.Matrix.Basis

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
  rw [show inclusion (Finset.union_subset hA hB) p = ∑ σ, ∑ τ, p σ τ •
      inclusion (Finset.union_subset hA hB) (Matrix.single σ τ (1 : ℂ)) from
    (inclusion (Finset.union_subset hA hB)).toAlgHom.toLinearMap.apply_eq_sum_sum_smul_single p,
    ← e.sum_comp, Fintype.sum_prod_type]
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
          rw [show inclusion hB (sliceB hd p σA τA) = ∑ σB, ∑ τB, sliceB hd p σA τA σB τB •
              inclusion hB (Matrix.single σB τB (1 : ℂ)) from
            (inclusion hB).toAlgHom.toLinearMap.apply_eq_sum_sum_smul_single
              (sliceB hd p σA τA), Matrix.mul_sum]
          refine Finset.sum_congr rfl fun σB _ => ?_
          rw [Matrix.mul_sum]
          exact Finset.sum_congr rfl fun τB _ => by rw [Matrix.mul_smul]; rfl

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
    simp_rw [hsingle, ← Finset.sum_mul, ← map_sum, Matrix.sum_single_one, map_one, Matrix.one_mul]
  rw [hL]
  exact Commute.sum_left _ _ _ fun a _ => ((hPR_comm _).mul_left hcomm).mul_left (hPR_comm _)

/-- The matrix-unit family on `(↥A → S) × Fin k` built from partial isometries
`v : Fin k → Matrix (↥B → S) _ ℂ`. -/
private def disentangleUnits {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    {k : ℕ} (v : Fin k → Matrix (↥B → S) (↥B → S) ℂ)
    (p q : (↥A → S) × Fin k) : Matrix (Λ → S) (Λ → S) ℂ :=
  inclusion hA (Matrix.single p.1 q.1 (1 : ℂ)) * inclusion hB (v p.2 * (v q.2)ᴴ)

private theorem isStarMatrixUnits_disentangleUnits {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) {k : ℕ} {f : Matrix (↥B → S) (↥B → S) ℂ} (hf : IsStarProjection f)
    {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) :
    TauCeti.IsStarMatrixUnits (disentangleUnits hA hB v) := by
  have hpi (i : Fin k) : IsStarPartialIsometry (v i) :=
    .of_star_mul_self_eq hf (by simpa [star_eq_conjTranspose] using hv_orth i i)
  have hmul (p q r s : (↥A → S) × Fin k) :
      disentangleUnits hA hB v p q * disentangleUnits hA hB v r s =
        inclusion hA (Matrix.single p.1 q.1 (1 : ℂ) * Matrix.single r.1 s.1 (1 : ℂ)) *
        inclusion hB (v p.2 * ((v q.2)ᴴ * v r.2) * (v s.2)ᴴ) := by
    simp only [disentangleUnits, map_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (inclusion hB (v q.2)ᴴ) (inclusion hA _),
        (commute_inclusion_inclusion hB hA hd.symm _ _).eq,
        Matrix.mul_assoc (inclusion hA _),
        ← Matrix.mul_assoc (inclusion hB (v p.2)) (inclusion hA _),
        (commute_inclusion_inclusion hB hA hd.symm _ _).eq]
    simp only [Matrix.mul_assoc]
  refine ⟨fun p q r => ?_, fun p q r s hne => ?_, fun p q => ?_⟩
  · rw [hmul, Matrix.single_mul_single_same, one_mul, hv_orth q.2 q.2, ite_eq_left rfl,
      show v p.2 * f = v p.2 by
        simpa [star_eq_conjTranspose, hv_orth p.2 p.2] using (hpi p.2).mul_star_mul_self_assoc]
    rfl
  · rw [hmul, hv_orth q.2 r.2]
    by_cases h1 : q.1 = r.1
    · have h2 : q.2 ≠ r.2 := fun h2 => hne (Prod.ext h1 h2)
      simp [h2]
    · simp [Matrix.single_mul_single_of_ne (1 : ℂ) p.1 q.1 r.1 h1 1]
  · simp only [disentangleUnits, star_mul, ← map_star, star_eq_conjTranspose,
      conjTranspose_single, star_one, conjTranspose_conjTranspose]
    exact (commute_inclusion_inclusion hB hA hd.symm _ _).eq

private theorem matrixHom_kronecker_one {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hunits : TauCeti.IsStarMatrixUnits (disentangleUnits hA hB v))
    (O_A : Matrix (↥A → S) (↥A → S) ℂ) :
    hunits.matrixHom ℂ (O_A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) =
      inclusion hA O_A * inclusion hB (∑ i, v i * (v i)ᴴ) := by
  simp only [TauCeti.IsStarMatrixUnits.matrixHom_apply, Fintype.sum_prod_type, disentangleUnits,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  conv_rhs =>
    rw [show inclusion hA O_A = ∑ σA, ∑ τA, O_A σA τA • inclusion hA (Matrix.single σA τA (1 : ℂ))
      from (inclusion hA).toAlgHom.toLinearMap.apply_eq_sum_sum_smul_single O_A, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σA _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τA _ => ?_
  rw [Matrix.smul_mul, map_sum, Finset.mul_sum, Finset.smul_sum]

private theorem matrixHom_one_kronecker {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hunits : TauCeti.IsStarMatrixUnits (disentangleUnits hA hB v))
    (N : Matrix (Fin k) (Fin k) ℂ) :
    hunits.matrixHom ℂ ((1 : Matrix (↥A → S) (↥A → S) ℂ) ⊗ₖ N) =
      inclusion hB (∑ i, ∑ j, N i j • (v i * (v j)ᴴ)) := by
  simp only [TauCeti.IsStarMatrixUnits.matrixHom_apply, Fintype.sum_prod_type, disentangleUnits,
    kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul]
  calc ∑ σA, ∑ i, ∑ τA, ∑ j,
        (if σA = τA then
          N i j • (inclusion hA (single σA τA 1) * inclusion hB (v i * (v j)ᴴ)) else 0)
      = ∑ σA, inclusion hA (Matrix.single σA σA 1) *
          inclusion hB (∑ i, ∑ j, N i j • (v i * (v j)ᴴ)) := by
          refine Finset.sum_congr rfl fun σA _ => ?_
          rw [Finset.sum_comm, Finset.sum_eq_single σA]
          · simp only [↓reduceIte, map_sum, Matrix.mul_sum, map_smul, Matrix.mul_smul]
          · intro τA _ hτA; simp [hτA.symm]
          · simp
    _ = inclusion hB (∑ i, ∑ j, N i j • (v i * (v j)ᴴ)) := by
          rw [← Finset.sum_mul, ← map_sum, Matrix.sum_single_one, map_one, Matrix.one_mul]

private theorem matrixHom_one {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hunits : TauCeti.IsStarMatrixUnits (disentangleUnits hA hB v)) :
    hunits.matrixHom ℂ 1 = inclusion hB (∑ i, v i * (v i)ᴴ) := by
  rw [Matrix.one_kronecker_one.symm, matrixHom_one_kronecker]
  congr 1; simp [Matrix.one_apply]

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

/-- Nonvanishing of each diagonal matrix unit multiplied by `PR` when `inclusion hB f * PR ≠ 0`. -/
private theorem disentangleUnits_diag_mul_PR_ne_zero {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) {PR : Matrix (Λ → S) (Λ → S) ℂ}
    (hPR_commA : ∀ O_A : Matrix (↥A → S) (↥A → S) ℂ, Commute (inclusion hA O_A) PR)
    {k : ℕ} {f : Matrix (↥B → S) (↥B → S) ℂ} (hf : IsStarProjection f)
    {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0)
    (hv_comm_PR : ∀ i, Commute (inclusion hB (v i)) PR)
    (hf_PR_ne : inclusion hB f * PR ≠ 0) (p : (↥A → S) × Fin k) :
    disentangleUnits hA hB v p p * PR ≠ 0 := fun h0 => by
  have hkill (a : ↥A → S) :
      inclusion hA (Matrix.single a a (1 : ℂ)) * (inclusion hB f * PR) = 0 := by
    have hAB (X : Matrix (↥A → S) (↥A → S) ℂ) (Y : Matrix (↥B → S) (↥B → S) ℂ) :
        inclusion hB Y * inclusion hA X = inclusion hA X * inclusion hB Y :=
      (commute_inclusion_inclusion hB hA hd.symm Y X).eq
    have := congrArg (fun X =>
        (inclusion hA (Matrix.single a p.1 (1 : ℂ)) * inclusion hB (v p.2)ᴴ) *
        X * (inclusion hA (Matrix.single p.1 a (1 : ℂ)) * inclusion hB (v p.2))) h0
    simp only [disentangleUnits, Matrix.mul_zero, Matrix.zero_mul, map_mul,
      Matrix.mul_assoc] at this
    rw [← mul_assoc (inclusion hB (v p.2)ᴴ) (inclusion hA (single p.1 p.1 (1 : ℂ))), hAB,
        mul_assoc, ← mul_assoc PR (inclusion hA (single p.1 a (1 : ℂ))), (hPR_commA _).symm.eq,
        mul_assoc, ← mul_assoc (inclusion hB (v p.2)ᴴ) (inclusion hA (single p.1 a (1 : ℂ))), hAB,
        mul_assoc, ← mul_assoc (inclusion hB (v p.2)) (inclusion hA (single p.1 a (1 : ℂ))), hAB,
        mul_assoc, ← mul_assoc (inclusion hB (v p.2)ᴴ) (inclusion hA (single p.1 a (1 : ℂ))),
        hAB] at this
    simp only [Matrix.mul_assoc] at this
    rw [← mul_assoc (inclusion hB (v p.2)ᴴ) PR, mul_assoc (inclusion hB (v p.2)ᴴ) PR,
        ← (hv_comm_PR p.2).eq] at this
    have hA_prod : inclusion hA (single a p.1 (1 : ℂ)) *
        (inclusion hA (single p.1 p.1 (1 : ℂ)) * inclusion hA (single p.1 a (1 : ℂ))) =
        inclusion hA (single a a (1 : ℂ)) := by
      simp only [← map_mul, single_mul_single_same, one_mul]
    have hB_prod : inclusion hB (v p.2)ᴴ *
        (inclusion hB (v p.2) * (inclusion hB (v p.2)ᴴ * inclusion hB (v p.2))) =
        inclusion hB f := by
      simp only [← map_mul, ← mul_assoc, hv_orth p.2 p.2, ↓reduceIte, hf.isIdempotentElem.eq]
    have hB_prod' : inclusion hB (v p.2)ᴴ *
        (inclusion hB (v p.2) * (inclusion hB (v p.2)ᴴ * (inclusion hB (v p.2) * PR))) =
        inclusion hB f * PR := by
      simpa only [Matrix.mul_assoc] using congrArg (· * PR) hB_prod
    have hA_prod' : inclusion hA (single a p.1 (1 : ℂ)) *
        (inclusion hA (single p.1 p.1 (1 : ℂ)) *
          (inclusion hA (single p.1 a (1 : ℂ)) * (inclusion hB f * PR))) =
        inclusion hA (single a a (1 : ℂ)) * (inclusion hB f * PR) := by
      simpa only [Matrix.mul_assoc] using congrArg (· * (inclusion hB f * PR)) hA_prod
    rwa [hB_prod', hA_prod'] at this
  exact hf_PR_ne (by
    calc inclusion hB f * PR = inclusion hA 1 * (inclusion hB f * PR) := by rw [map_one, one_mul]
      _ = ∑ a, inclusion hA (single a a (1 : ℂ)) * (inclusion hB f * PR) := by
            rw [← Matrix.sum_single_one, map_sum, Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun a _ => hkill a)

/-- Injectivity of `M ↦ hunits.matrixHom ℂ M * PR` when `inclusion hB f * PR ≠ 0`, deduced from
`TauCeti.IsStarMatrixUnits.matrixHom_injective` on the multiplied matrix-unit family. -/
private theorem matrixHom_mul_PR_eq_zero {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) {PR : Matrix (Λ → S) (Λ → S) ℂ} (hPR : IsStarProjection PR)
    (hPR_commA : ∀ O_A : Matrix (↥A → S) (↥A → S) ℂ, Commute (inclusion hA O_A) PR)
    {k : ℕ} {f : Matrix (↥B → S) (↥B → S) ℂ} (hf : IsStarProjection f)
    {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0)
    (hv_comm_PR : ∀ i, Commute (inclusion hB (v i)) PR)
    (hunits : TauCeti.IsStarMatrixUnits (disentangleUnits hA hB v))
    (hf_PR_ne : inclusion hB f * PR ≠ 0)
    {M : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ}
    (hM : hunits.matrixHom ℂ M * PR = 0) : M = 0 := by
  have hu_comm (p q) : Commute (disentangleUnits hA hB v p q) PR := by
    have hvd : Commute (inclusion hB (v q.2)ᴴ) PR := by
      rw [Commute, SemiconjBy, ← star_eq_conjTranspose, map_star]
      simpa [star_mul, hPR.isSelfAdjoint.star_eq] using
        (congrArg star (hv_comm_PR q.2).eq).symm
    rw [disentangleUnits, map_mul]
    exact (hPR_commA _).mul_left ((hv_comm_PR p.2).mul_left hvd)
  let uPR (p q) := disentangleUnits hA hB v p q * PR
  have hPR_u : TauCeti.IsStarMatrixUnits uPR :=
    ⟨fun p q r => by
        simp only [uPR, mul_assoc]
        rw [← mul_assoc PR, (hu_comm q r).symm.eq, mul_assoc, hPR.isIdempotentElem.eq,
          ← mul_assoc, hunits.mul_same],
     fun p q r s hne => by
        simp only [uPR, mul_assoc]
        rw [← mul_assoc PR, (hu_comm r s).symm.eq, mul_assoc (disentangleUnits hA hB v r s),
          hPR.isIdempotentElem.eq, ← mul_assoc, hunits.mul_of_ne _ _ hne, zero_mul],
     fun p q => by
        simp only [uPR, star_mul, hPR.isSelfAdjoint.star_eq, hunits.star_eq, (hu_comm q p).symm.eq]⟩
  have hhom : hPR_u.matrixHom ℂ M = 0 := by
    rw [← hM, TauCeti.IsStarMatrixUnits.matrixHom_apply, TauCeti.IsStarMatrixUnits.matrixHom_apply]
    simp only [uPR, Finset.sum_mul, Matrix.smul_mul]
  exact hPR_u.matrixHom_injective (R := ℂ) (fun p c hc =>
    (smul_eq_zero.1 hc).resolve_right
      (disentangleUnits_diag_mul_PR_ne_zero hA hB hd hPR_commA hf hv_orth hv_comm_PR hf_PR_ne p))
    (by simpa [map_zero] using hhom)

/-- Every corner `(v i)ᴴ * a * v j` of `𝒜` between partial isometries with initial projection
a minimal projection `f ∈ 𝒜` is a scalar multiple of `f`. -/
private theorem exists_smul_eq_of_partialIsometry_corner {B : Finset L}
    (𝒜 : StarSubalgebra ℂ (Matrix (↥B → S) (↥B → S) ℂ))
    {f : Matrix (↥B → S) (↥B → S) ℂ} (hf : 𝒜.IsMinimalProj f)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_mem : ∀ i, v i ∈ 𝒜) (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0)
    {a : Matrix (↥B → S) (↥B → S) ℂ} (ha : a ∈ 𝒜) (i j : Fin k) :
    ∃ c : ℂ, (v i)ᴴ * a * v j = c • f := by
  have hpi (l : Fin k) : IsStarPartialIsometry (v l) :=
    .of_star_mul_self_eq hf.2.1 (by simpa [star_eq_conjTranspose] using hv_orth l l)
  have hvf : v j * f = v j := by
    simpa [star_eq_conjTranspose, hv_orth j j] using (hpi j).mul_star_mul_self_assoc
  have hfvd : f * (v i)ᴴ = (v i)ᴴ := by
    simpa [star_eq_conjTranspose, hv_orth i i] using (hpi i).star_mul_mul_star_self
  obtain ⟨c, hc⟩ := 𝒜.exists_smul_eq_of_isMinimalProj hf
    (𝒜.mul_mem (𝒜.mul_mem (𝒜.star_mem' (hv_mem i)) ha) (hv_mem j))
  refine ⟨c, ?_⟩
  rw [← hc, show star (v i) = (v i)ᴴ from rfl,
    show f * ((v i)ᴴ * a * v j) = (v i)ᴴ * a * v j by simp only [← Matrix.mul_assoc, hfvd],
    show ((v i)ᴴ * a * v j) * f = (v i)ᴴ * a * v j by simp only [Matrix.mul_assoc, hvf]]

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
  have hpi (l : Fin k) : IsStarPartialIsometry (v l) :=
    .of_star_mul_self_eq hf.2.1 (by simpa [star_eq_conjTranspose] using hv_orth l l)
  have hvf (l : Fin k) : v l * f = v l := by
    simpa [star_eq_conjTranspose, hv_orth l l] using (hpi l).mul_star_mul_self_assoc
  have hve (l : Fin k) : v l * e = v l := (hpi l).mul_eq_self_of_star_mul_self_mul_eq
    (by simpa [star_eq_conjTranspose, hv_orth l l] using hfe)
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
            obtain ⟨c, hfix⟩ := exists_smul_eq_of_partialIsometry_corner 𝒜 hf hv_mem hv_orth ha p q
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
  have hpi (i : Fin k) : IsStarPartialIsometry (v i) :=
    .of_star_mul_self_eq hf.2.1 (by simpa [star_eq_conjTranspose] using hv_orth i i)
  calc e * M = e * M * e := by
          rw [(he.2.2.2.1 _ hM).eq, mul_assoc, he.2.1.isIdempotentElem.eq, ← (he.2.2.2.1 _ hM).eq]
    _ = (∑ i, v i * (v i)ᴴ) * M * (∑ j, v j * (v j)ᴴ) := by rw [hv_sum]
    _ = ∑ i, ∑ j, v i * ((v i)ᴴ * M * v j) * (v j)ᴴ := by
          simp only [Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]; exact Finset.sum_comm
    _ = ∑ i, ∑ j, c i j • (v i * (v j)ᴴ) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [hc i j, Matrix.mul_smul, Matrix.smul_mul,
              show v i * f = v i by
                simpa [star_eq_conjTranspose, hv_orth i i] using (hpi i).mul_star_mul_self_assoc]

/-- A matrix `pL'` whose `matrixHom` image equals `inclusion hB e * PL` (mod `PR`) is a star
projection when `ψ(·) * PR` is injective. -/
private theorem isStarProjection_of_matrixHom_eq {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    {PL PR : Matrix (Λ → S) (Λ → S) ℂ} (hPL : IsStarProjection PL)
    {e : Matrix (↥B → S) (↥B → S) ℂ} (he : IsStarProjection e)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hunits : TauCeti.IsStarMatrixUnits (disentangleUnits hA hB v))
    (hcent_comm_PL : Commute (inclusion hB e) PL)
    (hψ_inj : ∀ {M}, hunits.matrixHom ℂ M * PR = 0 → M = 0)
    {pL' : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ}
    (hψ_pL' : hunits.matrixHom ℂ pL' = inclusion hB e * PL) :
    IsStarProjection pL' := by
  have hprod : IsStarProjection (inclusion hB e * PL) :=
    (he.map (inclusion hB)).mul hPL hcent_comm_PL
  refine ⟨sub_eq_zero.1 (hψ_inj ?_), sub_eq_zero.1 (hψ_inj ?_)⟩
  · rw [map_sub, map_mul, Matrix.sub_mul, hψ_pL', hprod.isIdempotentElem.eq, sub_self]
  · rw [map_sub, map_star, Matrix.sub_mul, hψ_pL', hprod.isSelfAdjoint.star_eq, sub_self]

/-- Evaluation of `matrixHom` on a compressed projection `pL'`, its range dimension bound,
and its conjugation identity. -/
private theorem disentangle_compress_finrank_le_one {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    {PL PR : Matrix (Λ → S) (Λ → S) ℂ} {e : Matrix (↥B → S) (↥B → S) ℂ}
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hunits : TauCeti.IsStarMatrixUnits (disentangleUnits hA hB v))
    (hv_sum : ∑ i, v i * (v i)ᴴ = e)
    (he_P : inclusion hB e * (PL * PR) = PL * PR)
    (hψ_inj : ∀ {M}, hunits.matrixHom ℂ M * PR = 0 → M = 0)
    {pL' : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ} (hpL'_proj : IsStarProjection pL')
    (hψ_P : hunits.matrixHom ℂ pL' * PR = PL * PR)
    (hψ_conj : ∀ M, hunits.matrixHom ℂ (pL' * M * pL') * PR =
      (PL * PR) * hunits.matrixHom ℂ M * (PL * PR))
    (hcorrA : ∀ O_A, ∃ c : ℂ, (PL * PR) * inclusion hA O_A * (PL * PR) = c • (PL * PR))
    (hcorrB : ∀ O_B, ∃ c : ℂ, (PL * PR) * inclusion hB O_B * (PL * PR) = c • (PL * PR)) :
    Module.finrank ℂ (LinearMap.range pL'.mulVecLin) ≤ 1 := by
  refine Submodule.finrank_le_one_of_isDetectable_kronecker ?_ ?_
  · intro O_A; obtain ⟨c, hc⟩ := hcorrA O_A
    refine (isDetectable_range_iff hpL'_proj _).2 ⟨c, sub_eq_zero.1 (hψ_inj ?_)⟩
    rw [map_sub, map_smul, Matrix.sub_mul, Matrix.smul_mul, hψ_conj, hψ_P,
      matrixHom_kronecker_one, hv_sum,
      show (PL * PR) * (inclusion hA O_A * inclusion hB e) * (PL * PR) =
        (PL * PR) * inclusion hA O_A * (inclusion hB e * (PL * PR)) by simp only [Matrix.mul_assoc],
      he_P, hc, sub_self]
  · intro N; obtain ⟨c, hc⟩ := hcorrB (∑ i, ∑ j, N i j • (v i * (v j)ᴴ))
    refine (isDetectable_range_iff hpL'_proj _).2 ⟨c, sub_eq_zero.1 (hψ_inj ?_)⟩
    rw [map_sub, map_smul, Matrix.sub_mul, Matrix.smul_mul, hψ_conj, hψ_P,
      matrixHom_one_kronecker, hc, sub_self]

/-- Conjugation identity for `matrixHom` with a compressed projection `pL'`. -/
private theorem disentangle_conj_eq {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    {PL PR : Matrix (Λ → S) (Λ → S) ℂ} (hPR : IsStarProjection PR) (hcomm_LR : Commute PL PR)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hunits : TauCeti.IsStarMatrixUnits (disentangleUnits hA hB v))
    (hψ_comm_PR : ∀ M, Commute (hunits.matrixHom ℂ M) PR)
    {pL' : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ}
    (hψ_P : hunits.matrixHom ℂ pL' * PR = PL * PR)
    (M : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ) :
    hunits.matrixHom ℂ (pL' * M * pL') * PR =
      (PL * PR) * hunits.matrixHom ℂ M * (PL * PR) := by
  have hPR_P : PR * (PL * PR) = PL * PR := by
    rw [← Matrix.mul_assoc, hcomm_LR.symm.eq, Matrix.mul_assoc, hPR.isIdempotentElem.eq]
  calc hunits.matrixHom ℂ (pL' * M * pL') * PR
      = hunits.matrixHom ℂ pL' * hunits.matrixHom ℂ M * (hunits.matrixHom ℂ pL' * PR) := by
          rw [map_mul, map_mul, mul_assoc]
    _ = hunits.matrixHom ℂ pL' * hunits.matrixHom ℂ M * (PR * (PL * PR)) := by
          rw [hψ_P, hPR_P]
    _ = (hunits.matrixHom ℂ pL' * PR) * hunits.matrixHom ℂ M * (PL * PR) := by
          simp only [mul_assoc]
          rw [← mul_assoc (hunits.matrixHom ℂ M) PR (PL * PR), (hψ_comm_PR M).eq, mul_assoc]
    _ = (PL * PR) * hunits.matrixHom ℂ M * (PL * PR) := by rw [hψ_P]

/-- Constructing `pL'` with `hunits.matrixHom ℂ pL' = inclusion hB e * inclusion pL`. -/
private theorem exists_matrixHom_eq_central_mul {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) (pL : Matrix (↥(A ∪ B) → S) (↥(A ∪ B) → S) ℂ)
    {𝒜 : StarSubalgebra ℂ (Matrix (↥B → S) (↥B → S) ℂ)}
    (hslice_mem : ∀ σA τA, sliceB hd pL σA τA ∈ 𝒜)
    {e f : Matrix (↥B → S) (↥B → S) ℂ} (he : 𝒜.IsMinimalCentralProj e) (hf : 𝒜.IsMinimalProj f)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ} (hv_mem : ∀ i, v i ∈ 𝒜)
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) (hv_sum : ∑ i, v i * (v i)ᴴ = e)
    (hunits : TauCeti.IsStarMatrixUnits (disentangleUnits hA hB v)) :
    ∃ pL' : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ,
      hunits.matrixHom ℂ pL' = inclusion hB e * inclusion (Finset.union_subset hA hB) pL := by
  choose cL hcL using fun σA τA i j =>
    exists_smul_eq_of_partialIsometry_corner 𝒜 hf hv_mem hv_orth (hslice_mem σA τA) i j
  refine ⟨Matrix.of fun p q => cL p.1 q.1 p.2 q.2, ?_⟩
  rw [TauCeti.IsStarMatrixUnits.matrixHom_apply,
    inclusion_eq_sum_single_mul_sliceB hA hB hd pL, Matrix.mul_sum]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σA _ => by
    rw [Finset.sum_comm, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun τA _ => ?_
    rw [← Matrix.mul_assoc, (commute_inclusion_inclusion hB hA hd.symm e _).eq, Matrix.mul_assoc,
      ← map_mul, central_mul_sliceB_eq 𝒜 he hf hv_orth hv_sum (hslice_mem σA τA) (hcL σA τA),
      map_sum, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_sum, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Matrix.mul_smul]; rfl

/-- Given `PL = inclusion (A ∪ B) pL` and `PR` commuting with `A` and `PL`, `pL` compresses via
`matrixHom` to a projection `pL'` on `(↥A → S) × Fin k` whose range has dimension `≤ 1`. -/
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
    (hunits : TauCeti.IsStarMatrixUnits (disentangleUnits hA hB v))
    (he_P : inclusion hB e * (inclusion (Finset.union_subset hA hB) pL * PR) =
      inclusion (Finset.union_subset hA hB) pL * PR)
    (hψ_comm_PR : ∀ M, Commute (hunits.matrixHom ℂ M) PR)
    (hψ_inj : ∀ {M}, hunits.matrixHom ℂ M * PR = 0 → M = 0)
    (hcent_comm_PL : Commute (inclusion hB e) (inclusion (Finset.union_subset hA hB) pL))
    (hcorrA : ∀ O_A, ∃ c : ℂ, (inclusion (Finset.union_subset hA hB) pL * PR) * inclusion hA O_A *
        (inclusion (Finset.union_subset hA hB) pL * PR) =
        c • (inclusion (Finset.union_subset hA hB) pL * PR))
    (hcorrB : ∀ O_B, ∃ c : ℂ, (inclusion (Finset.union_subset hA hB) pL * PR) * inclusion hB O_B *
        (inclusion (Finset.union_subset hA hB) pL * PR) =
        c • (inclusion (Finset.union_subset hA hB) pL * PR)) :
    ∃ pL' : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ,
      IsStarProjection pL' ∧
      hunits.matrixHom ℂ pL' * PR = inclusion (Finset.union_subset hA hB) pL * PR ∧
      (∀ M, hunits.matrixHom ℂ (pL' * M * pL') * PR =
        (inclusion (Finset.union_subset hA hB) pL * PR) * hunits.matrixHom ℂ M *
        (inclusion (Finset.union_subset hA hB) pL * PR)) ∧
      Module.finrank ℂ (LinearMap.range pL'.mulVecLin) ≤ 1 := by
  have hPL_proj : IsStarProjection (inclusion (Finset.union_subset hA hB) pL) :=
    hpL.map (inclusion (Finset.union_subset hA hB))
  obtain ⟨pL', hψ_pL'⟩ :=
    exists_matrixHom_eq_central_mul hA hB hd pL hslice_mem he hf hv_mem hv_orth hv_sum hunits
  have hψ_P : hunits.matrixHom ℂ pL' * PR = inclusion (Finset.union_subset hA hB) pL * PR := by
    rw [hψ_pL', Matrix.mul_assoc, he_P]
  have hpL'_proj := isStarProjection_of_matrixHom_eq hA hB hPL_proj he.2.1 hunits
    hcent_comm_PL hψ_inj hψ_pL'
  have hψ_conj := disentangle_conj_eq hA hB hPR hcomm_LR hunits hψ_comm_PR hψ_P
  exact ⟨pL', hpL'_proj, hψ_P, hψ_conj,
    disentangle_compress_finrank_le_one hA hB hunits hv_sum he_P hψ_inj hpL'_proj hψ_P hψ_conj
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
  have hpi (i : Fin k) : IsStarPartialIsometry (v i) :=
    .of_star_mul_self_eq hf (by simpa [star_eq_conjTranspose] using hv_orth i i)
  have he_PR : inclusion hB e * PR = 0 := by
    rw [← hv_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hc : inclusion hB (v i)ᴴ * PR = PR * inclusion hB (v i)ᴴ := by
      simpa [star_eq_conjTranspose, map_star] using (h𝒜_comm_PR _ (𝒜.star_mem' (hv_mem i))).eq
    have hterm : inclusion hB (v i * (v i)ᴴ) * PR =
        inclusion hB (v i) * (inclusion hB f * PR) * inclusion hB (v i)ᴴ := by
      calc inclusion hB (v i * (v i)ᴴ) * PR
          = inclusion hB (v i * f) * (inclusion hB (v i)ᴴ * PR) := by
              rw [show v i * f = v i by
                simpa [star_eq_conjTranspose, hv_orth i i] using (hpi i).mul_star_mul_self_assoc]
              simp [map_mul, Matrix.mul_assoc]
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
    (hv_sum : ∑ i, v i * (v i)ᴴ = e)
    (hunits : TauCeti.IsStarMatrixUnits (disentangleUnits hA hB v))
    (O_B : Matrix (↥B → S) (↥B → S) ℂ) :
    inclusion hB e * inclusion hB O_B * inclusion hB e =
      ∑ i, ∑ j, hunits.matrixHom ℂ (1 ⊗ₖ Matrix.single i j (1 : ℂ)) *
        inclusion hB (∑ l : Fin k, v l * ((v i)ᴴ * O_B * v j) * (v l)ᴴ) := by
  have hpi (i : Fin k) : IsStarPartialIsometry (v i) :=
    .of_star_mul_self_eq hf (by simpa [star_eq_conjTranspose] using hv_orth i i)
  have hψ_s (i j : Fin k) :
      hunits.matrixHom ℂ (1 ⊗ₖ Matrix.single i j (1 : ℂ)) = inclusion hB (v i * (v j)ᴴ) := by
    rw [matrixHom_one_kronecker]; congr 1; simp [Matrix.single_apply, ite_and]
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
                have hfvd : f * (v i)ᴴ = (v i)ᴴ := by
                  simpa [star_eq_conjTranspose, hv_orth i i] using (hpi i).star_mul_mul_star_self
                simp only [← Matrix.mul_assoc, hfvd]]

/-- Final expansion of `P * (inclusion hA O_A * inclusion hB O_B) * P` from the compressed
projection `pL'` and the commutant twirls `T i j`. -/
private theorem disentangle_prod_detectable {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) {PL PR : Matrix (Λ → S) (Λ → S) ℂ}
    (hPL : IsStarProjection PL) (hPR : IsStarProjection PR) (hcomm_LR : Commute PL PR)
    {e f : Matrix (↥B → S) (↥B → S) ℂ} (hf : IsStarProjection f)
    {k : ℕ} {v : Fin k → Matrix (↥B → S) (↥B → S) ℂ}
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) (hv_sum : ∑ i, v i * (v i)ᴴ = e)
    (hunits : TauCeti.IsStarMatrixUnits (disentangleUnits hA hB v))
    (he_P : inclusion hB e * (PL * PR) = PL * PR) (he_comm_P : Commute (inclusion hB e) (PL * PR))
    (hψ_comm_PR : ∀ M, Commute (hunits.matrixHom ℂ M) PR)
    {pL' : Matrix ((↥A → S) × Fin k) ((↥A → S) × Fin k) ℂ}
    (hψ_P : hunits.matrixHom ℂ pL' * PR = PL * PR)
    (hψ_conj : ∀ M, hunits.matrixHom ℂ (pL' * M * pL') * PR =
      (PL * PR) * hunits.matrixHom ℂ M * (PL * PR))
    (hdim_le : Module.finrank ℂ (LinearMap.range pL'.mulVecLin) ≤ 1)
    (hpL'_proj : IsStarProjection pL') (O_A : Matrix (↥A → S) (↥A → S) ℂ)
    (O_B : Matrix (↥B → S) (↥B → S) ℂ)
    (hcomm_T_PL : ∀ i j : Fin k,
      Commute (inclusion hB (∑ l : Fin k, v l * ((v i)ᴴ * O_B * v j) * (v l)ᴴ)) PL)
    (hcorrB : ∀ O_B', ∃ c : ℂ, (PL * PR) * inclusion hB O_B' * (PL * PR) = c • (PL * PR)) :
    ∃ c : ℂ, (PL * PR) * (inclusion hA O_A * inclusion hB O_B) * (PL * PR) = c • (PL * PR) := by
  let P := PL * PR; let ψ := hunits.matrixHom ℂ
  let T (i j : Fin k) := ∑ l : Fin k, v l * ((v i)ᴴ * O_B * v j) * (v l)ᴴ
  choose cM hcM using fun i j => (isDetectable_range_iff hpL'_proj _).1
    (Submodule.isDetectable_of_finrank_le_one hdim_le (O_A ⊗ₖ single i j (1 : ℂ)))
  choose cT hcT using fun i j => hcorrB (T i j)
  refine ⟨∑ i, ∑ j, cM i j * cT i j, ?_⟩
  have hO_absorb (i j : Fin k) : inclusion hA O_A * ψ (1 ⊗ₖ single i j 1) =
      ψ (O_A ⊗ₖ single i j 1) := by
    have h1 : inclusion hB e * ψ (1 ⊗ₖ single i j 1) = ψ (1 ⊗ₖ single i j 1) := by
      rw [← hv_sum, ← matrixHom_one hA hB hunits, ← map_mul, one_mul]
    rw [← h1, ← mul_assoc, show inclusion hA O_A * inclusion hB e = ψ (O_A ⊗ₖ 1) by
        rw [matrixHom_kronecker_one, hv_sum], ← map_mul, ← mul_kronecker_mul, mul_one, one_mul]
  have hL : P * inclusion hA O_A = P * inclusion hA O_A * inclusion hB e := by
    conv_lhs => rw [← (show P * inclusion hB e = P by rw [← he_comm_P.eq, he_P])]
    rw [mul_assoc P, (commute_inclusion_inclusion hB hA hd.symm _ _).eq, ← mul_assoc]
  have hR : inclusion hB O_B * P = inclusion hB O_B * (inclusion hB e * P) :=
    congrArg (inclusion hB O_B * ·) he_P.symm
  have hP_PL : P * PL = P := by
    calc P * PL = PL * (PL * PR) := by rw [Matrix.mul_assoc, hcomm_LR.symm.eq]
      _ = P := by rw [← Matrix.mul_assoc, hPL.isIdempotentElem.eq]
  have hP_PR : P * PR = P := by rw [Matrix.mul_assoc, hPR.isIdempotentElem.eq]
  have hterm (i j : Fin k) :
      P * (ψ (O_A ⊗ₖ single i j 1) * inclusion hB (T i j)) * P = (cM i j * cT i j) • P :=
    separated_mul_detectable rfl hcomm_LR hP_PL hP_PR (hψ_comm_PR _) (hcomm_T_PL i j).symm
      (by rw [← hψ_conj, hcM i j, map_smul, Matrix.smul_mul, hψ_P]) (hcT i j)
  calc P * (inclusion hA O_A * inclusion hB O_B) * P
      = P * (inclusion hA O_A * (inclusion hB e * inclusion hB O_B * inclusion hB e)) * P := by
          simp only [mul_assoc] at hL hR ⊢; rw [← hR, ← mul_assoc P, hL]; simp only [mul_assoc]
    _ = ∑ i, ∑ j, P * (ψ (O_A ⊗ₖ single i j 1) * inclusion hB (T i j)) * P := by
          rw [inclusion_central_mul_ob_eq hA hB hf hv_orth hv_sum hunits O_B]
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
  have hPL_proj : IsStarProjection PL := hpL.map (inclusion (Finset.union_subset hA hB))
  have hP_proj : IsStarProjection (PL * PR) := hPL_proj.mul hPR hcomm_LR
  let 𝒜 : StarSubalgebra ℂ (Matrix (↥B → S) (↥B → S) ℂ) :=
    StarAlgebra.adjoin ℂ (Set.range fun p : (↥A → S) × (↥A → S) => sliceB hd pL p.1 p.2)
  have hslice_mem (σA τA) : sliceB hd pL σA τA ∈ 𝒜 := StarAlgebra.subset_adjoin ℂ _ ⟨(σA, τA), rfl⟩
  let 𝒞 : StarSubalgebra ℂ (Matrix (↥B → S) (↥B → S) ℂ) :=
    (StarSubalgebra.centralizer ℂ ({PR} : Set _)).comap (inclusion hB)
  have hgen : Set.range (fun p : (↥A → S) × (↥A → S) => sliceB hd pL p.1 p.2) ⊆ (𝒞 : Set _) := by
    rintro _ ⟨⟨σA, τA⟩, rfl⟩
    change inclusion hB (sliceB hd pL σA τA) ∈ StarSubalgebra.centralizer ℂ ({PR} : Set _)
    rw [StarSubalgebra.mem_centralizer_iff]
    intro g hg; rw [Set.mem_singleton_iff.1 hg, hPR.isSelfAdjoint.star_eq]
    have hc :=
      (commute_sliceB_of_commute_inclusion hA hB hd pL hPR_commA hcomm_LR σA τA).symm.eq
    exact ⟨hc, hc⟩
  have h𝒜_le : 𝒜 ≤ 𝒞 := StarAlgebra.adjoin_le hgen
  have h𝒜_comm_PR : ∀ a ∈ 𝒜, Commute (inclusion hB a) PR := fun a ha => by
    have hmem : inclusion hB a ∈ StarSubalgebra.centralizer ℂ ({PR} : Set _) := h𝒜_le ha
    rw [StarSubalgebra.mem_centralizer_iff] at hmem
    exact (hmem PR (Set.mem_singleton PR)).1.symm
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
  have hunits := isStarMatrixUnits_disentangleUnits hA hB hd hf.2.1 hv_orth
  have hψ_comm_PR (M) : Commute (hunits.matrixHom ℂ M) PR := by
    rw [TauCeti.IsStarMatrixUnits.matrixHom_apply]
    refine Commute.sum_left _ _ _ fun p _ => Commute.sum_left _ _ _ fun q _ => ?_
    exact ((hPR_commA _).mul_left
      (h𝒜_comm_PR _ (𝒜.mul_mem (hv_mem p.2) (𝒜.star_mem' (hv_mem q.2))))).smul_left _
  have hψ_inj {M} (hM : hunits.matrixHom ℂ M * PR = 0) : M = 0 :=
    matrixHom_mul_PR_eq_zero hA hB hd hPR hPR_commA hf.2.1 hv_orth
      (fun i => h𝒜_comm_PR _ (hv_mem i)) hunits
      (inclusion_minimal_mul_PR_ne_zero hB hP_ne h𝒜_comm_PR hf.2.1 hv_mem hv_orth hv_sum
        (hcomm_𝒜_PL he.2.2.2.1) he_P) hM
  obtain ⟨pL', hpL'_proj, hψ_P, hψ_conj, hdim_le⟩ :=
    disentangle_compress_proj hA hB hd hpL hPR hcomm_LR hslice_mem he hf hv_mem hv_orth hv_sum
      hunits he_P hψ_comm_PR hψ_inj (hcomm_𝒜_PL he.2.2.2.1) hcorrA hcorrB
  exact disentangle_prod_detectable hA hB hd hPL_proj hPR hcomm_LR hf.2.1 hv_orth hv_sum hunits
    he_P ((hcomm_𝒜_PL he.2.2.2.1).mul_right (h𝒜_comm_PR _ he.1)) hψ_comm_PR hψ_P hψ_conj hdim_le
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
  obtain ⟨sA, sR, hsA, hPeq, hPR_comm⟩ := F.exists_globalProj_factor_touching hA
  obtain ⟨pL, hpL, hpL_eq⟩ := F.exists_inclusion_subProj (Finset.union_subset hA hB)
    fun a ha => hsep a (hsA a ha)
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
