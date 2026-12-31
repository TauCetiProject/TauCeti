/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.TopologicalOrder.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Rank.Idempotent
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Projectivization.HermitianProjector
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Independence and non-vacuity witnesses for TQO-1 and TQO-2

This file establishes four existential finite-qubit separation and non-vacuity results for
`TauCeti.QuantumSpin.IsLocallyIndistinguishable` (TQO-1) and
`TauCeti.QuantumSpin.ReducedKernelsAgree` (TQO-2). Inside the proofs we use the following concrete
projectors (with `Q = 1` in each case):

* `exists_isLocallyIndistinguishable_and_not_reducedKernelsAgree`: witnessed on two qubits with
  `A = {0}` by the rank-1 projector `|00⟩⟨00|` and `1`.
* `exists_reducedKernelsAgree_and_not_isLocallyIndistinguishable`: witnessed on two qubits with
  `A = {0}` by the rank-2 projector fixing qubit `1` to `0` and `1`.
* `exists_reducedKernelsAgree_and_normalized_partialTrace_ne`: witnessed on two qubits with
  `A = {0}` by `1 - |11⟩⟨11|` and `1`.
* `exists_isLocallyIndistinguishable_and_reducedKernelsAgree_rank_two`: witnessed on four qubits
  with `A = {0}` by the rank-2 projector onto the four-qubit amplitude-damping code spanned by
  `|0000⟩ + |1111⟩` and `|0011⟩ + |1100⟩`, and `1`.

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, `arXiv:1001.0344v1`, §2.2, pp. 8–9.
* D. W. Leung, M. A. Nielsen, I. L. Chuang, and Y. Yamamoto, *Approximate quantum error correction
  can lead to better codes*, Phys. Rev. A 56 (1997), 2567–2573; `arXiv:quant-ph/9704002` (for the
  four-qubit code construction used in the rank-two witness).
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti.QuantumSpin

section SeparationWitnesses

/-- TQO-1 does not imply TQO-2: on two qubits with `A = {0}`, there exist nonzero star
projections `P` and `Q` with `P * Q = P` such that `P` satisfies TQO-1 while `P` and `Q` fail
TQO-2. -/
theorem exists_isLocallyIndistinguishable_and_not_reducedKernelsAgree :
    let Λ : Finset (Fin 2) := Finset.univ
    let A : Finset (Fin 2) := {0}
    ∃ (hA : A ⊆ Λ) (P Q : Matrix (Λ → ZMod 2) (Λ → ZMod 2) ℂ),
      IsStarProjection P ∧ IsStarProjection Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧ P * Q = P ∧
        IsLocallyIndistinguishable hA P ∧ ¬ ReducedKernelsAgree hA P Q := by
  intro Λ A
  let σ₀ : Λ → ZMod 2 := fun _ ↦ 0
  let P : Matrix (Λ → ZMod 2) (Λ → ZMod 2) ℂ := Matrix.diagonal (Set.indicator {σ₀} 1)
  have hA : A ⊆ Λ := Finset.subset_univ A
  have hP : IsStarProjection P := Matrix.isStarProjection_diagonal_indicator_one {σ₀}
  have hP0 : P ≠ 0 := fun h ↦ by simpa [P] using congrFun (congrFun h σ₀) σ₀
  have hrank : P.rank ≤ 1 := by
    dsimp only [P]
    rw [Matrix.rank_diagonal_indicator_one]
    simp
  refine ⟨hA, P, 1, hP, IsStarProjection.one _, hP0, one_ne_zero, Matrix.mul_one P,
    isLocallyIndistinguishable_of_rank_le_one hA hrank, ?_⟩
  intro hker
  rw [reducedKernelsAgree_iff, ker_partialTrace_one hA] at hker
  let v : (A → ZMod 2) → ℂ := Pi.single (fun _ ↦ (1 : ZMod 2)) 1
  have hvP : v ∈ LinearMap.ker (partialTrace hA P).mulVecLin := by
    have hne : (fun _ : A ↦ (1 : ZMod 2)) ≠ Finset.restrict₂ (π := fun _ ↦ ZMod 2) hA σ₀ :=
      fun h ↦ by simpa [σ₀, Finset.restrict₂] using congrFun h ⟨0, Finset.mem_singleton_self 0⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, partialTrace_diagonal_single hA σ₀,
      Matrix.diagonal_mulVec_single, Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne),
      zero_mul, Pi.single_zero]
  have hv0 : v = 0 := by simpa [hker] using hvP
  simpa [v] using congrFun hv0 (fun _ ↦ 1)

/-- TQO-2 does not imply TQO-1: on two qubits with `A = {0}`, there exist distinct nonzero star
projections `P` and `Q` with `P * Q = P` such that `P` and `Q` satisfy TQO-2 while `P` fails
TQO-1. -/
theorem exists_reducedKernelsAgree_and_not_isLocallyIndistinguishable :
    let Λ : Finset (Fin 2) := Finset.univ
    let A : Finset (Fin 2) := {0}
    ∃ (hA : A ⊆ Λ) (P Q : Matrix (Λ → ZMod 2) (Λ → ZMod 2) ℂ),
      IsStarProjection P ∧ IsStarProjection Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧ P ≠ Q ∧ P * Q = P ∧
        ReducedKernelsAgree hA P Q ∧ ¬ IsLocallyIndistinguishable hA P := by
  intro Λ A
  let B : Finset (Fin 2) := {1}
  have hA : A ⊆ Λ := Finset.subset_univ A
  have hB : B ⊆ Λ := Finset.subset_univ B
  let zB : B → ZMod 2 := fun _ ↦ 0
  let PB : Matrix (B → ZMod 2) (B → ZMod 2) ℂ := Matrix.diagonal (Set.indicator {zB} 1)
  let P : Matrix (Λ → ZMod 2) (Λ → ZMod 2) ℂ := inclusion hB PB
  have hP : IsStarProjection P :=
    (Matrix.isStarProjection_diagonal_indicator_one {zB}).map (inclusion hB)
  let σ₀ : Λ → ZMod 2 := fun _ ↦ 0
  let σ₁ : Λ → ZMod 2 := fun _ ↦ 1
  have hres0 : Finset.restrict₂ (π := fun _ ↦ ZMod 2) hB σ₀ = zB := by
    rw [Finset.restrict₂_def]
  have hP0 : P ≠ 0 := fun h ↦ by
    simpa [P, PB, inclusion_apply, hres0] using congrFun (congrFun h σ₀) σ₀
  have hPQ : P ≠ 1 := fun h ↦ by
    have hnz : Finset.restrict₂ (π := fun _ ↦ ZMod 2) hB σ₁ ≠ zB := fun heq ↦ by
      simpa [σ₁, zB] using congrFun heq ⟨1, Finset.mem_singleton_self 1⟩
    simpa [P, PB, inclusion_apply, hnz] using congrFun (congrFun h σ₁) σ₁
  have hker : ReducedKernelsAgree hA P 1 := by
    have hcard : Fintype.card ({i : Λ // (i : Fin 2) ∉ A ∪ B} → ZMod 2) = 1 := by
      rw [Fintype.card_fun, ZMod.card,
        show Fintype.card {i : Λ // (i : Fin 2) ∉ A ∪ B} = 0 by decide]
      norm_num
    have hpt : partialTrace hA P = 1 := by
      dsimp only [P]
      rw [partialTrace_inclusion_of_disjoint hA hB (by decide) PB, hcard]
      simp [PB, Matrix.trace]
    rw [reducedKernelsAgree_iff, hpt, ker_partialTrace_one hA]
    ext v; simp
  refine ⟨hA, P, 1, hP, IsStarProjection.one _, hP0, one_ne_zero, hPQ, Matrix.mul_one P, hker, ?_⟩
  intro htqo1
  let zA : A → ZMod 2 := fun _ ↦ 0
  let oA : A → ZMod 2 := fun _ ↦ 1
  let O : Matrix (A → ZMod 2) (A → ZMod 2) ℂ := Matrix.diagonal (Set.indicator {zA} 1)
  have hcomm : Commute (inclusion hA O) P := commute_inclusion_inclusion hA hB (by decide) _ _
  have hO1 : inclusion hA (O - localExpectation hA P O • 1) = 0 := by
    simpa only [Matrix.mul_one] using
      (annihilates_local_sub_localExpectation_of_commute hA hP Matrix.PosSemidef.one
        htqo1 hker hcomm).2
  have hOeq : O = localExpectation hA P O • 1 :=
    sub_eq_zero.mp (inclusion_injective hA (by simpa [map_zero] using hO1))
  have h00 := congrFun (congrFun hOeq zA) zA
  have h11 := congrFun (congrFun hOeq oA) oA
  have hne : oA ≠ zA := fun h ↦ by
    simpa [oA, zA] using congrFun h ⟨0, Finset.mem_singleton_self 0⟩
  simp [O, hne] at h00 h11
  exact one_ne_zero (h00.trans h11.symm)

/-- TQO-2 requires equality of reduced kernels, not equality of normalized reduced density
matrices: on two qubits with `A = {0}`, there exist nonzero star projections `P` and `Q` with
`P * Q = P` whose reduced kernels agree while their normalized partial traces differ. -/
theorem exists_reducedKernelsAgree_and_normalized_partialTrace_ne :
    let Λ : Finset (Fin 2) := Finset.univ
    let A : Finset (Fin 2) := {0}
    ∃ (hA : A ⊆ Λ) (P Q : Matrix (Λ → ZMod 2) (Λ → ZMod 2) ℂ),
      IsStarProjection P ∧ IsStarProjection Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧ P * Q = P ∧
        ReducedKernelsAgree hA P Q ∧
        (P.trace)⁻¹ • partialTrace hA P ≠ (Q.trace)⁻¹ • partialTrace hA Q := by
  intro Λ A
  have hA : A ⊆ Λ := Finset.subset_univ A
  let σ₁ : Λ → ZMod 2 := fun _ ↦ 1
  let R : Matrix (Λ → ZMod 2) (Λ → ZMod 2) ℂ := Matrix.diagonal (Set.indicator {σ₁} 1)
  let P : Matrix (Λ → ZMod 2) (Λ → ZMod 2) ℂ := 1 - R
  have hP : IsStarProjection P := (Matrix.isStarProjection_diagonal_indicator_one {σ₁}).one_sub
  let zA : A → ZMod 2 := fun _ ↦ 0
  let oA : A → ZMod 2 := Finset.restrict₂ (π := fun _ ↦ ZMod 2) hA σ₁
  have hcard : (Fintype.card ({i : Λ // (i : Fin 2) ∉ A} → ZMod 2) : ℂ) = 2 := by
    rw [Fintype.card_fun, ZMod.card]
    simp [show Fintype.card {i : Λ // (i : Fin 2) ∉ A} = 1 by decide]
  have hdiagP : partialTrace hA P = Matrix.diagonal fun ρ : A → ZMod 2 ↦
      if ρ = oA then (1 : ℂ) else 2 := by
    have hsub : partialTrace hA (1 - R) = partialTrace hA 1 - partialTrace hA R := by
      rw [sub_eq_add_neg, partialTrace_add, ← neg_one_smul ℂ R, partialTrace_smul, neg_one_smul,
        sub_eq_add_neg]
    dsimp only [P]
    rw [hsub, partialTrace_one, partialTrace_diagonal_single hA σ₁, hcard]
    ext ρ τ
    by_cases hρτ : ρ = τ
    · subst hρτ
      by_cases hρ : ρ = oA
      · simp [hρ, oA]; norm_num
      · simp [hρ, oA]
    · simp [hρτ]
  have hker : ReducedKernelsAgree hA P 1 := by
    rw [reducedKernelsAgree_iff, hdiagP, ker_partialTrace_one hA, Matrix.ker_mulVecLin_diagonal]
    have hempty : ({ρ : A → ZMod 2 | (if ρ = oA then (1 : ℂ) else 2) = 0} : Set _) = ∅ := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      split_ifs <;> norm_num
    simp [hempty]
  have htr1 : (1 : Matrix (Λ → ZMod 2) (Λ → ZMod 2) ℂ).trace = 4 := by
    simp [Matrix.trace, ZMod.card, Λ]
  have htrP : P.trace = 3 := by
    have htrR : R.trace = 1 := by simp [R, Matrix.trace]
    dsimp only [P]
    rw [Matrix.trace_sub, htr1, htrR]; norm_num
  have hP0 : P ≠ 0 := fun h ↦ by rw [h, Matrix.trace_zero] at htrP; norm_num at htrP
  have hneq : (P.trace)⁻¹ • partialTrace hA P ≠
      ((1 : Matrix (Λ → ZMod 2) (Λ → ZMod 2) ℂ).trace)⁻¹ • partialTrace hA 1 := by
    intro heq
    have h00 := congrFun (congrFun heq zA) zA
    have hne : zA ≠ oA := fun h ↦ by
      simpa [zA, oA, σ₁, Finset.restrict₂] using congrFun h ⟨0, Finset.mem_singleton_self 0⟩
    rw [hdiagP, partialTrace_one, htrP, htr1, hcard] at h00
    simp [hne] at h00
  exact ⟨hA, P, 1, hP, IsStarProjection.one _, hP0, one_ne_zero, Matrix.mul_one P, hker, hneq⟩

end SeparationWitnesses

section RankTwoWitness

/-- The four-qubit basis configurations used in the rank-two simultaneous TQO-1/TQO-2 witness. -/
private def w4Cfg (k : Fin 4) : ↥(Finset.univ : Finset (Fin 4)) → ZMod 2 :=
  match k with
  | 0 => fun _ ↦ 0
  | 1 => fun _ ↦ 1
  | 2 => fun i ↦ if (i : Fin 4) < 2 then 0 else 1
  | 3 => fun i ↦ if (i : Fin 4) < 2 then 1 else 0

/-- The first basis vector `|0000⟩ + |1111⟩` of the rank-two four-qubit code. -/
private def w4u0 : (↥(Finset.univ : Finset (Fin 4)) → ZMod 2) → ℂ :=
  Pi.single (w4Cfg 0) 1 + Pi.single (w4Cfg 1) 1

/-- The second basis vector `|0011⟩ + |1100⟩` of the rank-two four-qubit code. -/
private def w4u1 : (↥(Finset.univ : Finset (Fin 4)) → ZMod 2) → ℂ :=
  Pi.single (w4Cfg 2) 1 + Pi.single (w4Cfg 3) 1

/-- The rank-two projector on four qubits spanned by `|0000⟩ + |1111⟩` and `|0011⟩ + |1100⟩`. -/
private noncomputable def w4Proj :
    Matrix (↥(Finset.univ : Finset (Fin 4)) → ZMod 2)
      (↥(Finset.univ : Finset (Fin 4)) → ZMod 2) ℂ :=
  TauCeti.rankOneHermitianProjector w4u0 + TauCeti.rankOneHermitianProjector w4u1

private theorem w4Cfg_diff_outside_zero (i j : Fin 4) (hij : i ≠ j) :
    ∃ k : ↥(Finset.univ : Finset (Fin 4)), (k : Fin 4) ∉ ({0} : Finset (Fin 4)) ∧
      w4Cfg i k ≠ w4Cfg j k := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨⟨1, Finset.mem_univ 1⟩, by decide, by simp [w4Cfg]⟩
  · exact ⟨⟨2, Finset.mem_univ 2⟩, by decide, by simp [w4Cfg]⟩
  · exact ⟨⟨1, Finset.mem_univ 1⟩, by decide, by simp [w4Cfg]⟩
  · exact ⟨⟨1, Finset.mem_univ 1⟩, by decide, by simp [w4Cfg]⟩
  · exact absurd rfl hij
  · exact ⟨⟨1, Finset.mem_univ 1⟩, by decide, by simp [w4Cfg]⟩
  · exact ⟨⟨2, Finset.mem_univ 2⟩, by decide, by simp [w4Cfg]⟩
  · exact ⟨⟨2, Finset.mem_univ 2⟩, by decide, by simp [w4Cfg]⟩
  · exact ⟨⟨1, Finset.mem_univ 1⟩, by decide, by simp [w4Cfg]⟩
  · exact absurd rfl hij
  · exact ⟨⟨1, Finset.mem_univ 1⟩, by decide, by simp [w4Cfg]⟩
  · exact ⟨⟨1, Finset.mem_univ 1⟩, by decide, by simp [w4Cfg]⟩
  · exact ⟨⟨2, Finset.mem_univ 2⟩, by decide, by simp [w4Cfg]⟩
  · exact ⟨⟨1, Finset.mem_univ 1⟩, by decide, by simp [w4Cfg]⟩
  · exact absurd rfl hij

private theorem w4Cfg_injective : Function.Injective w4Cfg := by
  intro i j h
  by_contra hij
  obtain ⟨k, -, hne⟩ := w4Cfg_diff_outside_zero i j hij
  exact hne (congrFun h k)

private theorem w4u_gram :
    star w4u0 ⬝ᵥ w4u0 = 2 ∧ star w4u1 ⬝ᵥ w4u1 = 2 ∧
      star w4u0 ⬝ᵥ w4u1 = 0 ∧ star w4u1 ⬝ᵥ w4u0 = 0 := by
  have hne {i j : Fin 4} (h : i ≠ j) : w4Cfg i ≠ w4Cfg j := w4Cfg_injective.ne h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [w4u0, star_add, dotProduct_add, dotProduct_single, hne]; norm_num
  · simp [w4u1, star_add, dotProduct_add, dotProduct_single, hne]; norm_num
  · simp [w4u0, w4u1, star_add, dotProduct_add, dotProduct_single,
      hne (show (0 : Fin 4) ≠ 2 by decide), hne (show (0 : Fin 4) ≠ 3 by decide),
      hne (show (1 : Fin 4) ≠ 2 by decide), hne (show (1 : Fin 4) ≠ 3 by decide)]
  · simp [w4u0, w4u1, star_add, dotProduct_add, dotProduct_single,
      hne (show (2 : Fin 4) ≠ 0 by decide), hne (show (3 : Fin 4) ≠ 0 by decide),
      hne (show (2 : Fin 4) ≠ 1 by decide), hne (show (3 : Fin 4) ≠ 1 by decide)]

private theorem w4Proj_mulVec (v : (↥(Finset.univ : Finset (Fin 4)) → ZMod 2) → ℂ) :
    w4Proj *ᵥ v = (2⁻¹ : ℂ) • ((star w4u0 ⬝ᵥ v) • w4u0 + (star w4u1 ⬝ᵥ v) • w4u1) := by
  obtain ⟨h00, h11, -, -⟩ := w4u_gram
  simp only [w4Proj, add_mulVec, TauCeti.rankOneHermitianProjector_mulVec, h00, h11,
    div_eq_inv_mul, smul_add, smul_smul]

private theorem w4Proj_isStarProjection : IsStarProjection w4Proj := by
  obtain ⟨-, -, h01, -⟩ := w4u_gram
  refine (TauCeti.isStarProjection_rankOneHermitianProjector w4u0).add
    (TauCeti.isStarProjection_rankOneHermitianProjector w4u1) ?_
  rw [TauCeti.rankOneHermitianProjector_def, TauCeti.rankOneHermitianProjector_def,
    smul_mul_smul_comm, Matrix.vecMulVec_mul_vecMulVec, h01, zero_smul, Matrix.vecMulVec_zero,
    smul_zero]

private theorem w4Proj_range :
    LinearMap.range w4Proj.mulVecLin = Submodule.span ℂ ({w4u0, w4u1} : Set _) := by
  obtain ⟨h00, h11, h01, h10⟩ := w4u_gram
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩
    rw [mulVecLin_apply, w4Proj_mulVec v]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  · rintro x (rfl | rfl)
    · exact ⟨w4u0, by
        rw [mulVecLin_apply, w4Proj_mulVec, h00, h10, zero_smul, add_zero, smul_smul]; norm_num⟩
    · exact ⟨w4u1, by
        rw [mulVecLin_apply, w4Proj_mulVec, h01, h11, zero_smul, zero_add, smul_smul]; norm_num⟩

private theorem partialTrace_w4Proj :
    partialTrace (Finset.subset_univ ({0} : Finset (Fin 4))) w4Proj = 1 := by
  let hA : ({0} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
  let r (i : Fin 4) : ({0} : Finset (Fin 4)) → ZMod 2 :=
    Finset.restrict₂ (π := fun _ ↦ ZMod 2) hA (w4Cfg i)
  have hnot (i j : Fin 4) (hij : i ≠ j) :
      ¬ ∀ k : ↥(Finset.univ : Finset (Fin 4)), (k : Fin 4) ∉ ({0} : Finset (Fin 4)) →
        w4Cfg i k = w4Cfg j k := by
    obtain ⟨k, hkA, hne⟩ := w4Cfg_diff_outside_zero i j hij
    exact fun H ↦ hne (H k hkA)
  have hsum : partialTrace hA w4Proj =
      (2⁻¹ : ℂ) • (Matrix.single (r 0) (r 0) 1 + Matrix.single (r 1) (r 1) 1 +
        Matrix.single (r 2) (r 2) 1 + Matrix.single (r 3) (r 3) 1) := by
    obtain ⟨h00, h11, -, -⟩ := w4u_gram
    rw [w4Proj, TauCeti.rankOneHermitianProjector_def, TauCeti.rankOneHermitianProjector_def,
      h00, h11, ← smul_add]
    simp only [w4u0, w4u1, partialTrace_smul, partialTrace_add, star_add, vecMulVec_add,
      add_vecMulVec, Pi.star_single, star_one, ← Matrix.single_eq_single_vecMulVec_single,
      partialTrace_single]
    rw [ite_eq_right (hnot 1 0 (by decide)), ite_eq_right (hnot 0 1 (by decide)),
      ite_eq_right (hnot 3 2 (by decide)), ite_eq_right (hnot 2 3 (by decide))]
    simp only [implies_true, ↓reduceIte, add_zero, zero_add, add_assoc, r]
  have hr2 : r 2 = r 0 := funext fun k ↦ by
    rw [Subsingleton.elim k ⟨0, Finset.mem_singleton_self 0⟩]; simp [r, Finset.restrict₂, w4Cfg]
  have hr3 : r 3 = r 1 := funext fun k ↦ by
    rw [Subsingleton.elim k ⟨0, Finset.mem_singleton_self 0⟩]; simp [r, Finset.restrict₂, w4Cfg]
  have hr01 : r 0 ≠ r 1 := fun h ↦ by
    have := congrFun h ⟨0, Finset.mem_singleton_self 0⟩
    simp [r, Finset.restrict₂, w4Cfg] at this
  have huniv : (Finset.univ : Finset (({0} : Finset (Fin 4)) → ZMod 2)) = {r 0, r 1} := by
    refine (Finset.eq_univ_of_card {r 0, r 1} ?_).symm
    rw [Finset.card_pair hr01, Fintype.card_fun, ZMod.card, Fintype.card_coe,
      Finset.card_singleton]
    norm_num
  have hpair : Matrix.single (r 0) (r 0) (1 : ℂ) + Matrix.single (r 1) (r 1) 1 = 1 := by
    rw [← Matrix.sum_single_one (α := ℂ) (m := ({0} : Finset (Fin 4)) → ZMod 2), huniv,
      Finset.sum_pair hr01]
  rw [hsum, hr2, hr3]
  have hdouble :
      Matrix.single (r 0) (r 0) (1 : ℂ) + Matrix.single (r 1) (r 1) 1 +
          Matrix.single (r 0) (r 0) 1 + Matrix.single (r 1) (r 1) 1 =
        (2 : ℂ) • (Matrix.single (r 0) (r 0) 1 + Matrix.single (r 1) (r 1) 1) := by
    rw [two_smul]; abel
  rw [hdouble, hpair, smul_smul]; norm_num

private theorem w4Proj_rank : w4Proj.rank = 2 := by
  refine w4Proj_isStarProjection.isIdempotentElem.rank_eq_of_trace_eq ?_
  rw [← trace_partialTrace (Finset.subset_univ ({0} : Finset (Fin 4))) w4Proj,
    partialTrace_w4Proj, Matrix.trace_one, Fintype.card_fun, ZMod.card, Fintype.card_coe,
    Finset.card_singleton]
  norm_num

private theorem w4Proj_mat_elem
    (O : Matrix (({0} : Finset (Fin 4)) → ZMod 2) (({0} : Finset (Fin 4)) → ZMod 2) ℂ)
    {a b : (↥(Finset.univ : Finset (Fin 4)) → ZMod 2) → ℂ}
    (ha : a ∈ ({w4u0, w4u1} : Set _)) (hb : b ∈ ({w4u0, w4u1} : Set _)) :
    star a ⬝ᵥ (inclusion (Finset.subset_univ ({0} : Finset (Fin 4))) O *ᵥ b) =
      ((2⁻¹ : ℂ) * (O (fun _ ↦ 0) (fun _ ↦ 0) + O (fun _ ↦ 1) (fun _ ↦ 1))) *
        (star a ⬝ᵥ b) := by
  let A : Finset (Fin 4) := {0}
  have hA : A ⊆ Finset.univ := Finset.subset_univ A
  obtain ⟨h00, h11, h01, h10⟩ := w4u_gram
  have hO_off {i j : Fin 4} (hij : i ≠ j) : inclusion hA O (w4Cfg i) (w4Cfg j) = 0 := by
    obtain ⟨k, hkA, hne⟩ := w4Cfg_diff_outside_zero i j hij
    rw [inclusion_apply, ite_eq_right (fun H ↦ hne (H k hkA))]
  have hO_diag (i : Fin 4) : inclusion hA O (w4Cfg i) (w4Cfg i) =
      O (fun _ ↦ w4Cfg i ⟨0, Finset.mem_univ 0⟩) (fun _ ↦ w4Cfg i ⟨0, Finset.mem_univ 0⟩) := by
    rw [inclusion_apply, ite_eq_left (fun _ _ ↦ rfl)]
    congr 1 <;> (ext k; simp [Subsingleton.elim k ⟨0, Finset.mem_singleton_self 0⟩])
  have hpair (i j : Fin 4) :
      star (Pi.single (w4Cfg i) (1 : ℂ)) ⬝ᵥ (inclusion hA O *ᵥ Pi.single (w4Cfg j) 1) =
        inclusion hA O (w4Cfg i) (w4Cfg j) := by
    simp
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rw [h00]
    simp only [w4u0, star_add, add_dotProduct, mulVec_add, dotProduct_add, hpair, hO_diag,
      hO_off (by decide : (0 : Fin 4) ≠ 1), hO_off (by decide : (1 : Fin 4) ≠ 0)]
    simp only [w4Cfg]
    ring
  · rw [h01]
    simp only [w4u0, w4u1, star_add, add_dotProduct, mulVec_add, dotProduct_add, hpair,
      hO_off (by decide : (0 : Fin 4) ≠ 2), hO_off (by decide : (0 : Fin 4) ≠ 3),
      hO_off (by decide : (1 : Fin 4) ≠ 2), hO_off (by decide : (1 : Fin 4) ≠ 3)]
    ring
  · rw [h10]
    simp only [w4u0, w4u1, star_add, add_dotProduct, mulVec_add, dotProduct_add, hpair,
      hO_off (by decide : (2 : Fin 4) ≠ 0), hO_off (by decide : (3 : Fin 4) ≠ 0),
      hO_off (by decide : (2 : Fin 4) ≠ 1), hO_off (by decide : (3 : Fin 4) ≠ 1)]
    ring
  · rw [h11]
    simp only [w4u1, star_add, add_dotProduct, mulVec_add, dotProduct_add, hpair, hO_diag,
      hO_off (by decide : (2 : Fin 4) ≠ 3), hO_off (by decide : (3 : Fin 4) ≠ 2)]
    simp only [w4Cfg, show (0 : Fin 4) < 2 by decide, ↓reduceIte]
    ring

private theorem isLocallyIndistinguishable_w4Proj :
    IsLocallyIndistinguishable (Finset.subset_univ ({0} : Finset (Fin 4))) w4Proj := by
  have hA : ({0} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
  rw [isLocallyIndistinguishable_iff_forall_mem_range hA w4Proj_isStarProjection]
  intro O
  let c : ℂ := (2⁻¹ : ℂ) * (O (fun _ ↦ 0) (fun _ ↦ 0) + O (fun _ ↦ 1) (fun _ ↦ 1))
  refine ⟨c, fun ψ hψ φ hφ ↦ ?_⟩
  rw [w4Proj_range] at hψ hφ
  have hsub : star ψ ⬝ᵥ (inclusion hA O *ᵥ φ) - c * (star ψ ⬝ᵥ φ) =
      star ψ ⬝ᵥ ((inclusion hA O - c • 1) *ᵥ φ) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [← sub_eq_zero, hsub]
  refine Matrix.star_dotProduct_eq_zero_of_mem_span (fun a ha ↦ ?_) hψ
  refine Matrix.dotProduct_mulVec_eq_zero_of_mem_span (fun b hb ↦ ?_) hφ
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    w4Proj_mat_elem O ha hb, sub_self]

/-- Nontrivial simultaneous witness: on four qubits with `A = {0}`, there exist distinct star
projections `P` and `Q` with `P.rank = 2` that satisfy both TQO-1 and TQO-2. -/
theorem exists_isLocallyIndistinguishable_and_reducedKernelsAgree_rank_two :
    let Λ : Finset (Fin 4) := Finset.univ
    let A : Finset (Fin 4) := {0}
    ∃ (hA : A ⊆ Λ) (P Q : Matrix (Λ → ZMod 2) (Λ → ZMod 2) ℂ),
      IsStarProjection P ∧ IsStarProjection Q ∧ P.rank = 2 ∧ P ≠ Q ∧
        IsLocallyIndistinguishable hA P ∧ ReducedKernelsAgree hA P Q := by
  intro Λ A
  have hA : A ⊆ Λ := Finset.subset_univ A
  have hker : ReducedKernelsAgree hA w4Proj 1 := by
    rw [reducedKernelsAgree_iff, partialTrace_w4Proj, ker_partialTrace_one hA]; ext v; simp
  have hPQ : w4Proj ≠ 1 := fun h ↦ by
    have : w4Proj.rank = 16 := by rw [h, Matrix.rank_one, Fintype.card_fun, ZMod.card]; decide
    have hrank := w4Proj_rank
    omega
  exact ⟨hA, w4Proj, 1, w4Proj_isStarProjection, IsStarProjection.one _, w4Proj_rank, hPQ,
    isLocallyIndistinguishable_w4Proj, hker⟩

end RankTwoWitness

end TauCeti.QuantumSpin
