/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.TopologicalOrder.Basic
import TauCeti.LinearAlgebra.Matrix.Rank.Idempotent
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# Independence and non-vacuity witnesses for TQO-1 and TQO-2

This file constructs concrete finite-qubit star projections exercising the two local topological
quantum order conditions `TauCeti.QuantumSpin.IsLocallyIndistinguishable` (TQO-1) and
`TauCeti.QuantumSpin.ReducedKernelsAgree` (TQO-2):

* `exists_isLocallyIndistinguishable_and_not_reducedKernelsAgree`: on two qubits with `A = {0}`,
  the rank-1 projector `|00⟩⟨00|` satisfies TQO-1 but not TQO-2 against `1`.
* `exists_reducedKernelsAgree_and_not_isLocallyIndistinguishable`: on two qubits with `A = {0}`,
  the rank-2 projector fixing qubit `1` to `0` satisfies TQO-2 against `1` but not TQO-1.
* `exists_reducedKernelsAgree_and_normalized_partialTrace_ne`: on two qubits with `A = {0}`,
  `1 - |11⟩⟨11|` and `1` have equal reduced kernels yet distinct normalized partial traces.
* `exists_isLocallyIndistinguishable_and_reducedKernelsAgree_rank_two`: on four qubits with
  `A = {0}`, the rank-2 projector onto `span {|0000⟩ + |1111⟩, |0011⟩ + |1100⟩}` satisfies both
  TQO-1 and TQO-2 against `1`.

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, `arXiv:1001.0344v1`, §2.2, pp. 8–9.
-/

public section

open Matrix

namespace TauCeti.QuantumSpin

section Helpers

/-- Partial trace of `|s⟩⟨t|` over `Λ \ A`: equals `|s|_A⟩⟨t|_A|` when `s` and `t` agree off `A`,
and `0` otherwise. -/
private theorem partialTrace_vecMulVec_single {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {A Λ : Finset L} (hA : A ⊆ Λ) (s t : Λ → S) :
    partialTrace hA (Matrix.vecMulVec (Pi.single s (1 : ℂ)) (star (Pi.single t (1 : ℂ)))) =
      if ∀ i : Λ, (i : L) ∉ A → s i = t i then
        Matrix.vecMulVec
          (Pi.single (Finset.restrict₂ (π := fun _ ↦ S) hA s) (1 : ℂ))
          (star (Pi.single (Finset.restrict₂ (π := fun _ ↦ S) hA t) (1 : ℂ)))
      else 0 := by
  ext ρ τ
  rw [partialTrace_apply]
  have hterm (ζ : {i : Λ // (i : L) ∉ A} → S) :
      Matrix.vecMulVec (Pi.single s (1 : ℂ)) (star (Pi.single t (1 : ℂ)))
          ((configurationEquiv hA).symm (ρ, ζ)) ((configurationEquiv hA).symm (τ, ζ)) =
        if (configurationEquiv hA).symm (ρ, ζ) = s ∧ (configurationEquiv hA).symm (τ, ζ) = t
        then 1 else 0 := by
    simp only [vecMulVec_apply]
    by_cases h1 : (configurationEquiv hA).symm (ρ, ζ) = s <;>
      by_cases h2 : (configurationEquiv hA).symm (τ, ζ) = t <;> simp [h1, h2]
  simp_rw [hterm]
  split_ifs with hagree
  · by_cases hρτ : ρ = Finset.restrict₂ (π := fun _ ↦ S) hA s ∧
        τ = Finset.restrict₂ (π := fun _ ↦ S) hA t
    · rcases hρτ with ⟨rfl, rfl⟩
      let ζ₀ : {i : Λ // (i : L) ∉ A} → S := fun i ↦ s i.val
      rw [Finset.sum_eq_single ζ₀]
      · have hs : (configurationEquiv hA).symm
            (Finset.restrict₂ (π := fun _ ↦ S) hA s, ζ₀) = s := funext fun i ↦ by
          by_cases hi : (i : L) ∈ A <;>
            simp [configurationEquiv_symm_apply_of_mem, configurationEquiv_symm_apply_of_notMem,
              hi, ζ₀, Finset.restrict₂]
        have ht : (configurationEquiv hA).symm
            (Finset.restrict₂ (π := fun _ ↦ S) hA t, ζ₀) = t := funext fun i ↦ by
          by_cases hi : (i : L) ∈ A <;>
            simp [configurationEquiv_symm_apply_of_mem, configurationEquiv_symm_apply_of_notMem,
              hi, ζ₀, Finset.restrict₂, hagree]
        simp [vecMulVec_apply, hs, ht]
      · exact fun ζ _ hne ↦ ite_eq_right fun ⟨h1, _⟩ ↦ hne <| funext fun i ↦ by
          simpa [configurationEquiv_symm_apply_of_notMem, i.property, ζ₀] using congrFun h1 i.val
      · simp
    · have hzero : ∀ ζ, ¬((configurationEquiv hA).symm (ρ, ζ) = s ∧
          (configurationEquiv hA).symm (τ, ζ) = t) := fun ζ ⟨h1, h2⟩ ↦ hρτ
        ⟨funext fun i ↦ by simpa [configurationEquiv_symm_apply_of_mem, i.property,
            Finset.restrict₂] using congrFun h1 ⟨i, hA i.property⟩,
          funext fun i ↦ by simpa [configurationEquiv_symm_apply_of_mem, i.property,
            Finset.restrict₂] using congrFun h2 ⟨i, hA i.property⟩⟩
      simp only [hzero, ↓reduceIte, Finset.sum_const_zero, vecMulVec_apply]
      by_cases hρ : ρ = Finset.restrict₂ (π := fun _ ↦ S) hA s
      · simp [hρ, show τ ≠ Finset.restrict₂ (π := fun _ ↦ S) hA t from fun ht ↦ hρτ ⟨hρ, ht⟩]
      · simp [hρ]
  · refine Finset.sum_eq_zero fun ζ _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hagree fun i hi ↦ ?_
    exact (by simpa [configurationEquiv_symm_apply_of_notMem, hi] using congrFun h1 i :
      ζ ⟨i, hi⟩ = s i).symm.trans
      (by simpa [configurationEquiv_symm_apply_of_notMem, hi] using congrFun h2 i)

/-- The partial trace of a single diagonal matrix unit `|σ₀⟩⟨σ₀|` is `|σ₀|_A⟩⟨σ₀|_A|`. -/
private theorem partialTrace_diagonal_single {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {A Λ : Finset L} (hA : A ⊆ Λ) (σ₀ : Λ → S) :
    partialTrace hA (Matrix.diagonal (Set.indicator {σ₀} (1 : (Λ → S) → ℂ))) =
      Matrix.diagonal (Set.indicator {Finset.restrict₂ (π := fun _ ↦ S) hA σ₀} 1) := by
  have h1 : Matrix.diagonal (Set.indicator {σ₀} (1 : (Λ → S) → ℂ)) =
      Matrix.vecMulVec (Pi.single σ₀ 1) (star (Pi.single σ₀ 1)) := by
    ext a b
    by_cases ha : a = σ₀ <;> by_cases hb : b = σ₀ <;>
      simp [vecMulVec_apply, Matrix.diagonal_apply, ha, hb, Ne.symm]
  have h2 : Matrix.diagonal (Set.indicator {Finset.restrict₂ (π := fun _ ↦ S) hA σ₀}
        (1 : (A → S) → ℂ)) =
      Matrix.vecMulVec (Pi.single (Finset.restrict₂ (π := fun _ ↦ S) hA σ₀) 1)
        (star (Pi.single (Finset.restrict₂ (π := fun _ ↦ S) hA σ₀) 1)) := by
    ext a b
    by_cases ha : a = Finset.restrict₂ (π := fun _ ↦ S) hA σ₀ <;>
      by_cases hb : b = Finset.restrict₂ (π := fun _ ↦ S) hA σ₀ <;>
      simp [vecMulVec_apply, Matrix.diagonal_apply, ha, hb, Ne.symm]
  rw [h1, partialTrace_vecMulVec_single, ite_eq_left (fun _ _ ↦ rfl), h2]

/-- `partialTrace hA 1` has trivial kernel when the local basis is nonempty. -/
private theorem ker_partialTrace_one {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] [Nonempty S] {A Λ : Finset L} (hA : A ⊆ Λ) :
    LinearMap.ker (partialTrace hA (1 : Matrix (Λ → S) (Λ → S) ℂ)).mulVecLin = ⊥ := by
  ext v
  simp [partialTrace_one]

/-- Tracing out `Λ \ A` from a single-basis projector on a complementary subset `B` equals `1`. -/
private theorem partialTrace_inclusion_diag_single_of_disjoint {L S : Type*} [DecidableEq L]
    [Fintype S] [DecidableEq S] {A B Λ : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hdisj : Disjoint A B) (hcov : A ∪ B = Λ) (zB : B → S) :
    partialTrace hA (inclusion hB (Matrix.diagonal (Set.indicator {zB} (1 : (B → S) → ℂ)))) =
      1 := by
  ext ρ τ
  rw [partialTrace_apply, Matrix.one_apply]
  let ζ₀ : {i : Λ // (i : L) ∉ A} → S := fun i ↦
    zB ⟨i.val, (Finset.mem_union.mp (hcov.symm ▸ i.val.property)).resolve_left i.property⟩
  rw [Finset.sum_eq_single ζ₀]
  · have hagree : (∀ i : Λ, (i : L) ∉ B →
        (configurationEquiv hA).symm (ρ, ζ₀) i =
          (configurationEquiv hA).symm (τ, ζ₀) i) ↔ ρ = τ := by
      refine ⟨fun H ↦ funext fun i ↦ ?_, fun h i _ ↦ by simp [h]⟩
      have hiB : (i : L) ∉ B := Finset.disjoint_left.mp hdisj i.property
      simpa [configurationEquiv_symm_apply_of_mem] using H ⟨i, hA i.property⟩ hiB
    have hres : Finset.restrict₂ (π := fun _ ↦ S) hB
        ((configurationEquiv hA).symm (ρ, ζ₀)) = zB := funext fun i ↦ by
      have hiA : (i : L) ∉ A := Finset.disjoint_right.mp hdisj i.property
      simp [Finset.restrict₂, configurationEquiv_symm_apply_of_notMem, hiA, ζ₀]
    rw [inclusion_apply, if_congr hagree rfl rfl, hres]
    by_cases hρτ : ρ = τ
    · subst hρτ; simp [hres]
    · simp [hρτ]
  · intro ζ _ hne
    rw [inclusion_apply]
    split_ifs
    · by_cases hres : Finset.restrict₂ (π := fun _ ↦ S) hB
          ((configurationEquiv hA).symm (ρ, ζ)) = zB
      · exfalso; apply hne; funext ⟨i, hiA⟩
        have hiB : (i : L) ∈ B :=
          (Finset.mem_union.mp (hcov.symm ▸ i.property)).resolve_left hiA
        have hi := congrFun hres ⟨i, hiB⟩
        simpa [Finset.restrict₂, configurationEquiv_symm_apply_of_notMem, hiA, ζ₀] using hi
      · simp [Matrix.diagonal_apply, hres]
    · rfl
  · simp

/-- Diagonal entry of `inclusion hA O * inclusion hB (diag {zB})` at a configuration fixing `B`. -/
private theorem inclusion_mul_inclusion_diag_single_apply {L S : Type*} [DecidableEq L]
    [Fintype S] [DecidableEq S] {A B Λ : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (O : Matrix (A → S) (A → S) ℂ) (zB : B → S) (σ : Λ → S)
    (hσ : Finset.restrict₂ (π := fun _ ↦ S) hB σ = zB) :
    (inclusion hA O * inclusion hB (Matrix.diagonal (Set.indicator {zB} (1 : (B → S) → ℂ)))) σ σ =
      O (Finset.restrict₂ (π := fun _ ↦ S) hA σ) (Finset.restrict₂ (π := fun _ ↦ S) hA σ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single σ]
  · simp [inclusion_apply, hσ]
  · intro ρ _ hne
    have hP0 : inclusion hB (Matrix.diagonal (Set.indicator {zB} (1 : (B → S) → ℂ))) ρ σ = 0 := by
      rw [inclusion_apply]
      split_ifs with h1
      · by_cases hρ : Finset.restrict₂ (π := fun _ ↦ S) hB ρ = zB
        · exfalso; apply hne; funext i
          by_cases hiB : (i : L) ∈ B
          · exact (congrFun hρ ⟨i, hiB⟩).trans (congrFun hσ ⟨i, hiB⟩).symm
          · exact h1 i hiB
        · simp [Matrix.diagonal_apply, hρ]
      · rfl
    rw [hP0, mul_zero]
  · simp

end Helpers

section SeparationWitnesses

/-- TQO-1 does not imply TQO-2: on two qubits with `A = {0}`, the rank-1 projector `|00⟩⟨00|`
satisfies TQO-1 while failing TQO-2 against the identity projector. -/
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
    rw [show P = Matrix.diagonal (Set.indicator {σ₀} 1) from rfl,
      Matrix.rank_diagonal_indicator_one]
    simp
  refine ⟨hA, P, 1, hP, IsStarProjection.one _, hP0, one_ne_zero, Matrix.mul_one P,
    isLocallyIndistinguishable_of_rank_le_one hA hP hrank, ?_⟩
  intro hker
  rw [reducedKernelsAgree_iff, ker_partialTrace_one hA] at hker
  let v : (A → ZMod 2) → ℂ := Pi.single (fun _ ↦ (1 : ZMod 2)) 1
  have hvP : v ∈ LinearMap.ker (partialTrace hA P).mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, partialTrace_diagonal_single hA σ₀]
    ext τ
    have hne : (fun _ : A ↦ (1 : ZMod 2)) ≠ Finset.restrict₂ (π := fun _ ↦ ZMod 2) hA σ₀ :=
      fun h ↦ by simpa [σ₀, Finset.restrict₂] using congrFun h ⟨0, Finset.mem_singleton_self 0⟩
    by_cases hτ : τ = Finset.restrict₂ (π := fun _ ↦ ZMod 2) hA σ₀ <;>
      simp [mulVec_diagonal, v, hτ, hne.symm]
  have hv0 : v = 0 := by simpa [hker] using hvP
  simpa [v] using congrFun hv0 (fun _ ↦ 1)

/-- TQO-2 does not imply TQO-1: on two qubits with `A = {0}`, the rank-2 projector fixing qubit
`1` to `0` satisfies TQO-2 against the identity projector while failing TQO-1. -/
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
  let P : Matrix (Λ → ZMod 2) (Λ → ZMod 2) ℂ :=
    inclusion hB (Matrix.diagonal (Set.indicator {zB} 1))
  have hP : IsStarProjection P :=
    (Matrix.isStarProjection_diagonal_indicator_one {zB}).map (inclusion hB)
  let σ₀ : Λ → ZMod 2 := fun _ ↦ 0
  let σ₁ : Λ → ZMod 2 := fun _ ↦ 1
  let σ₁₀ : Λ → ZMod 2 := fun i ↦ if (i : Fin 2) = 0 then 1 else 0
  have hP0 : P ≠ 0 := fun h ↦ by
    have hz : Finset.restrict₂ (π := fun _ ↦ ZMod 2) hB σ₀ = zB := rfl
    simpa [P, inclusion_apply, hz] using congrFun (congrFun h σ₀) σ₀
  have hPQ : P ≠ 1 := fun h ↦ by
    have hnz : Finset.restrict₂ (π := fun _ ↦ ZMod 2) hB σ₁ ≠ zB := fun heq ↦ by
      simpa [σ₁, zB] using congrFun heq ⟨1, Finset.mem_singleton_self 1⟩
    simpa [P, inclusion_apply, hnz] using congrFun (congrFun h σ₁) σ₁
  have hker : ReducedKernelsAgree hA P 1 := by
    rw [reducedKernelsAgree_iff,
      partialTrace_inclusion_diag_single_of_disjoint hA hB (by decide) (by decide) zB,
      ker_partialTrace_one hA]
    ext v; simp
  refine ⟨hA, P, 1, hP, IsStarProjection.one _, hP0, one_ne_zero, hPQ, Matrix.mul_one P, hker, ?_⟩
  intro htqo1
  let zA : A → ZMod 2 := fun _ ↦ 0
  let O : Matrix (A → ZMod 2) (A → ZMod 2) ℂ := Matrix.diagonal (Set.indicator {zA} 1)
  obtain ⟨c, hc⟩ := htqo1.exists_mul_inclusion_mul_eq_smul O
  have hcomm : Commute P (inclusion hA O) := commute_inclusion_inclusion hB hA (by decide) _ _
  have hOP : inclusion hA O * P = c • P := by
    rw [Matrix.mul_assoc, ← hcomm.eq, ← Matrix.mul_assoc, hP.isIdempotentElem.eq] at hc
    rwa [← hcomm.eq]
  have hz0 : Finset.restrict₂ (π := fun _ ↦ ZMod 2) hB σ₀ = zB := rfl
  have hz10 : Finset.restrict₂ (π := fun _ ↦ ZMod 2) hB σ₁₀ = zB := funext fun i ↦ by
    rw [Subsingleton.elim i ⟨1, Finset.mem_singleton_self 1⟩]; simp [σ₁₀, zB]
  have h00 := congrFun (congrFun hOP σ₀) σ₀
  have h10 := congrFun (congrFun hOP σ₁₀) σ₁₀
  rw [inclusion_mul_inclusion_diag_single_apply hA hB O zB σ₀ hz0] at h00
  rw [inclusion_mul_inclusion_diag_single_apply hA hB O zB σ₁₀ hz10] at h10
  have hzA : Finset.restrict₂ (π := fun _ ↦ ZMod 2) hA σ₀ = zA := rfl
  have hnzA : Finset.restrict₂ (π := fun _ ↦ ZMod 2) hA σ₁₀ ≠ zA := fun heq ↦ by
    simpa [σ₁₀, zA] using congrFun heq ⟨0, Finset.mem_singleton_self 0⟩
  simp [O, P, inclusion_apply, hz0, hz10, hzA, hnzA] at h00 h10
  exact one_ne_zero (h00.trans h10.symm)

/-- TQO-2 requires equality of reduced kernels, not equality of normalized reduced density
matrices: on two qubits with `A = {0}`, `P = 1 - |11⟩⟨11|` and `Q = 1` agree in reduced kernel
while having distinct normalized partial traces. -/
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
    rw [show P = 1 - R from rfl, hsub, partialTrace_one,
      partialTrace_diagonal_single hA σ₁, hcard]
    ext ρ τ
    by_cases hρτ : ρ = τ
    · subst hρτ
      by_cases hρ : ρ = oA
      · simp [hρ, oA]; norm_num
      · simp [hρ, oA]
    · simp [hρτ]
  have hker : ReducedKernelsAgree hA P 1 := by
    rw [reducedKernelsAgree_iff, hdiagP, ker_partialTrace_one hA]
    ext v
    simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_bot, funext_iff, Pi.zero_apply,
      mulVec_diagonal]
    exact forall_congr' fun ρ ↦ by split_ifs <;> norm_num
  have htr1 : (1 : Matrix (Λ → ZMod 2) (Λ → ZMod 2) ℂ).trace = 4 := by
    simp [Matrix.trace, ZMod.card, Λ]
  have htrP : P.trace = 3 := by
    have htrR : R.trace = 1 := by simp [R, Matrix.trace]
    rw [show P = 1 - R from rfl, Matrix.trace_sub, htr1, htrR]; norm_num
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
  (2⁻¹ : ℂ) • (Matrix.vecMulVec w4u0 (star w4u0) + Matrix.vecMulVec w4u1 (star w4u1))

private theorem w4Cfg_injective : Function.Injective w4Cfg := by
  intro i j h
  have h0 := congrFun h ⟨0, Finset.mem_univ 0⟩
  have h2 := congrFun h ⟨2, Finset.mem_univ 2⟩
  fin_cases i <;> fin_cases j <;> simp_all [w4Cfg]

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
  simp [w4Proj, smul_mulVec, add_mulVec, vecMulVec_mulVec]

private theorem w4Proj_isStarProjection : IsStarProjection w4Proj := by
  obtain ⟨h00, h11, h01, h10⟩ := w4u_gram
  refine ⟨Matrix.ext_iff_mulVec.mpr fun v ↦ ?_, ?_⟩
  · rw [← mulVec_mulVec, w4Proj_mulVec v, w4Proj_mulVec]
    simp only [dotProduct_smul, dotProduct_add, h00, h11, h01, h10, smul_eq_mul,
      mul_zero, add_zero, zero_add]
    ext σ; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  · simp only [IsSelfAdjoint, star_eq_conjTranspose, w4Proj, conjTranspose_smul,
      conjTranspose_add, conjTranspose_vecMulVec, star_star]
    congr 1; norm_num

private theorem w4Proj_range_and_rank :
    LinearMap.range w4Proj.mulVecLin = Submodule.span ℂ ({w4u0, w4u1} : Set _) ∧
      w4Proj.rank = 2 := by
  obtain ⟨h00, h11, h01, h10⟩ := w4u_gram
  have hne {i j : Fin 4} (h : i ≠ j) : w4Cfg i ≠ w4Cfg j := w4Cfg_injective.ne h
  have hrange : LinearMap.range w4Proj.mulVecLin = Submodule.span ℂ ({w4u0, w4u1} : Set _) := by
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
  have hli : LinearIndependent ℂ ![w4u0, w4u1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc0 := congrFun hc (w4Cfg 0)
    have hc2 := congrFun hc (w4Cfg 2)
    have h01' := hne (show (0 : Fin 4) ≠ 1 by decide)
    have h02' := hne (show (0 : Fin 4) ≠ 2 by decide)
    have h03' := hne (show (0 : Fin 4) ≠ 3 by decide)
    have h12' := hne (show (1 : Fin 4) ≠ 2 by decide)
    have h23' := hne (show (2 : Fin 4) ≠ 3 by decide)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, w4u0, w4u1, Pi.single_eq_same,
      Pi.single_eq_of_ne h01', Pi.single_eq_of_ne h02', Pi.single_eq_of_ne h03',
      Pi.single_eq_of_ne h02'.symm, Pi.single_eq_of_ne h12'.symm,
      Pi.single_eq_of_ne h23', smul_eq_mul, add_zero, zero_add, mul_one, mul_zero] at hc0 hc2
    fin_cases i
    · exact hc0
    · exact hc2
  have hrank : w4Proj.rank = 2 := by
    rw [← Matrix.finrank_range_mulVecLin, hrange,
      show ({w4u0, w4u1} : Set _) = Set.range ![w4u0, w4u1] by ext; simp [or_comm],
      finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨hrange, hrank⟩

private theorem partialTrace_w4Proj_eq_sum (A : Finset (Fin 4)) (hA_eq : A = {0})
    (hA : A ⊆ Finset.univ) :
    let r (i : Fin 4) : A → ZMod 2 := Finset.restrict₂ (π := fun _ ↦ ZMod 2) hA (w4Cfg i)
    partialTrace hA w4Proj =
      (2⁻¹ : ℂ) •
        (Matrix.vecMulVec (Pi.single (r 0) 1) (star (Pi.single (r 0) 1)) +
          Matrix.vecMulVec (Pi.single (r 1) 1) (star (Pi.single (r 1) 1)) +
          Matrix.vecMulVec (Pi.single (r 2) 1) (star (Pi.single (r 2) 1)) +
          Matrix.vecMulVec (Pi.single (r 3) 1) (star (Pi.single (r 3) 1))) := by
  subst hA_eq
  intro r
  have hnot (i j : Fin 4) (hij : i ≠ j) :
      ¬ ∀ k : ↥(Finset.univ : Finset (Fin 4)), (k : Fin 4) ∉ ({0} : Finset (Fin 4)) →
        w4Cfg i k = w4Cfg j k := by
    obtain ⟨k, hkA, hne⟩ := w4Cfg_diff_outside_zero i j hij
    exact fun H ↦ hne (H k hkA)
  simp only [w4Proj, w4u0, w4u1, partialTrace_smul, partialTrace_add, star_add, vecMulVec_add,
    add_vecMulVec, partialTrace_vecMulVec_single]
  rw [ite_eq_right (hnot 1 0 (by decide)), ite_eq_right (hnot 0 1 (by decide)),
    ite_eq_right (hnot 3 2 (by decide)), ite_eq_right (hnot 2 3 (by decide))]
  simp only [implies_true, ↓reduceIte, add_zero, zero_add, add_assoc, r]

private theorem partialTrace_w4Proj :
    partialTrace (Finset.subset_univ ({0} : Finset (Fin 4))) w4Proj = 1 := by
  rw [partialTrace_w4Proj_eq_sum {0} rfl (Finset.subset_univ {0})]
  dsimp only
  ext ρ τ
  have hbit (u : ({0} : Finset (Fin 4)) → ZMod 2) : u ⟨0, Finset.mem_singleton_self 0⟩ = 0 ∨
      u ⟨0, Finset.mem_singleton_self 0⟩ = 1 := by
    generalize u ⟨0, Finset.mem_singleton_self 0⟩ = x
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hr_eq (i : Fin 4) (u : ({0} : Finset (Fin 4)) → ZMod 2) :
      u = Finset.restrict₂ (π := fun _ ↦ ZMod 2) (Finset.subset_univ {0}) (w4Cfg i) ↔
        u ⟨0, Finset.mem_singleton_self 0⟩ = w4Cfg i ⟨0, Finset.mem_univ 0⟩ :=
    ⟨fun h ↦ by simpa [Finset.restrict₂] using congrFun h ⟨0, Finset.mem_singleton_self 0⟩,
     fun h ↦ funext fun k ↦ by
       rw [Subsingleton.elim k ⟨0, Finset.mem_singleton_self 0⟩]
       simpa [Finset.restrict₂] using h⟩
  by_cases hρτ : ρ = τ
  · subst hρτ
    rcases hbit ρ with h0 | h1
    · simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
        Pi.single_apply, Matrix.one_apply_eq, smul_eq_mul, hr_eq, h0]
      simp [w4Cfg]
      norm_num
    · simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
        Pi.single_apply, Matrix.one_apply_eq, smul_eq_mul, hr_eq, h1]
      simp [w4Cfg]
      norm_num
  · have hne0 : ρ ⟨0, Finset.mem_singleton_self 0⟩ ≠ τ ⟨0, Finset.mem_singleton_self 0⟩ :=
      fun h ↦ hρτ (funext fun k ↦ by
        rw [Subsingleton.elim k ⟨0, Finset.mem_singleton_self 0⟩]; exact h)
    rcases hbit ρ with h0 | h1 <;> rcases hbit τ with h0' | h1'
    · exact absurd (h0.trans h0'.symm) hne0
    · simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
        Pi.single_apply, Matrix.one_apply_ne hρτ, smul_eq_mul, hr_eq, h0, h1']
      simp [w4Cfg]
    · simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
        Pi.single_apply, Matrix.one_apply_ne hρτ, smul_eq_mul, hr_eq, h1, h0']
      simp [w4Cfg]
    · exact absurd (h1.trans h1'.symm) hne0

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
  obtain ⟨hrange, _⟩ := w4Proj_range_and_rank
  rw [isLocallyIndistinguishable_iff_forall_mem_range hA w4Proj_isStarProjection]
  intro O
  refine ⟨(2⁻¹ : ℂ) * (O (fun _ ↦ 0) (fun _ ↦ 0) + O (fun _ ↦ 1) (fun _ ↦ 1)),
    fun ψ hψ φ hφ ↦ ?_⟩
  rw [hrange] at hψ hφ
  refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by simp [star_add, add_dotProduct, hx, hy, mul_add])
    (fun r x _ hx ↦ by simp [star_smul, smul_dotProduct, hx, mul_left_comm]) hψ
  refine Submodule.span_induction (fun b hb ↦ w4Proj_mat_elem O ha hb) (by simp)
    (fun x y _ _ hx hy ↦ by simp [mulVec_add, dotProduct_add, hx, hy, mul_add])
    (fun r x _ hx ↦ by simp [mulVec_smul, dotProduct_smul, hx, mul_left_comm]) hφ

/-- Nontrivial simultaneous witness: on four qubits with `A = {0}`, a rank-2 star projection `P`
(spanned by `|0000⟩ + |1111⟩` and `|0011⟩ + |1100⟩`) satisfies both TQO-1 and TQO-2 against the
identity projector. -/
theorem exists_isLocallyIndistinguishable_and_reducedKernelsAgree_rank_two :
    let Λ : Finset (Fin 4) := Finset.univ
    let A : Finset (Fin 4) := {0}
    ∃ (hA : A ⊆ Λ) (P Q : Matrix (Λ → ZMod 2) (Λ → ZMod 2) ℂ),
      IsStarProjection P ∧ IsStarProjection Q ∧ P.rank = 2 ∧ P ≠ Q ∧
        IsLocallyIndistinguishable hA P ∧ ReducedKernelsAgree hA P Q := by
  intro Λ A
  have hA : A ⊆ Λ := Finset.subset_univ A
  obtain ⟨_, hrank⟩ := w4Proj_range_and_rank
  have hker : ReducedKernelsAgree hA w4Proj 1 := by
    rw [reducedKernelsAgree_iff, partialTrace_w4Proj, ker_partialTrace_one hA]; ext v; simp
  have hPQ : w4Proj ≠ 1 := fun h ↦ by
    have : w4Proj.rank = 16 := by rw [h, Matrix.rank_one, Fintype.card_fun, ZMod.card]; decide
    omega
  exact ⟨hA, w4Proj, 1, w4Proj_isStarProjection, IsStarProjection.one _, hrank, hPQ,
    isLocallyIndistinguishable_w4Proj, hker⟩

end RankTwoWitness

end TauCeti.QuantumSpin
