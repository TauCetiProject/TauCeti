/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.Idempotents
public import TauCeti.Analysis.CStarAlgebra.FiniteDimensional.Classification
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# C⋆-algebras of dimension at most four

By the classification of finite-dimensional C⋆-algebras, a C⋆-algebra of dimension `d < 4` is
`ℂ^d` (`TauCeti.CStarAlgebra.nonempty_starAlgEquiv_pi_of_finrank_lt_four`), so in these dimensions
the dimension determines the algebra. In dimension `4` it does not: `ℂ⁴` and `M_2(ℂ)` are not
isomorphic (`TauCeti.CStarAlgebra.isEmpty_pi_fin_four_starAlgEquiv_cstarMatrix`).

The `n × n` matrices over a field contain at most `n` nonzero orthogonal idempotents
(`Matrix.OrthogonalIdempotents.card_le_card`). So a three-dimensional C⋆-algebra does not embed in
`M_2(ℂ)`, even if the embedding is not required to preserve the unit
(`TauCeti.CStarAlgebra.not_injective_of_finrank_eq_three`).
-/

public section

open Module

/-- There are at most `n` nonzero orthogonal idempotents in the `n × n` matrices over a field. -/
theorem Matrix.OrthogonalIdempotents.card_le_card {K ι n : Type*} [Field K] [Fintype ι] [Fintype n]
    [DecidableEq n] {e : ι → Matrix n n K} (he : OrthogonalIdempotents e) (h0 : ∀ i, e i ≠ 0) :
    Fintype.card ι ≤ Fintype.card n :=
  calc Fintype.card ι = ∑ _i : ι, 1 := by simp
    _ ≤ ∑ i, (e i).rank :=
      Finset.sum_le_sum fun i _ ↦ Nat.one_le_iff_ne_zero.2 fun h ↦ h0 i (rank_eq_zero_iff.1 h)
    _ = (∑ i, e i).rank := (OrthogonalIdempotents.rank_sum he _).symm
    _ ≤ _ := rank_le_card_width _

namespace TauCeti.CStarAlgebra

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

omit [FiniteDimensional ℂ B] in
/-- **C⋆-algebras of dimension at most three.** A C⋆-algebra of dimension `d < 4` is isomorphic, as
a star algebra, to `ℂ^d`. The bound is sharp: `M_2(ℂ)` is not commutative. -/
theorem nonempty_starAlgEquiv_pi_of_finrank_lt_four (h : finrank ℂ A < 4) :
    Nonempty (A ≃⋆ₐ[ℂ] (Fin (finrank ℂ A) → ℂ)) := by
  obtain ⟨k, n, -, ⟨e⟩⟩ := exists_nonempty_starAlgEquiv_pi_cstarMatrix A
  refine nonempty_starAlgEquiv_pi_of_mul_comm <|
    (forall_mul_comm_iff_forall_subsingleton e).2 fun i ↦ ?_
  rw [← Fintype.card_le_one_iff_subsingleton]
  rw [finrank_eq_sum_card_sq e] at h
  have := (Finset.single_le_sum (f := fun i ↦ Fintype.card (Fin (n i)) ^ 2)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_lt h
  by_contra! hi
  nlinarith

/-- C⋆-algebras of the same dimension `d < 4` are isomorphic. -/
theorem nonempty_starAlgEquiv_of_finrank_eq_of_lt_four (h : finrank ℂ A = finrank ℂ B)
    (hB : finrank ℂ B < 4) : Nonempty (A ≃⋆ₐ[ℂ] B) := by
  obtain ⟨e⟩ := nonempty_starAlgEquiv_pi_of_finrank_lt_four (h.trans_lt hB)
  obtain ⟨f⟩ := nonempty_starAlgEquiv_pi_of_finrank_lt_four hB
  rw [h] at e
  exact ⟨e.trans f.symm⟩

omit [FiniteDimensional ℂ A] in
/-- A two-dimensional C⋆-algebra is `ℂ²`. -/
theorem nonempty_starAlgEquiv_pi_fin_two (h : finrank ℂ A = 2) :
    Nonempty (A ≃⋆ₐ[ℂ] (Fin 2 → ℂ)) := by
  have : FiniteDimensional ℂ A := .of_finrank_pos (by lia)
  exact nonempty_starAlgEquiv_of_finrank_eq_of_lt_four (by simp [h]) (by simp)

omit [FiniteDimensional ℂ A] in
/-- A three-dimensional C⋆-algebra is `ℂ³`. -/
theorem nonempty_starAlgEquiv_pi_fin_three (h : finrank ℂ A = 3) :
    Nonempty (A ≃⋆ₐ[ℂ] (Fin 3 → ℂ)) := by
  have : FiniteDimensional ℂ A := .of_finrank_pos (by lia)
  exact nonempty_starAlgEquiv_of_finrank_eq_of_lt_four (by simp [h]) (by simp)

omit [FiniteDimensional ℂ A] in
/-- A three-dimensional C⋆-algebra does not embed in `M_2(ℂ)`, not even with a different unit. -/
theorem not_injective_of_finrank_eq_three (h : finrank ℂ A = 3)
    (f : A →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) : ¬ Function.Injective f := by
  intro hf
  obtain ⟨e⟩ := nonempty_starAlgEquiv_pi_fin_three h
  have he : OrthogonalIdempotents fun i : Fin 3 ↦
      CStarMatrix.ofMatrix.symm (f (e.symm (Pi.single i 1))) := by
    have h1 := (CompleteOrthogonalIdempotents.single fun _ : Fin 3 ↦ ℂ).toOrthogonalIdempotents
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [IsIdempotentElem, ← CStarMatrix.ofMatrix_symm_mul, ← map_mul f, ← map_mul e.symm,
        (h1.idem i).eq]
    · beta_reduce
      rw [← CStarMatrix.ofMatrix_symm_mul, ← map_mul f, ← map_mul e.symm, h1.ortho hij,
        map_zero, map_zero]
      rfl
  have := Matrix.OrthogonalIdempotents.card_le_card he fun i h0 ↦ by
    have h1 : f (e.symm (Pi.single i 1)) = 0 := CStarMatrix.ofMatrix.symm.injective h0
    have h2 := EquivLike.injective e.symm
      ((hf (h1.trans (map_zero f).symm)).trans (map_zero e.symm).symm)
    simp at h2
  simp at this

/-- `ℂ⁴` and `M_2(ℂ)` have the same dimension. -/
theorem finrank_pi_fin_four_eq_finrank_cstarMatrix :
    finrank ℂ (Fin 4 → ℂ) = finrank ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  rw [← (CStarMatrix.ofMatrixₗ (R := ℂ) (A := ℂ) (m := Fin 2) (n := Fin 2)).finrank_eq]
  simp [finrank_matrix]

/-- `ℂ⁴` and `M_2(ℂ)` are not isomorphic. By
`TauCeti.CStarAlgebra.nonempty_starAlgEquiv_of_finrank_eq_of_lt_four` they are a pair of
non-isomorphic C⋆-algebras of the smallest possible equal dimension. -/
theorem isEmpty_pi_fin_four_starAlgEquiv_cstarMatrix :
    IsEmpty ((Fin 4 → ℂ) ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨fun e ↦ ?_⟩
  have h : CStarMatrix.matrixUnit (0 : Fin 2) (1 : Fin 2) * CStarMatrix.matrixUnit 1 1 =
      CStarMatrix.matrixUnit 1 1 * CStarMatrix.matrixUnit 0 1 := by
    apply EquivLike.injective e.symm
    rw [map_mul, map_mul, mul_comm]
  have h' := congrFun₂ h 0 1
  simp [CStarMatrix.mul_apply, CStarMatrix.matrixUnit_apply] at h'

end TauCeti.CStarAlgebra
