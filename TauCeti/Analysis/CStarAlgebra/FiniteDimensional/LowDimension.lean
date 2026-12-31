/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.FiniteDimensional.Classification
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.Algebra.Star.Pi
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# C⋆-algebras of dimension at most four

By the classification of finite-dimensional C⋆-algebras, a C⋆-algebra of dimension `d < 4` is
`ℂ^d` (`TauCeti.CStarAlgebra.nonempty_starAlgEquiv_pi_of_finrank_lt_four`), so in these dimensions
the dimension determines the algebra. In dimension `4` it does not: `ℂ⁴` and `M_2(ℂ)` are not
isomorphic (`TauCeti.CStarAlgebra.isEmpty_pi_fin_four_starAlgEquiv_cstarMatrix`).

The `n × n` matrices over a field contain at most `n` nonzero orthogonal idempotents
(`Matrix.OrthogonalIdempotents.card_le_card`). So if a direct sum of matrix algebras embeds in
`M_n(ℂ)`, then the block sizes add up to at most `n`, even if the embedding is not required to
preserve the unit (`StarAlgEquiv.sum_card_le_card_of_injective`). Hence a commutative C⋆-algebra
which embeds in `M_n(ℂ)` has dimension at most `n`
(`TauCeti.CStarAlgebra.finrank_le_card_of_mul_comm_of_injective`), and a three-dimensional
C⋆-algebra does not embed in `M_2(ℂ)`
(`TauCeti.CStarAlgebra.not_injective_nonUnitalAlgHom_cstarMatrix_fin_two_of_finrank_eq_three`).
-/

public section

open Module

namespace StarAlgEquiv

/-- If a direct sum of matrix algebras embeds in `M_n(ℂ)`, then the block sizes add up to at most
`n`. The embedding need not preserve the unit or the adjoint. -/
theorem sum_card_le_card_of_injective {A : Type*} [NonUnitalNonAssocSemiring A] [Star A]
    [Module ℂ A] {ι : Type*} [Fintype ι] {m : ι → Type*} [∀ i, Fintype (m i)]
    (e : A ≃⋆ₐ[ℂ] ∀ i, CStarMatrix (m i) (m i) ℂ) {n : Type*} [Fintype n]
    (f : A →ₙₐ[ℂ] CStarMatrix n n ℂ) (hf : Function.Injective f) :
    ∑ i, Fintype.card (m i) ≤ Fintype.card n := by
  classical
  -- The images of the diagonal matrix units are nonzero orthogonal idempotents.
  have he : OrthogonalIdempotents fun x : Σ i, m i ↦
      CStarMatrix.ofMatrix.symm (f (e.matrixUnitBasis ⟨x.1, x.2, x.2⟩)) := by
    refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · rw [IsIdempotentElem, ← CStarMatrix.ofMatrix_symm_mul, ← map_mul f,
        matrixUnitBasis_mul_matrixUnitBasis_same]
    · obtain ⟨i, p⟩ := x
      obtain ⟨j, q⟩ := y
      have h0 : e.matrixUnitBasis ⟨i, p, p⟩ * e.matrixUnitBasis ⟨j, q, q⟩ = 0 := by
        obtain rfl | hij := eq_or_ne i j
        · exact e.matrixUnitBasis_mul_matrixUnitBasis_of_ne i p (fun h ↦ hxy (by rw [h])) q
        · exact e.matrixUnitBasis_mul_matrixUnitBasis_of_fst_ne hij
      rw [← CStarMatrix.ofMatrix_symm_mul, ← map_mul f, h0, map_zero,
        CStarMatrix.ofMatrix_symm_zero]
  simpa using Matrix.OrthogonalIdempotents.card_le_card he fun x h0 ↦
    e.matrixUnitBasis.ne_zero ⟨x.1, x.2, x.2⟩ <| hf <|
      (CStarMatrix.ofMatrix.symm.injective (h0.trans CStarMatrix.ofMatrix_symm_zero.symm)).trans
        (map_zero f).symm

end StarAlgEquiv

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
    e.forall_mul_comm_iff_forall_subsingleton.2 fun i ↦ ?_
  rw [← Fintype.card_le_one_iff_subsingleton]
  rw [e.finrank_eq_sum_card_sq] at h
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
/-- A commutative C⋆-algebra which embeds in `M_n(ℂ)` has dimension at most `n`. The embedding need
not preserve the unit or the adjoint. -/
theorem finrank_le_card_of_mul_comm_of_injective {n : Type*} [Fintype n]
    (h : ∀ a b : A, a * b = b * a) (f : A →ₙₐ[ℂ] CStarMatrix n n ℂ) (hf : Function.Injective f) :
    finrank ℂ A ≤ Fintype.card n := by
  have : FiniteDimensional ℂ A := .of_injective (LinearMap.ofClass f) hf
  obtain ⟨k, m, -, ⟨e⟩⟩ := exists_nonempty_starAlgEquiv_pi_cstarMatrix A
  have hs := e.forall_mul_comm_iff_forall_subsingleton.1 h
  -- Every block has size at most one, so its dimension is at most its size.
  rw [e.finrank_eq_sum_card_sq]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (e.sum_card_le_card_of_injective f hf)
  have := Fintype.card_le_one_iff_subsingleton.2 (hs i)
  nlinarith

omit [FiniteDimensional ℂ A] in
/-- A three-dimensional C⋆-algebra does not embed in `M_2(ℂ)`, not even with a different unit. -/
theorem not_injective_nonUnitalAlgHom_cstarMatrix_fin_two_of_finrank_eq_three
    (h : finrank ℂ A = 3) (f : A →ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) :
    ¬ Function.Injective f := by
  intro hf
  obtain ⟨e⟩ := nonempty_starAlgEquiv_pi_fin_three h
  have := finrank_le_card_of_mul_comm_of_injective
    (fun a b ↦ EquivLike.injective e (by rw [map_mul, map_mul, mul_comm])) f hf
  simp [h] at this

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
  have := (StarAlgEquiv.funUnique ℂ Unit
    (CStarMatrix (Fin 2) (Fin 2) ℂ)).symm.forall_mul_comm_iff_forall_subsingleton.1
      (fun a b ↦ EquivLike.injective e.symm (by rw [map_mul, map_mul, mul_comm])) ()
  exact not_subsingleton (Fin 2) this

end TauCeti.CStarAlgebra
