/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.Algebra.Lie.CartanInvolution.RealRank
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.Orthogonal.Cartan
import TauCeti.Algebra.Lie.Orthogonal.RealRank
import TauCeti.Algebra.Lie.Prod.Ideal
import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Killing
import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.RealRank
import TauCeti.Algebra.Lie.Symplectic.IsSimple
import TauCeti.Algebra.Lie.Symplectic.RealRank
import TauCeti.Algebra.Lie.Symplectic.SpecialLinear
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Values of the real rank

* `𝔤𝔩_n(ℝ)` for `n ≥ 1` has real rank `0` because it is not semisimple
  (`TauCeti.not_hasTrivialRadical_matrix`), so it has no Cartan involution.
* `𝔰𝔬(n)` for `n ≥ 3`, for instance `𝔰𝔬(3)`, has negative definite Killing form
  (`LieAlgebra.Orthogonal.killingForm_so_self_neg`), so it has real rank `0`.
* `𝔰𝔭(4, ℝ)` and `𝔰𝔬(2, 3)` have real rank `2`.
* `𝔰𝔩₂(ℝ) × 𝔰𝔩₂(ℝ)` has real rank `2`, but none of its simple ideals has: each is isomorphic to
  `𝔰𝔩₂(ℝ)`, of real rank `1`.
-/

public section

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

/-- `𝔤𝔩_n(ℝ)`, `n ≥ 1`, has real rank `0`, since it is not semisimple. -/
theorem realRank_matrix {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    realRank (Matrix n n ℝ) = 0 :=
  realRank_eq_zero_of_not_isSemisimple fun _ ↦ not_hasTrivialRadical_matrix ℝ n inferInstance

/-- `𝔰𝔬(n)`, `n ≥ 3`, has real rank `0`. -/
theorem realRank_so {l : Type*} [Fintype l] [DecidableEq l] (hl : 3 ≤ Fintype.card l) :
    realRank (Orthogonal.so l ℝ) = 0 :=
  realRank_eq_zero_of_killingForm_neg (Orthogonal.killingForm_so_self_neg hl)

/-- The compact Lie algebra `𝔰𝔬(3)` has real rank `0`. -/
example : realRank (Orthogonal.so (Fin 3) ℝ) = 0 :=
  realRank_so (by simp)

/-- `𝔰𝔭(4, ℝ)` has real rank `2`. -/
example : realRank (Symplectic.sp (Fin 2) ℝ) = 2 := by
  simp [realRank_sp]

/-- `𝔰𝔬(2, 3)` has real rank `2`. -/
example : realRank (Orthogonal.so' (Fin 2) (Fin 3) ℝ) = 2 := by
  simp [realRank_so']

/-- `𝔰𝔩₂(ℝ) × 𝔰𝔩₂(ℝ)` has real rank `2`. -/
theorem realRank_sl_two_prod_sl_two :
    realRank (SpecialLinear.sl (Fin 2) ℝ × SpecialLinear.sl (Fin 2) ℝ) = 2 := by
  have := (SpecialLinear.isCartanInvolution_cartanInvolution (n := Fin 2) (K := ℝ)).isKilling
  rw [realRank_prod, realRank_sl]

/-- `𝔰𝔩₂(ℝ) = 𝔰𝔭(2, ℝ)` is simple. -/
private theorem isSimple_sl_two : IsSimple ℝ (SpecialLinear.sl (Fin 2) ℝ) := by
  let e : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ≃ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.reindexLieEquiv finSumFinEquiv
  refine (LieEquiv.ofSubalgebras (Symplectic.sp (Fin 1) ℝ) _ e ?_).isSimple_iff.mp inferInstance
  rw [Symplectic.sp_eq_sl]
  ext A
  rw [LieSubalgebra.mem_map]
  refine ⟨?_, fun hA ↦ ⟨e.symm A, ?_, e.apply_symm_apply A⟩⟩
  · rintro ⟨B, hB, rfl⟩
    rw [SpecialLinear.mem_sl_iff] at hB ⊢
    exact (Matrix.trace_reindex_self _ _).trans hB
  · rw [SpecialLinear.mem_sl_iff] at hA ⊢
    exact (Matrix.trace_reindex_self finSumFinEquiv (e.symm A)).symm.trans <|
      (congrArg Matrix.trace (e.apply_symm_apply A)).trans hA

/-- Every simple ideal of `𝔰𝔩₂(ℝ) × 𝔰𝔩₂(ℝ)` has real rank `1`, although the product has real
rank `2`. -/
theorem realRank_eq_one_of_isSimple_ideal_sl_two_prod_sl_two
    (I : LieIdeal ℝ (SpecialLinear.sl (Fin 2) ℝ × SpecialLinear.sl (Fin 2) ℝ))
    [IsSimple ℝ I] : realRank I = 1 := by
  have := isSimple_sl_two
  rcases I.nonempty_equiv_left_or_right with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ <;> rw [realRank_congr e, realRank_sl]

end TauCeti
