/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.MaxwellSymbol
public import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Domain

/-!
# The pointwise Maxwell symbol

Evaluate the mixed-index polynomial matrix `maxwellSymbol ε` at a covector `ξ`, writing
`ε * ξ` for the pointwise product giving the raised vector. Over a field, away from the
characteristic cone the left kernel is the line spanned by `ξ`. Over a domain the ranks
are unchanged by passage to the fraction field. On the cone the kernel equation amounts
to orthogonality to `ε * ξ`. A covector in the radical gives the zero matrix.

These formulas describe the kernel after evaluation. The separate question of which
elements lift to polynomial identities uses `vecMul_maxwellSymbol_eq_zero_iff`.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial Matrix Module

variable {R K ι : Type*}

section Evaluation

variable [CommSemiring R] (ε ξ : ι → R)

variable [Fintype ι]

/-- The wave symbol evaluates to the contraction of the covector with its raised vector. -/
theorem eval_waveSymbol :
    eval ξ (waveSymbol ε) = ξ ⬝ᵥ (ε * ξ) := by
  rw [← X_dotProduct_raisedCovector, dotProduct, dotProduct]
  simp

/-- Evaluation of the wave symbol commutes with a change of coefficients. -/
theorem map_eval_waveSymbol {S : Type*} [CommSemiring S] (f : R →+* S) :
    f (eval ξ (waveSymbol ε)) = eval (f ∘ ξ) (waveSymbol (f ∘ ε)) := by
  simp [eval_waveSymbol, dotProduct]

end Evaluation

section Ring

variable [CommRing R] [Fintype ι] [DecidableEq ι] (ε ξ : ι → R)

/-- Evaluation commutes with the scalar and outer-product terms of the symbol. -/
theorem map_eval_maxwellSymbol :
    (maxwellSymbol ε).map (eval ξ) =
      eval ξ (waveSymbol ε) • (1 : Matrix ι ι R) - vecMulVec (ε * ξ) ξ := by
  ext i j
  by_cases h : i = j <;> simp [vecMulVec_apply, h]

/-- Change of coefficients commutes with evaluation of the Maxwell matrix. -/
theorem map_map_eval_maxwellSymbol {S : Type*} [CommRing S] (f : R →+* S) :
    ((maxwellSymbol ε).map (eval ξ)).map f =
      (maxwellSymbol (f ∘ ε)).map (eval (f ∘ ξ)) := by
  ext i j
  by_cases h : i = j <;> simp [h, map_eval_waveSymbol]

/-- A row `v` times the evaluated Maxwell symbol is `q(ξ) v - (v · (ε * ξ)) ξ`. -/
theorem vecMul_map_eval_maxwellSymbol (v : ι → R) :
    v ᵥ* (maxwellSymbol ε).map (eval ξ) =
      eval ξ (waveSymbol ε) • v - (v ⬝ᵥ (ε * ξ)) • ξ := by
  rw [map_eval_maxwellSymbol, vecMul_sub, vecMul_smul, vecMul_one, vecMul_vecMulVec]

/-- The evaluated Noether row always belongs to the pointwise kernel. -/
theorem span_le_ker_vecMulLinear_map_eval_maxwellSymbol :
    R ∙ ξ ≤ LinearMap.ker ((maxwellSymbol ε).map (eval ξ)).vecMulLinear := by
  rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, vecMulLinear_apply,
    vecMul_map_eval_maxwellSymbol, eval_waveSymbol, sub_self]

/-- If the wave symbol evaluates to a unit, the evaluated Noether row generates
the whole left kernel. -/
theorem ker_vecMulLinear_map_eval_maxwellSymbol_of_isUnit
    (hq : IsUnit (eval ξ (waveSymbol ε))) :
    LinearMap.ker ((maxwellSymbol ε).map (eval ξ)).vecMulLinear = R ∙ ξ := by
  refine le_antisymm ?_ (span_le_ker_vecMulLinear_map_eval_maxwellSymbol ε ξ)
  intro v hv
  rw [LinearMap.mem_ker, vecMulLinear_apply, vecMul_map_eval_maxwellSymbol,
    sub_eq_zero] at hv
  rw [← Submodule.smul_mem_iff_of_isUnit _ hq, hv]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Radical covectors annihilate both terms of the symbol. -/
theorem map_eval_maxwellSymbol_eq_zero_of_mul_eq_zero (h : ε * ξ = 0) :
    (maxwellSymbol ε).map (eval ξ) = 0 := by
  rw [map_eval_maxwellSymbol, eval_waveSymbol, h]
  simp

/-- At a null covector the pointwise left kernel is the annihilator of the raised vector.
The zero covector is allowed. -/
theorem vecMul_map_eval_maxwellSymbol_eq_zero_iff_of_eval_eq_zero [IsDomain R]
    (hq : eval ξ (waveSymbol ε) = 0) (v : ι → R) :
    v ᵥ* (maxwellSymbol ε).map (eval ξ) = 0 ↔ v ⬝ᵥ (ε * ξ) = 0 := by
  rw [vecMul_map_eval_maxwellSymbol, hq]
  by_cases h : ξ = 0
  · simp [h]
  · simp [smul_eq_zero, h]

end Ring

section Domain

variable [CommRing K] [IsDomain K] [Fintype ι] [DecidableEq ι] (ε ξ : ι → K)

/-- Away from the null cone over an integral domain the Maxwell symbol has corank one. -/
theorem rank_map_eval_maxwellSymbol_of_eval_ne_zero (hq : eval ξ (waveSymbol ε) ≠ 0) :
    ((maxwellSymbol ε).map (eval ξ)).rank = Fintype.card ι - 1 := by
  let F := FractionRing K
  let f := algebraMap K F
  have hq' : eval (f ∘ ξ) (waveSymbol (f ∘ ε)) ≠ 0 := by
    rw [← map_eval_waveSymbol]
    exact fun h ↦ hq (IsFractionRing.injective K F (h.trans (map_zero f).symm))
  have hξ : f ∘ ξ ≠ 0 := fun h ↦ hq' (by rw [eval_waveSymbol, h, zero_dotProduct])
  -- Over the fraction field the nonzero wave value is a unit.
  have hk := ((maxwellSymbol (f ∘ ε)).map (eval (f ∘ ξ))).finrank_ker_vecMulLinear
  rw [ker_vecMulLinear_map_eval_maxwellSymbol_of_isUnit _ _ (isUnit_iff_ne_zero.mpr hq'),
    finrank_span_singleton hξ] at hk
  rw [← rank_map_of_isFractionRing F, map_map_eval_maxwellSymbol]
  dsimp only [f] at hk
  omega

/-- A null covector outside the radical gives a matrix of rank one. -/
theorem rank_map_eval_maxwellSymbol_of_eval_eq_zero (hq : eval ξ (waveSymbol ε) = 0)
    (h : ε * ξ ≠ 0) :
    ((maxwellSymbol ε).map (eval ξ)).rank = 1 := by
  let F := FractionRing K
  let f := algebraMap K F
  rw [← rank_map_of_isFractionRing F, map_map_eval_maxwellSymbol, map_eval_maxwellSymbol,
    ← map_eval_waveSymbol, hq, map_zero, zero_smul, zero_sub, rank_neg]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [Pi.mul_apply, Pi.zero_apply] at hi
  apply rank_vecMulVec_eq_one_of_isUnit (i := i) (j := i)
  rw [isUnit_iff_ne_zero, vecMulVec_apply, Pi.mul_apply, Function.comp_apply,
    Function.comp_apply, ← map_mul, ← map_mul]
  exact fun he ↦ mul_ne_zero hi (right_ne_zero_of_mul hi)
    (IsFractionRing.injective K F (he.trans (map_zero f).symm))

/-- The null kernel has codimension one if the raised vector is nonzero. -/
theorem finrank_ker_vecMulLinear_map_eval_maxwellSymbol_of_eval_eq_zero
    (hq : eval ξ (waveSymbol ε) = 0) (h : ε * ξ ≠ 0) :
    finrank K (LinearMap.ker ((maxwellSymbol ε).map (eval ξ)).vecMulLinear) =
      Fintype.card ι - 1 := by
  rw [finrank_ker_vecMulLinear, rank_map_eval_maxwellSymbol_of_eval_eq_zero ε ξ hq h]

end Domain

end TauCeti
