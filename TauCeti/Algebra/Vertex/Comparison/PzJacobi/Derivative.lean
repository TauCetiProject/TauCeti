/-
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Comparison.PzJacobi.Conformal

/-! # The coupled derivative of the logarithmic coefficient family -/

public section

noncomputable section

open TauCeti.FormalVertexAxioms.WeakModule
open scoped BigOperators DirectSum VertexOperator

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

variable [DecidableEq ℂ]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
  (F : Blocks B C D) (hF : HasWeightRecurrence F)
  [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ c, FiniteDimensional ℂ (Weight D c)]
  (htr : ∀ a b (x : Weight B a) (y : Weight C b) (g : ℂ),
    ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k x y = 0)

private theorem baseDerivative_of_bracket (a b c : ℂ)
    (hj : stateJacobiCoeff hB hC F 0 1 0 1 c hF Complex.exp_zero htr A.conformalVector = 0) :
    let T := weightMode B A.conformalVector_mem_grading_two 0 a
    (F (a + ((2 - 0 - 1 : ℤ) : ℂ)) b c 0).comp T =
      (-(a + b - c)) • F a b c 0 + weightDefect a b c (F a b c 0) := by
  dsimp only
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  let T := weightMode B A.conformalVector_mem_grading_two 0 a
  let x0 : Weight B a := ⟨B.L 0 x, zeroMode_mapsTo_weight B a x.property⟩
  let y0 : Weight C b := ⟨C.L 0 y, zeroMode_mapsTo_weight C b y.property⟩
  let I := evaluateCompleted hB hC F 0
  have hT : (T x : M) = B.L (-1) x := by
    exact (coe_weightMode_apply B A.conformalVector_mem_grading_two 0 a x).trans
      (by rw [L_def, neg_add_cancel])
  have hh : D.L 0 (I x y c : P) =
      (I x y0 c : P) + ((I (T x) y c : P) + (I x0 y c : P)) := by
    have h := completed_conformalBracket hB hC F 0 1 c hF Complex.exp_zero htr 1 (x : M) (y : N) hj
    dsimp only at h
    have hc : c + ((((1 : ℕ) : ℤ) - 1 : ℤ) : ℂ) = c := by norm_num
    rw [hc] at h
    rw [hT]
    norm_num [I, x0, y0, Finset.sum_range_succ] at h ⊢
    rw [add_comm (evaluateCompleted hB hC F 0 (B.L 0 x) y c : P)
      (evaluateCompleted hB hC F 0 (B.L (-1) x) y c : P)] at h
    exact h
  change D.L 0 (evaluateCompleted hB hC F 0 (x : M) (y : N) c : P) = _ at hh
  simp only [I, evaluateCompleted_weight, evaluateWeightBlock_zero] at hh
  have hx0 : nilpotentPart B a x = x0 - a • x := by
    apply Subtype.ext
    simp only [coe_nilpotentPart_apply, Submodule.coe_sub, Submodule.coe_smul, x0]
  have hy0 : nilpotentPart C b y = y0 - b • y := by
    apply Subtype.ext
    simp only [coe_nilpotentPart_apply, Submodule.coe_sub, Submodule.coe_smul, y0]
  have hX : (↑(F a b c 0 (nilpotentPart B a x) y) : P) =
      (↑(F a b c 0 x0 y) : P) - a • (↑(F a b c 0 x y) : P) := by
    rw [hx0]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Submodule.coe_smul, Submodule.coe_sub]
  have hY : (↑(F a b c 0 x (nilpotentPart C b y)) : P) =
      (↑(F a b c 0 x y0) : P) - b • (↑(F a b c 0 x y) : P) := by
    rw [hy0]
    simp only [map_sub, map_smul, Submodule.coe_smul, Submodule.coe_sub]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
    Submodule.coe_smul, weightDefect, bilinearDefect_apply, Submodule.coe_sub,
    coe_nilpotentPart_apply, hX, hY]
  linear_combination (norm := module) -hh

include hF htr in
/-- The actual L(−1) insertion shifts the mode index by one and forces the coupled log derivative. -/
theorem logarithmicDerivative_of_jacobi (a b c : ℂ) (k : ℕ)
    (hj : ∀ (u : V) (r : ℂ) (j : ℕ), stateLogJacobiCoeff hB hC F 0 1 u r j = 0) :
    let T := weightMode B A.conformalVector_mem_grading_two 0 a
    (F (a + ((2 - 0 - 1 : ℤ) : ℂ)) b c k).comp T =
      (-(a + b - c)) • F a b c k + ((k : ℂ) + 1) • F a b c (k + 1) := by
  dsimp only
  rw [hF]
  let a' : ℂ := a + ((2 - 0 - 1 : ℤ) : ℂ)
  let T := weightMode B A.conformalVector_mem_grading_two 0 a
  let E := weightDefect (B := B) (C := C) (D := D) a b c
  let q : ℂ := -(a + b - c)
  change (F a' b c k).comp T = q • F a b c k + E (F a b c k)
  induction k with
  | zero =>
    apply baseDerivative_of_bracket hB hC F hF htr
    exact (stateJacobi_eq_zero_iff hB hC F 0 1 0 1 hF Complex.exp_zero htr).mpr hj A.conformalVector c
  | succ k ih =>
    let s : ℂ := (k : ℂ) + 1
    have hs : s ≠ 0 := by dsimp [s]; exact_mod_cast Nat.succ_ne_zero k
    have hc :
        s • ((F a' b c (k + 1)).comp T) =
          s • (q • F a b c (k + 1) + E (F a b c (k + 1))) := by
      calc
        _ = (s • F a' b c (k + 1)).comp T := rfl
        _ = E ((F a' b c k).comp T) := by
          rw [show s • F a' b c (k + 1) = weightDefect a' b c (F a' b c k) from hF a' b c k]
          exact (weightDefect_firstMode A.conformalVector_mem_grading_two 0 a b c (F a' b c k)).symm
        _ = s • (q • F a b c (k + 1) + E (F a b c (k + 1))) := by
          have he : E (F a b c k) = s • F a b c (k + 1) := (hF a b c k).symm
          rw [ih, map_add, map_smul, he, map_smul, smul_add, smul_comm q s]
    have hinv := congrArg (s⁻¹ • ·) hc
    simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using hinv

end TauCeti.VertexOperator.WeightCompletion
