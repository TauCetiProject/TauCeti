/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.OqSL2.Woronowicz

/-! Ordinary-import checks for the fundamental Woronowicz matrix of SUq(2). -/

open Matrix

namespace TauCeti.OqSL2

public noncomputable section

local instance halfNonzero : Fact ((1 / 2 : ℂ) ≠ 0) := ⟨by norm_num⟩
local instance halfReal : Fact (IsSelfAdjoint (1 / 2 : ℂ)) := ⟨by simp [IsSelfAdjoint]⟩
local instance oneNonzero : Fact ((1 : ℂ) ≠ 0) := ⟨one_ne_zero⟩
local instance oneReal : Fact (IsSelfAdjoint (1 : ℂ)) := ⟨by simp [IsSelfAdjoint]⟩
local instance negOneNonzero : Fact ((-1 : ℂ) ≠ 0) := ⟨by norm_num⟩
local instance negOneReal : Fact (IsSelfAdjoint (-1 : ℂ)) := ⟨by simp [IsSelfAdjoint]⟩

local instance fundamental (q : ℂ) [Fact (q ≠ 0)] :
    Comodule ℂ (OqSL2 q) (Fin 2 → ℂ) := fundamentalComodule q

/-- The h-dependent fundamental formula specializes to the diagonal with entries 2 and 1/2. -/
theorem fundamentalWoronowiczMatrix_half (h : AlgebraicHaar (OqSL2 (1 / 2))) :
    h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2)) = diagonal ![2, 1 / 2] := by
  rw [woronowiczMatrix_one_fundamental]
  congr 1
  funext i
  fin_cases i <;> norm_num [norm_div]

example (h : AlgebraicHaar (OqSL2 (1 / 2))) :
    (h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2))).trace = 5 / 2 := by
  rw [(trace_woronowiczMatrix_fundamental h).1]
  norm_num [norm_div]

example (h : AlgebraicHaar (OqSL2 (1 / 2))) :
    (h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2))).trace =
      LinearMap.trace ℂ _ (UqSl2.LadderModule.rep (1 / 2) 1 1 (UqSl2.kInv (1 / 2))) :=
  (trace_woronowiczMatrix_eq_pivotal h (by norm_num) (by norm_num)).1

example (h : AlgebraicHaar (OqSL2 1)) :
    h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2)) = 1 ∧ h.modularAut = AlgEquiv.refl := by
  constructor
  · rw [woronowiczMatrix_one_fundamental]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · exact modularAut_eq_refl_of_sq_eq_one h (by norm_num)

example (h : AlgebraicHaar (OqSL2 (-1))) :
    h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2)) = 1 ∧ h.modularAut = AlgEquiv.refl := by
  constructor
  · rw [woronowiczMatrix_one_fundamental]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · exact modularAut_eq_refl_of_sq_eq_one h (by norm_num)

example (h : AlgebraicHaar (OqSL2 1)) (x y : OqSL2 1) :
    h (x * y) = h (y * x) :=
  (h.modularAut_eq_refl_iff.mp (modularAut_eq_refl_of_sq_eq_one h (by norm_num))) x y

example (h : AlgebraicHaar (OqSL2 (-1))) (x y : OqSL2 (-1)) :
    h (x * y) = h (y * x) :=
  (h.modularAut_eq_refl_iff.mp (modularAut_eq_refl_of_sq_eq_one h (by norm_num))) x y

section NegativeParameter

local instance negTwoNonzero : Fact ((-2 : ℂ) ≠ 0) := ⟨by norm_num⟩
local instance negTwoReal : Fact (IsSelfAdjoint (-2 : ℂ)) := ⟨by simp [IsSelfAdjoint]⟩

example (h : AlgebraicHaar (OqSL2 (-2))) :
    (h.woronowiczMatrix 1 (Pi.basisFun ℂ (Fin 2))).trace =
      -LinearMap.trace ℂ _ (UqSl2.LadderModule.rep (-2) 1 1 (UqSl2.kInv (-2))) :=
  (trace_woronowiczMatrix_eq_neg_pivotal h (by norm_num) (by norm_num)).1

end NegativeParameter

example (h : AlgebraicHaar (OqSL2 (1 / 2))) (y : OqSL2 (1 / 2)) :
    h ((a (1 / 2) * c (1 / 2)) * y) = h (y * ((4 : ℂ) • a (1 / 2) * c (1 / 2))) := by
  have hw := haar_mul_generatorWord h [.a, .c] y
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    modularAut_a, modularAut_c] at hw
  norm_num at hw
  simpa [smul_mul_assoc, mul_smul_comm] using hw

end

end TauCeti.OqSL2
