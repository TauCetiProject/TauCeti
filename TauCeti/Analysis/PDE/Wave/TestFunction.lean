/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Operator
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# The d'Alembertian on test functions

On an open subset of Minkowski space, the wave operator preserves smooth test functions
and acts continuously in their topology. This allows its iterates to be transposed to
distributions, in particular when continuing the Riesz family.
-/

public section

noncomputable section

open TopologicalSpace
open scoped Distributions

namespace TestFunction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens (ℝ × E)}

/-- The d'Alembertian of a test function, as a continuous linear endomorphism. -/
def dAlembertianCLM : 𝓓(Ω, F) →L[ℝ] 𝓓(Ω, F) :=
  let D (v : ℝ × E) : 𝓓(Ω, F) →L[ℝ] 𝓓(Ω, F) := lineDerivCLM ℝ v
  D (1, 0) ∘L D (1, 0) -
    ∑ i, D (0, stdOrthonormalBasis ℝ E i) ∘L D (0, stdOrthonormalBasis ℝ E i)

/-- On the underlying function this is the classical d'Alembertian. -/
@[simp]
theorem coe_dAlembertianCLM (φ : 𝓓(Ω, F)) :
    ⇑(dAlembertianCLM φ) = TauCeti.dAlembertian φ := by
  funext p
  rw [TauCeti.dAlembertian_eq_sub_sum (stdOrthonormalBasis ℝ E)
    (φ.contDiff.of_le (by simp)).contDiffAt]
  simp only [dAlembertianCLM, sub_apply, sum_apply,
    ContinuousLinearMap.comp_apply,
    lineDerivCLM_lineDerivCLM_apply φ le_top le_top]

/-- Iteration agrees with the classical powers of the wave operator. -/
@[simp]
theorem coe_iterate_dAlembertianCLM (φ : 𝓓(Ω, F)) (k : ℕ) :
    ⇑(dAlembertianCLM^[k] φ) = TauCeti.dAlembertian^[k] φ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      coe_dAlembertianCLM, ih]

/-- Applying a continuous linear map to the values commutes with the wave operator. -/
theorem dAlembertianCLM_postcompCLM {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (φ : 𝓓(Ω, F)) :
    dAlembertianCLM (postcompCLM L φ) = postcompCLM L (dAlembertianCLM φ) := by
  simp only [dAlembertianCLM, sub_apply, sum_apply,
    ContinuousLinearMap.comp_apply, lineDerivCLM_postcompCLM, map_sub, map_sum]

end TestFunction
