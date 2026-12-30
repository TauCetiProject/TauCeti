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
open scoped Distributions LineDeriv

namespace TestFunction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens (ℝ × E)}

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
  [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]

/-- The d'Alembertian of a test function, as a continuous `𝕜`-linear endomorphism. -/
def dAlembertianCLM : 𝓓(Ω, F) →L[𝕜] 𝓓(Ω, F) :=
  let D (v : ℝ × E) : 𝓓(Ω, F) →L[𝕜] 𝓓(Ω, F) := lineDerivCLM 𝕜 v
  D (1, 0) ∘L D (1, 0) -
    ∑ i, D (0, stdOrthonormalBasis ℝ E i) ∘L D (0, stdOrthonormalBasis ℝ E i)

variable {𝕜}

/-- On the underlying function this is the classical d'Alembertian. -/
@[simp]
theorem coe_dAlembertianCLM (φ : 𝓓(Ω, F)) :
    ⇑(dAlembertianCLM 𝕜 φ) = TauCeti.dAlembertian φ := by
  funext p
  rw [TauCeti.dAlembertian_eq_sub_sum (stdOrthonormalBasis ℝ E)
    (φ.contDiff.of_le (by simp)).contDiffAt]
  simp only [dAlembertianCLM, sub_apply, sum_apply,
    ContinuousLinearMap.comp_apply,
    lineDerivCLM_lineDerivCLM_apply φ le_top le_top]

/-- In any orthonormal spatial basis, the wave operator is the second time derivative
minus the sum of the second spatial derivatives, as an equality of test functions. -/
theorem dAlembertianCLM_eq_sub_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (φ : 𝓓(Ω, F)) :
    dAlembertianCLM 𝕜 φ = ∂_{((1, 0) : ℝ × E)} (∂_{((1, 0) : ℝ × E)} φ) -
      ∑ i, ∂_{((0 : ℝ), b i)} (∂_{((0 : ℝ), b i)} φ) := by
  ext p
  rw [coe_dAlembertianCLM, TauCeti.dAlembertian_eq_sub_sum b
    (φ.contDiff.of_le (by simp)).contDiffAt]
  simp only [sub_apply, sum_apply, lineDerivOp_eq_lineDerivCLM 𝕜,
    lineDerivCLM_lineDerivCLM_apply φ le_top le_top]

/-- Iteration agrees with the classical powers of the wave operator. -/
@[simp]
theorem coe_iterate_dAlembertianCLM (φ : 𝓓(Ω, F)) (k : ℕ) :
    ⇑((dAlembertianCLM 𝕜)^[k] φ) = TauCeti.dAlembertian^[k] φ :=
  Function.Semiconj.iterate_right (f := fun ψ : 𝓓(Ω, F) ↦ ⇑ψ)
    (ga := dAlembertianCLM 𝕜) (gb := TauCeti.dAlembertian) coe_dAlembertianCLM k φ

/-- Applying a continuous linear map to the values commutes with the wave operator. -/
theorem dAlembertianCLM_postcompCLM {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G] (L : F →L[𝕜] G) (φ : 𝓓(Ω, F)) :
    dAlembertianCLM 𝕜 (postcompCLM L φ) = postcompCLM L (dAlembertianCLM 𝕜 φ) := by
  simp only [dAlembertianCLM_eq_sub_sum (stdOrthonormalBasis ℝ E),
    lineDerivOp_eq_lineDerivCLM 𝕜, lineDerivCLM_postcompCLM, map_sub, map_sum]

end TestFunction
