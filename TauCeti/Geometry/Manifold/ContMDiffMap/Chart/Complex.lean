/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CLMApply
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation

/-!
# The weak Whitney topology on complex-valued maps

The complex-valued `C^n` functions on a real manifold form a complex vector space, with the
pointwise complex scalar action. The weak Whitney topology, defined by the coordinate derivatives
over `ℝ`, makes it a complex topological vector space: multiplication by a complex number `c` is
`f ↦ (re c) f + (im c) (i f)`, and `f ↦ i f` is postcomposition with a continuous real-linear map.
Evaluation at a point is a continuous complex-linear functional on it, and the inclusion into the
continuous functions is a continuous complex-linear map.

## Main definitions

* `ContMDiffMap.evalCLM`: evaluation at a point, as a continuous complex-linear functional.
* `ContMDiffMap.toContinuousMapCLM`: the inclusion into the continuous functions, as a continuous
  complex-linear map.

## Main results

* `ContMDiffMap.continuousSMul_complex_manifoldWeakWhitney`: complex scalar multiplication is
  jointly continuous for the weak Whitney topology.
-/

public section

open scoped Manifold TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞} [IsManifold I n M]

/-- Complex scalar multiplication of complex-valued `C^n` functions on a real manifold is jointly
continuous for the weak Whitney topology. -/
theorem continuousSMul_complex_manifoldWeakWhitney :
    ContinuousSMul ℂ C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ where
  continuous_smul := by
    have hI : Continuous fun f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ ↦ Complex.I • f :=
      (continuous_clmApplyLinearMap (I := I) (M := M) (n := n)
        (const (ContinuousLinearMap.mul ℝ ℂ Complex.I))).congr fun f ↦ by
          ext x
          rw [clmApplyLinearMap_apply, const_apply, ContinuousLinearMap.mul_apply',
            complex_smul_apply]
    have h (p : ℂ × C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
        p.1 • p.2 = p.1.re • p.2 + p.1.im • (Complex.I • p.2) := by
      ext x
      simp only [complex_smul_apply, coe_add, coe_smul, Pi.add_apply, Pi.smul_apply,
        Complex.real_smul]
      linear_combination -(p.2 x) * Complex.re_add_im p.1
    simp only [h]
    exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
      ((Complex.continuous_im.comp continuous_fst).smul (hI.comp continuous_snd))

/-- Evaluation at a point, as a continuous complex-linear functional on the complex-valued `C^n`
functions with the weak Whitney topology. -/
def evalCLM (x : M) : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℂ] ℂ where
  toFun f := f x
  map_add' f g := by simp
  map_smul' c f := by simp
  cont := continuous_eval_const_manifoldWeakWhitney x

@[simp]
theorem evalCLM_apply (x : M) (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) : evalCLM x f = f x :=
  (rfl)

/-- The inclusion of the complex-valued `C^n` functions, with the weak Whitney topology, into the
continuous functions, with the compact-open topology, as a continuous complex-linear map. This is
the linear form of `ContMDiffMap.forgetManifoldWeakWhitney`. -/
noncomputable def toContinuousMapCLM [LocallyCompactSpace E] :
    C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℂ] C(M, ℂ) where
  toFun := forgetManifoldWeakWhitney
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp
  cont := forgetManifoldWeakWhitney.continuous

@[simp]
theorem toContinuousMapCLM_apply [LocallyCompactSpace E] (f : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    toContinuousMapCLM f x = f x :=
  forgetManifoldWeakWhitney_apply f x

end ContMDiffMap

-- The complex vector-space structure travels with the scoped weak Whitney topology.
scoped[TauCeti.ManifoldWeakWhitney] attribute [instance]
  ContMDiffMap.continuousSMul_complex_manifoldWeakWhitney
