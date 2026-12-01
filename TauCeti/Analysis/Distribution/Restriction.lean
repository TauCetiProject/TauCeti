/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SmulLeft

/-!
# Restriction of distributions to open subsets

A test function on an open set `Ω' ⊆ Ω`, extended by zero, is a test function on `Ω`
(`TestFunction.monoCLM`). Transposing, a distribution `T` on `Ω` restricts to the distribution
`T|_{Ω'} : φ ↦ T φ` on `Ω'`. This file packages the restriction as a continuous linear map
`Distribution.restrictCLM`, which, like `TestFunction.monoCLM`, is zero when `Ω'` is not contained
in `Ω`. Restriction is what makes distributions a sheaf on open sets; the gluing half of the sheaf
property is `Distribution.existsUnique_gluing`.

## Main declarations

* `Distribution.restrictCLM`: the restriction `T|_{Ω'}`, with `Distribution.restrictCLM_apply`.
* `Distribution.restrictCLM_self`, `Distribution.restrictCLM_restrictCLM`: restriction to `Ω`
  itself is the identity, and restrictions compose.
* `Distribution.restrictCLM_smul`: restriction commutes with scalars acting on the values, such
  as complex scalars on complex-valued distributions.
* `Distribution.restrictCLM_smulLeftCLM`, `Distribution.restrictCLM_smulLeftCLMOfContDiffOn`,
  `Distribution.mapCLM_restrictCLM`: restriction commutes with multiplication by smooth functions,
  also by functions smooth on `Ω` only, and with continuous linear maps of the values.
* `Distribution.complexPairing_restrictCLM`: the pairing of `T|_{Ω'}` with a complex test function.
* `Distribution.exists_opens_le_mem_restrictCLM_eq_zero_of_notMem_dsupport`: a distribution
  restricts to zero on a neighbourhood of each point outside its support.
* `Distribution.restrictCLM_ofFun`: the restriction of the regular distribution of a locally
  integrable function is its regular distribution on the smaller set.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §2.2.
-/

public section

noncomputable section

open Complex Set TopologicalSpace
open scoped Distributions

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω Ω' Ω'' : Opens E} {n : ℕ∞}
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]

/-- The **restriction** `T|_{Ω'}` of a distribution `T` on `Ω` to an open set `Ω'`, defined by
`T|_{Ω'} φ = T φ` for test functions `φ` on `Ω'` extended by zero. It is zero unless `Ω' ≤ Ω`. -/
def restrictCLM : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω', F) :=
  (TestFunction.monoCLM ℝ : 𝓓^{n}(Ω', ℝ) →L[ℝ] 𝓓^{n}(Ω, ℝ)).precompCompactConvergenceCLM F

@[simp]
theorem restrictCLM_apply (T : 𝓓'^{n}(Ω, F)) (φ : 𝓓^{n}(Ω', ℝ)) :
    restrictCLM T φ = T (TestFunction.monoCLM ℝ φ) :=
  (rfl)

/-- Restricting a distribution on `Ω` to `Ω` itself does nothing. -/
@[simp]
theorem restrictCLM_self (T : 𝓓'^{n}(Ω, F)) : (restrictCLM T : 𝓓'^{n}(Ω, F)) = T := by
  ext φ
  rw [restrictCLM_apply]
  congr 1
  ext x
  simp

/-- Restricting from `Ω` to `Ω'` and then to `Ω'' ≤ Ω'` is restricting from `Ω` to `Ω''`. -/
theorem restrictCLM_restrictCLM (h₁ : Ω'' ≤ Ω') (h₂ : Ω' ≤ Ω) (T : 𝓓'^{n}(Ω, F)) :
    (restrictCLM (restrictCLM T : 𝓓'^{n}(Ω', F)) : 𝓓'^{n}(Ω'', F)) = restrictCLM T := by
  ext φ
  simp only [restrictCLM_apply]
  congr 1
  ext x
  simp [h₁, h₂, h₁.trans h₂]

/-- Restriction commutes with multiplication by scalars acting on the values. -/
@[simp]
theorem restrictCLM_smul {𝕜 : Type*} [Monoid 𝕜] [DistribMulAction 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [ContinuousConstSMul 𝕜 F] (c : 𝕜) (T : 𝓓'^{n}(Ω, F)) :
    (restrictCLM (c • T) : 𝓓'^{n}(Ω', F)) = c • restrictCLM T := by
  ext φ
  simp

/-- Restriction commutes with multiplication by a smooth function. -/
@[simp]
theorem restrictCLM_smulLeftCLM {g : E → ℝ} (hg : ContDiff ℝ n g) (T : 𝓓'^{n}(Ω, F)) :
    (restrictCLM (smulLeftCLM hg T) : 𝓓'^{n}(Ω', F)) = smulLeftCLM hg (restrictCLM T) := by
  ext φ
  simp

/-- Restriction to `Ω' ≤ Ω` commutes with multiplication by a function `C^n` on `Ω`. -/
@[simp]
theorem restrictCLM_smulLeftCLMOfContDiffOn [FiniteDimensional ℝ E] {g : E → ℝ}
    (hg : ContDiffOn ℝ n g Ω) (h : Ω' ≤ Ω) (T : 𝓓'^{n}(Ω, F)) :
    (restrictCLM (smulLeftCLMOfContDiffOn hg T) : 𝓓'^{n}(Ω', F)) =
      smulLeftCLMOfContDiffOn (hg.mono h) (restrictCLM T) := by
  ext φ
  simp [h]

/-- Restriction commutes with applying a continuous linear map to the values. -/
@[simp]
theorem mapCLM_restrictCLM {F' : Type*} [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F']
    [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F'] (A : F →L[ℝ] F') (T : 𝓓'^{n}(Ω, F)) :
    mapCLM A (restrictCLM T : 𝓓'^{n}(Ω', F)) = restrictCLM (mapCLM A T) := by
  ext φ
  simp

/-- The complex-linear extension of `T|_{Ω'}` pairs it with a complex test function `ψ` on `Ω'`
as `T` with the extension of `ψ` by zero. -/
@[simp]
theorem complexPairing_restrictCLM (T : 𝓓'^{n}(Ω, ℂ)) (ψ : 𝓓^{n}(Ω', ℂ)) :
    (restrictCLM T).complexPairing ψ = T.complexPairing (TestFunction.monoCLM ℝ ψ) := by
  have hpart (L : ℂ →L[ℝ] ℝ) :
      TestFunction.postcompCLM (𝕜 := ℝ) L (TestFunction.monoCLM ℝ ψ : 𝓓^{n}(Ω, ℂ)) =
        TestFunction.monoCLM ℝ (TestFunction.postcompCLM (𝕜 := ℝ) L ψ) := by
    ext x
    by_cases h : Ω' ≤ Ω <;> simp [h]
  simp [complexPairing_apply, hpart]

/-- A distribution restricts to zero on an open neighbourhood `Ω' ≤ Ω` of each point of `Ω`
outside its support. -/
theorem exists_opens_le_mem_restrictCLM_eq_zero_of_notMem_dsupport {T : 𝓓'^{n}(Ω, F)} {x : E}
    (hx : x ∈ Ω) (hxT : x ∉ dsupport T) :
    ∃ Ω' ≤ Ω, x ∈ Ω' ∧ (restrictCLM T : 𝓓'^{n}(Ω', F)) = 0 := by
  obtain ⟨U, hTU, hU, hxU⟩ := (notMem_dsupport_iff x).1 hxT
  refine ⟨⟨U, hU⟩ ⊓ Ω, inf_le_right, ⟨hxU, hx⟩, ?_⟩
  ext φ
  rw [restrictCLM_apply, zero_apply]
  refine hTU _ ?_
  rw [TestFunction.coe_monoCLM_of_le le_rfl inf_le_right]
  exact φ.tsupport_subset.trans inf_le_left

/-- Restricting the regular distribution of a function locally integrable on `Ω` to an open set
`Ω' ≤ Ω` gives the regular distribution of the function on `Ω'`. -/
theorem restrictCLM_ofFun [MeasurableSpace E] [OpensMeasurableSpace E] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (h : Ω' ≤ Ω) {g : E → G} {μ : MeasureTheory.Measure E}
    (hg : MeasureTheory.LocallyIntegrableOn g Ω μ) :
    (restrictCLM (ofFun Ω g μ n) : 𝓓'^{n}(Ω', G)) = ofFun Ω' g μ n := by
  ext φ
  rw [restrictCLM_apply, ofFun_apply hg, ofFun_apply (hg.mono_set h),
    TestFunction.coe_monoCLM_of_le le_rfl h]

end Distribution
