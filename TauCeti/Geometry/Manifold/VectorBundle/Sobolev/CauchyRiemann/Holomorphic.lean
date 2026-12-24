/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.CauchyRiemann
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel

/-!
# The kernel and cokernel of `∂bar` on a holomorphic bundle

Let `V` be a holomorphic vector bundle over a Riemann surface `M`, with
finite-dimensional model fibre `F` and a finite bundle atlas `A`. Its Cauchy–Riemann operator
`∂bar` (`TauCeti.dbarSection`) is a real Cauchy–Riemann operator, smooth by
`TauCeti.contMDiffCovariantDerivativeOn_dbarSection`, so it has a realization
`W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)` (`TauCeti.IsRealCauchyRiemannOperator.sobolevL`). This file
identifies its kernel, for `1 < p ≤ ∞`, with the holomorphic sections of `V`.

By kernel regularity every element of the kernel is the Sobolev section of a smooth section `s`
with `∂bar s = 0` (`TauCeti.IsRealCauchyRiemannOperator.exists_contMDiff_of_sobolevL_eq_zero`),
and at a point where `s` is real differentiable `∂bar s` vanishes exactly when `s` is complex
differentiable there (`TauCeti.dbarSection_eq_zero_iff`). Conversely a holomorphic section is
smooth over `ℝ` (`MDifferentiable.contMDiff_section_real`). So:

* the Sobolev section of a `C¹` section `s` lies in the kernel exactly when `x ↦ (x, s x)` is
  holomorphic
  (`TauCeti.ofContMDiffSection_mem_ker_sobolevL_dbarSection_iff`);
* every element of the kernel is the Sobolev section of a holomorphic section
  (`TauCeti.exists_mdifferentiable_of_sobolevL_dbarSection_eq_zero`), and the Sobolev section of
  every holomorphic section lies in the kernel
  (`TauCeti.sobolevL_dbarSection_ofContMDiffSection_eq_zero`).

On a compact Hausdorff surface the cokernel of `∂bar` on smooth sections is finite-dimensional
(`TauCeti.finiteDimensional_quotient_range_dbarSmoothL`), as for every smooth real Cauchy–Riemann
operator.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Appendix C.1 (Remark C.1.1 and Theorem C.1.10).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, ℂ)]

local instance instFiniteDimensionalRealSobolevDbar : FiniteDimensional ℝ F :=
  FiniteDimensional.complexToReal F

local instance instVectorBundleRealSobolevDbar : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

local instance instContMDiffVectorBundleRealSobolevDbar :
    ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ) :=
  ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
    (inferInstance : ContMDiffVectorBundle ∞ F V 𝓘(ℂ, ℂ))

variable (A : FiniteBundleAtlas ℂ M F V) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The kernel of `∂bar` consists of holomorphic sections.** For `1 < p ≤ ∞`, the Sobolev
section of a `C¹` section `s` of a holomorphic bundle lies in the kernel of the realization
`W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)` of `∂bar` exactly when `x ↦ (x, s x)` is holomorphic. -/
theorem ofContMDiffSection_mem_ker_sobolevL_dbarSection_iff (hp : 1 < p)
    (s : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); F, V⟯) :
    SobolevSection.ofContMDiffSection A volume p 1 s ∈
        (isRealCauchyRiemannOperator_dbarSection.sobolevL A
          (contMDiffCovariantDerivativeOn_dbarSection (by simp) le_rfl) volume p).ker ↔
      MDifferentiable 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) (T% (⇑s)) := by
  rw [IsRealCauchyRiemannOperator.ofContMDiffSection_mem_ker_sobolevL_iff A _ _ hp]
  exact forall_congr' fun x ↦
    dbarSection_eq_zero_iff ((s.contMDiff x).mdifferentiableAt one_ne_zero)

/-- **Holomorphic sections lie in the kernel of `∂bar`.** The Sobolev section of a holomorphic
section is in the kernel of the realization of `∂bar`, for every `1 ≤ p ≤ ∞`. -/
theorem sobolevL_dbarSection_ofContMDiffSection_eq_zero {σ : Π x : M, V x}
    (hσ : MDifferentiable 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) (T% σ)) :
    isRealCauchyRiemannOperator_dbarSection.sobolevL A
        (contMDiffCovariantDerivativeOn_dbarSection (by simp) le_rfl) volume p
        (SobolevSection.ofContMDiffSection A volume p 1
          ⟨σ, MDifferentiable.contMDiff_section_real hσ⟩) = 0 :=
  IsRealCauchyRiemannOperator.sobolevL_ofContMDiffSection_eq_zero A _ _ fun x ↦
    (dbarSection_eq_zero_iff ((MDifferentiable.contMDiff_section_real hσ x).mdifferentiableAt
      one_ne_zero)).2 (hσ x)

/-- **Kernel elements of `∂bar` are holomorphic sections.** For `1 < p ≤ ∞`, every element of the
kernel of the realization `W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)` of `∂bar` is the Sobolev section of
a section `σ` for which `x ↦ (x, σ x)` is holomorphic. -/
theorem exists_mdifferentiable_of_sobolevL_dbarSection_eq_zero (hp : 1 < p)
    {w : SobolevSection A volume p 1}
    (hw : isRealCauchyRiemannOperator_dbarSection.sobolevL A
      (contMDiffCovariantDerivativeOn_dbarSection (by simp) le_rfl) volume p w = 0) :
    ∃ (σ : Π x : M, V x) (hσ : MDifferentiable 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) (T% σ)),
      w = SobolevSection.ofContMDiffSection A volume p 1
        ⟨σ, MDifferentiable.contMDiff_section_real hσ⟩ := by
  obtain ⟨σ, hσs, rfl, hσ⟩ :=
    IsRealCauchyRiemannOperator.exists_contMDiff_of_sobolevL_eq_zero A _ _ hp hw
  exact ⟨σ, fun x ↦ (dbarSection_eq_zero_iff ((hσs x).mdifferentiableAt (by simp))).1 (hσ x),
    rfl⟩

variable (F V) in
/-- **The cokernel of `∂bar` is finite-dimensional.** On a compact Hausdorff Riemann surface, the
smooth `(0,1)`-forms with values in a holomorphic vector bundle `V` of finite rank, modulo `∂bar` of
smooth sections of `V`, form a finite-dimensional real vector space. -/
instance finiteDimensional_quotient_range_dbarSmoothL [CompactSpace M] :
    FiniteDimensional ℝ (smoothZeroOneSections F V ⧸ (dbarSmoothL F V).range) := by
  rw [dbarSmoothL_def]
  exact IsRealCauchyRiemannOperator.finiteDimensional_quotient_range_smoothL _ _

end TauCeti
