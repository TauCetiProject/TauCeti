/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.DBar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ScalarOneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Cotangent
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The trivial complex line with the connection `d + i θ`

The trivial bundle `M × ℂ` is a real plane bundle with the fibre inner product
`⟪z, w⟫ = Re (conj z * w)`, and multiplication by `i` (`Bundle.Trivial.complexStructure`) makes it a
complex line. For a real one-form `θ`, the twist of the flat connection `d` by `θ ⊗ i`
(`CovariantDerivative.smulRightOneForm`) is the connection `d + i θ`:

`(d + i θ)_v σ = dσ(v) + i θ(v) σ`

(`CovariantDerivative.trivial_addOneForm_smulRightOneForm_complexStructure_apply`). It is a unitary
connection on this Hermitian line
(`CovariantDerivative.isHermitianLine_trivial_addOneForm_smulRightOneForm`), and its curvature
form is `dθ`, since the constant section `1` has unit length and phase form `θ`
(`CovariantDerivative.lineCurvatureForm_trivial_addOneForm_smulRightOneForm`). Over an almost
complex manifold `(M, j)` its antiholomorphic derivative is

`∂bar α (w) = (L w + i L (j w)) / 2`,  `L = dα + i θ α`

(`CovariantDerivative.covariantDBar_trivial_addOneForm_smulRightOneForm_apply`), and for a smooth
function `α` the operator norm of `∂bar α` is continuous on a manifold with a continuous Riemannian
metric (`CovariantDerivative.continuous_norm_covariantDBar_trivial_addOneForm_smulRightOneForm`).

This is how a complex-valued function `α` with the one-form `L = dα + i θ α` is read as a section of
a Hermitian line, so that results stated for Hermitian lines, such as the comparison of the cutoff
current of `α` with the curvature current, apply to it. In Taubes's analysis of the
Seiberg–Witten equations perturbed by `r ω`, `α` is the component of the normalized spinor along
the canonical unit section and `θ` the twist of the solution's connection.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5.
-/

public section

open Bundle TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace Bundle.Trivial

variable (M : Type*)

/-- Multiplication by `i` on the fibres of the trivial complex line `M × ℂ`, as a field of real
endomorphisms: the complex structure of `M × ℂ` viewed as a real plane bundle. -/
def complexStructure : Π x : M, Trivial M ℂ x →L[ℝ] Trivial M ℂ x :=
  fun _ ↦ Complex.I • ContinuousLinearMap.id ℝ ℂ

variable {M}

@[simp]
theorem complexStructure_apply (x : M) (z : ℂ) : complexStructure M x z = Complex.I * z := by
  simp [complexStructure]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M]

/-- Multiplication by `i` is a smooth section of the endomorphism bundle of `M × ℂ`. -/
theorem contMDiff_complexStructure :
    ContMDiff I (I.prod 𝓘(ℝ, ℂ →L[ℝ] ℂ)) ∞ (fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ)
      (E := fun y ↦ Trivial M ℂ y →L[ℝ] Trivial M ℂ y) x (complexStructure M x)) := by
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, Trivial.symmL_trivialization,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  exact contMDiffAt_const

end Bundle.Trivial

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The connection `d + i θ` on `M × ℂ` is smooth. -/
instance (θ : SmoothForm I M ℝ 1) : ContMDiffCovariantDerivative
    ((trivial (I := I) (M := M) ℂ).addOneForm
      (smulRightOneForm θ (Trivial.complexStructure M))) ∞ :=
  contMDiffCovariantDerivative_addOneForm_smulRightOneForm inferInstance θ
    Trivial.contMDiff_complexStructure

/-- The connection `d + i θ` on `M × ℂ` evaluates as `dσ(v) + i θ(v) σ`. -/
theorem trivial_addOneForm_smulRightOneForm_complexStructure_apply (θ : SmoothForm I M ℝ 1)
    (σ : M → ℂ) (x : M) (v : TangentSpace I x) :
    (trivial ℂ).addOneForm (smulRightOneForm θ (Trivial.complexStructure M)) σ x v =
      mvfderiv I σ x v + Complex.I * θ.val x ![v] * σ x := by
  rw [addOneForm_smulRightOneForm_apply, trivial_apply, Trivial.complexStructure_apply,
    Complex.real_smul]
  ring

/-- **The antiholomorphic derivative on `M × ℂ` with the connection `d + i θ`.** Over an almost
complex manifold `(M, j)`, for `L = dα + i θ α`,

`∂bar α (w) = (L w + i L (j w)) / 2`. -/
theorem covariantDBar_trivial_addOneForm_smulRightOneForm_apply (θ : SmoothForm I M ℝ 1)
    (j : SmoothAlmostComplexStructure I M) (α : M → ℂ) (x : M) (w : TangentSpace I x) :
    ((trivial ℂ).addOneForm (smulRightOneForm θ (Trivial.complexStructure M))).covariantDBar
        (Trivial.complexStructure M) j α x w =
      (mvfderiv I α x w + Complex.I * θ.val x ![w] * α x +
        Complex.I * (mvfderiv I α x (j x w) + Complex.I * θ.val x ![j x w] * α x)) / 2 := by
  rw [covariantDBar_apply, Trivial.complexStructure_apply,
    trivial_addOneForm_smulRightOneForm_complexStructure_apply,
    trivial_addOneForm_smulRightOneForm_complexStructure_apply, Complex.real_smul]
  push_cast
  ring

variable [FiniteDimensional ℝ E] [T2Space M]

/-- **The trivial complex line with the connection `d + i θ` is a Hermitian line.** The flat
connection is metric for the fibre inner product `Re (conj z * w)`, multiplication by `i` is
skew-adjoint for it, and twisting by `θ ⊗ i` keeps the connection metric. -/
theorem isHermitianLine_trivial_addOneForm_smulRightOneForm (θ : SmoothForm I M ℝ 1) :
    ((trivial ℂ).addOneForm (smulRightOneForm θ (Trivial.complexStructure M))).IsHermitianLine
      (Trivial.complexStructure M) :=
  (isMetricCompatible_trivial.addOneForm_smulRightOneForm θ fun x a b ↦ by
      simp [Complex.inner]; ring).isHermitianLine
    Complex.finrank_real_complex Trivial.contMDiff_complexStructure
    (fun x a b ↦ by simp [Complex.inner]; ring) (fun x a ↦ by simp [← mul_assoc])

/-- **The curvature form of `d + i θ` is `dθ`.** The constant section `1` of `M × ℂ` has unit
length and phase form `θ`, so in complex terms the curvature is `i dθ`. -/
theorem lineCurvatureForm_trivial_addOneForm_smulRightOneForm (θ : SmoothForm I M ℝ 1) :
    ((trivial ℂ).addOneForm (smulRightOneForm θ (Trivial.complexStructure M))).lineCurvatureForm
      (Trivial.complexStructure M) = mextDeriv θ.val := by
  funext x
  refine (isHermitianLine_trivial_addOneForm_smulRightOneForm θ).lineCurvatureForm_eq_mextDeriv
    (u := fun _ ↦ (1 : ℂ)) (Trivial.contMDiff_mk_const 1) isOpen_univ (fun _ _ ↦ by simp) θ
    (fun y v ↦ ?_) (Set.mem_univ x)
  rw [phaseForm_apply, trivial_addOneForm_smulRightOneForm_complexStructure_apply,
    mvfderiv_const]
  simp [Complex.inner]

omit [T2Space M] in
/-- On a manifold with a continuous Riemannian metric, the operator norm of the antiholomorphic
derivative `∂bar α` of a smooth function `α` for the connection `d + i θ` is continuous. -/
theorem continuous_norm_covariantDBar_trivial_addOneForm_smulRightOneForm
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] (θ : SmoothForm I M ℝ 1)
    (j : SmoothAlmostComplexStructure I M) {α : M → ℂ} (hα : ContMDiff I 𝓘(ℝ, ℂ) ∞ α) :
    Continuous fun x ↦ ‖((trivial ℂ).addOneForm
      (smulRightOneForm θ (Trivial.complexStructure M))).covariantDBar
        (Trivial.complexStructure M) j α x‖ :=
  (contMDiff_covariantDBar _ j Trivial.contMDiff_complexStructure
    (Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, hα⟩)).continuous.norm_clm_trivial

end CovariantDerivative
