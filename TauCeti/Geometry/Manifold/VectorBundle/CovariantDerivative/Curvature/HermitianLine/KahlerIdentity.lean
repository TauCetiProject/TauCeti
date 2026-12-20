/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.DBar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Pairing
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.AlternatingForm
import TauCeti.Geometry.Manifold.DeRham.Harmonic
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Symplectic.Complex.HilbertSchmidt

/-!
# The Kähler identity for sections of a Hermitian line

Let `(V, J, ∇)` be a Hermitian line over a manifold `M` (`CovariantDerivative.IsHermitianLine`),
with real curvature form `f`, so that `R(a, b) = f(a, b) J` and `i F_∇ = -f`
(`CovariantDerivative.lineCurvatureForm`). For a smooth section `α` the **phase form**
`θ = ⟪J α, ∇α⟫` (`CovariantDerivative.phaseForm`) is the imaginary part of the Hermitian pairing
`⟨α, ∇α⟩`. Its exterior derivative is

`dθ(a, b) = 2 ⟪J ∇_a α, ∇_b α⟫ + f(a, b) |α|²`

(`CovariantDerivative.IsHermitianLine.`
`mextDeriv_apply_eq_two_mul_inner_add_lineCurvatureForm_mul`), by metric compatibility, `∇J = 0`
and the definition of the curvature. Where `|α| = 1` the first term vanishes and this is `f = dθ`
(`CovariantDerivative.IsHermitianLine.lineCurvatureForm_eq_mextDeriv`).

Now let `M` carry a Riemannian metric and an orthogonal almost complex structure `j`, with Kähler
form `ω(u, w) = ⟪j u, w⟫`, and let `∂bar α = (∇α + J ∇α ∘ j) / 2` be the complex-antilinear part
of `∇α` (`CovariantDerivative.covariantDBar`). The inner product of `ω` with a two-form `β` is
`(1/2) ∑ᵢ β(eᵢ, j eᵢ)` in an orthonormal basis
(`TauCeti.AlmostComplexStructure.alternatingFormInner_alternatingFormEquiv_kahlerForm_eq_sum`),
and the Hilbert–Schmidt norms of a real-linear map `A` satisfy
`|A|² - 2 |∂bar A|² = ∑ᵢ ⟪J (A eᵢ), A (j eᵢ)⟫`
(`TauCeti.AlmostComplexStructure.hilbertSchmidtInner_self_sub_two_mul_complexAntilinearPart`).
Pairing `dθ` with `ω` therefore gives the pointwise identity

`|∇α|² - 2 |∂bar α|² + ⟨ω, f⟩ |α|² = ⟨ω, dθ⟩`

(`CovariantDerivative.IsHermitianLine.`
`innerCovariantDerivative_sub_two_mul_add_eq_alternatingFormInner`), in any dimension. Since
`|∇α|² = |∂α|² + |∂bar α|²`, the left side is `|∂α|² - |∂bar α|² + ⟨ω, f⟩ |α|²`.

On a closed oriented four-manifold with a compatible almost complex structure whose Kähler form is
closed, `⟨ω, dθ⟩ = -d*a` for the one-form `a` with `J₁ a = θ`
(`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation.`
`codifferential_eq_neg_innerZeroForm`), so `⟨ω, dθ⟩` has integral zero. Integrating the pointwise
identity against the Riemannian volume gives the **Kähler identity** for sections of a Hermitian
line,

`∫ |∇α|² + ∫ ⟨ω, f⟩ |α|² = 2 ∫ |∂bar α|²`

(`CovariantDerivative.IsHermitianLine.`
`integral_innerCovariantDerivative_add_integral_eq_two_mul_integral`), with Hilbert–Schmidt
norms. With the real curvature `F = i F_∇ = -f` it reads
`∫ |∇α|² = 2 ∫ |∂bar α|² + ∫ ⟨ω, F⟩ |α|²`, the form in which Taubes uses it to show that the
large-parameter Seiberg–Witten solutions on a line of nonpositive area are the vacuum. No
integrability of `j` is used, only `dω = 0`.

## Main results

* `CovariantDerivative.IsHermitianLine.`
  `mextDeriv_apply_eq_two_mul_inner_add_lineCurvatureForm_mul`:
  `dθ(a, b) = 2 ⟪J ∇_a α, ∇_b α⟫ + f(a, b) |α|²`.
* `CovariantDerivative.IsHermitianLine.`
  `innerCovariantDerivative_sub_two_mul_add_eq_alternatingFormInner`:
  `|∇α|² - 2 |∂bar α|² + ⟨ω, f⟩ |α|² = ⟨ω, dθ⟩` pointwise.
* `CovariantDerivative.IsHermitianLine.`
  `integral_innerCovariantDerivative_add_integral_eq_two_mul_integral`:
  `∫ |∇α|² + ∫ ⟨ω, f⟩ |α|² = 2 ∫ |∂bar α|²` on a closed almost-Kähler four-manifold.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 3.1
  (the Kähler identities).
* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822, Section 2.
-/

public section

noncomputable section

open Bundle FiberBundle Module MeasureTheory TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : M, V x →L[ℝ] V x}

/-- **The exterior derivative of the phase form of a section.** On a Hermitian line, if the
smooth one-form `θ` is the phase form `⟪J α, ∇α⟫` of a smooth section `α`, then
`dθ(a, b) = 2 ⟪J ∇_a α, ∇_b α⟫ + f(a, b) |α|²`, where `f` is the curvature form. -/
theorem mextDeriv_apply_eq_two_mul_inner_add_lineCurvatureForm_mul (hL : cov.IsHermitianLine J)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) (θ : SmoothForm I M ℝ 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm J α x v)
    (x : M) (a b : TangentSpace I x) :
    mextDeriv θ.val x ![a, b] =
      2 * ⟪J x (cov α x a), cov α x b⟫ + cov.lineCurvatureForm J x ![a, b] * ‖α x‖ ^ 2 := by
  -- Extend `a` and `b` to smooth vector fields and use `dθ(X, Y) = X θ(Y) - Y θ(X) - θ([X, Y])`.
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ a
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ b
  rw [SmoothForm.mextDeriv_apply_one (hX.mdifferentiableAt (by simp))
    (hY.mdifferentiableAt (by simp))]
  simp only [hθ, phaseForm_apply]
  have hαd (y : M) : MDiffAt (T% α) y := hα.mdifferentiableAt (by simp)
  have hJα (y : M) : MDiffAt (T% fun y ↦ J y (α y)) y :=
    ((hL.contMDiff y).mdifferentiableAt (by simp)).clm_bundle_apply (hαd y)
  have hXα : CMDiff ∞ (T% fun y ↦ cov α y (X y)) := cov.contMDiff_apply hX hα
  have hYα : CMDiff ∞ (T% fun y ↦ cov α y (Y y)) := cov.contMDiff_apply hY hα
  -- Differentiate `⟪J α, ∇_Y α⟫` along `X` and `⟪J α, ∇_X α⟫` along `Y`.
  have h₁ := hL.isMetricCompatible.mvfderiv_inner_eq X (hJα x) (hYα.mdifferentiableAt (by simp))
  have h₂ := hL.isMetricCompatible.mvfderiv_inner_eq Y (hJα x) (hXα.mdifferentiableAt (by simp))
  simp only at h₁ h₂
  rw [h₁, h₂, hL.apply_comm (hαd x), hL.apply_comm (hαd x)]
  -- The second derivatives combine into `⟪J α, R(X, Y) α⟫ = f(X, Y) |α|²`.
  have hR := cov.curvatureTensor_apply x hX hY hα
  rw [hL.curvatureTensor_eq_lineCurvatureForm_smul, curvatureOperator_apply] at hR
  have hcurv := congrArg (inner ℝ (J x (α x))) hR
  rw [inner_smul_right, real_inner_self_eq_norm_sq, hL.norm_apply, inner_sub_right,
    inner_sub_right] at hcurv
  have hskew : ⟪J x (cov α x (Y x)), cov α x (X x)⟫ = -⟪J x (cov α x (X x)), cov α x (Y x)⟫ := by
    rw [hL.inner_apply_left, real_inner_comm]
  rw [hskew]
  linarith

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {j : SmoothAlmostComplexStructure I M}

/-- **The pointwise Kähler identity for a section of a Hermitian line.** Over a Riemannian
manifold with an orthogonal almost complex structure `j` and Kähler form `ω`, let `θ` be the phase
form `⟪J α, ∇α⟫` of a smooth section `α`. Then, at every point,
`|∇α|² - 2 |∂bar α|² + ⟨ω, f⟩ |α|² = ⟨ω, dθ⟩`, with Hilbert–Schmidt norms, `∂bar α` the
complex-antilinear part of `∇α` and `f` the curvature form. -/
theorem innerCovariantDerivative_sub_two_mul_add_eq_alternatingFormInner
    (hL : cov.IsHermitianLine J) (hj : ∀ x (u w : TangentSpace I x), ⟪j x u, j x w⟫ = ⟪u, w⟫)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) (θ : SmoothForm I M ℝ 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm J α x v) (x : M) :
    cov.innerCovariantDerivative α α x -
        2 * (cov.covariantDBar J j α x).hilbertSchmidtInner (cov.covariantDBar J j α x) +
        alternatingFormInner (TangentSpace I x) 2 ((j.kahlerTwoForm hj).val x)
          (cov.lineCurvatureForm J x) * ‖α x‖ ^ 2 =
      alternatingFormInner (TangentSpace I x) 2 ((j.kahlerTwoForm hj).val x)
        (mextDeriv θ.val x) := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  set K : AlmostComplexStructure (V x) :=
    AlmostComplexStructure.ofLinearMap (J x) (hL.apply_apply x)
  have hK (u w : V x) : ⟪K u, K w⟫ = ⟪u, w⟫ := by
    simp only [K, AlmostComplexStructure.ofLinearMap_apply]
    rw [hL.inner_apply_left, hL.apply_apply, inner_neg_right, neg_neg]
  have hdbar : cov.covariantDBar J j α x = (complexAntilinearPart
      (j.almostComplexStructureAt x).toLinearMap K.toLinearMap
      (cov α x).toLinearMap).toContinuousLinearMap := by
    ext v
    simp [K, complexAntilinearPart_apply]
  have hHS := AlmostComplexStructure.hilbertSchmidtInner_self_sub_two_mul_complexAntilinearPart
    (J := j.almostComplexStructureAt x) (K := K)
    (by simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hj x) hK
    (cov α x) b
  rw [SmoothAlmostComplexStructure.kahlerTwoForm_apply,
    (j.almostComplexStructureAt x).alternatingFormInner_alternatingFormEquiv_kahlerForm_eq_sum b,
    (j.almostComplexStructureAt x).alternatingFormInner_alternatingFormEquiv_kahlerForm_eq_sum b,
    innerCovariantDerivative_def, hdbar, hHS]
  simp only [hL.mextDeriv_apply_eq_two_mul_inner_add_lineCurvatureForm_mul hα θ hθ x,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, K,
    AlmostComplexStructure.ofLinearMap_apply]
  ring

/-- The Riemannian volume measure needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceKahlerIdentity :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- **The Kähler identity for a section of a Hermitian line.** On a closed oriented Riemannian
four-manifold with a compatible almost complex structure `j` whose Kähler form `ω` is closed, every
smooth section `α` of a Hermitian line with curvature form `f` satisfies
`∫ |∇α|² + ∫ ⟨ω, f⟩ |α|² = 2 ∫ |∂bar α|²` against the Riemannian volume, with Hilbert–Schmidt norms
and `∂bar α` the complex-antilinear part of `∇α`. With the real curvature `F = i F_∇ = -f` this is
`∫ |∇α|² = 2 ∫ |∂bar α|² + ∫ ⟨ω, F⟩ |α|²`. -/
theorem integral_innerCovariantDerivative_add_integral_eq_two_mul_integral [CompactSpace M]
    [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
    (o : Manifold.Orientation I M (Fin (2 + 2))) (hjo : j.IsCompatibleOrientation o)
    (hω : mextDerivₗ I 2 (j.kahlerTwoForm hjo.inner_apply_apply) = 0)
    (hL : cov.IsHermitianLine J) {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) :
    ∫ x, cov.innerCovariantDerivative α α x ∂riemannianVolume I M +
        ∫ x, alternatingFormInner (TangentSpace I x) 2
          ((j.kahlerTwoForm hjo.inner_apply_apply).val x) (cov.lineCurvatureForm J x) *
            ‖α x‖ ^ 2 ∂riemannianVolume I M =
      2 * ∫ x, (cov.covariantDBar J j α x).hilbertSchmidtInner (cov.covariantDBar J j α x)
        ∂riemannianVolume I M := by
  set Ω := j.kahlerTwoForm hjo.inner_apply_apply
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm J α hL.contMDiff hα
  -- `θ` is the rotation `J₁ a` of `a = -J₁ θ`, so `d*a = -⟨ω, dθ⟩`.
  set a := -j.covectorComplexStructure θ
  have hJa : j.covectorComplexStructure a = θ := by
    simp [a, AlmostComplexStructure.apply_apply]
  have hcod := hjo.codifferential_eq_neg_innerZeroForm hω a
  rw [hJa] at hcod
  set δ := SmoothForm.codifferential o (show 0 + 1 + 3 = 2 + 2 from rfl) a
  set A : M → ℝ := fun x ↦ cov.innerCovariantDerivative α α x
  set D : M → ℝ := fun x ↦
    (cov.covariantDBar J j α x).hilbertSchmidtInner (cov.covariantDBar J j α x)
  set C : M → ℝ := fun x ↦
    alternatingFormInner (TangentSpace I x) 2 (Ω.val x) (cov.lineCurvatureForm J x) * ‖α x‖ ^ 2
  -- Pointwise, `|∇α|² - 2 |∂bar α|² + ⟨ω, f⟩ |α|² = ⟨ω, dθ⟩ = -d*a`.
  have hpt (x : M) : A x - 2 * D x + C x = -δ.val x 0 := by
    rw [hL.innerCovariantDerivative_sub_two_mul_add_eq_alternatingFormInner
      hjo.inner_apply_apply hα θ hθ x, hcod]
    simp [SmoothForm.innerZeroForm_apply, mextDerivₗ_apply]
  -- All integrands are continuous on the compact manifold, hence integrable.
  have hδ : Continuous fun x ↦ δ.val x 0 := (SmoothForm.contMDiff_apply_zero δ).continuous
  have hA : Continuous A := (cov.contMDiff_innerCovariantDerivative hα hα).continuous
  have hC : Continuous C := by
    set fS : SmoothForm I M ℝ 2 :=
      ⟨cov.lineCurvatureForm J, hL.isSmoothForm_lineCurvatureForm.mem_smoothBundleForms⟩
    have h₁ := (SmoothForm.contMDiff_apply_zero (SmoothForm.innerZeroForm o Ω fS)).continuous
    have h₂ : Continuous fun x ↦ ‖α x‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using (hα.inner_bundle hα).continuous
    refine (h₁.mul h₂).congr fun x ↦ ?_
    simp [C, SmoothForm.innerZeroForm_apply, fS]
  have hD : D = fun x ↦ (A x + C x + δ.val x 0) / 2 := funext fun x ↦ by linarith [hpt x]
  have hint {g : M → ℝ} (hg : Continuous g) : Integrable g (riemannianVolume I M) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- `∫ d*a = 0`.
  have h0 : ∫ x, δ.val x 0 ∂riemannianVolume I M = 0 := by
    rw [← integralTopForm_smul_riemannianVolumeForm o hδ (HasCompactSupport.of_compactSpace _)]
    exact SmoothForm.integralTopForm_codifferential_smul_riemannianVolumeForm_eq_zero o _ (by simp)
  rw [hD, integral_div,
    integral_add (f := fun x ↦ A x + C x) ((hint hA).add (hint hC)) (hint hδ),
    integral_add (hint hA) (hint hC), h0]
  ring

end CovariantDerivative.IsHermitianLine
