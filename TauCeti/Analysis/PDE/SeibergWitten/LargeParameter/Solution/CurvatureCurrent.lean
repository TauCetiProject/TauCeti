/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.LineInclusion
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Solution.Symplectic
public import TauCeti.Geometry.Manifold.Current.FormCurrent
public import TauCeti.Geometry.Manifold.Current.Positive.ConeDefect
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffArea
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent.CurvatureComparison
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent.PositiveLimit
import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature
import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.ConeDistance
import TauCeti.Geometry.Manifold.Current.Mass.FormCurrent
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.AlmostKahler
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.ScalarOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism.ScalarOneForm
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.VectorBundle.ContinuousSection
import TauCeti.Topology.VectorBundle.Riemannian.OperatorNorm

/-!
# Weak limits of the curvature currents of solutions at large parameter

On a closed symplectic four-manifold `(M, ω)` with a compatible almost complex structure `j`, take
the solutions `(χ, θ)` of the Seiberg–Witten equations perturbed by `r ω`
(`TauCeti.SeibergWitten.IsLargeParameterSolution`). Their component `P χ` in the canonical line is a
section `α` of a Hermitian line `(L, J_L, ∇^L)`
(`TauCeti.SeibergWitten.IsCanonicalLineInclusion`), on which the solution defines the connection
`∇ᵃ = ∇^L + θ ⊗ J_L`. Let `f` be its curvature form, so that `i F_a = -f`. This file proves Taubes's
compactness statement for the currents `ζ ↦ ∫ (i F_a / 2π) ∧ ζ`: as `r → ∞` they have weak limits,
and every weak limit is a closed positive current. All constants are independent of `r` and of the
solution.

**The estimates of the section.** Let `w = max (1 - |α|²) 0` and `β = χ - P χ`. Taubes's gradient
bound gives `|∇ᵃα|² ≤ C (r w + 1)` and `|∇'β|² ≤ C (w + 1 / r)`. The Dirac equation bounds `∂bar α`
by `∇'β`, so `|∂bar α|² ≤ C (w + 1 / r)`. The bound on the defect energy gives `r ∫ w ≤ C`.

**Mass.** The curvature form satisfies Taubes's coarse estimates up to the fixed curvature of `∇^L`,
so `∫ |f| ≤ C`, although `f` may have size `r`.

**Positivity.** Let `ψ` be a smooth nondecreasing cutoff which vanishes near `0`, with `ψ(1) = 1`,
and let `Θ = i F_a + d(ψ(|α|²) τ)` be Taubes's cutoff current
(`CovariantDerivative.cutoffCurrent`). Its distance to the cone of positive `(1,1)`-forms is at most
`(1 - ψ(|α|²)) dist(i F_a) + 4 ψ'(|α|²) |∂bar α| |∇ᵃα|`. Here `1 - ψ(|α|²) ≤ C w`,
`dist(i F_a) ≤ C √r`, and `|∂bar α| |∇ᵃα| ≤ C √r (w + 1 / r)`. So the integral of the distance is
at most `C √r ∫ (w + 1 / r) = O(r^(-1/2))`.

**Comparison.** Likewise `∫ |1 - |α|²|` and `∫ |∂bar α|` are `O(r^(-1/2))`, so `Θ` and `i F_a` have
the same weak limits. Those of `Θ` are closed and positive.

## Main results

* `TauCeti.SeibergWitten.exists_forall_canonicalComponent_bounds_of_isLargeParameterSolution`: the
  estimates of the section `α`.
* `TauCeti.SeibergWitten.`
  `exists_forall_mass_formCurrent_lineCurvatureForm_le_of_isLargeParameterSolution`: the curvature
  currents have bounded mass.
* `TauCeti.SeibergWitten.`
  `exists_forall_lintegral_coneDefect_cutoffCurrent_le_of_isLargeParameterSolution`: the integrated
  distance of `Θ` to the positive cone is `O(r^(-1/2))`, and the mass of `Θ` is bounded.
* `TauCeti.SeibergWitten.mapClusterPt_formCurrent_cutoffCurrent_iff_of_isLargeParameterSolution`:
  the currents of `Θ` and of `i F_a` have the same weak limits.
* `TauCeti.SeibergWitten.exists_forall_mapClusterPt_formCurrent_lineCurvatureForm_isPositive` and
  `TauCeti.SeibergWitten.exists_forall_isPositive_of_mapClusterPt_formCurrent_lineCurvatureForm`:
  weak limits exist, and all of them are closed and positive, with a prescribed pairing with `ω`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 5.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Filter Module MeasureTheory Metric TauCeti.Manifold CovariantDerivative
  Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real RealInnerProductSpace Topology

namespace TauCeti.SeibergWitten

/-! ### Arithmetic and cutoffs -/

/-- For a smooth nondecreasing cutoff `ψ` with `ψ(1) = 1`, both `(1 - ψ(s)) / max (1 - s) 0` and
`ψ'(s)` are bounded on every interval `[0, 1 + K]`. -/
private theorem exists_forall_cutoff_bounds {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψm : Monotone ψ)
    (hψ₁ : ψ 1 = 1) (K : ℝ) :
    ∃ A ≥ 0, ∀ s, 0 ≤ s → s ≤ 1 + K → 1 - ψ s ≤ A * max (1 - s) 0 ∧ deriv ψ s ≤ A := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max 1 (1 + K))).exists_bound_of_continuousOn
    (hψ.continuous_deriv (by simp)).continuousOn
  have hA' (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ max 1 (1 + K)) : |deriv ψ s| ≤ A := hA s ⟨h₀, h₁⟩
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA' 0 le_rfl (by simp))
  refine ⟨A, hA₀, fun s h₀ h₁ ↦ ⟨?_, (le_abs_self _).trans (hA' s h₀ (le_max_of_le_right h₁))⟩⟩
  rcases le_total 1 s with hs | hs
  · have := hψm hs
    have : 0 ≤ A * max (1 - s) 0 := by positivity
    linarith
  · have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := ψ) (C := A)
      (fun x _ ↦ hψ.differentiable (by simp) x)
      (fun x hx ↦ hA x (Icc_subset_Icc_right (le_max_left _ _) hx)) ⟨h₀, hs⟩ ⟨zero_le_one, le_rfl⟩
    rw [hψ₁, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs)] at h
    exact (le_abs_self _).trans (h.trans (by gcongr; exact le_max_left _ _))

/-- The arithmetic for `|∂bar α|²`: `G` and `G'` are `|∇ᴾβ|²` and `|∇ᴾφ|²`, and `b = |β|²`. -/
private theorem mul_add_mul_le_of_add_mul_le {r C K A p w G G' b : ℝ} (hr : 0 < r)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hw : 0 ≤ w) (hG' : 0 ≤ G') (hG : G' + r * G ≤ C * r * w + C)
    (hb : r * b ≤ K) :
    8 * (G + 9 * p ^ 2 * b) ≤ (8 * C + 72 * p ^ 2 * K + K * (A + 4)) * (w + 1 / r) := by
  have h₁ : G ≤ C * (w + 1 / r) := by
    refine le_of_mul_le_mul_left ?_ hr
    calc r * G ≤ C * r * w + C := by linarith
      _ = _ := by field_simp
  have h₂ : b ≤ K * (w + 1 / r) := by
    refine le_of_mul_le_mul_left ?_ hr
    calc r * b ≤ K + K * r * w := hb.trans (le_add_of_nonneg_right (by positivity))
      _ = _ := by field_simp; ring
  calc _ ≤ 8 * (C * (w + 1 / r) + 9 * p ^ 2 * (K * (w + 1 / r))) := by gcongr
    _ = (8 * C + 72 * p ^ 2 * K) * (w + 1 / r) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact le_add_of_nonneg_right (by positivity)

/-- The arithmetic for `|∂bar α| |∇α|`: from `D² ≤ C (w + 1 / r)` and `N² ≤ C (r w + 1)`. -/
private theorem mul_le_mul_sqrt_mul {r C w D N : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hD : D ^ 2 ≤ C * (w + 1 / r)) (hN : N ^ 2 ≤ C * (r * w + 1)) :
    D * N ≤ C * (√r * (w + 1 / r)) := by
  have hrr : √r ^ 2 = r := Real.sq_sqrt hr.le
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  calc (D * N) ^ 2 = D ^ 2 * N ^ 2 := mul_pow _ _ _
    _ ≤ (C * (w + 1 / r)) * (C * (r * w + 1)) := by gcongr
    _ = (C * (√r * (w + 1 / r))) ^ 2 := by
      rw [mul_pow, mul_pow, hrr]
      field_simp

/-- The arithmetic for `|∂bar α|`: `2 D ≤ √r D² + 1 / √r`. -/
private theorem le_mul_sqrt_mul {r C w D : ℝ} (hr : 0 < r) (hw : 0 ≤ w)
    (hD : D ^ 2 ≤ C * (w + 1 / r)) : 2 * D ≤ (C + 1) * (√r * (w + 1 / r)) := by
  have h₁ : √r * D ^ 2 ≤ √r * (C * (w + 1 / r)) := by gcongr
  have h₂ : 1 / √r ≤ √r * (w + 1 / r) := by
    calc 1 / √r = √r * (1 / r) := by rw [mul_one_div, Real.sqrt_div_self, one_div]
      _ ≤ √r * (w + 1 / r) := by gcongr; exact le_add_of_nonneg_left hw
  have h₃ : √r * D ^ 2 + 1 / √r - 2 * D = (√r * D - 1) ^ 2 / √r := by
    field_simp
    ring
  have h₄ : 0 ≤ (√r * D - 1) ^ 2 / √r := by positivity
  linarith

/-- The three quantities of a solution which enter the comparison of currents are dominated by
`√r (w + 1 / r)`, for `w = max (1 - |α|²) 0`. Here `s = |α|²`, `t` and `t'` are the values of the
cutoff and of its derivative, `d` is the distance of the curvature to the positive cone, and `D` and
`N` are `|∂bar α|` and `|∇α|`. -/
private theorem cone_integrand_le {r A B C s t t' d D N : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hs : s ≤ 1 + C / r) (ht : 1 - t ≤ A * max (1 - s) 0) (ht₁ : t ≤ 1) (ht'₀ : 0 ≤ t')
    (ht' : t' ≤ A) (hd : d ≤ B * √r)
    (hD : D ^ 2 ≤ C * (max (1 - s) 0 + 1 / r)) (hN : N ^ 2 ≤ C * (r * max (1 - s) 0 + 1)) :
    (1 - t) * d + 4 * t' * (D * N) ≤
        (A * B + 4 * A * C + C + 1) * (√r * (max (1 - s) 0 + 1 / r)) ∧
      |1 - s| ≤ (A * B + 4 * A * C + C + 1) * (√r * (max (1 - s) 0 + 1 / r)) ∧
      D ≤ (A * B + 4 * A * C + C + 1) * (√r * (max (1 - s) 0 + 1 / r)) := by
  have hr0 : 0 < r := by linarith
  have hr₁ : 1 ≤ √r := Real.one_le_sqrt.2 hr
  have hA : 0 ≤ A := ht'₀.trans ht'
  set w := max (1 - s) 0
  have hw : 0 ≤ w := le_max_right _ _
  set X := √r * (w + 1 / r) with hX
  have hX₀ : 0 ≤ X := by positivity
  have hwX : w + 1 / r ≤ X := le_mul_of_one_le_left (by positivity) hr₁
  have hDN : D * N ≤ C * X := mul_le_mul_sqrt_mul hr0 hC hw hD hN
  have hAB : 0 ≤ A * B * X := by positivity
  have hAC : 0 ≤ 4 * A * C * X := by positivity
  have hCX : 0 ≤ C * X := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h₁ : (1 - t) * d ≤ A * B * X := by
      calc (1 - t) * d ≤ (1 - t) * (B * √r) := mul_le_mul_of_nonneg_left hd (by linarith)
        _ ≤ (A * w) * (B * √r) := by gcongr
        _ = A * B * (√r * w) := by ring
        _ ≤ A * B * X := by
          gcongr
          rw [hX]
          gcongr
          exact le_add_of_nonneg_right (by positivity)
    have h₂ : 4 * t' * (D * N) ≤ 4 * A * (C * X) := by
      calc 4 * t' * (D * N) ≤ 4 * t' * (C * X) := by gcongr
        _ ≤ _ := by gcongr
    linarith
  · have h₁ : |1 - s| ≤ w + C * (1 / r) := by
      rw [mul_one_div, abs_le]
      have : 0 ≤ C / r := by positivity
      exact ⟨by linarith, (le_max_left _ _).trans (le_add_of_nonneg_right this)⟩
    have h₂ : C * (1 / r) ≤ C * X := by
      gcongr
      exact (le_add_of_nonneg_left hw).trans hwX
    have h₃ : w ≤ X := (le_add_of_nonneg_right (by positivity)).trans hwX
    linarith
  · have h₁ : 2 * D ≤ (C + 1) * X := le_mul_sqrt_mul hr0 hw hD
    linarith

/-- Weak cluster points are compatible with multiplication by a nonzero constant. -/
private theorem mapClusterPt_const_smul_iff {ι T : Type*} {l : Filter ι} {c : ℝ} (hc : c ≠ 0)
    {S : T → ℝ} {u : ι → T → ℝ} :
    MapClusterPt (c • S) l (fun n ↦ c • u n) ↔ MapClusterPt S l u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.continuousAt_comp (continuous_const_smul c).continuousAt⟩
  have := h.continuousAt_comp (f := fun v : T → ℝ ↦ c⁻¹ • v)
    (continuous_const_smul c⁻¹).continuousAt
  simpa only [Function.comp_def, smul_smul, inv_mul_cancel₀ hc, one_smul] using this

attribute [local instance] finiteDimensional_of_finrank_four

-- The Riemannian volume is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {L : M → Type*} [TopologicalSpace (TotalSpace F' L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
  [FiberBundle F' L] [VectorBundle ℝ F' L] [ContMDiffVectorBundle ∞ F' L I]
  [IsContMDiffRiemannianBundle I ∞ F' L]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J P : Π x : M, V x →L[ℝ] V x}
  {JL : Π x : M, L x →L[ℝ] L x} {ν : Π x : M, L x →L[ℝ] V x}
  {cov : _root_.CovariantDerivative I F V} {covL : _root_.CovariantDerivative I F' L}
  {j : SmoothAlmostComplexStructure I M} {oM : Manifold.Orientation I M (Fin (2 + 2))}

/-- The Kähler form `ω` of a compatible metric tames `j`, as `ω(v, j v) = |j v|²`. -/
private theorem tames_kahlerTwoForm (hjo : j.IsCompatibleOrientation oM) :
    SmoothTwoForm.Tames (j.kahlerTwoForm hjo.inner_apply_apply) j := by
  refine SmoothTwoForm.tames_iff.2 fun x v hv ↦ ?_
  rw [SmoothBundleForm.eval₂_apply, j.kahlerTwoForm_apply_two, hjo.inner_apply_apply]
  exact real_inner_self_pos.2 hv

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The unitary frames of a compatible almost complex structure, in terms of its values. -/
private theorem exists_unitary_frame (hjo : j.IsCompatibleOrientation oM) (x : M) :
    ∃ e : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x),
      j x (e 0) = e 1 ∧ j x (e 2) = e 3 ∧ e.toBasis.orientation = oM.orientationAt x := by
  obtain ⟨e, he, h₀, h₂⟩ := hjo.exists_frame x
  exact ⟨e, by simpa using h₀, by simpa using h₂, he⟩

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The curvature form of the unitary connection `∇^L + θ ⊗ J_L` is `f + dθ`, for the curvature form
`f` of `∇^L`. -/
private theorem lineCurvatureForm_addOneForm_eq [ContMDiffCovariantDerivative covL ∞]
    (hL : covL.IsHermitianLine JL) (θ : SmoothForm I M ℝ 1) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
    (covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL =
      covL.lineCurvatureForm JL + mextDeriv θ.val := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
  funext x
  ext v
  rw [← FinVec.etaExpand_eq v]
  refine (hL.addOneForm_smulRightOneForm θ).lineCurvatureForm_apply_eq fun w ↦ ?_
  rw [curvatureTensor_addOneForm_smulRightOneForm_of_hom_eq_zero covL θ hL.contMDiff x
    (hL.hom_eq_zero x), hL.curvatureTensor_eq_lineCurvatureForm_smul, ← add_smul]
  rfl

/-! ### Pointwise bounds from the gradient bound -/

section Pointwise

variable {W₀ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℂ W₀]
  {ρ₀ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W₀} {κ : Π x : M, V x ≃ₗᵢ[ℝ] W₀}

variable {o} in
omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContMDiffRiemannianBundle I ∞ F' L] in
/-- The derivative of `α` is that of `P χ` for the projected connection: for `ν α = P χ`,
`|∇ᵃα|² ≤ |∇ᴾ(P χ)|²`, with the operator norm on the left and the Hilbert–Schmidt norm on the
right. -/
private theorem norm_covariantDerivative_sq_le
    (hν : IsCanonicalLineInclusion o ρ₀ cov covL J P JL κ ν)
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
    (hPP : ∀ x s, P x (P x s) = P x s)
    (θ : SmoothForm I M ℝ 1) {χ : Π y : M, V y} (hχ : CMDiff ∞ (T% χ)) {α : Π y : M, L y}
    (hα : CMDiff ∞ (T% α)) (hαχ : ∀ y, ν y (α y) = P y (χ y)) (x : M) :
    ‖covL.addOneForm (smulRightOneForm θ JL) α x‖ ^ 2 ≤
      ((cov.addOneForm (smulRightOneForm θ J)).projected P).innerCovariantDerivative
        (fun y ↦ P y (χ y)) (fun y ↦ P y (χ y)) x := by
  refine (Real.le_sqrt (norm_nonneg (covL.addOneForm (smulRightOneForm θ JL) α x))
    (innerCovariantDerivative_self_nonneg _ _ _)).1 ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hσ : MDiffAt (T% fun y ↦ P y (χ y)) x :=
    (hP.clm_bundle_apply hχ).mdifferentiableAt (by simp)
  have h : ν x (covL.addOneForm (smulRightOneForm θ JL) α x v) =
      (cov.addOneForm (smulRightOneForm θ J)).projected P (fun y ↦ P y (χ y)) x v := by
    rw [hν.apply_covariantDerivative θ (hα.mdifferentiableAt (by simp)) v,
      projected_apply_of_apply_eq_self _ (fun y ↦ hPP y (χ y)) (hP.mdifferentiableAt (by simp)) hσ]
    simp only [hαχ]
  rw [← hν.norm_apply, h]
  exact norm_apply_le_sqrt_innerCovariantDerivative _ _ x v

end Pointwise

/-- If `r ∫ w ≤ C`, then `∫ √r (w + 1 / r) ≤ (C + Vol(M)) / √r`. -/
private theorem integral_sqrt_mul_add_le [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {w : M → ℝ} (hw : Continuous w) {r C : ℝ} (hr : 0 < r)
    (h : r * ∫ x, w x ∂riemannianVolume I M ≤ C) :
    ∫ x, √r * (w x + 1 / r) ∂riemannianVolume I M ≤
      (C + (riemannianVolume I M).real univ) / √r := by
  set S := (riemannianVolume I M).real univ
  have h₂ : ∫ x, w x ∂riemannianVolume I M ≤ C * (1 / r) := by
    rwa [mul_one_div, le_div_iff₀ hr, mul_comm]
  rw [integral_const_mul, integral_add (Continuous.integrable_of_compactSpace (by fun_prop))
    (integrable_const _), integral_const, smul_eq_mul]
  calc _ ≤ √r * (C * (1 / r) + S * (1 / r)) := by gcongr
    _ = (C + S) * (√r / r) := by ring
    _ = _ := by rw [Real.sqrt_div_self, div_eq_mul_inv]

/-- The bound `(r / 4) ∫ |1 - |φ|² - |β|²| ≤ K` on the defect energy and `r |β|² ≤ K` give
`r ∫ max (1 - |φ|²) 0 ≤ K (Vol(M) + 4)`. -/
private theorem mul_integral_max_le_of_defectMeasure_le [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] {hjo : j.IsCompatibleOrientation oM} {G G' : Type*} [NormedAddCommGroup G]
    [NormedAddCommGroup G'] {f : SmoothForm I M ℝ 2} {φ : M → G} {β : M → G'} {r K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (h : IsCoarselyBounded hjo f φ β r K)
    (hdef : defectMeasure (riemannianVolume I M) r φ β univ ≤ ENNReal.ofReal K) :
    r * ∫ x, max (1 - ‖φ x‖ ^ 2) 0 ∂riemannianVolume I M ≤
      K * ((riemannianVolume I M).real univ + 4) := by
  have hφ := h.continuous_left
  have hβ := h.continuous_right
  have h₁ : ∫ x, r / 4 * |1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2| ∂riemannianVolume I M ≤ K := by
    rw [integral_const_mul, ← setIntegral_univ, ← toReal_defectMeasure_apply hr.le
      (Continuous.aestronglyMeasurable (by fun_prop))]
    exact ENNReal.toReal_le_of_le_ofReal hK hdef
  have h₂ : ∫ x, r / 4 * max (1 - ‖φ x‖ ^ 2) 0 ∂riemannianVolume I M ≤
      ∫ x, (r / 4 * |1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2| + K / 4) ∂riemannianVolume I M :=
    integral_mono (Continuous.integrable_of_compactSpace (by fun_prop))
      (Continuous.integrable_of_compactSpace (by fun_prop)) fun x ↦
      (div_mul_max_le_div_mul_abs_add hr.le (sq_nonneg ‖β x‖)).trans
        (by gcongr; exact h.mul_norm_sq_le x)
  rw [integral_const_mul, integral_add (Continuous.integrable_of_compactSpace (by fun_prop))
    (integrable_const _), integral_const, smul_eq_mul] at h₂
  linarith

variable [CompactSpace M] [I.Boundaryless] [IsRiemannianManifold I M] [MeasurableSpace M]
  [BorelSpace M] [ContMDiffCovariantDerivative cov ∞]
  -- The reference connection, and the frames in which the Clifford module is read.
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hcov : cov.IsMetricCompatible)
  (hcomp : ∀ x, cov.IsCliffordCompatibleAt (leviCivitaConnection I M) c x)
  (hcd : ∀ {x : M} {Y : Π y : M, TangentSpace I y} {s : Π y : M, V y}, MDiffAt (T% Y) x →
    MDiffAt (T% s) x → MDiffAt (T% (fun y ↦ c y (Y y) (s y))) x)
  (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
  (hJp : ∀ x, cov.hom cov J x = 0) {τ : Π x : M, TangentSpace I x ≃ₗᵢ[ℝ] U}
  (hτo : ∀ x, Orientation.map (Fin (2 + 2)) (τ x).toLinearEquiv (oM.orientationAt x) = o)
  {κ : Π x : M, V x ≃ₗᵢ[ℝ] W} (hκc : ∀ x v s, κ x (c x v s) = ρ (ι Q (τ x v)) (κ x s))
  (hκJ : ∀ x s, κ x (J x s) = Complex.I • κ x s)
  -- The projection to the canonical line.
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (P x)))
  (hPadj : ∀ x u v, ⟪P x u, v⟫_ℝ = ⟪u, P x v⟫_ℝ) (hPP : ∀ x s, P x (P x s) = P x s)
  (hPJ : ∀ x, (P x).comp (J x) = (J x).comp (P x))
  -- The symplectic form, read in the frames.
  (hjo : j.IsCompatibleOrientation oM) (hω : (j.kahlerTwoForm hjo.inner_apply_apply).IsClosed)
  {Ω : M → ⋀[ℝ]^2 U}
  (hΩω : ∀ x u w, ⟪Ω x, exteriorPower.ιMulti ℝ 2 ![τ x u, τ x w]⟫_ℝ =
    (j.kahlerTwoForm hjo.inner_apply_apply).val x ![u, w])
  (hPκ : ∀ x (s : V x) (ψ : positiveHalfSpinors o ρ), κ x s = ψ →
    κ x (P x s) = cliffordProjection o ρ (Ω x) ψ)
  -- The Hermitian line whose tensor product with the canonical line is `P V`.
  (hL : covL.IsHermitianLine JL) (hν : IsCanonicalLineInclusion o ρ cov covL J P JL κ ν)

omit [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I M] [I.Boundaryless] in
include hP hPJ in
/-- The derivative of `P` for `∇ + θ ⊗ J` is that for `∇`, so it is bounded uniformly in `θ`. -/
private theorem exists_forall_norm_hom_projection_le :
    ∃ p ≥ 0, ∀ (θ : SmoothForm I M ℝ 1) (x : M),
      ‖(cov.addOneForm (smulRightOneForm θ J)).hom (cov.addOneForm (smulRightOneForm θ J)) P x‖ ≤
        p := by
  have : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hD := (cov.hom cov).contMDiff_covariantDerivative (n := ∞) (by simpa using hP)
  have hM : IsCompact (univ : Set M) := isCompact_univ
  obtain ⟨p, hp, h⟩ := hM.exists_forall_norm_section_le hD.continuous.continuousOn
  refine ⟨p, hp, fun θ x ↦ ?_⟩
  rw [hom_addOneForm_smulRightOneForm cov θ J (hP.mdifferentiable (by simp)) hPJ]
  exact h x (mem_univ x)

include hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hω hΩω hPκ hL hν

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [IsRiemannianManifold I M]
  [I.Boundaryless] [ContMDiffCovariantDerivative cov ∞] hP hPJ in
/-- The Dirac equation at `x` gives `|∂bar α|² ≤ 8 (|∇ᴾβ|² + 9 p² |β|²)` for `β = χ - P χ`, where
`p` bounds the derivative of `P` and `∇ᴾ` is the projected connection. -/
private theorem norm_covariantDBar_sq_le {p : ℝ} {θ : SmoothForm I M ℝ 1}
    {χ : Π y : M, V y} (hχ : CMDiff ∞ (T% χ)) {α : Π y : M, L y} (hα : CMDiff ∞ (T% α))
    (hαχ : ∀ y, ν y (α y) = P y (χ y)) {x : M}
    (hp : ‖(cov.addOneForm (smulRightOneForm θ J)).hom (cov.addOneForm (smulRightOneForm θ J)) P x‖
      ≤ p)
    (hD : (cov.addOneForm (smulRightOneForm θ J)).diracOperator c χ x = 0) :
    ‖(covL.addOneForm (smulRightOneForm θ JL)).covariantDBar JL j α x‖ ^ 2 ≤
      8 * (((cov.addOneForm (smulRightOneForm θ J)).projected P).innerCovariantDerivative
        (fun y ↦ χ y - P y (χ y)) (fun y ↦ χ y - P y (χ y)) x +
          9 * p ^ 2 * ‖χ x - P x (χ x)‖ ^ 2) := by
  obtain ⟨e, -⟩ := hjo.exists_frame x
  set cov' := cov.addOneForm (smulRightOneForm θ J)
  set β : Π y : M, V y := fun y ↦ χ y - P y (χ y)
  set G := (cov'.projected P).innerCovariantDerivative β β x
  have hG : 0 ≤ G := innerCovariantDerivative_self_nonneg _ _ _
  have hk (k : Fin 4) : ‖cov' β x (e k)‖ ^ 2 ≤ 2 * (G + 9 * p ^ 2 * ‖β x‖ ^ 2) := by
    have h : ‖cov' β x (e k)‖ ≤ √G + 3 * p * ‖β x‖ := by
      have h := cov'.norm_apply_le_sqrt_innerCovariantDerivative_projected_add (hPP x) (hPadj x) β
        (e k)
      rw [e.orthonormal.1 k, mul_one] at h
      exact h.trans (by gcongr)
    calc ‖cov' β x (e k)‖ ^ 2 ≤ (√G + 3 * p * ‖β x‖) ^ 2 := by gcongr
      _ ≤ 2 * (√G ^ 2 + (3 * p * ‖β x‖) ^ 2) := add_sq_le
      _ = _ := by rw [Real.sq_sqrt hG]; ring
  have h := norm_covariantDBar_le_sqrt_sum_norm_sq hQ hκc hκJ hjo hΩω hPκ hρ h₂ hcov hcomp hcd hJs
    hJp hτo hPadj hω hL hν θ (hχ.mdifferentiableAt (by simp)) (hα.mdifferentiableAt (by simp)) hαχ
    hD e
  calc _ ≤ √(∑ k, ‖cov' β x (e k)‖ ^ 2) ^ 2 := by gcongr
    _ = ∑ k, ‖cov' β x (e k)‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ ∑ _k : Fin 4, 2 * (G + 9 * p ^ 2 * ‖β x‖ ^ 2) := Finset.sum_le_sum fun k _ ↦ hk k
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

/-- **Taubes's estimates for the canonical component of a solution, as a section of a line.** On a
closed symplectic four-manifold with a compatible metric, for every `Λ ≥ 0` there are constants `C`
and `r₀` such that for `r ≥ r₀`, for every solution `(χ, θ)` with forcing bounded by `Λ` and the
section `α` of the Hermitian line `L` with `ν α = P χ`:

* `|α|² ≤ 1 + C / r`;
* `|∇ᵃα|² ≤ C (r max (1 - |α|²) 0 + 1)` for the connection `∇ᵃ = ∇^L + θ ⊗ J_L`;
* `|∂bar α|² ≤ C (max (1 - |α|²) 0 + 1 / r)` for the antilinear part of `∇ᵃ`;
* `r ∫ max (1 - |α|²) 0 ≤ C`.

So `∂bar α` is smaller than `∇ᵃα` by the factor `1 / √r`. The constants do not depend on `r` or on
the solution. -/
theorem exists_forall_canonicalComponent_bounds_of_isLargeParameterSolution {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) →
      (∀ x, ‖α x‖ ^ 2 ≤ 1 + C / r) ∧
      (∀ x, ‖covL.addOneForm (smulRightOneForm θ JL) α x‖ ^ 2 ≤
        C * (r * max (1 - ‖α x‖ ^ 2) 0 + 1)) ∧
      (∀ x, ‖(covL.addOneForm (smulRightOneForm θ JL)).covariantDBar JL j α x‖ ^ 2 ≤
        C * (max (1 - ‖α x‖ ^ 2) 0 + 1 / r)) ∧
      r * ∫ x, max (1 - ‖α x‖ ^ 2) 0 ∂riemannianVolume I M ≤ C := by
  have hΩ (x : M) := hjo.hodgeStar_eq_self_of_inner_eq_kahlerTwoForm o (hτo x) (hΩω x)
  have hΩ₂ (x : M) :=
    SmoothAlmostComplexStructure.norm_sq_eq_two_of_inner_eq_kahlerTwoForm hjo.inner_apply_apply
      (hΩω x)
  obtain ⟨C, hC, r₁, -, hgrad⟩ :=
    exists_forall_innerCovariantDerivative_add_mul_le_of_diracOperator_eq_zero o hQ hρ h₂ oM hcov
      hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ
      (hjo.codifferential_kahlerTwoForm ((SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 hω))
      hΩω (Fact.out : finrank ℝ U = 4).symm hΩ hΩ₂ hPκ hΛ
  obtain ⟨K, hK, r₂, hr₂, hsol⟩ := exists_forall_isCoarselyBounded_of_isLargeParameterSolution o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  obtain ⟨p, -, hp⟩ := exists_forall_norm_hom_projection_le (cov := cov) hP hPJ
  set A := (riemannianVolume I M).real univ
  have hA : 0 ≤ A := measureReal_nonneg
  refine ⟨8 * C + 72 * p ^ 2 * K + K * (A + 4), by positivity, max r₁ r₂, le_max_of_le_right hr₂,
    fun r hr θ η χ h α hα hαχ ↦ ?_⟩
  obtain ⟨hr₁', hr₂'⟩ := max_le_iff.1 hr
  have hr1 : 1 ≤ r := hr₂.trans hr₂'
  have hr0 : 0 < r := by linarith
  obtain ⟨hcb, -, hdef⟩ := hsol r hr₂' h
  have hαn (x : M) : ‖α x‖ = ‖P x (χ x)‖ := by rw [← hαχ, hν.norm_apply]
  have hG (x : M) := hgrad r hr₁' θ η χ h.contMDiff h.mem_positiveHalfSpinors
    h.diracOperator_eq_zero h.add_hodgeStar_apply_eq h.abs_apply_le h.abs_derivBilinearTensor_le
    h.abs_mextDerivₗ_codifferential_le x
  have hβ (x : M) : r * ‖χ x - P x (χ x)‖ ^ 2 ≤ K := by simpa using hcb.mul_norm_sq_le x
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · have h₁ := hcb.norm_sq_add_norm_sq_le x
    simp only [norm_norm] at h₁
    rw [hαn]
    calc ‖P x (χ x)‖ ^ 2 ≤ 1 + K / r := by linarith [sq_nonneg ‖χ x - P x (χ x)‖]
      _ ≤ _ := by gcongr; nlinarith [mul_nonneg hK.le hA, mul_nonneg (sq_nonneg p) hK.le]
  · have h₁ := norm_covariantDerivative_sq_le hν hP hPP θ h.contMDiff hα hαχ x
    have h₂ := mul_nonneg hr0.le (innerCovariantDerivative_self_nonneg
      ((cov.addOneForm (smulRightOneForm θ J)).projected P) (fun y ↦ χ y - P y (χ y)) x)
    rw [hαn]
    calc _ ≤ C * (r * max (1 - ‖P x (χ x)‖ ^ 2) 0 + 1) :=
          h₁.trans ((le_add_of_nonneg_right h₂).trans ((hG x).trans_eq (by ring)))
      _ ≤ _ := by
        gcongr
        nlinarith [mul_nonneg hK.le hA, mul_nonneg (sq_nonneg p) hK.le]
  · have h₁ := norm_covariantDBar_sq_le o hQ hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hPadj hPP hjo
      hω hΩω hPκ hL hν h.contMDiff hα hαχ (hp θ x) (h.diracOperator_eq_zero x)
    have h₂ := innerCovariantDerivative_self_nonneg
      ((cov.addOneForm (smulRightOneForm θ J)).projected P) (fun y ↦ P y (χ y)) x
    rw [hαn]
    exact h₁.trans (mul_add_mul_le_of_add_mul_le hr0 hK.le hA (le_max_right _ _) h₂ (hG x) (hβ x))
  · simp only [hαn]
    have h₁ := mul_integral_max_le_of_defectMeasure_le hr0 hK.le hcb hdef
    simp only [norm_norm] at h₁
    refine h₁.trans (le_add_of_nonneg_left (by positivity))

/-! ### The curvature current -/

omit hL hν in
variable [ContMDiffCovariantDerivative covL ∞] in
include hL in
/-- The two consequences of the coarse estimates for the curvature form `f` of `∇^L + θ ⊗ J_L`: the
distance of `-f` to the cone of positive `(1,1)`-forms is `O(√r)`, and `∫ |f|` is bounded. -/
private theorem exists_forall_infDist_le_and_lintegral_le {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ B : ℝ≥0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
      (∀ x, infDist ((alternatingFormEquiv (TangentSpace I x) 2).symm
          (-(covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL x))
          ((j.almostComplexStructureAt x).positiveCone : Set (⋀[ℝ]^2 (TangentSpace I x))) ≤
            B * √r) ∧
      ∫⁻ x, ‖(covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL x‖ₑ
        ∂riemannianVolume I M ≤ B := by
  obtain ⟨K, hK, r₀, hr₀, hsol⟩ := exists_forall_isCoarselyBounded_of_isLargeParameterSolution o hQ
    hρ h₂ hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hΛ
  have hf₀ : IsSmoothForm I 0 (covL.lineCurvatureForm JL) :=
    hL.isSmoothForm_lineCurvatureForm.of_le (by simp)
  obtain ⟨B₁, hB₁⟩ := hf₀.exists_norm_alternatingFormEquiv_symm_le isCompact_univ (by simp)
  obtain ⟨B₂, hB₂⟩ := hf₀.exists_bound_norm_of_isCompact isCompact_univ
  set A := (riemannianVolume I M) univ
  have hA : A ≠ ⊤ := measure_ne_top _ _
  set S : ℝ≥0∞ := ENNReal.ofReal (2 + K) * ENNReal.ofReal K + ENNReal.ofReal (K * (K + 4)) * A +
    B₂ * A
  have hS : S ≠ ⊤ := by finiteness
  refine ⟨(2 + 7 * K).toNNReal + B₁ + S.toNNReal, r₀, hr₀, fun r hr θ η χ h ↦ ?_⟩
  have hr1 : 1 ≤ r := hr₀.trans hr
  obtain ⟨hcb, -, hdef⟩ := hsol r hr h
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
  have hcurv (x : M) : (covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL x =
      covL.lineCurvatureForm JL x - (-mextDerivₗ I 1 θ).val x := by
    rw [lineCurvatureForm_addOneForm_eq hL θ]
    simp [mextDerivₗ_apply]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [hcurv, neg_sub, map_sub]
    refine (infDist_le_infDist_add_dist (y := (alternatingFormEquiv (TangentSpace I x) 2).symm
      ((-mextDerivₗ I 1 θ).val x))).trans ?_
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    have h₁ : (B₁ : ℝ) ≤ B₁ * √r := le_mul_of_one_le_right B₁.coe_nonneg (Real.one_le_sqrt.2 hr1)
    have h₂ : 0 ≤ (S.toNNReal : ℝ) * √r := by positivity
    rw [NNReal.coe_add, NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
    linarith [hcb.infDist_positiveCone_le hr1 hK.le x, hB₁ x]
  · refine le_trans ?_ (show S ≤ _ by
      rw [← ENNReal.coe_toNNReal hS]
      exact_mod_cast le_add_of_nonneg_left zero_le)
    calc _ ≤ ∫⁻ x, (‖(-mextDerivₗ I 1 θ).val x‖ₑ + B₂) ∂riemannianVolume I M := by
          refine lintegral_mono fun x ↦ ?_
          rw [hcurv]
          have h₁ : ‖covL.lineCurvatureForm JL x‖ₑ ≤ B₂ := by
            rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (hB₂ x (mem_univ x))
          exact eNorm_sub_le.trans ((add_le_add h₁ le_rfl).trans_eq (add_comm _ _))
      _ = ∫⁻ x, ‖(-mextDerivₗ I 1 θ).val x‖ₑ ∂riemannianVolume I M + B₂ * A := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]
      _ ≤ S := by
          refine add_le_add ((hcb.lintegral_enorm_le hr1 hK.le).trans ?_) le_rfl
          gcongr

omit hL hν in
variable [ContMDiffCovariantDerivative covL ∞] in
include hL in
/-- **The curvature currents of solutions have bounded mass.** On a closed symplectic
four-manifold with a compatible metric, for every `Λ ≥ 0` there are constants `C` and `r₀` such that
for `r ≥ r₀` and every solution with forcing bounded by `Λ`, the current
`ζ ↦ ∫ (i F_a / 2π) ∧ ζ` has mass at most `C`. Here `F_a` is the curvature of the connection
`∇^L + θ ⊗ J_L` of the solution on a Hermitian line `L`, with `i F_a = -f` for the curvature form
`f`. -/
theorem exists_forall_mass_formCurrent_lineCurvatureForm_le_of_isLargeParameterSolution {Λ : ℝ}
    (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ≥0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
      Current.mass ((2 * π)⁻¹ • oM.formCurrent
        (-(covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL)) ≤ C := by
  obtain ⟨B, r₀, hr₀, hB⟩ := exists_forall_infDist_le_and_lintegral_le o hQ hρ h₂ hcov hcomp hcd
    hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hΛ
  refine ⟨‖(2 * π)⁻¹‖₊ * (6 * B), r₀, hr₀, fun r hr θ η χ h ↦ ?_⟩
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
  have hsm : IsSmoothForm I 0 (-(covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL) :=
    ((hL.addOneForm_smulRightOneForm θ).isSmoothForm_lineCurvatureForm.of_le (by simp)).neg
  have h₂ : ((2 + 2).choose 2 : ℝ≥0∞) = 6 := by norm_num [Nat.choose]
  rw [Current.mass_smul, eNorm_eq_nnNorm]
  push_cast
  gcongr
  refine (oM.mass_formCurrent_le (j := 2) (l := 2) hsm).trans ?_
  rw [h₂]
  gcongr
  refine (lintegral_congr fun x ↦ ?_).trans_le (hB r hr h).2
  exact eNorm_neg ((covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL x)

section Cutoff

variable [ContMDiffCovariantDerivative covL ∞] {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
  (hψm : Monotone ψ) (hψI : ∀ s, ψ s ∈ Icc (0 : ℝ) 1) (hψ₁ : ψ 1 = 1)

include hψ hψm hψI hψ₁

/-- The integrals which enter the comparison of the currents are `O(r^(-1/2))`: that of the bound
for the distance of the cutoff current to the positive cone, `∫ |1 - |α|²|`, and `∫ |∂bar α|`. -/
private theorem exists_forall_integral_le {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C > 0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
      ∫⁻ x, ENNReal.ofReal ((1 - ψ (‖α x‖ ^ 2)) *
          infDist ((alternatingFormEquiv (TangentSpace I x) 2).symm
            (-(covL.addOneForm (smulRightOneForm θ JL)).lineCurvatureForm JL x))
            ((j.almostComplexStructureAt x).positiveCone : Set (⋀[ℝ]^2 (TangentSpace I x))) +
        4 * deriv ψ (‖α x‖ ^ 2) *
          (‖(covL.addOneForm (smulRightOneForm θ JL)).covariantDBar JL j α x‖ *
            ‖covL.addOneForm (smulRightOneForm θ JL) α x‖)) ∂riemannianVolume I M ≤
        ENNReal.ofReal (C / √r) ∧
      ∫ x, |1 - ‖α x‖ ^ 2| ∂riemannianVolume I M ≤ C / √r ∧
      ∫ x, ‖(covL.addOneForm (smulRightOneForm θ JL)).covariantDBar JL j α x‖
        ∂riemannianVolume I M ≤ C / √r := by
  obtain ⟨C, hC, r₁, hr₁, hest⟩ :=
    exists_forall_canonicalComponent_bounds_of_isLargeParameterSolution o hQ hρ h₂ hcov hcomp hcd
      hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hΛ
  obtain ⟨B, r₂, -, hB⟩ := exists_forall_infDist_le_and_lintegral_le o hQ hρ h₂ hcov hcomp hcd
    hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hΛ
  obtain ⟨A, hA, hcut⟩ := exists_forall_cutoff_bounds hψ hψm hψ₁ C
  set S := (riemannianVolume I M).real univ
  have : 0 ≤ S := measureReal_nonneg
  set C' := A * B + 4 * A * C + C + 1
  have : 0 < C' := by positivity
  refine ⟨C' * (C + S), by positivity, max r₁ r₂, le_max_of_le_left hr₁,
    fun r hr θ η χ h α hα hαχ ↦ ?_⟩
  obtain ⟨hr₁', hr₂'⟩ := max_le_iff.1 hr
  have hr1 : 1 ≤ r := hr₁.trans hr₁'
  have hr0 : 0 < r := by linarith
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
  have : IsContinuousRiemannianBundle F' L :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨hs, hN, hD, hint⟩ := hest r hr₁' h hα hαχ
  have hαc : Continuous fun x ↦ ‖α x‖ := hα.continuous.norm_bundle
  have hDc : Continuous fun x ↦
      ‖(covL.addOneForm (smulRightOneForm θ JL)).covariantDBar JL j α x‖ :=
    (contMDiff_covariantDBar _ j hL.contMDiff hα).continuous.norm_bundle_of_continuousFiberNorm
  set X : M → ℝ := fun x ↦ C' * (√r * (max (1 - ‖α x‖ ^ 2) 0 + 1 / r))
  have hXc : Continuous X := by fun_prop
  have hXi : Integrable X (riemannianVolume I M) := hXc.integrable_of_compactSpace
  have hpt (x : M) := cone_integrand_le hr1 B.coe_nonneg hC.le (hs x)
    (hcut _ (sq_nonneg _) ((hs x).trans (by gcongr; exact div_le_self hC.le hr1))).1 (hψI _).2
    hψm.deriv_nonneg
    (hcut _ (sq_nonneg _) ((hs x).trans (by gcongr; exact div_le_self hC.le hr1))).2
    ((hB r hr₂' h).1 x) (hD x) (hN x)
  have hX : ∫ x, X x ∂riemannianVolume I M ≤ C' * (C + S) / √r := by
    rw [integral_const_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (integral_sqrt_mul_add_le (by fun_prop) hr0 hint)
      (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hpt x).1).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hXi (ae_of_all _ fun x ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal hX
  · exact (integral_mono (Continuous.integrable_of_compactSpace (by fun_prop)) hXi
      fun x ↦ (hpt x).2.1).trans hX
  · exact (integral_mono hDc.integrable_of_compactSpace hXi fun x ↦ (hpt x).2.2).trans hX

/-- **The cutoff currents of solutions are within `O(r^(-1/2))` of the positive currents.** Let `ψ`
be a smooth nondecreasing cutoff with values in `[0, 1]` which vanishes near `0`, with `ψ(1) = 1`.
For every `Λ ≥ 0` there are constants `C` and `r₀` such that for `r ≥ r₀` and every solution with
forcing bounded by `Λ`, Taubes's cutoff current `Θ = i F_a + d(ψ(|α|²) τ)` satisfies

`∫ dist(Θ, positive (1,1)-forms) ≤ C / √r`   and   `mass Θ ≤ C`.

The distance is the cone defect `TauCeti.RoughForm.coneDefect`. The constants depend on `ψ`, but not
on `r` or on the solution. -/
theorem exists_forall_lintegral_coneDefect_cutoffCurrent_le_of_isLargeParameterSolution
    (hψ₀ : ψ =ᶠ[𝓝 0] 0) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ C : ℝ≥0, ∃ r₀ ≥ 1, ∀ r, r₀ ≤ r → ∀ {θ : SmoothForm I M ℝ 1} {η : SmoothForm I M ℝ 2}
      {χ : Π y : M, V y}, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) r Λ θ η χ →
      ∀ {α : Π y : M, L y}, CMDiff ∞ (T% α) → (∀ y, ν y (α y) = P y (χ y)) →
      haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
      ∫⁻ x, ENNReal.ofReal (RoughForm.coneDefect j oM
          ((covL.addOneForm (smulRightOneForm θ JL)).cutoffCurrent JL ψ α) x)
        ∂riemannianVolume I M ≤ ENNReal.ofReal (C / √r) ∧
      Current.mass (oM.formCurrent
        ((covL.addOneForm (smulRightOneForm θ JL)).cutoffCurrent JL ψ α)) ≤ C := by
  obtain ⟨C, hC, r₀, hr₀, hint⟩ := exists_forall_integral_le o hQ hρ h₂ hcov hcomp hcd hJs hJp hτo
    hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hψ hψm hψI hψ₁ hΛ
  obtain ⟨C', hC'⟩ := (tames_kahlerTwoForm hjo).exists_lintegral_enorm_le oM
  set A := (-integralTopForm oM ((covL.lineCurvatureForm JL).wedge
    (j.kahlerTwoForm hjo.inner_apply_apply).val)).toNNReal
  refine ⟨C.toNNReal + 6 * (C' * (A + C.toNNReal)), r₀, hr₀, fun r hr θ η χ h α hα hαχ ↦ ?_⟩
  have hr1 : 1 ≤ r := hr₀.trans hr
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) θ hL.contMDiff
  have hLθ := hL.addOneForm_smulRightOneForm θ
  have hsm := (hLθ.isSmoothForm_cutoffCurrent hα hψ hψ₀).of_le (m := 0) (by simp)
  have hD : ∫⁻ x, ENNReal.ofReal (RoughForm.coneDefect j oM
      ((covL.addOneForm (smulRightOneForm θ JL)).cutoffCurrent JL ψ α) x)
        ∂riemannianVolume I M ≤ ENNReal.ofReal (C / √r) := by
    refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_).trans (hint r hr h hα hαχ).1
    obtain ⟨e, h₀, h₂₃, he⟩ := exists_unitary_frame hjo x
    rw [RoughForm.coneDefect_eq_infDist_positiveCone h₀ h₂₃ he]
    exact hLθ.infDist_positiveCone_cutoffCurrent_le hα (hjo.inner_apply_apply x)
      (hψ.differentiable (by simp) _) hψ₀ (hψI _).2 hψm.deriv_nonneg
  refine ⟨hD.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · gcongr
    rw [NNReal.coe_add, Real.coe_toNNReal _ hC.le]
    exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
  · have hpair : oM.formCurrent ((covL.addOneForm (smulRightOneForm θ JL)).cutoffCurrent JL ψ α)
        (TestForm.ofSmoothForm (j.kahlerTwoForm hjo.inner_apply_apply)
          (isClosed_tsupport _).isCompact) = -integralTopForm oM ((covL.lineCurvatureForm JL).wedge
            (j.kahlerTwoForm hjo.inner_apply_apply).val) := by
      rw [Manifold.Orientation.formCurrent_apply oM ((isSmoothForm_def 0 _).1 hsm).continuous,
        TestForm.coe_formEquiv_ofSmoothForm]
      exact hLθ.integralTopForm_cutoffCurrent_wedge_eq_neg hL hα hψ hψ₀ oM
        ((mem_compactlySupportedClosedForms I).2 ⟨by simp,
          (mem_closedForms I _).2 ((SmoothForm.isClosed_def _).1 hω)⟩)
    have h₁ := hC' _ hsm
    rw [hpair] at h₁
    have h₂ : ((2 + 2).choose 2 : ℝ≥0∞) = 6 := by norm_num [Nat.choose]
    refine (oM.mass_formCurrent_le (j := 2) (l := 2) hsm).trans ?_
    rw [h₂]
    push_cast
    refine le_trans ?_ le_add_self
    gcongr
    refine h₁.trans (mul_le_mul_right (add_le_add le_rfl ?_) _)
    exact hD.trans (ENNReal.ofReal_le_ofReal (div_le_self hC.le (Real.one_le_sqrt.2 hr1)))

/-- **The cutoff currents and the curvature currents of solutions have the same weak limits.** Take
solutions with forcing bounded by `Λ` at parameters `r n → ∞`, and a cutoff `ψ` as before. The
normalized currents of `Θ` and of `i F_a`, both divided by `2π`, have the same cluster points `S` as
functionals on the test two-forms. -/
theorem mapClusterPt_formCurrent_cutoffCurrent_iff_of_isLargeParameterSolution
    (hψ₀ : ψ =ᶠ[𝓝 0] 0) {Λ : ℝ} (hΛ : 0 ≤ Λ) {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l atTop) {θ : ι → SmoothForm I M ℝ 1} {η : ι → SmoothForm I M ℝ 2}
    {χ : ι → Π y : M, V y} (h : ∀ n, IsLargeParameterSolution o ρ oM cov c J κ
      (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n))
    {α : ι → Π y : M, L y} (hα : ∀ n, CMDiff ∞ (T% (α n)))
    (hαχ : ∀ n y, ν y (α n y) = P y (χ n y)) {S : TestForm I M 2 → ℝ} :
    haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
    MapClusterPt S l (fun n ↦ ⇑((2 * π)⁻¹ • oM.formCurrent
        ((covL.addOneForm (smulRightOneForm (θ n) JL)).cutoffCurrent JL ψ (α n)))) ↔
      MapClusterPt S l (fun n ↦ ⇑((2 * π)⁻¹ • oM.formCurrent
        (-(covL.addOneForm (smulRightOneForm (θ n) JL)).lineCurvatureForm JL))) := by
  have := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
  have : IsContinuousRiemannianBundle F' L :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨C, -, r₀, -, hint⟩ := exists_forall_integral_le o hQ hρ h₂ hcov hcomp hcd hJs hJp hτo
    hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hψ hψm hψI hψ₁ hΛ
  have hlim : Tendsto (fun n ↦ C / √(r n)) l (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hr).const_div_atTop C
  have hαc (n : ι) : Continuous fun x ↦ |1 - ‖α n x‖ ^ 2| := by
    have : Continuous fun x ↦ ‖α n x‖ := (hα n).continuous.norm_bundle
    fun_prop
  have hDc (n : ι) : Continuous fun x ↦
      ‖(covL.addOneForm (smulRightOneForm (θ n) JL)).covariantDBar JL j (α n) x‖ :=
    (contMDiff_covariantDBar _ j hL.contMDiff (hα n)).continuous.norm_bundle_of_continuousFiberNorm
  have hint' : ∀ᶠ n in l, r₀ ≤ r n := hr.eventually_ge_atTop r₀
  have key := IsHermitianLine.mapClusterPt_formCurrent_cutoffCurrent_iff (j := j) (L := l)
    (fun n ↦ hL.addOneForm_smulRightOneForm (θ n)) hα hψ hψ₀
    (fun t ↦ abs_le.2 ⟨by linarith [(hψI t).1], (hψI t).2⟩) oM hDc (fun _ _ ↦ le_rfl)
    (by
      simp only [fun n ↦ integralTopForm_smul_riemannianVolumeForm oM (hαc n)
        (HasCompactSupport.of_compactSpace _)]
      exact squeeze_zero' (.of_forall fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        (hint'.mono fun n hn ↦ (hint (r n) hn (h n) (hα n) (hαχ n)).2.1) hlim)
    (by
      simp only [fun n ↦ integralTopForm_smul_riemannianVolumeForm oM (hDc n)
        (HasCompactSupport.of_compactSpace _)]
      exact squeeze_zero' (.of_forall fun n ↦ integral_nonneg fun x ↦ norm_nonneg
        ((covL.addOneForm (smulRightOneForm (θ n) JL)).covariantDBar JL j (α n) x))
        (hint'.mono fun n hn ↦ (hint (r n) hn (h n) (hα n) (hαχ n)).2.2) hlim)
    (S := (2 * π) • S)
  have hπ : (2 * π)⁻¹ ≠ 0 := by positivity
  have hS : S = (2 * π)⁻¹ • ((2 * π) • S) := by rw [smul_smul, inv_mul_cancel₀ (by positivity),
    one_smul]
  rw [hS]
  simp only [FunLike.coe_smul]
  rw [mapClusterPt_const_smul_iff hπ, mapClusterPt_const_smul_iff hπ]
  exact key

end Cutoff

/-- **The curvature currents of solutions have closed positive weak limits.** On a closed symplectic
four-manifold with a compatible almost complex structure `j`, take solutions `(χ n, θ n)` with
forcing bounded by `Λ`, at parameters `r n → ∞` along a nontrivial filter. The currents
`ζ ↦ ∫ (i F_a / 2π) ∧ ζ` of the connections `∇^L + θ n ⊗ J_L` on the Hermitian line `L` have a weak
cluster point `T` which is closed and positive for `j`. Its pairing with `ω` is the topological
number `a = -(2π)⁻¹ ∫ f ∧ ω` for the curvature form `f` of the fixed connection `∇^L`, and its mass
is at most `C a`, with `C` depending only on `(M, ω, j)`. -/
theorem exists_forall_mapClusterPt_formCurrent_lineCurvatureForm_isPositive
    [ContMDiffCovariantDerivative covL ∞] :
    ∃ C : ℝ≥0, ∀ {Λ : ℝ}, 0 ≤ Λ → ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {r : ι → ℝ},
      Tendsto r l atTop → ∀ {θ : ι → SmoothForm I M ℝ 1} {η : ι → SmoothForm I M ℝ 2}
      {χ : ι → Π y : M, V y}, (∀ n, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n)) →
      ∀ {α : ι → Π y : M, L y}, (∀ n, CMDiff ∞ (T% (α n))) →
      (∀ n y, ν y (α n y) = P y (χ n y)) →
      haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
      ∃ T : Current I M 2,
        MapClusterPt (⇑T) l (fun n ↦ ⇑((2 * π)⁻¹ • oM.formCurrent
          (-(covL.addOneForm (smulRightOneForm (θ n) JL)).lineCurvatureForm JL))) ∧
        Current.boundaryCLM T = 0 ∧ Current.IsPositive j T ∧
        T (TestForm.ofSmoothForm (j.kahlerTwoForm hjo.inner_apply_apply)
          (isClosed_tsupport _).isCompact) = -((2 * π)⁻¹ * integralTopForm oM
            ((covL.lineCurvatureForm JL).wedge (j.kahlerTwoForm hjo.inner_apply_apply).val)) ∧
        Current.mass T ≤ C * ENNReal.ofReal (-((2 * π)⁻¹ * integralTopForm oM
            ((covL.lineCurvatureForm JL).wedge (j.kahlerTwoForm hjo.inner_apply_apply).val))) := by
  obtain ⟨C, hC⟩ :=
    (tames_kahlerTwoForm hjo).exists_mapClusterPt_formCurrent_cutoffCurrent_isPositive
    (F := F') (V := L) (J := JL) hω oM (exists_unitary_frame hjo)
  refine ⟨C, fun {Λ} hΛ {ι l} _ {r} hr {θ η χ} h {α} hα hαχ ↦ ?_⟩
  have := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
  -- A cutoff.
  set ψ : ℝ → ℝ := fun s ↦ Real.smoothTransition (2 * s - 1)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hψ₀ : ψ =ᶠ[𝓝 0] 0 := (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)).mono fun s hs ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hψm : Monotone ψ := Real.smoothTransition.monotone.comp fun s t hst ↦ by linarith
  have hψI (s : ℝ) : ψ s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hψ₁ : ψ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  obtain ⟨C', -, r₀, -, hint⟩ := exists_forall_integral_le o hQ hρ h₂ hcov hcomp hcd hJs hJp hτo
    hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hψ hψm hψI hψ₁ hΛ
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (C' / √(r n))) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((Real.tendsto_sqrt_atTop.comp hr).const_div_atTop C')
  obtain ⟨T, hT, hT'⟩ := hC (l := l) (fun n ↦ hL.addOneForm_smulRightOneForm (θ n)) hL hα hψ hψ₀ hψm
    (fun s ↦ (hψI s).2) (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) ((hr.eventually_ge_atTop r₀).mono fun n hn ↦
        (hint (r n) hn (h n) (hα n) (hαχ n)).1))
  exact ⟨T, (mapClusterPt_formCurrent_cutoffCurrent_iff_of_isLargeParameterSolution o hQ hρ h₂ hcov
    hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν hψ hψm hψI hψ₁ hψ₀ hΛ hr h
    hα hαχ).1 hT, hT'⟩

/-- **Every weak limit of the curvature currents of solutions is a closed positive current**, with
the pairing with `ω` and the bound on the mass of
`TauCeti.SeibergWitten.exists_forall_mapClusterPt_formCurrent_lineCurvatureForm_isPositive`. -/
theorem exists_forall_isPositive_of_mapClusterPt_formCurrent_lineCurvatureForm
    [ContMDiffCovariantDerivative covL ∞] :
    ∃ C : ℝ≥0, ∀ {Λ : ℝ}, 0 ≤ Λ → ∀ {ι : Type*} {l : Filter ι} {r : ι → ℝ},
      Tendsto r l atTop → ∀ {θ : ι → SmoothForm I M ℝ 1} {η : ι → SmoothForm I M ℝ 2}
      {χ : ι → Π y : M, V y}, (∀ n, IsLargeParameterSolution o ρ oM cov c J κ
        (j.kahlerTwoForm hjo.inner_apply_apply) (r n) Λ (θ n) (η n) (χ n)) →
      ∀ {α : ι → Π y : M, L y}, (∀ n, CMDiff ∞ (T% (α n))) →
      (∀ n y, ν y (α n y) = P y (χ n y)) →
      haveI := fun n ↦ contMDiffCovariantDerivative_addOneForm_smulRightOneForm
        (inferInstance : ContMDiffCovariantDerivative covL ∞) (θ n) hL.contMDiff
      ∀ {T : Current I M 2},
        MapClusterPt (⇑T) l (fun n ↦ ⇑((2 * π)⁻¹ • oM.formCurrent
          (-(covL.addOneForm (smulRightOneForm (θ n) JL)).lineCurvatureForm JL))) →
        Current.boundaryCLM T = 0 ∧ Current.IsPositive j T ∧
        T (TestForm.ofSmoothForm (j.kahlerTwoForm hjo.inner_apply_apply)
          (isClosed_tsupport _).isCompact) = -((2 * π)⁻¹ * integralTopForm oM
            ((covL.lineCurvatureForm JL).wedge (j.kahlerTwoForm hjo.inner_apply_apply).val)) ∧
        Current.mass T ≤ C * ENNReal.ofReal (-((2 * π)⁻¹ * integralTopForm oM
            ((covL.lineCurvatureForm JL).wedge (j.kahlerTwoForm hjo.inner_apply_apply).val))) := by
  obtain ⟨C, hC⟩ := exists_forall_mapClusterPt_formCurrent_lineCurvatureForm_isPositive o hQ hρ h₂
    hcov hcomp hcd hJs hJp hτo hκc hκJ hP hPadj hPP hPJ hjo hω hΩω hPκ hL hν
  refine ⟨C, fun {Λ} hΛ {ι l r} hr {θ η χ} h {α} hα hαχ T hT ↦ ?_⟩
  -- Along an ultrafilter the currents converge to `T`, so `T` is the limit found before.
  obtain ⟨U, hU, hUT⟩ := mapClusterPt_iff_ultrafilter.1 hT
  obtain ⟨T', hT', hprop⟩ := hC hΛ (hr.mono_left hU) h hα hαχ
  obtain ⟨U', hU', hUT'⟩ := mapClusterPt_iff_ultrafilter.1 hT'
  rwa [DFunLike.coe_injective (tendsto_nhds_unique (hUT.mono_left hU') hUT')]

end TauCeti.SeibergWitten
