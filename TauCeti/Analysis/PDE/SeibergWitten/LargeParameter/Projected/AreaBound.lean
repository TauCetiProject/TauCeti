/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.AreaBound
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# The energy of a solution of the projected Seiberg–Witten equations

This file bounds the energy of a solution of the projected Seiberg–Witten equations on a Hermitian
line `L`, at large `r`, by the area of `L`, in terms of the differential inequality for `|β|²`
(`TauCeti.SeibergWitten.integral_innerCovariantDerivative_add_le_of_norm_covariantDBar_le`). It is
`TauCeti.SeibergWitten.`
`integral_innerCovariantDerivative_add_le_of_poincarePairing_kahlerTwoForm_le` with hypotheses in
operator norms.

The inequality is derived from the projected Weitzenböck equation, and the bound stated in terms of
the equations themselves, in `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.Label`.

## Main results

* `TauCeti.SeibergWitten.integral_innerCovariantDerivative_add_le_of_norm_covariantDBar_le`: the
  energy bounds on a Hermitian line of area at most `A`.
* `TauCeti.SeibergWitten.eq_zero_and_norm_eq_one_of_integral_innerCovariantDerivative_add_nonpos`: a
  pair `(α, β)` whose energies are at most zero is the vacuum.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

open Bundle CovariantDerivative MeasureTheory Module TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] {β : Π x : M, V x} {r c K₁ 𝒜 : ℝ}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **The energy of a solution on a Hermitian line, in operator norms.** Let `(M, g, j)` be a
compact Riemannian four-manifold with an orthogonal almost complex structure, compatible with the
orientation `o`, whose Kähler form `ω` is closed, and `(L, J', ∇)` a Hermitian line with real
curvature `F = i F_∇` and `⟨[F], [ω]⟩ ≤ A`. Let `α` be a smooth section of `L`, `β` a field of
vectors and `Dβ` a function, standing for `|∇β|`, such that

* `|α|² ≤ 1 + K₁ / r`;
* `-Δ|β|² / 2 + |∇β|² + (r / 4) (|α|² + |β|² + 1) |β|² ≤ c |β| (|∇α| + |β|)`;
* `|∂bar α| ≤ |∇β|`;
* `⟨ω, F⟩ / 2 = (r / 8) (1 - |α|² + |β|²)`,

with operator norms on the right of the second line and in the third, and let `r` be large against
`c ≥ dim(M)` and `K₁`. Then

* `∫ |∇α|² + (r / 2) ∫ (1 - |α|²)² ≤ 2 A`;
* `∫ |∇β|² + (r / 8) ∫ |β|² ≤ (8 c² / r) A`;
* `r ∫ |1 - |α|² - |β|²| ≤ 4 A + 2 K₁ Vol(M)`,

with the Hilbert–Schmidt norm of `∇α` in the first line. -/
theorem integral_innerCovariantDerivative_add_le_of_norm_covariantDBar_le
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {L : M → Type*} [TopologicalSpace (TotalSpace G L)]
    [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
    [FiberBundle G L] [VectorBundle ℝ G L] [ContMDiffVectorBundle ∞ G L I]
    [IsContMDiffRiemannianBundle I ∞ G L]
    {covL : _root_.CovariantDerivative I G L} [ContMDiffCovariantDerivative covL ∞]
    {J' : Π x : M, L x →L[ℝ] L x} (hL : covL.IsHermitianLine J') {G₂ : SmoothForm I M ℝ 2}
    (hG₂ : G₂.val = -covL.lineCurvatureForm J')
    (o : Manifold.Orientation I M (Fin (2 + 2))) {j : SmoothAlmostComplexStructure I M}
    (hjo : j.IsCompatibleOrientation o)
    (hω : (j.kahlerTwoForm hjo.inner_apply_apply).IsClosed)
    (hcE : finrank ℝ E ≤ c) (hK₁ : 0 ≤ K₁)
    (hrK : 2 * c ^ 2 * (16 * c ^ 2 + K₁) ≤ r) {α : Π x : M, L x} (hα : CMDiff ∞ (T% α))
    (hβ : ContMDiff I 𝓘(ℝ) 2 fun x ↦ ‖β x‖ ^ 2) {Dβ : M → ℝ} (hDβ : Continuous Dβ)
    (hsup : ∀ x, ‖α x‖ ^ 2 ≤ 1 + K₁ / r)
    (hW : ∀ x, -laplaceBeltrami I (fun y ↦ ‖β y‖ ^ 2) x / 2 + Dβ x ^ 2 +
      r / 4 * (‖α x‖ ^ 2 + ‖β x‖ ^ 2 + 1) * ‖β x‖ ^ 2 ≤
        c * ‖β x‖ * (‖covL α x‖ + ‖β x‖))
    (hdirac : ∀ x, ‖covL.covariantDBar J' j α x‖ ≤ Dβ x)
    (hcurv : ∀ x, alternatingFormInner (TangentSpace I x) 2
        ((j.kahlerTwoForm hjo.inner_apply_apply).val x) (G₂.val x) / 2 =
      r / 8 * (1 - ‖α x‖ ^ 2 + ‖β x‖ ^ 2))
    (hpair : poincarePairing I M o (deRhamCohomology.mk I 2 ⟨G₂, (mem_closedForms I G₂).2 (by
        rw [hG₂, mextDeriv_neg, hL.mextDeriv_lineCurvatureForm, neg_zero])⟩)
      (compactlySupportedDeRhamCohomology.mk I 2 ⟨j.kahlerTwoForm hjo.inner_apply_apply,
        (mem_compactlySupportedClosedForms I).2
          ⟨(mem_compactlySupportedForms I).2 (HasCompactSupport.of_compactSpace _),
            (mem_closedForms I _).2 ((SmoothForm.isClosed_def _).1 hω)⟩⟩) ≤ 𝒜) :
    ∫ x, covL.innerCovariantDerivative α α x ∂riemannianVolume I M +
        r / 2 * ∫ x, (1 - ‖α x‖ ^ 2) ^ 2 ∂riemannianVolume I M ≤ 2 * 𝒜 ∧
      ∫ x, Dβ x ^ 2 ∂riemannianVolume I M +
        r / 8 * ∫ x, ‖β x‖ ^ 2 ∂riemannianVolume I M ≤ 8 * c ^ 2 / r * 𝒜 ∧
      r * ∫ x, |1 - ‖α x‖ ^ 2 - ‖β x‖ ^ 2| ∂riemannianVolume I M ≤
        4 * 𝒜 + 2 * K₁ * riemannianTotalVolume I M := by
  -- `c ≥ dim M = 4`, so the bound on `r` gives `r ≥ 32 c⁴`, above `8` and `16 c`.
  have hc4 : 4 ≤ c := by
    have h : finrank ℝ E = 4 := by simpa using o.card_eq.symm
    rw [h] at hcE
    exact_mod_cast hcE
  have hc3 : 64 ≤ c ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hc4 3]
  have hr4 : 2048 * c ≤ r := by nlinarith [mul_nonneg (sq_nonneg c) hK₁]
  -- The hypotheses bound operator norms, and the energy bound reads Hilbert–Schmidt norms.
  have hW' (y : M) : -laplaceBeltrami I (fun y ↦ ‖β y‖ ^ 2) y / 2 + ‖Dβ y‖ ^ 2 +
      r / 4 * (‖α y‖ ^ 2 + ‖β y‖ ^ 2 + 1) * ‖β y‖ ^ 2 ≤
        c * ‖β y‖ * (√(covL.innerCovariantDerivative α α y) + ‖β y‖) := by
    rw [Real.norm_eq_abs, sq_abs]
    refine (hW y).trans ?_
    gcongr
    exact norm_le_sqrt_innerCovariantDerivative _ _ _
  have hdirac' (y : M) : √((covL.covariantDBar J' j α y).hilbertSchmidtInner
      (covL.covariantDBar J' j α y)) ≤ c * (‖Dβ y‖ + ‖β y‖) := by
    rw [ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm,
      Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)]
    refine (ContinuousLinearMap.hilbertSchmidtNorm_le_sqrt_finrank_mul_norm
      (E := TangentSpace I y) _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by linarith))
    · exact (Real.sqrt_le_self_iff.2 (by exact_mod_cast Nat.eq_zero_or_pos _)).trans hcE
    · exact (hdirac y).trans ((le_abs_self _).trans (le_add_of_nonneg_right (norm_nonneg _)))
  simpa only [Real.norm_eq_abs, sq_abs] using
    integral_innerCovariantDerivative_add_le_of_poincarePairing_kahlerTwoForm_le
      o hjo hL (by linarith) (by linarith) hK₁ hrK hα hβ (hDβ.norm.pow 2) hsup hW' hdirac' _ hG₂
      hcurv hpair

omit [I.Boundaryless] [T2Space M] in
/-- **Zero energy is the vacuum on a line.** Let `α` and `β` be smooth sections of Riemannian
bundles `L` and `V` over a compact Riemannian manifold, with connections `∇^L` and `∇`, and `0 < r`.
If the energies `∫ |∇^L α|² + (r / 2) ∫ (1 - |α|²)²` and `∫ |∇β|² + (r / 8) ∫ |β|²` are at most
zero, then `β = 0`, `|α| = 1` and `∇^L α = 0` everywhere. -/
theorem eq_zero_and_norm_eq_one_of_integral_innerCovariantDerivative_add_nonpos
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : M → Type*} [TopologicalSpace (TotalSpace G L)]
    [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℝ (L x)]
    [FiberBundle G L] [VectorBundle ℝ G L]
    [IsContMDiffRiemannianBundle I ∞ G L]
    {covL : _root_.CovariantDerivative I G L} [ContMDiffCovariantDerivative covL ∞]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace (TotalSpace F V)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [IsContMDiffRiemannianBundle I ∞ F V]
    {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
    (hr : 0 < r) {α : Π x : M, L x} (hα : CMDiff ∞ (T% α)) (hβ : CMDiff ∞ (T% β))
    (h₁ : ∫ x, covL.innerCovariantDerivative α α x ∂riemannianVolume I M +
      r / 2 * ∫ x, (1 - ‖α x‖ ^ 2) ^ 2 ∂riemannianVolume I M ≤ 0)
    (h₂ : ∫ x, cov.innerCovariantDerivative β β x ∂riemannianVolume I M +
      r / 8 * ∫ x, ‖β x‖ ^ 2 ∂riemannianVolume I M ≤ 0) (x : M) :
    β x = 0 ∧ ‖α x‖ = 1 ∧ covL α x = 0 := by
  obtain ⟨e₁, -, e₃, e₄⟩ := norm_eq_zero_and_norm_eq_one_of_integral_norm_sq_add_nonpos
    (α := α) (β := β) (Dα := fun x ↦ √(covL.innerCovariantDerivative α α x))
    (Dβ := fun x ↦ √(cov.innerCovariantDerivative β β x)) (μ := riemannianVolume I M) hr
    (by simpa only [real_inner_self_eq_norm_sq] using (ContMDiff.inner_bundle hα hα).continuous)
    (by simpa only [real_inner_self_eq_norm_sq] using (ContMDiff.inner_bundle hβ hβ).continuous)
    (by simpa only [norm_sqrt_innerCovariantDerivative_self_sq] using
      (contMDiff_innerCovariantDerivative covL hα hα).continuous)
    (by simpa only [norm_sqrt_innerCovariantDerivative_self_sq] using
      (contMDiff_innerCovariantDerivative cov hβ hβ).continuous)
    (by simpa only [norm_sqrt_innerCovariantDerivative_self_sq] using h₁)
    (by simpa only [norm_sqrt_innerCovariantDerivative_self_sq] using h₂) x
  rw [norm_eq_zero, Real.sqrt_eq_zero (covL.innerCovariantDerivative_self_nonneg α x)] at e₁
  exact ⟨norm_eq_zero.1 e₃, e₄, (covL.innerCovariantDerivative_self_eq_zero_iff α x).1 e₁⟩

end TauCeti.SeibergWitten
