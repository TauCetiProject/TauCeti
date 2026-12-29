/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.VacuumRigidity

/-!
# Rigidity of the projected Seiberg–Witten equations

This file proves that at large `r` the projected Seiberg–Witten equations have only the vacuum
solution on a Hermitian line `L` of nonpositive area, in terms of the differential inequality for
`|β|²` (`TauCeti.SeibergWitten.norm_eq_zero_and_norm_eq_one_of_norm_covariantDBar_le`).

The inequality is derived from the projected Weitzenböck equation, and the rigidity theorem stated
in terms of the equations themselves, in
`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.Label`. The case of the trivial line is
in `TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.TrivialLine`.

## Main results

* `TauCeti.SeibergWitten.norm_eq_zero_and_norm_eq_one_of_norm_covariantDBar_le`: rigidity on a
  Hermitian line of nonpositive area.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

open Bundle CovariantDerivative Module TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] {β : Π x : M, V x} {r c K₁ : ℝ}

/-- **Rigidity of the vacuum on a Hermitian line, in operator norms.** Let `(M, g, j)` be a compact
Riemannian four-manifold with an orthogonal almost complex structure, compatible with the
orientation `o`, whose Kähler form `ω` is closed, and `(L, J', ∇)` a Hermitian line with real
curvature `F = i F_∇` and `⟨[F], [ω]⟩ ≤ 0`. Let `α` be a smooth section of `L`, `β` a field of
vectors and `Dβ` a function, standing for `|∇β|`, such that

* `|α|² ≤ 1 + K₁ / r`;
* `-Δ|β|² / 2 + |∇β|² + (r / 4) (|α|² + |β|² + 1) |β|² ≤ c |β| (|∇α| + |β|)`;
* `|∂bar α| ≤ |∇β|`;
* `⟨ω, F⟩ / 2 = (r / 8) (1 - |α|² + |β|²)`,

with operator norms on the right of the second line and in the third, and let `r` be large against
`c ≥ dim(M)` and `K₁`. Then `β = 0`, `|α| = 1` and `∇α = 0` everywhere. This is
`TauCeti.SeibergWitten.cov_eq_zero_and_norm_eq_one_of_poincarePairing_kahlerTwoForm_nonpos`, whose
hypotheses are stated in Hilbert–Schmidt norms and with further lower bounds on `r`. -/
theorem norm_eq_zero_and_norm_eq_one_of_norm_covariantDBar_le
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
            (mem_closedForms I _).2 ((SmoothForm.isClosed_def _).1 hω)⟩⟩) ≤ 0) (x : M) :
    ‖β x‖ = 0 ∧ ‖α x‖ = 1 ∧ covL α x = 0 := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  -- `c ≥ dim M = 4`, so the bound on `r` gives `r ≥ 32 c⁴`, above `8` and `16 c`.
  have hc4 : 4 ≤ c := by
    have h : finrank ℝ E = 4 := by simpa using o.card_eq.symm
    rw [h] at hcE
    exact_mod_cast hcE
  have hc3 : 64 ≤ c ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hc4 3]
  have hr4 : 2048 * c ≤ r := by nlinarith [mul_nonneg (sq_nonneg c) hK₁]
  -- The hypotheses bound operator norms, and the rigidity theorem reads Hilbert–Schmidt norms.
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
  obtain ⟨h₁, h₂, -, h₃⟩ := cov_eq_zero_and_norm_eq_one_of_poincarePairing_kahlerTwoForm_nonpos
    o hjo hL (by linarith) (by linarith) hK₁ hrK hα hβ (hDβ.norm.pow 2) hsup hW' hdirac' _ hG₂
    hcurv hpair x
  exact ⟨h₃, h₂, h₁⟩

end TauCeti.SeibergWitten
