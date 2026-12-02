/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.FormMetric.FiberMap
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral

/-!
# The Witten Laplacian away from the critical points

Let `f` be a smooth function on an oriented Riemannian manifold `M` and
`Δ_t = Δ + t K_f + t² |df|²` its Witten Laplacian (`TauCeti.wittenLaplacian`,
`TauCeti.wittenLaplacian_apply`). Where `|df|²` is bounded below by `c`, the
potential `t² |df|²` dominates as `t → ∞`: for every compact set `K` there is a constant `C ≥ 0`,
independent of `t`, such that

`(t² c - |t| C) ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol`

for every smooth form `α` supported in `K`, whenever `c ≤ |grad f|²` on `K`
(`TauCeti.exists_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`). Away from the
critical points of `f` one can take `c > 0`, and then the quadratic form of `Δ_t` on forms
supported in `K` grows like `t²`. This is the estimate on the pieces of an IMS localization
(`TauCeti.sum_integralTopForm_inner_wittenLaplacian_funSMulₗ_le`) supported away from the critical
points, in Witten's proof of the Morse inequalities: the low-lying eigenforms of `Δ_t`
concentrate near the critical points as `t → ∞`.

The proof bounds the three terms of `⟨Δ_t α, α⟩ = ⟨Δα, α⟩ + t ⟨K_f α, α⟩ + t² |df|² |α|²` pointwise
and integrates. The Hodge Laplacian contributes `∫_M ⟨Δα, α⟩ vol ≥ 0`. The Hessian term `K_f` is
linear over smooth functions, so its quadratic form is bounded on `K`,
`|⟨K_f(x) a, a⟩| ≤ C |a|²` (`TauCeti.SmoothForm.exists_abs_alternatingFormInner_fiberMap_le`), which
gives the term `-|t| C |α|²`. The potential contributes at least `t² c |α|²` on `K`, and `α`
vanishes off `K`.

## Main results

* `TauCeti.exists_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`: the lower bound
  `(t² c - |t| C) ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol` for forms supported in a compact set on
  which `|grad f|² ≥ c`.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692,
  Section 2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV : étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (Witten's proof of the Morse inequalities).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M] {m k l : ℕ}

/-- The pointwise form of
`TauCeti.exists_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian`: if
`c ≤ |grad f|²` at `x` and the Hessian term satisfies `|⟨K_f(x) a, a⟩| ≤ C |a|²` at `x`, then
`(t² c - |t| C) |α|² + ⟨Δα, α⟩ ≤ ⟨Δ_t α, α⟩` at `x`. -/
private theorem mul_add_le_alternatingFormInner_wittenLaplacian
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m)
    (α : SmoothForm I M ℝ k) {x : M} {c C : ℝ} (hc : c ≤ ‖Manifold.mgradient I f x‖ ^ 2)
    (hC : |alternatingFormInner (TangentSpace I x) k (SmoothForm.fiberMap x
      (wittenHessianTerm o f hkl) (wittenHessianTerm_funSMulₗ o f hkl) (α.val x)) (α.val x)| ≤
        C * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) :
    (t ^ 2 * c - |t| * C) * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) +
        alternatingFormInner (TangentSpace I x) k ((SmoothForm.hodgeLaplacian o hkl α).val x)
          (α.val x) ≤
      alternatingFormInner (TangentSpace I x) k ((wittenLaplacian o f t hkl α).val x)
        (α.val x) := by
  have hq := alternatingFormInner_self_nonneg (α.val x) (V := TangentSpace I x) (k := k)
  rw [wittenLaplacian_apply, SmoothForm.apply_eq_fiberMap (wittenHessianTerm_funSMulₗ o f hkl)]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  -- The Hessian term contributes at least `-|t| C |α|²`.
  have h₁ : -(|t| * (C * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x))) ≤
      t * alternatingFormInner (TangentSpace I x) k
        (SmoothForm.fiberMap x (wittenHessianTerm o f hkl) (wittenHessianTerm_funSMulₗ o f hkl)
          (α.val x)) (α.val x) := by
    rw [neg_le]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hC (abs_nonneg t)
  -- The potential contributes at least `t² c |α|²`.
  have h₂ : t ^ 2 * c * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) ≤
      t ^ 2 * ‖Manifold.mgradient I f x‖ ^ 2 *
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (sq_nonneg t)) hq
  linarith

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- The integrated form of `mul_add_le_alternatingFormInner_wittenLaplacian`: for a compactly
supported smooth form `α`, the pointwise bound `a |α|² + ⟨Δα, α⟩ ≤ ⟨Δ_t α, α⟩` gives
`a ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol`, since `∫_M ⟨Δα, α⟩ vol ≥ 0`. -/
private theorem mul_integralTopForm_le_of_forall [NeZero m] (o : Manifold.Orientation I M (Fin m))
    (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (hkl : k + l = m) {α : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) {a : ℝ}
    (hpt : ∀ x, a * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) +
      alternatingFormInner (TangentSpace I x) k ((SmoothForm.hodgeLaplacian o hkl α).val x)
        (α.val x) ≤
      alternatingFormInner (TangentSpace I x) k ((wittenLaplacian o f t hkl α).val x) (α.val x)) :
    a * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) • riemannianVolumeForm o x) ≤
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  -- The top forms `⟨β, α⟩ vol` are integrable, being supported in that of `α`.
  have hint (β : SmoothForm I M ℝ k) : IntegrableTopForm fun x ↦
      alternatingFormInner (TangentSpace I x) k (β.val x) (α.val x) •
        riemannianVolumeForm o x := by
    refine (isSmoothForm_smul_riemannianVolumeForm o
      (β.isSmoothForm.contMDiff_alternatingFormInner α.isSmoothForm).continuous).integrableTopForm
      ?_ b
    have hc := RoughForm.isCompact_tsupport_inner_smul_riemannianVolumeForm o α.val β.val
      ((mem_compactlySupportedForms I).1 hα)
    simpa only [alternatingFormInner_comm] using hc
  have hq : IntegrableTopForm (fun x ↦ (a * alternatingFormInner (TangentSpace I x) k (α.val x)
      (α.val x)) • riemannianVolumeForm o x) := by
    convert (hint α).smul a using 1
    funext x
    simp only [Pi.smul_apply, mul_smul]
  -- Integrate `⟨Δ_t α, α⟩ - a |α|² - ⟨Δα, α⟩ ≥ 0`, and drop `∫ ⟨Δα, α⟩ vol ≥ 0`.
  have hR := integralTopForm_smul_riemannianVolumeForm_nonneg o (f := fun x ↦
    alternatingFormInner (TangentSpace I x) k ((wittenLaplacian o f t hkl α).val x) (α.val x) -
      a * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) -
      alternatingFormInner (TangentSpace I x) k ((SmoothForm.hodgeLaplacian o hkl α).val x)
        (α.val x)) fun x ↦ by linarith [hpt x]
  rw [show (fun x ↦ (alternatingFormInner (TangentSpace I x) k
      ((wittenLaplacian o f t hkl α).val x) (α.val x) -
      a * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) -
      alternatingFormInner (TangentSpace I x) k ((SmoothForm.hodgeLaplacian o hkl α).val x)
        (α.val x)) • riemannianVolumeForm o x) = (fun x ↦ alternatingFormInner (TangentSpace I x) k
      ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) -
      (fun x ↦ (a * alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x)) •
        riemannianVolumeForm o x) -
      (fun x ↦ alternatingFormInner (TangentSpace I x) k
        ((SmoothForm.hodgeLaplacian o hkl α).val x) (α.val x) • riemannianVolumeForm o x) from
      funext fun x ↦ by
        -- `sub_smul` is applied through `exact`, since `rw` does not see the scalar action on the
        -- fibre `TangentSpace I x [⋀^Fin m]→L[ℝ] Trivial M ℝ x` as a module action.
        have e (A B D : ℝ) (v : TangentSpace I x [⋀^Fin m]→L[ℝ] Trivial M ℝ x) :
            (A - B - D) • v = A • v - B • v - D • v :=
          (sub_smul _ _ _).trans (congrArg (· - D • v) (sub_smul _ _ _))
        exact e _ _ _ _,
    integralTopForm_sub_of_integrable o (by rw [sub_eq_add_neg]; exact (hint _).add hq.neg)
      (hint _), integralTopForm_sub_of_integrable o (hint _) hq] at hR
  have h0 := integralTopForm_inner_wittenLaplacian_self_nonneg o f 0 hkl hα
  rw [wittenLaplacian_zero] at h0
  rw [← integralTopForm_mul_smul_riemannianVolumeForm]
  linarith

/-- **The Witten Laplacian away from the critical points**: on an oriented boundaryless Riemannian
manifold of positive dimension, let `K` be compact with `c ≤ |grad f|²` on `K`. There is `C ≥ 0`
such that for every `t` and every smooth form `α` supported in `K`,

`(t² c - |t| C) ∫_M |α|² vol ≤ ∫_M ⟨Δ_t α, α⟩ vol`.

For `c > 0`, the quadratic form of `Δ_t` on forms supported in `K` is at least of order `t²`. -/
theorem exists_mul_integralTopForm_le_integralTopForm_inner_wittenLaplacian [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (hkl : k + l = m)
    {K : Set M} (hK : IsCompact K) {c : ℝ}
    (hc : ∀ x ∈ K, c ≤ ‖Manifold.mgradient I f x‖ ^ 2) :
    ∃ C, 0 ≤ C ∧ ∀ (t : ℝ) (α : SmoothForm I M ℝ k),
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) α.val ⊆ K →
      (t ^ 2 * c - |t| * C) * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
            riemannianVolumeForm o x) ≤
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
          ((wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨C, hC, hK'⟩ := SmoothForm.exists_abs_alternatingFormInner_fiberMap_le
    (wittenHessianTerm_funSMulₗ o f hkl) hK
  refine ⟨C, hC, fun t α hsupp ↦ mul_integralTopForm_le_of_forall o f t hkl
    ((mem_compactlySupportedForms I).2 (hK.of_isClosed_subset (isClosed_tsupport _) hsupp))
    fun x ↦ ?_⟩
  -- On `K` this is the pointwise bound; off `K` both sides vanish.
  by_cases hx : x ∈ K
  · exact mul_add_le_alternatingFormInner_wittenLaplacian o f t hkl α (hc x hx)
      (hK' x hx (α.val x))
  · have h0 : α.val x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
    simp [h0]

end TauCeti
