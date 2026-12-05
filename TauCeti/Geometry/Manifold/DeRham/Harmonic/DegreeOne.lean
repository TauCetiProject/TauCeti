/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.Riemannian.Poisson.Smooth
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure

/-!
# The Hodge theorem in degree one

Let `M` be a compact oriented manifold without boundary modelled on `ℝⁿ`, with a smooth Riemannian
metric. This file proves the Hodge theorem for one-forms: every de Rham class of degree one has
exactly one harmonic representative
(`TauCeti.harmonicForms.toDeRhamCohomology_bijective_one`). Uniqueness holds in every degree
(`TauCeti.harmonicForms.toDeRhamCohomology_injective`); existence comes from the decomposition

`φ = h + df`, `h` harmonic, `f` a smooth function,

of every closed one-form `φ` (`TauCeti.exists_sub_mextDerivₗ_mem_harmonicForms`). In degree one the
potential `f` is a function, so it is found by solving a scalar equation: the form `φ - df` is
closed, and it is coclosed exactly when `d*df = d*φ`. The operator `d*d` on functions is minus the
Laplace–Beltrami operator (`TauCeti.SmoothForm.hodgeLaplacian_ofFunction_apply_zero`), so this is
the Poisson equation `Δf = -d*φ`, which has a smooth solution when `d*φ` is `L²`-orthogonal to the
harmonic functions (`TauCeti.exists_smoothLaplaceBeltrami_eq_iff`). It is: a harmonic function `v`
is closed, `dv = 0` (`TauCeti.SmoothForm.hodgeLaplacian_eq_zero_iff_mextDeriv_eq_zero`), so
`∫ v d*φ dV = ∫ ⟨dv, φ⟩ dV = 0` since `d*` is the formal adjoint of `d`
(`TauCeti.integral_mul_codifferential_eq_zero_of_smoothLaplaceBeltrami_eq_zero`).

Together with the Hodge theorem in degree zero and in the top degree
(`TauCeti.harmonicForms.toDeRhamCohomology_bijective_zero`,
`TauCeti.harmonicForms.toDeRhamCohomology_bijective_top`), this gives the Hodge theorem in every
degree on manifolds of dimension at most two, such as closed oriented surfaces
(`TauCeti.harmonicForms.toDeRhamCohomology_bijective_of_le_two`). In the degrees `2 ≤ k < m` the
potential of a closed `k`-form is a form of positive degree, and this scalar argument does not
apply.

## Main results

* `TauCeti.integral_mul_codifferential_eq_zero_of_smoothLaplaceBeltrami_eq_zero`: codifferentials
  of one-forms are `L²`-orthogonal to the harmonic functions.
* `TauCeti.exists_sub_mextDerivₗ_mem_harmonicForms`: every closed one-form is a harmonic one-form
  plus the differential of a smooth function.
* `TauCeti.harmonicForms.toDeRhamCohomology_bijective_one`: the Hodge theorem in degree one.
* `TauCeti.harmonicForms.toDeRhamCohomology_bijective_of_le_two`: the Hodge theorem in every degree
  in dimension at most two.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), Chapter 6 (the Hodge theorem).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

section Orthogonality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Two smooth `0`-forms with the same underlying function are equal. -/
private theorem smoothForm_zero_ext {α β : SmoothForm I M ℝ 0}
    (h : ∀ x, α.val x 0 = β.val x 0) : α = β :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [Subsingleton.elim v 0]
    exact h x

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m l : ℕ}

/-- **Codifferentials are orthogonal to harmonic functions**: on a compact oriented manifold
without boundary with a smooth Riemannian metric, `∫ v d*φ dV = 0` for every one-form `φ` and every
smooth function `v` with `Δv = 0`, where `Δ` is the Laplace–Beltrami operator and `dV` the
Riemannian volume. Indeed `v` is closed, and `∫ v d*φ dV = ∫ ⟨dv, φ⟩ dV`. -/
theorem integral_mul_codifferential_eq_zero_of_smoothLaplaceBeltrami_eq_zero
    (o : Manifold.Orientation I M (Fin m)) (hl : 0 + 1 + l = m) (φ : SmoothForm I M ℝ (0 + 1))
    {v : C^∞⟮I, M; ℝ⟯} (hv : smoothLaplaceBeltrami I M v = 0) :
    ∫ x, v x * (SmoothForm.codifferential o hl φ).val x 0 ∂riemannianVolume I M = 0 := by
  have hl₀ : 0 + (l + 1) = m := by omega
  -- A harmonic function is closed.
  have hΔv : SmoothForm.hodgeLaplacian o hl₀ (SmoothForm.ofFunction v) = 0 :=
    smoothForm_zero_ext fun x ↦ by
      rw [SmoothForm.hodgeLaplacian_ofFunction_apply_zero]
      simpa using DFunLike.congr_fun hv x
  have hdv := (SmoothForm.hodgeLaplacian_eq_zero_iff_mextDeriv_eq_zero o hl₀
    (by simp [compactlySupportedForms_eq_top])).1 hΔv
  -- So `0 = ∫ ⟨dv, φ⟩ dV = ∫ v d*φ dV`.
  have hadj := SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential o hl
    (SmoothForm.ofFunction v) φ (.inl (by simp [compactlySupportedForms_eq_top]))
  rw [hdv, SmoothForm.integralTopForm_inner_zero_left] at hadj
  have hpt (x : M) : alternatingFormInner (TangentSpace I x) 0 ((SmoothForm.ofFunction v).val x)
      ((SmoothForm.codifferential o hl φ).val x) =
        v x * (SmoothForm.codifferential o hl φ).val x 0 := by
    rw [alternatingFormInner_zero_apply _ _ 0, congrFun (SmoothForm.ofFunction_apply_zero v) x]
  simp_rw [hpt] at hadj
  rw [← integralTopForm_smul_riemannianVolumeForm o
    (f := fun x ↦ v x * (SmoothForm.codifferential o hl φ).val x 0)
    (v.contMDiff.continuous.mul (SmoothForm.contMDiff_apply_zero _).continuous)
    (isClosed_tsupport _).isCompact, ← hadj]

end Orthogonality

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)] {m l : ℕ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

attribute [local instance] Manifold.SobolevH1.instIsContinuousRiemannianBundleOfContMDiffInfty

/-- **Harmonic representatives of closed one-forms.** On a compact oriented manifold without
boundary, modelled on `ℝⁿ`, with a smooth Riemannian metric, every closed one-form `φ` differs
from a harmonic one-form by the differential of a smooth function: `φ - df` is harmonic for some
smooth `f`. -/
theorem exists_sub_mextDerivₗ_mem_harmonicForms (o : Manifold.Orientation I₀ M (Fin m))
    (hl : 1 + l = m) {φ : SmoothForm I₀ M ℝ 1} (hφ : φ ∈ closedForms I₀ M 1) :
    ∃ f : SmoothForm I₀ M ℝ 0, φ - mextDerivₗ I₀ 0 f ∈ harmonicForms o hl := by
  borelize M
  have hl' : 0 + 1 + l = m := by omega
  have hl₀ : 0 + (l + 1) = m := by omega
  -- The codifferential `d*φ`, as a smooth function `g`.
  set g : C^∞⟮I₀, M; ℝ⟯ :=
    ⟨fun x ↦ (SmoothForm.codifferential o hl' φ).val x 0,
      (SmoothForm.codifferential o hl' φ).contMDiff_apply_zero⟩
  -- Solve the Poisson equation `Δu = -g`: `g` is orthogonal to the harmonic functions.
  obtain ⟨u, hu⟩ := (exists_smoothLaplaceBeltrami_eq_iff (-g)).2 fun v hv ↦ by
    simp only [ContMDiffMap.coe_neg, Pi.neg_apply, mul_neg, integral_neg, neg_eq_zero]
    exact integral_mul_codifferential_eq_zero_of_smoothLaplaceBeltrami_eq_zero o hl' φ hv
  refine ⟨SmoothForm.ofFunction u, ?_⟩
  -- `d*du = -Δu = g = d*φ`.
  have hdu : SmoothForm.codifferential o hl' (mextDerivₗ I₀ 0 (SmoothForm.ofFunction u)) =
      SmoothForm.codifferential o hl' φ := by
    rw [← SmoothForm.hodgeLaplacian_zero_add_one o hl₀ hl']
    refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ ?_
    rw [Subsingleton.elim w 0, SmoothForm.hodgeLaplacian_ofFunction_apply_zero,
      ← smoothLaplaceBeltrami_apply, hu, ContMDiffMap.coe_neg, Pi.neg_apply, neg_neg]
    -- `g x` is the value of `d*φ` at `x` by the definition of `g`.
    rfl
  -- `φ - du` is closed, since `φ` is, and coclosed by the choice of `u`.
  refine (mem_harmonicForms_add_one_iff o hl' _).2 ⟨?_, ?_⟩
  · rw [map_sub, (mem_closedForms_iff_mextDerivₗ_eq_zero I₀ φ).1 hφ, ← LinearMap.comp_apply,
      mextDerivₗ_comp_mextDerivₗ, LinearMap.zero_apply, sub_zero]
  · rw [map_sub, hdu, sub_self]

/-- **The Hodge theorem in degree one**: on a compact oriented manifold without boundary, modelled
on `ℝⁿ`, with a smooth Riemannian metric, every de Rham class of degree one has exactly one
harmonic representative. -/
theorem harmonicForms.toDeRhamCohomology_bijective_one (o : Manifold.Orientation I₀ M (Fin m))
    (hl : 1 + l = m) : Function.Bijective (harmonicForms.toDeRhamCohomology o hl) := by
  refine ⟨harmonicForms.toDeRhamCohomology_injective o hl, fun c ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I₀ 1 c
  obtain ⟨f, hf⟩ := exists_sub_mextDerivₗ_mem_harmonicForms o hl φ.property
  refine ⟨⟨_, hf⟩, ?_⟩
  rw [harmonicForms.toDeRhamCohomology_apply, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff, exactForms_succ]
  exact ⟨-f, by simp⟩

/-- **The Hodge theorem in dimension at most two**: on a compact oriented manifold of dimension
`m ≤ 2` without boundary, modelled on `ℝⁿ`, with a smooth Riemannian metric, such as a closed
oriented surface, every de Rham class of every degree has exactly one harmonic representative. -/
theorem harmonicForms.toDeRhamCohomology_bijective_of_le_two
    (o : Manifold.Orientation I₀ M (Fin m)) (hm : m ≤ 2) {k : ℕ} (hkl : k + l = m) :
    Function.Bijective (harmonicForms.toDeRhamCohomology o hkl) := by
  rcases k with _ | _ | k
  · exact harmonicForms.toDeRhamCohomology_bijective_zero o hkl
  · exact harmonicForms.toDeRhamCohomology_bijective_one o hkl
  · obtain ⟨rfl, rfl⟩ : l = 0 ∧ m = k + 1 + 1 := by omega
    exact harmonicForms.toDeRhamCohomology_bijective_top o hkl

end TauCeti
