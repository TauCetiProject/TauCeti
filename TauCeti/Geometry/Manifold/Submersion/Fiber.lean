/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Submodule
public import TauCeti.Geometry.Manifold.Submersion.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Comp

/-!
# Local parametrizations of submersion fibers

The projection charts of `IsSubmersionAtOfComplement` give
`IsSubmersionAtOfComplement.exists_local_fiber_parametrization`, with the kernel of the
manifold derivative as the parameter space.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace Manifold.IsSubmersionAtOfComplement

variable {𝕜 E G F H H₂ M N : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H] [TopologicalSpace H₂]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 G H₂}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H₂ N]
  {f : M → N} {x : M}

local notation "kerD" => LinearMap.ker (R := 𝕜) (R₂ := 𝕜) (M := E) (M₂ := G)
  (ContinuousLinearMap.toLinearMap (mfderiv I J f x))

/-- The differential of a submersion chart identifies the kernel of `mfderiv` with the
complement coordinate, by taking the second component. -/
private theorem exists_continuousLinearEquiv_ker (h : IsSubmersionAtOfComplement F I J n f x)
    (hn : n ≠ 0) {A : E ≃L[𝕜] E}
    (hA : A.toContinuousLinearMap = mfderiv I 𝓘(𝕜, E) (h.domChart.extend I) x) :
    ∃ L : kerD ≃L[𝕜] F, ∀ v : kerD, h.equiv (A v) = (0, L v) := by
  let B := A.trans h.equiv
  have hker (v : E) : v ∈ kerD ↔ (B v).1 = 0 := by
    have hv : A v = mfderiv I 𝓘(𝕜, E) (h.domChart.extend I) x v := congrArg (· v) hA
    have hzero : (mfderiv I J f x) v = 0 ↔ (h.equiv (A v)).1 = 0 :=
      hv.symm ▸ h.mfderiv_eq_zero_iff hn h.mem_domChart_source v
    exact (LinearMap.mem_ker).trans hzero
  let p := (ContinuousLinearMap.snd 𝕜 G F).comp
    (B.toContinuousLinearMap.comp (Submodule.subtypeL kerD))
  let i := (B.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr 𝕜 G F)).codRestrict
    kerD (fun w ↦ (hker _).2 (by simp))
  have hpi : p.comp i = ContinuousLinearMap.id 𝕜 F := by
    ext w
    simp [p, i]
  have hip : i.comp p = ContinuousLinearMap.id 𝕜 kerD := by
    ext v
    have hv : (0, (B (v : E)).2) = B v := Prod.ext ((hker _).1 v.property).symm rfl
    exact (congrArg B.symm hv).trans (B.symm_apply_apply v)
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap p i hpi hip, fun v ↦ ?_⟩
  exact Prod.ext ((hker _).1 v.property) rfl

/-- For a `C^n` submersion with `n ≠ 0` and boundaryless source, an open part of the fiber
through `x` is parametrized by an open neighborhood of zero in the kernel of the derivative.
The inverse extends to a `C^n` map on the ambient neighborhood, and the derivative of the
parametrization at zero is the kernel inclusion. -/
theorem exists_local_fiber_parametrization [I.Boundaryless]
    (h : IsSubmersionAtOfComplement F I J n f x) (hn : n ≠ 0) :
    ∃ (S : Set kerD) (V : Set M) (ψ : kerD → M) (ρ : M → kerD),
      IsOpen S ∧ 0 ∈ S ∧ IsOpen V ∧ x ∈ V ∧ ψ 0 = x ∧
      ContMDiffOn 𝓘(𝕜, kerD) I n ψ S ∧ ContMDiffOn I 𝓘(𝕜, kerD) n ρ V ∧
      LeftInvOn ρ ψ S ∧ ψ '' S = V ∩ f ⁻¹' {f x} ∧
      HasMFDerivAt 𝓘(𝕜, kerD) I ψ 0 (Submodule.subtypeL kerD) := by
  let e := h.domChart.extend I
  have hx : x ∈ e.source := by simpa [e] using h.mem_domChart_source
  have he1 : h.domChart ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)
      h.domChart_mem_maximalAtlas
  -- View the derivative between tangent spaces as a map between model spaces.
  let D : E →L[𝕜] E := mfderiv I 𝓘(𝕜, E) e x
  obtain ⟨A, hA⟩ : D.IsInvertible := isInvertible_mfderiv_extend he1 h.mem_domChart_source
  obtain ⟨L, hL⟩ := h.exists_continuousLinearEquiv_ker hn hA
  -- Translate the image of the kernel so that zero maps to the chart of `x`.
  let a := A.toContinuousLinearMap.comp (Submodule.subtypeL kerD)
  let g : kerD → E := fun v ↦ e x + a v
  let ρ : M → kerD := fun y ↦ L.symm ((h.equiv (e y)).2 - (h.equiv (e x)).2)
  have hg (v : kerD) : h.equiv (g v) = ((h.equiv (e x)).1, (h.equiv (e x)).2 + L v) := by
    simp only [g, a, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearEquiv.coe_coe, map_add, hL]
    exact Prod.ext (add_zero _) rfl
  have hgd : ContMDiff 𝓘(𝕜, kerD) 𝓘(𝕜, E) n g := (contDiff_const.add a.contDiff).contMDiff
  have hed : ContMDiffOn 𝓘(𝕜, E) I n e.symm e.target := by
    simpa only [e, OpenPartialHomeomorph.extend_target'] using
      contMDiffOn_extend_symm h.domChart_mem_maximalAtlas
  refine ⟨g ⁻¹' e.target, h.domChart.source, e.symm ∘ g, ρ,
    h.domChart.isOpen_extend_target.preimage hgd.continuous,
    by simpa [g, mem_preimage] using e.map_source hx,
    h.domChart.open_source, h.mem_domChart_source, ?_,
    hed.comp hgd.contMDiffOn (fun _ hv ↦ hv), ?_, ?_, ?_, ?_⟩
  · simpa [g] using e.left_inv hx
  · -- The ambient inverse is smooth by projection onto the second coordinate.
    let b := (ContinuousLinearMap.snd 𝕜 G F).comp h.equiv.toContinuousLinearMap
    exact (L.symm.contDiff.comp (b.contDiff.sub contDiff_const)).contMDiff.comp_contMDiffOn
      (h.domChart.contMDiffOn_extend h.domChart_mem_maximalAtlas)
  · -- On the parametrized slice this projection recovers the kernel parameter.
    intro v hv
    simp only [ρ, Function.comp_apply, e.right_inv hv, hg, add_sub_cancel_left,
      L.symm_apply_apply]
  -- The two coordinates characterize precisely the points in the local fiber.
  · ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hy : e.symm (g v) ∈ h.domChart.source := by simpa [e] using e.map_target hv
      have heq : (h.equiv (e (e.symm (g v)))).1 = (h.equiv (e x)).1 := by
        simp only [e.right_inv hv, hg]
      exact ⟨hy, (h.apply_eq_iff_equiv_fst_eq hy h.mem_domChart_source).2 heq⟩
    · rintro ⟨hy, hyf⟩
      have hyExt : y ∈ e.source := by simpa [e] using hy
      have hgy : g (ρ y) = e y := h.equiv.injective (by
        rw [hg, ← (h.apply_eq_iff_equiv_fst_eq hy h.mem_domChart_source).1 hyf]
        exact Prod.ext rfl (by simp [ρ, add_sub_cancel]))
      refine ⟨ρ y, ?_, by rw [Function.comp_apply, hgy, e.left_inv hyExt]⟩
      simpa only [mem_preimage, hgy] using e.map_source hyExt
  · -- The inverse chart cancels the chart derivative used to define `g`.
    have hgD : g = fun v ↦ e x + D (Submodule.subtypeL kerD v) := by
      funext v
      exact congrArg (fun Q : E →L[𝕜] E ↦ e x + Q (Submodule.subtypeL kerD v)) hA
    rw [hgD]
    exact h.domChart.hasMFDerivAt_extend_symm_comp_add
      he1 h.mem_domChart_source (Submodule.subtypeL kerD)

end Manifold.IsSubmersionAtOfComplement
