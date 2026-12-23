/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Fibres of submersions

Every value of a submersion is a regular value (`Manifold.IsSubmersion.isRegularValue`), so the
regular-fibre theorem applies to every fibre. The projection charts of
`IsSubmersionAtOfComplement` give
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
  obtain ⟨L, hL⟩ := h.exists_continuousLinearEquiv_ker hn
  let a : kerD →L[𝕜] E := (mfderiv I 𝓘(𝕜, E) e x).comp (Submodule.subtypeL kerD)
  let g : kerD → E := fun v ↦ e x + a v
  let ρ : M → kerD := fun y ↦ L.symm ((h.equiv (e y)).2 - (h.equiv (e x)).2)
  have hg (v : kerD) : h.equiv (g v) = ((h.equiv (e x)).1, (h.equiv (e x)).2 + L v) := by
    have hav : h.equiv (a v) = (0, L v) := hL v
    apply Prod.ext <;> simp only [g, map_add, hav, Prod.fst_add, Prod.snd_add, add_zero]
  have hgd : ContMDiff 𝓘(𝕜, kerD) 𝓘(𝕜, E) n g := (contDiff_const.add a.contDiff).contMDiff
  have hed : ContMDiffOn 𝓘(𝕜, E) I n e.symm e.target := by
    rw [OpenPartialHomeomorph.extend_target']
    exact contMDiffOn_extend_symm h.domChart_mem_maximalAtlas
  refine ⟨g ⁻¹' e.target, h.domChart.source, e.symm ∘ g, ρ,
    h.domChart.isOpen_extend_target.preimage hgd.continuous,
    by simpa [g, mem_preimage] using e.map_source hx, h.domChart.open_source, h.mem_domChart_source,
    ?_, hed.comp hgd.contMDiffOn (fun _ hv ↦ hv), ?_, ?_, ?_, ?_⟩
  · simpa [g] using e.left_inv hx
  · let b := (ContinuousLinearMap.snd 𝕜 G F).comp h.equiv.toContinuousLinearMap
    exact (L.symm.contDiff.comp (b.contDiff.sub contDiff_const)).contMDiff.comp_contMDiffOn
      (h.domChart.contMDiffOn_extend h.domChart_mem_maximalAtlas)
  · intro v hv
    simp only [ρ, Function.comp_apply, e.right_inv hv, hg, add_sub_cancel_left, L.symm_apply_apply]
  · ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hy : e.symm (g v) ∈ h.domChart.source := by simpa [e] using e.map_target hv
      have hyf : (h.equiv (e (e.symm (g v)))).1 = (h.equiv (e x)).1 := by
        rw [e.right_inv hv, hg]
      exact ⟨hy, (h.apply_eq_iff_equiv_fst_eq hy h.mem_domChart_source).2 hyf⟩
    · rintro ⟨hy, hyf⟩
      have hyExt : y ∈ e.source := by simpa [e] using hy
      have hgy : g (ρ y) = e y := h.equiv.injective (by
        rw [hg, ← (h.apply_eq_iff_equiv_fst_eq hy h.mem_domChart_source).1 hyf]
        exact Prod.ext rfl (by simp [ρ, add_sub_cancel]))
      refine ⟨ρ y, ?_, by rw [Function.comp_apply, hgy, e.left_inv hyExt]⟩
      simpa only [mem_preimage, hgy] using e.map_source hyExt
  · exact h.domChart.hasMFDerivAt_extend_symm_comp_add
      (IsManifold.maximalAtlas_subset_of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)
        h.domChart_mem_maximalAtlas) h.mem_domChart_source (Submodule.subtypeL kerD)

end Manifold.IsSubmersionAtOfComplement

namespace Manifold

variable {𝕜 E E' H H' M N : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → N}

/-- A point at which a map is a `C^n` submersion, with `n ≠ 0`, is a regular point. -/
theorem IsSubmersionAt.isRegularPoint {x : M} (h : IsSubmersionAt I J n f x) (hn : n ≠ 0) :
    TauCeti.IsRegularPoint I J f x :=
  TauCeti.isRegularPoint_iff.2 (h.surjective_mfderiv hn)

/-- Every value of a `C^n` submersion, with `n ≠ 0`, is a regular value. -/
theorem IsSubmersion.isRegularValue (h : IsSubmersion I J n f) (hn : n ≠ 0) (y : N) :
    TauCeti.IsRegularValue I J f y :=
  TauCeti.isRegularValue_iff.2 fun x _ ↦ (h.isSubmersionAt x).isRegularPoint hn

end Manifold
