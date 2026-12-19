/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature.Radical

/-!
# Critical points along a submersion

Let `π : Z → B` be a map whose derivative is onto at `z` and let `f : B → ℝ`. By the chain rule,
`z` is a critical point of `f ∘ π` exactly when `π z` is a critical point of `f`, and there the
critical Hessian of `f ∘ π` is the critical Hessian of `f` read through `dπ`:

`Hess (f ∘ π) z (u, w) = Hess f (π z) (dπ u, dπ w)`.

Since `dπ` is onto, the kernel of the Hessian of `f ∘ π` at `z` is the preimage under `dπ` of the
kernel of the Hessian of `f` at `π z`, and the two Morse indices agree. These are the pointwise
facts behind the Morse–Bott property of the pullback of a Morse function along a submersion
(`TauCeti.IsMorse.isMorseBottFamily_comp`).

## Main results

* `TauCeti.IsRegularPoint.mem_criticalPoints_comp_iff`: at a point where `dπ` is onto, `z` is a
  critical point of `f ∘ π` exactly when `π z` is a critical point of `f`
  (`TauCeti.IsRegularPoint.mvfderiv_comp_eq_zero_iff` states this with differentials, and
  `Manifold.IsSubmersionAt.mvfderiv_comp_eq_zero_iff` for a submersion).
* `TauCeti.IsRegularPoint.ker_criticalHessian_comp`: there the kernel of the Hessian of `f ∘ π` is
  the preimage under `dπ` of the kernel of the Hessian of `f`.
* `TauCeti.IsRegularPoint.manifoldMorseIndex_comp`: the Morse index of `f ∘ π` at `z` is that of
  `f` at `π z`.
* `TauCeti.ker_mfderiv_le_of_finrank_add_manifoldMorseIndex_eq`: over a critical point of `f`, a
  subspace of largest dimension on which the Hessian of `f ∘ π` is positive semidefinite contains
  `ker dπ`, which lies in the radical of that Hessian.
* `TauCeti.eventually_mem_preimage_of_mfderiv_eq_zero`: for a submersion `π`, the preimage of a
  piece of the critical set of `f` is a piece of the critical set of `f ∘ π`.

## References

* A. Banyaga and D. E. Hurtubise, *Lectures on Morse Homology*, Kluwer, 2004, Section 3.5.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B]
  {E' H' Z : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace Z] [ChartedSpace H' Z]
  {π : Z → B} {f : B → ℝ} {z : Z}

namespace IsRegularPoint

/-- **Critical points along a submersion.** At a point `z` where the derivative of `π` is onto,
`z` is a critical point of `f ∘ π` exactly when `π z` is a critical point of `f`: the differential
of `f ∘ π` is `df ∘ dπ`, which vanishes exactly when `df` does. -/
theorem mem_criticalPoints_comp_iff (hπ : IsRegularPoint I' I π z)
    (hπd : MDifferentiableAt I' I π z) (hf : MDifferentiableAt I 𝓘(ℝ) f (π z)) :
    z ∈ criticalPoints I' (f ∘ π) ↔ π z ∈ criticalPoints I f := by
  simp only [mem_criticalPoints_iff_mfderiv_eq_zero, mfderiv_comp z hf hπd]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_,
    fun h ↦ by rw [h, ContinuousLinearMap.zero_comp]⟩
  obtain ⟨u, rfl⟩ := isRegularPoint_iff.1 hπ v
  exact congr($h u)

/-- **Critical points along a submersion**, stated with differentials: at a point `z` where the
derivative of `π` is onto, the differential of `f ∘ π` vanishes at `z` exactly when that of `f`
vanishes at `π z`. -/
theorem mvfderiv_comp_eq_zero_iff (hπ : IsRegularPoint I' I π z)
    (hπd : MDifferentiableAt I' I π z) (hf : MDifferentiableAt I 𝓘(ℝ) f (π z)) :
    mvfderiv I' (f ∘ π) z = 0 ↔ mvfderiv I f (π z) = 0 := by
  simpa only [mem_criticalPoints] using hπ.mem_criticalPoints_comp_iff hπd hf

variable [I.Boundaryless] [I'.Boundaryless]

/-- **The kernel of the Hessian along a submersion.** If `π z` is a critical point of a function
`f` which is `C²` there, `π` is `C²` at `z` and its derivative there is onto, then the kernel of the
critical Hessian of `f ∘ π` at `z` is the preimage under `dπ` of the kernel of the critical Hessian
of `f` at `π z`. -/
theorem ker_criticalHessian_comp (hπ : IsRegularPoint I' I π z)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (π z)) (hπ₂ : ContMDiffAt I' I 2 π z)
    (hcrit : π z ∈ criticalPoints I f) :
    (criticalHessian I' (f ∘ π) z).ker =
      (criticalHessian I f (π z)).ker.comap (mfderiv I' I π z).toLinearMap := by
  ext u
  simp only [Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hu ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun hu ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := isRegularPoint_iff.1 hπ v
    have := congr($hu w)
    rwa [criticalHessian_comp_apply rfl hf hπ₂ hcrit] at this
  · rw [criticalHessian_comp_apply rfl hf hπ₂ hcrit, hu, zero_apply, zero_apply]

/-- **The Morse index along a submersion.** If `π z` is a critical point of a function `f` which
is `C²` there, `π` is `C²` at `z` and its derivative there is onto, then the Morse index of
`f ∘ π` at `z` is the Morse index of `f` at `π z`: the quadratic form of the Hessian of `f ∘ π` is
that of `f` pulled back along the surjection `dπ`, which does not change its negative index. -/
theorem manifoldMorseIndex_comp [FiniteDimensional ℝ E'] (hπ : IsRegularPoint I' I π z)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (π z)) (hπ₂ : ContMDiffAt I' I 2 π z)
    (hcrit : π z ∈ criticalPoints I f) :
    manifoldMorseIndex I' (f ∘ π) z = manifoldMorseIndex I f (π z) := by
  -- Tangent spaces are their model spaces.
  have : FiniteDimensional ℝ (TangentSpace I' z) := inferInstanceAs (FiniteDimensional ℝ E')
  rw [manifoldMorseIndex_eq_sigNeg_criticalHessian, manifoldMorseIndex_eq_sigNeg_criticalHessian,
    toQuadraticMap_toBilinForm_criticalHessian_comp hf hπ₂ hcrit,
    QuadraticForm.sigNeg_comp_of_surjective _ (isRegularPoint_iff.1 hπ)]

end IsRegularPoint

/-- **Critical points along a submersion**, stated with differentials: if `π` is a `C^n` submersion
at `z` with `n ≠ 0` and `f` is differentiable at `π z`, the differential of `f ∘ π` vanishes at `z`
exactly when that of `f` vanishes at `π z`. -/
theorem _root_.Manifold.IsSubmersionAt.mvfderiv_comp_eq_zero_iff {n : ℕ∞ω}
    (hπ : Manifold.IsSubmersionAt I' I n π z) (hn : n ≠ 0)
    (hf : MDifferentiableAt I 𝓘(ℝ) f (π z)) :
    mvfderiv I' (f ∘ π) z = 0 ↔ mvfderiv I f (π z) = 0 :=
  (isRegularPoint_iff.2 (hπ.surjective_mfderiv hn)).mvfderiv_comp_eq_zero_iff
    (hπ.contMDiffAt.mdifferentiableAt hn) hf

open Module in
/-- **Maximal positive semidefinite subspaces contain the fibre directions.** Let `π` be `C²` at
`z` and let `π z` be a critical point of a function `f` which is `C²` there. A subspace `K` of
`T_z Z` on which the critical Hessian of `f ∘ π` is positive semidefinite, of the largest possible
dimension `dim K + ind_z (f ∘ π) = dim Z`, contains `ker dπ_z`: the Hessian of `f ∘ π` is that of
`f` read through `dπ_z`, so `ker dπ_z` lies in its radical, which such a subspace contains. -/
theorem ker_mfderiv_le_of_finrank_add_manifoldMorseIndex_eq [I.Boundaryless] [I'.Boundaryless]
    [FiniteDimensional ℝ E'] {K : Submodule ℝ (TangentSpace I' z)}
    (hπ : ContMDiffAt I' I 2 π z) (hf : ContMDiffAt I 𝓘(ℝ) 2 f (π z))
    (hcrit : π z ∈ criticalPoints I f) (hK : ∀ v ∈ K, 0 ≤ criticalHessian I' (f ∘ π) z v v)
    (hdim : finrank ℝ K + manifoldMorseIndex I' (f ∘ π) z = finrank ℝ E') :
    LinearMap.ker (mfderiv I' I π z : TangentSpace I' z →ₗ[ℝ] TangentSpace I (π z)) ≤ K := by
  -- Tangent spaces are their model spaces.
  have : FiniteDimensional ℝ (TangentSpace I' z) := inferInstanceAs (FiniteDimensional ℝ E')
  have hrad : LinearMap.ker (mfderiv I' I π z : TangentSpace I' z →ₗ[ℝ] TangentSpace I (π z)) ≤
      (criticalHessian I' (f ∘ π) z).toBilinForm.toQuadraticMap.radical := fun v hv ↦ by
    have hv' : mfderiv I' I π z v = 0 := hv
    rw [toQuadraticMap_toBilinForm_criticalHessian_comp hf hπ hcrit]
    simp [QuadraticMap.mem_radical_iff', hv']
  refine hrad.trans <| QuadraticForm.radical_le_of_finrank_add_sigNeg_eq _ (fun v hv ↦ ?_) ?_
  · simpa using hK v hv
  · rw [← manifoldMorseIndex_eq_sigNeg_criticalHessian]
    exact hdim

/-- **Pieces of the critical set along a submersion.** If `π` is differentiable with onto
derivative everywhere and `f` is differentiable, and every critical point of `f` near a point of `S`
lies in `S`, then every critical point of `f ∘ π` near a point of `π⁻¹ S` lies in `π⁻¹ S`: it lies
over a critical point of `f` near a point of `S`. -/
theorem eventually_mem_preimage_of_mfderiv_eq_zero {S : Set B} (hπ : MDifferentiable I' I π)
    (hreg : ∀ z, IsRegularPoint I' I π z) (hf : MDifferentiable I 𝓘(ℝ) f)
    (hS : ∀ p ∈ S, ∀ᶠ q in 𝓝 p, mfderiv I 𝓘(ℝ) f q = 0 → q ∈ S) :
    ∀ p ∈ π ⁻¹' S, ∀ᶠ q in 𝓝 p, mfderiv I' 𝓘(ℝ) (f ∘ π) q = 0 → q ∈ π ⁻¹' S :=
  fun p hp ↦ ((hπ.continuous.tendsto p).eventually (hS _ hp)).mono fun q hq h0 ↦ hq <|
    mem_criticalPoints_iff_mfderiv_eq_zero.1 <| ((hreg q).mem_criticalPoints_comp_iff (hπ q)
      (hf (π q))).1 (mem_criticalPoints_iff_mfderiv_eq_zero.2 h0)

end TauCeti
