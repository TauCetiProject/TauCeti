/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Holder.CompLinear
import TauCeti.Analysis.Holder.Directional
import TauCeti.Geometry.Manifold.ContMDiff.Holder.ChartRange

/-!
# The class `C^{k,α}_loc` on an open subset of a normed space

`TauCeti.ContMDiffHolderOn` is the class of maps that are `C^{k,α}` near each point of a set. For
maps between normed spaces and an open set `Ω`, it is the class `C^{k,α}_loc(Ω)` in which interior
regularity is stated, as a predicate on maps defined on the whole space. This file gives two
descriptions of it when the domain is finite dimensional.

* `TauCeti.contMDiffHolderOn_iff_contDiffOn_and_holderOnWith`: `f` is of class `C^k` on `Ω`, and
  its `k`-th derivative is `α`-Hölder on every compact subset of `Ω`. This is the condition under
  which `f` defines an element of the function spaces `TauCeti.CkHolderLocSpace`
  (`TauCeti.CkHolderLocSpace.ofContDiffOn`) and `TauCeti.CkHolderSpaceLoc`
  (`TauCeti.CkHolderSpaceLoc.exists_eq_iff`).
* `TauCeti.contMDiffHolderOn_succ_iff_fderiv_apply`: the recursion on the order. A map is
  `C^{k+1,α}` on `Ω` exactly when it is differentiable there and its directional derivatives are
  `C^{k,α}`. Inductions on the regularity of solutions of an equation, which differentiate the
  equation in each direction, use this form.
-/

public section

open Metric Set
open scoped Manifold NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k : ℕ} {α : ℝ≥0} {f : E → F} {Ω : Set E}

/-- On an open subset `Ω` of a locally compact, that is finite-dimensional, space, a map is
`C^{k,α}` near each point of `Ω` exactly when it is of class `C^k` on `Ω` and its `k`-th derivative
is `α`-Hölder on every compact subset of `Ω`. -/
theorem contMDiffHolderOn_iff_contDiffOn_and_holderOnWith [LocallyCompactSpace E]
    (hΩ : IsOpen Ω) :
    ContMDiffHolderOn 𝓘(ℝ, E) 𝓘(ℝ, F) k α f Ω ↔ ContDiffOn ℝ k f Ω ∧
      ∀ K ⊆ Ω, IsCompact K → ∃ C, HolderOnWith C α (iteratedFDeriv ℝ k f) K := by
  refine ⟨fun h ↦ ⟨contMDiffOn_iff_contDiffOn.1 h.contMDiffOn, fun K hKΩ hK ↦ ?_⟩,
    fun ⟨hf, hH⟩ ↦ contMDiffHolderOn_iff.2 fun x hx ↦ ?_⟩
  · refine hK.exists_holderOnWith_of_forall_mem_nhds_inter subset_rfl fun x hx ↦ ?_
    obtain ⟨r, hr, C, hC⟩ :=
      (contMDiffHolderOn_iff.1 h x (hKΩ hx)).exists_holderOnWith_iteratedFDeriv_ball
    exact ⟨ball x r, ball_mem_nhds x hr, C, hC.mono inter_subset_left⟩
  · obtain ⟨K, hK, hKΩ, hKc⟩ := local_compact_nhds (hΩ.mem_nhds hx)
    obtain ⟨C, hC⟩ := hH K hKΩ hKc
    refine (contMDiffHolderAt_iff_exists_mem_nhds
      (hf.contDiffAt (hΩ.mem_nhds hx)).contMDiffAt).2 ⟨K, by simpa using hK, C, ?_⟩
    simpa [iteratedFDerivWithin_univ] using hC

/-- **Recursion on the order through directional derivatives.** On an open subset `Ω` of a
finite-dimensional space, a map is `C^{k+1,α}` near each point of `Ω` exactly when it is
differentiable on `Ω` and all its directional derivatives are `C^{k,α}` near each point of `Ω`. -/
theorem contMDiffHolderOn_succ_iff_fderiv_apply [FiniteDimensional ℝ E] (hΩ : IsOpen Ω) :
    ContMDiffHolderOn 𝓘(ℝ, E) 𝓘(ℝ, F) (k + 1) α f Ω ↔ DifferentiableOn ℝ f Ω ∧
      ∀ v, ContMDiffHolderOn 𝓘(ℝ, E) 𝓘(ℝ, F) k α (fun x ↦ fderiv ℝ f x v) Ω := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  simp only [contMDiffHolderOn_iff_contDiffOn_and_holderOnWith hΩ, Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨hf, hH⟩
    have hf' : ContDiffOn ℝ k (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ le_rfl
    refine ⟨hf.differentiableOn (by simp), fun v ↦
      ⟨hf'.clm_apply contDiffOn_const, fun K hKΩ hK ↦ ?_⟩⟩
    obtain ⟨C, hC⟩ := hH K hKΩ hK
    exact ⟨_, (ContinuousLinearMap.apply ℝ F v).holderOnWith_iteratedFDeriv_comp_left_of_contDiffAt
      (fun z hz ↦ hf'.contDiffAt (hΩ.mem_nhds (hKΩ hz)))
      (holderOnWith_iteratedFDeriv_succ_iff.1 hC)⟩
  · rintro ⟨hf, h⟩
    refine ⟨(contDiffOn_succ_iff_fderiv_of_isOpen hΩ).2
      ⟨hf, by simp, contDiffOn_clm_apply.2 fun v ↦ (h v).1⟩, fun K hKΩ hK ↦ ?_⟩
    -- The derivatives along a basis determine the whole derivative.
    let b := Module.finBasis ℝ E
    choose C hC using fun i ↦ (h (b i)).2 K hKΩ hK
    exact ⟨_, holderOnWith_iteratedFDeriv_succ_of_fderiv_apply b
      (fun i ↦ (b.coord i).toContinuousLinearMap) (fun w ↦ by simp)
      (fun i x hx ↦ (h (b i)).1.contDiffAt (hΩ.mem_nhds (hKΩ hx))) hC⟩

end TauCeti
