/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Path
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.SmoothApprox.Relative

/-!
# Smooth contractions of contractible open sets

A contractible open subset `U` of a finite-dimensional real normed space admits, for every
`c₀ ∈ U`, a smooth map `Γ : ℝ × U → U` with `Γ (0, x) = x` and `Γ (1, x) = c₀`
(`TauCeti.exists_contMDiff_contraction_of_contractibleSpace`). The definition of contractibility
only provides a continuous contraction.

For a set which is star-convex about `c₀`, straight-line interpolation is a smooth contraction
(`TauCeti.exists_contMDiff_contraction_of_starConvex`). In general a continuous contraction,
extended to all times by keeping it constant outside `[0, 1]`, is approximated inside `U` by a
smooth map equal to it for the times `0` and `1`.

## Main results

* `TauCeti.exists_contMDiff_contraction_of_contractibleSpace`: the smooth contraction.

## References

* M. W. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 2, Section 2 (relative
  smooth approximation).
-/

public section

open Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Contractible open sets are smoothly contractible.** A contractible open subset `U` of a
finite-dimensional real normed space has a smooth contraction to each of its points `c₀`, defined
for all times: a smooth map `Γ : ℝ × U → U` with `Γ (0, x) = x` and `Γ (1, x) = c₀`. -/
theorem exists_contMDiff_contraction_of_contractibleSpace (U : Opens F) [ContractibleSpace U]
    (c₀ : U) : ∃ Γ : ℝ × U → U, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ Γ ∧
      (∀ x, Γ (0, x) = x) ∧ ∀ x, Γ (1, x) = c₀ := by
  obtain ⟨h⟩ : (ContinuousMap.id U).Homotopic (ContinuousMap.const U c₀) := by
    obtain ⟨y, hy⟩ := id_nullhomotopic U
    exact hy.trans (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined y c₀))
  -- Extend the contraction to all times, constantly outside `[0, 1]`.
  let f : ℝ × U → F := fun p ↦ h (projIcc 0 1 zero_le_one p.1, p.2)
  have hf : Continuous f := by fun_prop
  -- The ends of the contraction, near the times `0` and `1`.
  let e : ℝ × U → F := fun p ↦ if p.1 < 1 / 2 then p.2 else c₀
  let A : Set (ℝ × U) := Prod.fst ⁻¹' {0, 1}
  let O : Set (ℝ × U) := Prod.fst ⁻¹' {1 / 2}ᶜ
  have hA : IsClosed A := (Set.toFinite _).isClosed.preimage continuous_fst
  have hO : IsOpen O := isClosed_singleton.isOpen_compl.preimage continuous_fst
  have hAO : A ⊆ O := by
    rintro ⟨t, x⟩ (rfl | rfl) <;> simp [O]
  have he : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ e O := by
    rintro ⟨t, x⟩ ht
    refine ContMDiffAt.contMDiffWithinAt ?_
    rcases lt_or_gt_of_ne (show t ≠ 1 / 2 from ht) with ht | ht
    · refine (contMDiff_subtypeVal.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds ht] with p hp
      exact ite_eq_left hp
    · refine (contMDiffAt_const (c := (c₀ : F))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds ht] with p hp
      exact ite_eq_right (not_lt.2 (le_of_lt hp))
  have hfe : EqOn f e A := by
    rintro ⟨t, x⟩ (rfl | rfl)
    · simp [f, e]
    · simp [f, e, show ¬ (1 : ℝ) < 2⁻¹ by norm_num]
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨g, hg, G, hG⟩ := hf.exists_contMDiff_eventuallyEq_and_homotopyRel
    (I := 𝓘(ℝ).prod 𝓘(ℝ, F)) ⊤ (continuous_const (y := (1 : ℝ))) (fun _ ↦ one_pos) hA
    (hO.mem_nhdsSet.2 hAO) he hfe U.isOpen fun p ↦ (h _).property
  have hgU (p : ℝ × U) : g p ∈ U := by simpa using (hG 1 p).2
  have hgA (p : ℝ × U) (hp : p ∈ A) : g p = e p := hg.self_of_nhdsSet hp
  refine ⟨fun p ↦ ⟨g p, hgU p⟩, ?_, fun x ↦ Subtype.ext ?_, fun x ↦ Subtype.ext ?_⟩
  · exact (ContMDiff.subtypeVal_comp_iff _ _).1 g.contMDiff
  · simpa [e] using hgA (0, x) (by simp [A])
  · simpa [e, show ¬ (1 : ℝ) < 2⁻¹ by norm_num] using hgA (1, x) (by simp [A])

end TauCeti
