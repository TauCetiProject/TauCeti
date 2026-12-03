/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Order.CompactlyGenerated.Basic
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# Stabilizers vanishing on a prescribed set

A Fredholm operator `D` with values in `Lᵖ(μ, F)` need not be onto. Adjoining a
finite-dimensional space `S` of sections that complements the range of `D` makes the stabilized
operator `(ξ, σ) ↦ D ξ + σ` onto. Linear gluing of Cauchy–Riemann and Floer operators along long
necks needs such stabilizers whose sections vanish where the necks are inserted, far out on the
ends of the domain.

This file provides them for every finite `p`. Let `s i` be a decreasing family of measurable sets
with empty intersection, for instance the parts of a domain beyond the height `i` on its
cylindrical ends. The sections vanishing on some `s i` are dense in `Lᵖ`, since cutting a section
off to the complement of `s i` approximates it
(`MeasureTheory.Lp.tendsto_indicatorMultiplication_compl`). So a stabilizer can be chosen among
them (`ContinuousLinearMap.IsFredholm.exists_le_isTopCompl_rightInverse_coprod_of_dense`), and,
being finite-dimensional, it vanishes on one common `s i`
(`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero_of_antitone`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator by a finite-dimensional space complementing its range) and
  Chapter 10 (linear gluing).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace ContinuousLinearMap

variable {𝕜 E F α ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] [IsCountablyGenerated (atTop : Filter ι)]

/-- **Stabilizers vanishing on a prescribed set.** Let `s i` be a decreasing family of measurable
sets with empty intersection. For `p ≠ ∞`, a Fredholm operator `D` from a Banach space into
`Lᵖ(μ, F)` has a stabilizer `S` that is a topological complement of the range of `D`, hence
finite-dimensional and isomorphic to the cokernel of `D`, whose sections all vanish on one common
set `s i`. The stabilized operator `(ξ, σ) ↦ D ξ + σ` has a bounded linear right inverse `Q`. -/
theorem IsFredholm.exists_isTopCompl_forall_ae_eq_zero_of_antitone {s : ι → Set α}
    (hs : ∀ i, MeasurableSet (s i)) (hanti : Antitone s) (hempty : ⋂ i, s i = ∅)
    {D : E →L[𝕜] Lp F p μ} (hD : D.IsFredholm) (hp : p ≠ ∞) :
    ∃ S : Submodule 𝕜 (Lp F p μ), S.IsTopCompl D.range ∧ FiniteDimensional 𝕜 S ∧
      (∃ i, ∀ η ∈ S, ∀ᵐ x ∂μ, x ∈ s i → η x = 0) ∧
      ∃ Q : Lp F p μ →L[𝕜] E × S,
        (D.coprod S.subtypeL).comp Q = ContinuousLinearMap.id 𝕜 _ := by
  -- The sections vanishing on `s i` form the kernel of the cut-off to `s i`.
  set V : ι → Submodule 𝕜 (Lp F p μ) :=
    fun i ↦ LinearMap.ker
      (Lp.indicatorMultiplication (E := F) (μ := μ) 𝕜 p (hs i)).toLinearMap with hV
  have hmem (i : ι) (η : Lp F p μ) : η ∈ V i ↔ ∀ᵐ x ∂μ, x ∈ s i → η x = 0 := by
    rw [hV, LinearMap.mem_ker, coe_coe, Lp.indicatorMultiplication_eq_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · filter_upwards [h, Lp.coeFn_zero F p μ] with x hx h0 hxs
      rw [indicator_of_mem hxs] at hx
      rw [hx, h0, Pi.zero_apply]
    · filter_upwards [h, Lp.coeFn_zero F p μ] with x hx h0
      rw [h0, Pi.zero_apply]
      by_cases hxs : x ∈ s i
      · rw [indicator_of_mem hxs, hx hxs]
      · rw [indicator_of_notMem hxs]
  have hmono : Monotone V := fun i j hij η hη ↦
    (hmem j η).2 (((hmem i η).1 hη).mono fun _ hx hxs ↦ hx (hanti hij hxs))
  -- Every section is the limit of its cut-offs to the complements of the `s i`.
  have hdense : Dense ((⨆ i, V i : Submodule 𝕜 (Lp F p μ)) : Set (Lp F p μ)) := fun f ↦
    mem_closure_of_tendsto (Lp.tendsto_indicatorMultiplication_compl hp hs hanti hempty f)
      (Eventually.of_forall fun i ↦ Submodule.mem_iSup_of_mem i ((hmem i _).2 (by
        filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := 𝕜) (hs i).compl f] with x hx hxs
        rw [hx, indicator_of_notMem (notMem_compl_iff.2 hxs)])))
  obtain ⟨S, hSV, hS, hfin, Q, hQ⟩ := hD.exists_le_isTopCompl_rightInverse_coprod_of_dense hdense
  -- A finite-dimensional submodule below the directed supremum lies below one of the `V i`.
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).1
    ((Submodule.fg_iff_compact S).1 ((Submodule.fg_iff_finiteDimensional S).2 hfin))
    (range V) (range_nonempty _) hmono.directed_le.directedOn_range (by rwa [sSup_range])
  exact ⟨S, hS, hfin, ⟨i, fun η hη ↦ (hmem i η).1 (hi hη)⟩, Q, hQ⟩

end ContinuousLinearMap
