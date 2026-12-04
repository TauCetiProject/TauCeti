/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.Complement
import TauCeti.Algebra.Module.Submodule.Finite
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
(`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero_of_antitone`). The last step
holds for every finitely generated space of `Lᵖ` sections, each vanishing on some `s i`
(`Submodule.FG.exists_forall_ae_eq_zero_of_antitone`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator by a finite-dimensional space complementing its range) and
  Chapter 10 (linear gluing).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

/-- **Common vanishing set of finitely many sections.** Let `s i` be a decreasing family of sets.
If every section of a finitely generated space `S` of `Lᵖ` sections vanishes almost everywhere on
some `s i`, they all vanish almost everywhere on one common `s i`. -/
theorem Submodule.FG.exists_forall_ae_eq_zero_of_antitone {𝕜 F α ι : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] {s : ι → Set α}
    {S : Submodule 𝕜 (Lp F p μ)} (hS : S.FG) (hanti : Antitone s)
    (h : ∀ η ∈ S, ∃ i, ∀ᵐ x ∂μ, x ∈ s i → η x = 0) :
    ∃ i, ∀ η ∈ S, ∀ᵐ x ∂μ, x ∈ s i → η x = 0 := by
  -- The sections vanishing on `s i` form an increasing family of submodules.
  let V : ι → Submodule 𝕜 (Lp F p μ) := fun i ↦
    { carrier := {η | ∀ᵐ x ∂μ, x ∈ s i → η x = 0}
      zero_mem' := by filter_upwards [Lp.coeFn_zero F p μ] with x hx _ using hx
      add_mem' := fun {η η'} (hη : ∀ᵐ x ∂μ, _) (hη' : ∀ᵐ x ∂μ, _) ↦ by
        filter_upwards [Lp.coeFn_add η η', hη, hη'] with x hx h h' hxs
        rw [hx, Pi.add_apply, h hxs, h' hxs, add_zero]
      smul_mem' := fun c η (hη : ∀ᵐ x ∂μ, _) ↦ by
        filter_upwards [Lp.coeFn_smul c η, hη] with x hx h hxs
        rw [hx, Pi.smul_apply, h hxs, smul_zero] }
  have hV : Monotone V := fun i j hij η (hη : ∀ᵐ x ∂μ, _) ↦ by
    filter_upwards [hη] with x hx hxs using hx (hanti hij hxs)
  obtain ⟨i, hi⟩ := hS.exists_le_of_le_iSup hV.directed_le fun η hη ↦
    have ⟨i, hi⟩ := h η hη
    Submodule.mem_iSup_of_mem (p := V) i hi
  exact ⟨i, fun η hη ↦ hi hη⟩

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
  -- Each section of `S` lies in one of the directed `V i`, so all of them vanish on one `s i`.
  refine ⟨S, hS, hfin, Submodule.FG.exists_forall_ae_eq_zero_of_antitone
    ((Submodule.fg_iff_finiteDimensional S).2 hfin) hanti fun η hη ↦ ?_, Q, hQ⟩
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed V hmono.directed_le).1 (hSV hη)
  exact ⟨i, (hmem i η).1 hi⟩

end ContinuousLinearMap
