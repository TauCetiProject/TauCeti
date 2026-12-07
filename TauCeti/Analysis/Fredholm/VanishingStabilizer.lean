/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.Complement
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.MeasureTheory.Function.Lp.VanishingOn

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
is `Submodule.FG.exists_forall_ae_eq_zero_of_antitone`, for every finitely generated space of `Lᵖ`
sections, each vanishing on some `s i`. Both steps use the submodule
`MeasureTheory.Lp.vanishingOn 𝕜 F p μ s` of the sections vanishing almost everywhere on `s`.
For the sets `{f > n}` of a measurable real function `f`, such as a height on the ends of a
domain, the stabilizer vanishes where `f` exceeds a common bound
(`ContinuousLinearMap.IsFredholm.exists_isTopCompl_forall_ae_eq_zero_of_measurable`).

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
  -- The sections vanishing on `s i` form an increasing family of submodules.
  set V : ι → Submodule 𝕜 (Lp F p μ) := fun i ↦ Lp.vanishingOn 𝕜 F p μ (s i)
  have hmono : Monotone V := Lp.vanishingOn_anti.comp hanti
  -- Every section is the limit of its cut-offs to the complements of the `s i`.
  have hdense : Dense ((⨆ i, V i : Submodule 𝕜 (Lp F p μ)) : Set (Lp F p μ)) := fun f ↦
    mem_closure_of_tendsto (Lp.tendsto_indicatorMultiplication_compl hp hs hanti hempty f)
      (Eventually.of_forall fun i ↦
        Submodule.mem_iSup_of_mem i (Lp.indicatorMultiplication_compl_mem_vanishingOn (hs i) f))
  obtain ⟨S, hSV, hS, hfin, Q, hQ⟩ := hD.exists_le_isTopCompl_rightInverse_coprod_of_dense hdense
  -- Each section of `S` lies in one of the directed `V i`, so all of them vanish on one `s i`.
  refine ⟨S, hS, hfin, Submodule.FG.exists_forall_ae_eq_zero_of_antitone
    ((Submodule.fg_iff_finiteDimensional S).2 hfin) hanti fun η hη ↦ ?_, Q, hQ⟩
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed V hmono.directed_le).1 (hSV hη)
  exact ⟨i, Lp.mem_vanishingOn_iff.1 hi⟩

/-- **Stabilizers vanishing where a function is large.** Let `f : α → ℝ` be measurable, for
instance a height function on the cylindrical ends of a domain. For `p ≠ ∞`, a Fredholm operator
`D` from a Banach space into `Lᵖ(μ, F)` has a stabilizer `S` that is a topological complement of
the range of `D`, hence finite-dimensional and isomorphic to the cokernel of `D`, whose sections all
vanish where `f` exceeds a common bound `T`. The stabilized operator `(ξ, σ) ↦ D ξ + σ` has a
bounded linear right inverse `Q`. -/
theorem IsFredholm.exists_isTopCompl_forall_ae_eq_zero_of_measurable {f : α → ℝ}
    (hf : Measurable f) {D : E →L[𝕜] Lp F p μ} (hD : D.IsFredholm) (hp : p ≠ ∞) :
    ∃ S : Submodule 𝕜 (Lp F p μ), S.IsTopCompl D.range ∧ FiniteDimensional 𝕜 S ∧
      (∃ T : ℝ, ∀ η ∈ S, ∀ᵐ x ∂μ, T < f x → η x = 0) ∧
      ∃ Q : Lp F p μ →L[𝕜] E × S,
        (D.coprod S.subtypeL).comp Q = ContinuousLinearMap.id 𝕜 _ := by
  -- The sets `{f > n}` decrease to the empty set.
  obtain ⟨S, hS, hfin, ⟨n, hn⟩, Q, hQ⟩ := hD.exists_isTopCompl_forall_ae_eq_zero_of_antitone
    (s := fun n : ℕ ↦ {x | (n : ℝ) < f x}) (fun _ ↦ measurableSet_lt measurable_const hf)
    (fun _ _ hmn ↦ ofPred_subset_ofPred.2 fun _ ↦ (Nat.cast_le.2 hmn).trans_lt)
    (eq_empty_of_forall_notMem fun x hx ↦
      have ⟨n, hn⟩ := exists_nat_gt (f x)
      (mem_iInter.1 hx n).not_gt hn) hp
  exact ⟨S, hS, hfin, ⟨n, hn⟩, Q, hQ⟩

end ContinuousLinearMap
