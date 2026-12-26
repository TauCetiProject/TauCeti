/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.ModelTheory.OMinimal.Basic
import TauCeti.ModelTheory.OMinimal.OneVariable
import TauCeti.ModelTheory.OMinimal.OrderedGroup

/-!
# Examples for definable choice and curve selection

* The ordered group `ℤ` has no o-minimal structure in which addition is definable, since such a
  group is densely ordered.
* For the strip `{(x, y) ∈ ℝ² | x ≤ y ≤ x + 1}` the identity `x ↦ x` is a section as provided by
  definable choice.
* The origin lies in the closure of the graph of `x ↦ sin (1 / x)` on `(0, ∞)`, but it is not the
  limit of a continuous curve in this graph. So curve selection fails for the graph, and indeed the
  graph is definable in no o-minimal structure on `ℝ`.
-/

public section

open Filter Set
open scoped Real Topology

namespace TauCeti.OMinimalStructure

/-- The ordered group `ℤ` has no o-minimal structure in which addition is definable. -/
theorem not_definable_add_int (S : OMinimalStructure ℤ) :
    ¬ S.Definable 3 {x | x 2 = x 0 + x 1} := fun hadd =>
  have := denselyOrdered_of_definable_add hadd
  let ⟨_, h₀, h₁⟩ := exists_between (zero_lt_one' ℤ)
  h₁.not_ge (Int.add_one_le_iff.2 h₀)

/-- The identity is a definable section of the strip `{(x, y) ∈ ℝ² | x ≤ y ≤ x + 1}` over its
projection `ℝ`. -/
example (S : OMinimalStructure ℝ) :
    S.DefinableMapOn (fun x : Fin 1 → ℝ => x) univ ∧ ∀ x : Fin 1 → ℝ,
      Fin.append x x ∈ {z : Fin (1 + 1) → ℝ | z 0 ≤ z 1 ∧ z 1 ≤ z 0 + 1} := by
  refine ⟨definableMapOn_precomp (S.definable_univ 1) id, fun x => ?_⟩
  have h₀ : Fin.append x x 0 = x 0 := Fin.append_left x x 0
  have h₁ : Fin.append x x 1 = x 0 := Fin.append_right x x 0
  simp [h₀, h₁]

/-- The function `t ↦ sin (1 / t)` takes each of its values arbitrarily near `0` on the right. -/
private theorem frequently_sin_inv_eq (a : ℝ) :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), Real.sin t⁻¹ = Real.sin a := by
  have h : Tendsto (fun k : ℕ => (a + k * (2 * π))⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp <| tendsto_atTop_add_const_left _ _ <|
      tendsto_natCast_atTop_atTop.atTop_mul_const Real.two_pi_pos
  exact h.frequently (Frequently.of_forall fun k => by simp [Real.sin_add_nat_mul_two_pi])

/-- The origin lies in the closure of the graph of `x ↦ sin (1 / x)` on `(0, ∞)`. -/
theorem zero_mem_closure_graph_sin_inv :
    (0 : Fin 2 → ℝ) ∈ closure {z : Fin 2 → ℝ | 0 < z 0 ∧ z 1 = Real.sin (z 0)⁻¹} := by
  have hcont : Tendsto (fun t : ℝ => ![t, 0]) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · exact nhdsWithin_le_nhds
    · exact tendsto_const_nhds
  refine mem_closure_iff_frequently.2 <| hcont.frequently <|
    ((frequently_sin_inv_eq 0).and_eventually self_mem_nhdsWithin).mono fun t ht => ?_
  exact ⟨ht.2, by simpa using ht.1.symm⟩

/-- No continuous curve in the graph of `x ↦ sin (1 / x)` on `(0, ∞)` tends to the origin. -/
theorem not_tendsto_zero_of_mapsTo_graph_sin_inv {ε : ℝ} (hε : 0 < ε) {γ : ℝ → Fin 2 → ℝ}
    (hγ : ContinuousOn γ (Ioo 0 ε))
    (hmaps : MapsTo γ (Ioo 0 ε) {z | 0 < z 0 ∧ z 1 = Real.sin (z 0)⁻¹}) :
    ¬ Tendsto γ (𝓝[>] 0) (𝓝 0) := by
  intro h
  rw [tendsto_pi_nhds] at h
  -- On some interval `(0, δ)` the second coordinate stays below `1`.
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hε).1 <|
    ((h 1).eventually_lt_const (zero_lt_one' ℝ)).and (Ioo_mem_nhdsGT hε)
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.2 (mem_Ioi.1 hδ)
  -- The first coordinate takes there a value `s` with `sin (1 / s) = 1`.
  obtain ⟨s, hs, hs0, hst⟩ := ((frequently_sin_inv_eq (π / 2)).and_eventually
    (Ioo_mem_nhdsGT (hmaps (hsub ht₀).2).1)).exists
  obtain ⟨t₁, ht₁s, ht₁⟩ := (((h 0).eventually_lt_const hs0).and (Ioo_mem_nhdsGT hδ)).exists
  obtain ⟨t, ht, rfl⟩ := isPreconnected_Ioo.intermediate_value ht₁ ht₀
    ((continuous_apply 0).comp_continuousOn (hγ.mono fun t ht => (hsub ht).2)) ⟨ht₁s.le, hst.le⟩
  exact (hsub ht).1.ne ((hmaps (hsub ht).2).2.trans (by simpa using hs))

/-- The graph of `x ↦ sin (1 / x)` on `(0, ∞)` is definable in no o-minimal structure on `ℝ`. -/
theorem not_definable_graph_sin_inv (S : OMinimalStructure ℝ) :
    ¬ S.Definable 2 {z | 0 < z 0 ∧ z 1 = Real.sin (z 0)⁻¹} := by
  intro hS
  -- The points at height `1` form a definable subset of the line.
  have h : S.Definable 1 {x | x 0 ∈ {t : ℝ | 0 < t ∧ 1 = Real.sin t⁻¹}} := by
    have h : S.Definable 2 {z | 0 < z (Fin.succ 0) ∧ z 0 = Real.sin (z (Fin.succ 0))⁻¹} := by
      simpa [preimage] using hS.preimage_comp ![1, 0]
    simpa only [Fin.cons_succ, Fin.cons_zero, mem_ofPred_eq] using h.setOf_cons_const 1
  obtain h | h := h.eventually_nhdsGT_or 0
  · obtain ⟨t, ht, ht'⟩ := ((frequently_sin_inv_eq 0).and_eventually h).exists
    simp [ht] at ht'
  · obtain ⟨t, ht, ht', ht0⟩ :=
      ((frequently_sin_inv_eq (π / 2)).and_eventually (h.and self_mem_nhdsWithin)).exists
    exact ht' ⟨ht0, by simpa using ht.symm⟩

end TauCeti.OMinimalStructure
