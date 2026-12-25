/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PolyaUrn.TwoColours
import TauCeti.Probability.Distributions.Beta.Uniform

/-!
# Pólya urns with two colours: the rule of succession and a uniform limit

Worked checks for the two-colour Pólya urn. For coin flips whose bias is uniform on `[0, 1]`,
Laplace's rule of succession says that after `n` heads in `n` flips the next `m` flips are all heads
with probability `(n + 1) / (n + m + 1)`. The urn started with one ball of each colour has a uniform
limit proportion. The draws are not independent: with initial weights `1` and `2`, the first two
draws both have the first colour with probability `1 / 6`, while each has it with probability
`1 / 3`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Finset unitInterval

namespace TauCeti.Examples.PolyaUrn

open TauCeti.Probability

/-- If the colour `false` has weight `1`, the first `m` draws are all `true` with probability
`a true / (a true + m)`. -/
theorem polyaWordProb_const_true {a : Bool → ℝ} (ht : 0 < a true) (hf : a false = 1) (m : ℕ) :
    polyaWordProb a (fun _ : Fin m => true) = a true / (a true + m) := by
  induction m with
  | zero => simp [ht.ne']
  | succ m ih =>
    have hword : (fun _ : Fin (m + 1) => true) = Fin.snoc (fun _ : Fin m => true) true := by
      ext i
      cases i using Fin.lastCases <;> simp
    rw [hword, polyaWordProb_snoc, ih, Fintype.sum_bool, hf]
    simp only [filter_true, card_univ, Fintype.card_fin]
    push_cast
    have : a true + m ≠ 0 := by positivity
    have : a true + 1 + m ≠ 0 := by positivity
    field_simp
    ring

/-- Laplace's rule of succession for a uniform bias: given `n` heads in the first `n` flips, the
next `m` flips are all heads with probability `(n + 1) / (n + m + 1)`. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) {Θ : Ω → I}
    (hlaw : μ.map (fun ω => (Θ ω : ℝ)) = uniformMeasure 0 1)
    (hc : ConditionallyIIDWith μ X fun ω => coinKernel (Θ ω)) (n m : ℕ) :
    (μ[|{ω | ∀ i : Fin n, X i ω = true}]).real {ω | ∀ i : Fin m, X (n + i) ω = true} =
      (n + 1) / (n + m + 1) := by
  have h : IsPolyaUrn μ X fun _ => 1 :=
    isPolyaUrn_of_conditionallyIIDWith_coinKernel (fun _ => one_pos) hX
      (hlaw.trans betaMeasure_one_one.symm) hc
  rw [(h.cond_prefix fun _ : Fin n => true).word m fun _ => true,
    polyaWordProb_const_true (by positivity) (by simp)]
  simp only [card_univ, Fintype.card_fin, filter_true]
  ring

/-- The proportion of one colour in the urn started with one ball of each of two colours has a
uniform limit. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Bool}
    (h : IsPolyaUrn μ X fun _ => 1) :
    ∃ Θ : Ω → I, μ.map (fun ω => (Θ ω : ℝ)) = uniformMeasure 0 1 ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => urnProportion (fun _ => 1) X true n ω) atTop (𝓝 (Θ ω : ℝ)) := by
  obtain ⟨Θ, -, hlim, -, hlaw, -⟩ := h.exists_tendsto_betaMeasure
  exact ⟨Θ, hlaw.trans betaMeasure_one_one, hlim⟩

/-- The draws of a Pólya urn are not independent: with weights `1` for `true` and `2` for `false`,
the first draw is `true` with probability `1 / 3`, and the first two with probability `1 / 6`. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Bool}
    (h : IsPolyaUrn μ X fun b => cond b 1 2) :
    μ.real {ω | ∀ i : Fin 1, X i ω = true} = 1 / 3 ∧
      μ.real {ω | ∀ i : Fin 2, X i ω = true} = 1 / 6 := by
  rw [h.word 1 fun _ => true, h.word 2 fun _ => true, polyaWordProb_eq, polyaWordProb_eq]
  norm_num [ascPochhammer_succ_eval]

end TauCeti.Examples.PolyaUrn
