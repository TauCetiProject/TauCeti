/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.BorelIsomorphism
public import TauCeti.ModelTheory.RelationalConfiguration.OrderClass
public import TauCeti.ModelTheory.RelationalConfiguration.RankBounded

/-!
# Examples: the Friedman–Stanley obstruction

For an analytic class the obstruction is the contrapositive of the non-Borelness of Borel complete
isomorphism relations, whatever the rank: the class is an analytic subset of itself, so some level
is the whole class. In particular no rank on the coded graphs satisfies both hypotheses.

The lemma has content for classes that are not analytic, such as the coded strict well-orders
`wellOrderClass leSymb` on `ℕ`, with the order type as rank. Hypothesis (b) is the boundedness of
order types on analytic sets (`exists_type_lt_omega_one_of_analyticSet`). For (a): codes in
`wellOrderClass leSymb` are isomorphic exactly when they have the same type
(`isoSetoid_iff_type_eq`), so on the level `K_α` isomorphism is the union, over the countably many
types `γ ≤ α`, of the squares of the codes of type `γ`; each of these is empty or the trace of an
isomorphism class, which is Borel (`measurableSet_setOf_isoSetoid_left`). So the coded
well-orders are not Borel complete.
-/

universe u v

public section

open FirstOrder FirstOrder.Language MeasureTheory Ordinal TauCeti RelationalConfiguration Set

variable {L : Language.{u, v}} [L.IsRelational] [∀ n, Countable (L.Relations n)]

-- For an analytic class, hypothesis (b) makes some level `K_α` with `α < ω₁` the whole class.
example {K : Set (RelationalConfiguration L ℕ)} (hK : AnalyticSet K)
    (ρ : RelationalConfiguration L ℕ → Ordinal.{0})
    (hb : ∀ A ⊆ K, AnalyticSet A → ∃ α < ω₁, ∀ c ∈ A, ρ c ≤ α) :
    ∃ α < ω₁, K ∩ {c | ρ c ≤ α} = K := by
  obtain ⟨α, hα, hρ⟩ := hb K subset_rfl hK
  exact ⟨α, hα, inter_eq_left.2 hρ⟩

-- With `ρ = 0` every level is the whole class, and the obstruction says that a class whose
-- isomorphism relation is Borel is not Borel complete.
example {K : Set (RelationalConfiguration L ℕ)}
    (h : MeasurableSet {p : K × K | classIso K p.1 p.2}) : ¬ BorelComplete K := by
  refine not_borelComplete_of_rank_bounded (fun _ ↦ 0) (fun α _ ↦ ?_)
    fun _ _ _ ↦ ⟨0, omega_pos 1, fun _ _ ↦ le_rfl⟩
  rw [show K ∩ {_c | (0 : Ordinal.{0}) ≤ α} = K by simp]
  exact h

-- No rank on the coded graphs satisfies both hypotheses: they are Borel complete.
example (ρ : RelationalConfiguration Language.graph ℕ → Ordinal.{0}) :
    ¬ ((∀ α < ω₁, MeasurableSet {p : ↥(graphClass ∩ {c | ρ c ≤ α}) ×
        ↥(graphClass ∩ {c | ρ c ≤ α}) | classIso (graphClass ∩ {c | ρ c ≤ α}) p.1 p.2}) ∧
      ∀ A ⊆ graphClass, AnalyticSet A → ∃ α < ω₁, ∀ c ∈ A, ρ c ≤ α) :=
  fun h ↦ not_borelComplete_of_rank_bounded ρ h.1 h.2 borelComplete_graphClass

namespace TauCeti.Examples.RankBounded

/-- The rank of the well-order example: the order type of a coded strict well-order, `0` on the
other codes. -/
noncomputable def wellOrderRank (c : RelationalConfiguration Language.order ℕ) : Ordinal.{0} :=
  open Classical in
  if hc : c ∈ wellOrderClass leSymb then
    @Ordinal.type ℕ (codeRel leSymb c) (mem_wellOrderClass.1 hc)
  else 0

theorem wellOrderRank_of_mem {c : RelationalConfiguration Language.order ℕ}
    (hc : c ∈ wellOrderClass leSymb) :
    wellOrderRank c = @Ordinal.type ℕ (codeRel leSymb c) (mem_wellOrderClass.1 hc) := by
  simp [wellOrderRank, hc]

-- The coded strict well-orders on `ℕ` are not Borel complete.
example : ¬ BorelComplete (wellOrderClass (V := ℕ) (L := Language.order) leSymb) := by
  refine not_borelComplete_of_rank_bounded wellOrderRank (fun α hα ↦ ?_) fun A hAK hA ↦ ?_
  · set Kα := wellOrderClass (V := ℕ) (L := Language.order) leSymb ∩ {c | wellOrderRank c ≤ α}
    -- on `K_α`, isomorphism is equality of types
    have key (x y : Kα) : classIso Kα x y ↔ wellOrderRank x = wellOrderRank y := by
      rw [classIso_apply, isoSetoid_iff_type_eq x.prop.left y.prop.left,
        wellOrderRank_of_mem x.prop.left, wellOrderRank_of_mem y.prop.left]
    -- the codes of one type form the trace of an isomorphism class, or the empty set
    have hlev (γ : Ordinal.{0}) : MeasurableSet {x : Kα | wellOrderRank x = γ} := by
      by_cases h : ∃ x₀ : Kα, wellOrderRank x₀ = γ
      · obtain ⟨x₀, rfl⟩ := h
        have : {x : Kα | wellOrderRank x = wellOrderRank x₀} =
            Subtype.val ⁻¹' {d | isoSetoid Language.order ℕ x₀ d} := by
          ext x
          simp only [mem_ofPred_eq, mem_preimage, ← classIso_apply, key, eq_comm]
        rw [this]
        exact measurable_subtypeVal (measurableSet_setOf_isoSetoid_left _)
      · push Not at h
        simp [h]
    have hiso : {p : Kα × Kα | classIso Kα p.1 p.2} =
        ⋃ γ ∈ Iic α, {x : Kα | wellOrderRank x = γ} ×ˢ {x : Kα | wellOrderRank x = γ} := by
      ext p
      simp only [mem_ofPred_eq, key, mem_iUnion, mem_prod, mem_Iic, exists_prop]
      exact ⟨fun h ↦ ⟨_, p.snd.prop.right, h, rfl⟩, fun ⟨_, _, h1, h2⟩ ↦ h1.trans h2.symm⟩
    rw [hiso]
    have hcount : (Iic α).Countable := by
      rw [← insert_Iio]
      exact (Cardinal.countable_Iio_of_lt_omega_one hα).insert α
    exact MeasurableSet.biUnion hcount fun γ _ ↦ (hlev γ).prod (hlev γ)
  · obtain ⟨β, hβ, hb⟩ := exists_type_lt_omega_one_of_analyticSet hA hAK
    exact ⟨β, hβ, fun c hc ↦ (wellOrderRank_of_mem (hAK hc)).trans_le (hb c hc).le⟩

end TauCeti.Examples.RankBounded
