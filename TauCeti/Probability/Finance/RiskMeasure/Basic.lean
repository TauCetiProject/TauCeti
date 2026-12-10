/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.Pi
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Monetary, convex and coherent risk measures

A *position* is a function `X : Ω → ℝ` on a set of scenarios, read as a discounted payoff, so
that larger is better. A *risk measure* `ρ : (Ω → ℝ) → ℝ` is read as a capital requirement: the
amount of cash that, added to a position, makes it acceptable. This file sets up the axioms of
such functionals and the correspondence between risk measures and their acceptance sets.

* `TauCeti.Finance.IsMonetaryRiskMeasure ρ`: `ρ` is antitone for the pointwise order and cash
  invariant, `ρ (X + m) = ρ X - m` for every constant `m`.
* `TauCeti.Finance.IsConvexRiskMeasure ρ`: moreover `ρ` is convex.
* `TauCeti.Finance.IsCoherentRiskMeasure ρ`: moreover `ρ (t • X) = t * ρ X` for `t ≥ 0`.
* `TauCeti.Finance.acceptanceSet ρ`: the positions `X` with `ρ X ≤ 0`.
* `TauCeti.Finance.riskMeasureOf A`: the least constant that makes a position belong to `A`,
  `X ↦ sInf {m | X + m ∈ A}`.

The main results are the following.

* A monetary risk measure is `1`-Lipschitz for the supremum distance
  (`TauCeti.Finance.IsMonetaryRiskMeasure.abs_sub_le`), hence continuous on a finite set, and it
  is recovered from its acceptance set: `X + m` is acceptable exactly when `ρ X ≤ m`
  (`TauCeti.Finance.IsMonetaryRiskMeasure.setOf_add_const_mem_acceptanceSet`), so
  `riskMeasureOf (acceptanceSet ρ) = ρ` (`TauCeti.Finance.riskMeasureOf_acceptanceSet`).
* A coherent risk measure vanishes at `0` and is subadditive, and a positively homogeneous,
  subadditive monetary risk measure is coherent
  (`TauCeti.Finance.IsCoherentRiskMeasure.of_map_add_le_add`).
* A monetary risk measure is convex exactly when its acceptance set is convex
  (`TauCeti.Finance.IsMonetaryRiskMeasure.convexOn_iff_convex_acceptanceSet`), and positively
  homogeneous exactly when its acceptance set is a cone
  (`TauCeti.Finance.IsMonetaryRiskMeasure.homogeneous_iff_cone_acceptanceSet`).
* For an upward closed set `A` of positions such that every `{m | X + m ∈ A}` is nonempty and
  bounded below, `riskMeasureOf A` is a monetary risk measure
  (`TauCeti.Finance.isMonetaryRiskMeasure_riskMeasureOf`), convex when `A` is convex and coherent
  when `A` is moreover a cone. On a finite set its acceptance set is the closure of `A`
  (`TauCeti.Finance.acceptanceSet_riskMeasureOf`).
* The worst-case risk measure `X ↦ -⨅ ω, X ω` on a finite nonempty set is coherent
  (`TauCeti.Finance.isCoherentRiskMeasure_neg_iInf`).

Risk measures here are real valued and monotone for the pointwise order on all functions
`Ω → ℝ`; no reference probability measure enters the axioms.

## References

* Hans Föllmer and Alexander Schied, *Convex and coherent risk measures*, survey of October 8,
  2008, Definitions 2.1–2.3 and §3, (3.1)–(3.5).
* Philippe Artzner, Freddy Delbaen, Jean-Marc Eber and David Heath, *Coherent measures of risk*,
  Mathematical Finance 9 (1999), Axioms T, S, PH and M, Definition 2.4 and Propositions 2.1
  and 2.2.
-/

public section

noncomputable section

open Set Filter Topology

namespace TauCeti.Finance

variable {Ω : Type*} {ρ : (Ω → ℝ) → ℝ} {A : Set (Ω → ℝ)} {X Y : Ω → ℝ} {m : ℝ}

/-! ### The axioms -/

/-- A **monetary risk measure** on positions `X : Ω → ℝ`: a functional that is antitone for the
pointwise order and cash invariant, `ρ (X + m) = ρ X - m` for every constant `m`. -/
structure IsMonetaryRiskMeasure (ρ : (Ω → ℝ) → ℝ) : Prop where
  /-- A position that is pointwise larger needs less capital. -/
  antitone : Antitone ρ
  /-- Adding cash `m` to a position lowers its capital requirement by `m`. -/
  map_add_const (X : Ω → ℝ) (m : ℝ) : ρ (X + Function.const Ω m) = ρ X - m

/-- A **convex risk measure**: a monetary risk measure that is a convex function. -/
structure IsConvexRiskMeasure (ρ : (Ω → ℝ) → ℝ) : Prop extends IsMonetaryRiskMeasure ρ where
  /-- The risk measure is convex. -/
  convexOn : ConvexOn ℝ univ ρ

/-- A **coherent risk measure**: a convex risk measure that is positively homogeneous,
`ρ (t • X) = t * ρ X` for every `t ≥ 0`. -/
structure IsCoherentRiskMeasure (ρ : (Ω → ℝ) → ℝ) : Prop extends IsConvexRiskMeasure ρ where
  /-- The risk measure is positively homogeneous. -/
  map_smul (t : ℝ) (ht : 0 ≤ t) (X : Ω → ℝ) : ρ (t • X) = t * ρ X

/-- The **acceptance set** of `ρ`: the positions that need no added capital, `ρ X ≤ 0`. -/
def acceptanceSet (ρ : (Ω → ℝ) → ℝ) : Set (Ω → ℝ) :=
  {X | ρ X ≤ 0}

@[simp]
theorem mem_acceptanceSet : X ∈ acceptanceSet ρ ↔ ρ X ≤ 0 :=
  (Iff.rfl)

/-! ### Monetary risk measures -/

namespace IsMonetaryRiskMeasure

variable (hρ : IsMonetaryRiskMeasure ρ)
include hρ

/-- Withdrawing cash `m` from a position raises its capital requirement by `m`. -/
theorem map_sub_const (X : Ω → ℝ) (m : ℝ) : ρ (X - Function.const Ω m) = ρ X + m := by
  have := hρ.map_add_const X (-m)
  rw [sub_neg_eq_add] at this
  rwa [sub_eq_add_neg, Function.const_neg]

/-- The capital requirement of a constant position `m` is `ρ 0 - m`. -/
theorem map_const (m : ℝ) : ρ (Function.const Ω m) = ρ 0 - m := by
  simpa using hρ.map_add_const 0 m

/-- Adding cash `m` makes `X` acceptable exactly when `m` covers the capital requirement. -/
theorem add_const_mem_acceptanceSet_iff :
    X + Function.const Ω m ∈ acceptanceSet ρ ↔ ρ X ≤ m := by
  simp [hρ.map_add_const]

/-- The constants that make `X` acceptable are exactly those at least `ρ X`; in particular the
capital requirement `ρ X` is the least of them. -/
theorem setOf_add_const_mem_acceptanceSet (X : Ω → ℝ) :
    {m : ℝ | X + Function.const Ω m ∈ acceptanceSet ρ} = Ici (ρ X) := by
  ext m
  exact hρ.add_const_mem_acceptanceSet_iff

/-- Adding its capital requirement makes a position acceptable. -/
theorem add_const_self_mem_acceptanceSet (X : Ω → ℝ) :
    X + Function.const Ω (ρ X) ∈ acceptanceSet ρ :=
  hρ.add_const_mem_acceptanceSet_iff.2 le_rfl

/-- The acceptance set of a monetary risk measure is upward closed. -/
theorem isUpperSet_acceptanceSet : IsUpperSet (acceptanceSet ρ) :=
  fun _ _ hXY hX => (hρ.antitone hXY).trans hX

/-- A monetary risk measure is `1`-Lipschitz for the supremum distance: if `X` and `Y` differ by
at most `c` at every scenario, their capital requirements differ by at most `c`. -/
theorem abs_sub_le {c : ℝ} (h : ∀ ω, |X ω - Y ω| ≤ c) : |ρ X - ρ Y| ≤ c := by
  have hX : X ≤ Y + Function.const Ω c := fun ω => by
    have := (abs_le.1 (h ω)).2
    simp only [Pi.add_apply, Function.const_apply]
    linarith
  have hY : Y ≤ X + Function.const Ω c := fun ω => by
    have := (abs_le.1 (h ω)).1
    simp only [Pi.add_apply, Function.const_apply]
    linarith
  have h₁ := hρ.antitone hX
  have h₂ := hρ.antitone hY
  rw [hρ.map_add_const] at h₁ h₂
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- On a finite set, a monetary risk measure is `1`-Lipschitz for the supremum distance. -/
theorem lipschitzWith [Fintype Ω] : LipschitzWith 1 ρ :=
  LipschitzWith.of_dist_le_mul fun X Y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact hρ.abs_sub_le fun ω => by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist X Y ω

/-- On a finite set, a monetary risk measure is continuous. -/
theorem continuous [Finite Ω] : Continuous ρ := by
  cases nonempty_fintype Ω
  exact hρ.lipschitzWith.continuous

/-- On a finite set, the acceptance set of a monetary risk measure is closed. -/
theorem isClosed_acceptanceSet [Finite Ω] : IsClosed (acceptanceSet ρ) :=
  isClosed_le hρ.continuous continuous_const

/-- A monetary risk measure is convex exactly when its acceptance set is convex. -/
theorem convexOn_iff_convex_acceptanceSet :
    ConvexOn ℝ univ ρ ↔ Convex ℝ (acceptanceSet ρ) := by
  refine ⟨fun h => by simpa [acceptanceSet] using h.convex_le 0, fun h => ⟨convex_univ, ?_⟩⟩
  intro X _ Y _ a b ha hb hab
  -- The convex combination of the acceptable positions `X + ρ X` and `Y + ρ Y` is acceptable.
  have hmem := h (hρ.add_const_self_mem_acceptanceSet X) (hρ.add_const_self_mem_acceptanceSet Y)
    ha hb hab
  have heq : a • (X + Function.const Ω (ρ X)) + b • (Y + Function.const Ω (ρ Y)) =
      a • X + b • Y + Function.const Ω (a * ρ X + b * ρ Y) := by
    ext; simp only [Pi.add_apply, Pi.smul_apply, Function.const_apply, smul_eq_mul]; ring
  rw [heq, hρ.add_const_mem_acceptanceSet_iff] at hmem
  simpa using hmem

/-- A monetary risk measure is positively homogeneous exactly when its acceptance set is a
cone. -/
theorem homogeneous_iff_cone_acceptanceSet :
    (∀ t : ℝ, 0 ≤ t → ∀ X : Ω → ℝ, ρ (t • X) = t * ρ X) ↔
      ∀ t : ℝ, 0 ≤ t → ∀ X ∈ acceptanceSet ρ, t • X ∈ acceptanceSet ρ := by
  refine ⟨fun h t ht X hX => ?_, fun h t ht X => ?_⟩
  · rw [mem_acceptanceSet, h t ht]
    exact mul_nonpos_of_nonneg_of_nonpos ht hX
  rcases ht.eq_or_lt with rfl | ht
  · -- `ρ 0 = 0`: the acceptable constant `ρ 0` gives `ρ 0 ≤ 2 ρ 0`, and `0 = 0 • X` is acceptable.
    have h₀ := hρ.add_const_self_mem_acceptanceSet 0
    have h₂ := h 2 zero_le_two _ h₀
    have h₃ := h 0 le_rfl _ h₀
    rw [smul_add, smul_zero, Function.smul_const, smul_eq_mul,
      hρ.add_const_mem_acceptanceSet_iff] at h₂
    rw [zero_smul, mem_acceptanceSet] at h₃
    rw [zero_smul, zero_mul]
    linarith
  · -- For `t > 0`, `X + m` is acceptable exactly when `t • X + t * m` is.
    have h₁ := h t ht.le _ (hρ.add_const_self_mem_acceptanceSet X)
    have h₂ := h t⁻¹ (inv_nonneg.2 ht.le) _ (hρ.add_const_self_mem_acceptanceSet (t • X))
    rw [smul_add, Function.smul_const, smul_eq_mul, hρ.add_const_mem_acceptanceSet_iff] at h₁
    rw [smul_add, inv_smul_smul₀ ht.ne', Function.smul_const, smul_eq_mul,
      hρ.add_const_mem_acceptanceSet_iff, inv_mul_eq_div, le_div_iff₀ ht] at h₂
    linarith

end IsMonetaryRiskMeasure

/-! ### Coherent risk measures -/

namespace IsCoherentRiskMeasure

variable (hρ : IsCoherentRiskMeasure ρ)
include hρ

/-- A coherent risk measure requires no capital for the zero position. -/
theorem map_zero : ρ 0 = 0 := by
  simpa using hρ.map_smul 0 le_rfl 0

/-- A coherent risk measure is subadditive: diversification does not increase risk. -/
theorem map_add_le_add (X Y : Ω → ℝ) : ρ (X + Y) ≤ ρ X + ρ Y := by
  have h := hρ.convexOn.2 (mem_univ X) (mem_univ Y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq : X + Y = (2 : ℝ) • ((1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y) := by
    rw [smul_add, smul_smul, smul_smul]; norm_num
  rw [heq, hρ.map_smul 2 zero_le_two]
  simp only [smul_eq_mul] at h
  linarith

omit hρ in
/-- A monetary risk measure that is positively homogeneous and subadditive is coherent. -/
theorem of_map_add_le_add (hρ : IsMonetaryRiskMeasure ρ)
    (hsmul : ∀ t : ℝ, 0 ≤ t → ∀ X : Ω → ℝ, ρ (t • X) = t * ρ X)
    (hadd : ∀ X Y : Ω → ℝ, ρ (X + Y) ≤ ρ X + ρ Y) : IsCoherentRiskMeasure ρ where
  toIsMonetaryRiskMeasure := hρ
  convexOn := ⟨convex_univ, fun X _ Y _ a b ha hb _ => by
    simpa [hsmul a ha, hsmul b hb] using hadd (a • X) (b • Y)⟩
  map_smul := hsmul

end IsCoherentRiskMeasure

/-! ### The risk measure of an acceptance set -/

/-- The **risk measure of a set `A` of positions**: the least constant that, added to a position,
makes it belong to `A`, `X ↦ sInf {m | X + m ∈ A}`. -/
def riskMeasureOf (A : Set (Ω → ℝ)) (X : Ω → ℝ) : ℝ :=
  sInf {m : ℝ | X + Function.const Ω m ∈ A}

theorem riskMeasureOf_def (A : Set (Ω → ℝ)) (X : Ω → ℝ) :
    riskMeasureOf A X = sInf {m : ℝ | X + Function.const Ω m ∈ A} :=
  (rfl)

/-- If adding `m` brings `X` into `A`, then `riskMeasureOf A X ≤ m`. -/
theorem riskMeasureOf_le (hbdd : BddBelow {m : ℝ | X + Function.const Ω m ∈ A})
    (h : X + Function.const Ω m ∈ A) : riskMeasureOf A X ≤ m :=
  csInf_le hbdd h

/-- A lower bound for every constant that brings `X` into `A` bounds `riskMeasureOf A X`. -/
theorem le_riskMeasureOf {m₀ : ℝ} (hne : {m : ℝ | X + Function.const Ω m ∈ A}.Nonempty)
    (h : ∀ m, X + Function.const Ω m ∈ A → m₀ ≤ m) : m₀ ≤ riskMeasureOf A X :=
  le_csInf hne h

/-- A monetary risk measure is the risk measure of its acceptance set. -/
theorem riskMeasureOf_acceptanceSet (hρ : IsMonetaryRiskMeasure ρ) :
    riskMeasureOf (acceptanceSet ρ) = ρ := by
  ext X
  rw [riskMeasureOf_def, hρ.setOf_add_const_mem_acceptanceSet, csInf_Ici]

section riskMeasureOf

variable (hne : ∀ X : Ω → ℝ, {m : ℝ | X + Function.const Ω m ∈ A}.Nonempty)
  (hbdd : ∀ X : Ω → ℝ, BddBelow {m : ℝ | X + Function.const Ω m ∈ A})

include hne hbdd

/-- The risk measure of a set of positions is cash invariant when every `{m | X + m ∈ A}` is
nonempty and bounded below. -/
theorem riskMeasureOf_add_const (X : Ω → ℝ) (k : ℝ) :
    riskMeasureOf A (X + Function.const Ω k) = riskMeasureOf A X - k := by
  refine le_antisymm ?_ ?_
  · refine le_sub_iff_add_le.2 (le_riskMeasureOf (hne X) fun m hm => ?_)
    refine le_sub_iff_add_le.1 (riskMeasureOf_le (hbdd _) ?_)
    rwa [add_assoc, Function.const_add, add_sub_cancel]
  · refine le_riskMeasureOf (hne _) fun m hm => ?_
    rw [add_assoc, Function.const_add] at hm
    linarith [riskMeasureOf_le (hbdd X) hm]

/-- The risk measure of an upward closed set `A` of positions is a monetary risk measure when
every `{m | X + m ∈ A}` is nonempty and bounded below. -/
theorem isMonetaryRiskMeasure_riskMeasureOf (hA : IsUpperSet A) :
    IsMonetaryRiskMeasure (riskMeasureOf A) where
  antitone X Y hXY := le_riskMeasureOf (hne X) fun _ hm =>
    riskMeasureOf_le (hbdd Y) (hA (add_le_add hXY le_rfl) hm)
  map_add_const := riskMeasureOf_add_const hne hbdd

/-- A position is acceptable for `riskMeasureOf A` exactly when adding any positive amount of
cash brings it into `A`. -/
theorem mem_acceptanceSet_riskMeasureOf_iff (hA : IsUpperSet A) :
    X ∈ acceptanceSet (riskMeasureOf A) ↔ ∀ ε > 0, X + Function.const Ω ε ∈ A := by
  refine ⟨fun h ε hε => ?_, fun h => ?_⟩
  · obtain ⟨m, hm, hmε⟩ := exists_lt_of_csInf_lt (hne X) (h.trans_lt hε)
    exact hA (add_le_add le_rfl fun _ => hmε.le) hm
  · rw [mem_acceptanceSet]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact riskMeasureOf_le (hbdd X) (h ε hε)

omit hne in
/-- Every position of `A` is acceptable for `riskMeasureOf A`. -/
theorem subset_acceptanceSet_riskMeasureOf : A ⊆ acceptanceSet (riskMeasureOf A) :=
  fun X hX => riskMeasureOf_le (hbdd X) (by simpa using hX)

/-- On a finite set, the acceptance set of the risk measure of an upward closed set `A` of
positions, with every `{m | X + m ∈ A}` nonempty and bounded below, is the closure of `A`. -/
theorem acceptanceSet_riskMeasureOf [Finite Ω] (hA : IsUpperSet A) :
    acceptanceSet (riskMeasureOf A) = closure A := by
  refine subset_antisymm (fun X hX => ?_) (closure_minimal
    (subset_acceptanceSet_riskMeasureOf hbdd)
    (isMonetaryRiskMeasure_riskMeasureOf hne hbdd hA).isClosed_acceptanceSet)
  -- `X` is the limit of `X + ε` as `ε → 0⁺`, and these positions lie in `A`.
  have hlim : Tendsto (fun ε : ℝ => X + Function.const Ω ε) (𝓝[>] 0) (𝓝 X) := by
    have : Continuous fun ε : ℝ => X + Function.const Ω ε :=
      continuous_const.add (continuous_pi fun _ => continuous_id)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall
    ((mem_acceptanceSet_riskMeasureOf_iff hne hbdd hA).1 hX))

/-- The risk measure of a convex upward closed set `A` of positions, with every
`{m | X + m ∈ A}` nonempty and bounded below, is a convex risk measure. -/
theorem isConvexRiskMeasure_riskMeasureOf (hA : IsUpperSet A) (hconv : Convex ℝ A) :
    IsConvexRiskMeasure (riskMeasureOf A) where
  toIsMonetaryRiskMeasure := isMonetaryRiskMeasure_riskMeasureOf hne hbdd hA
  convexOn := by
    refine (isMonetaryRiskMeasure_riskMeasureOf hne hbdd hA).convexOn_iff_convex_acceptanceSet.2
      fun X hX Y hY a b ha hb hab => ?_
    rw [mem_acceptanceSet_riskMeasureOf_iff hne hbdd hA] at hX hY ⊢
    intro ε hε
    have heq : a • X + b • Y + Function.const Ω ε =
        a • (X + Function.const Ω ε) + b • (Y + Function.const Ω ε) := by
      ext; simp only [Pi.add_apply, Pi.smul_apply, Function.const_apply, smul_eq_mul]
      linear_combination (-ε) * hab
    rw [heq]
    exact hconv (hX ε hε) (hY ε hε) ha hb hab

/-- The risk measure of a convex upward closed cone `A` of positions, with every
`{m | X + m ∈ A}` nonempty and bounded below, is a coherent risk measure. -/
theorem isCoherentRiskMeasure_riskMeasureOf (hA : IsUpperSet A) (hconv : Convex ℝ A)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ X ∈ A, t • X ∈ A) :
    IsCoherentRiskMeasure (riskMeasureOf A) where
  toIsConvexRiskMeasure := isConvexRiskMeasure_riskMeasureOf hne hbdd hA hconv
  map_smul := by
    refine (isMonetaryRiskMeasure_riskMeasureOf hne hbdd hA).homogeneous_iff_cone_acceptanceSet.2
      fun t ht X hX => ?_
    rw [mem_acceptanceSet_riskMeasureOf_iff hne hbdd hA] at hX ⊢
    intro ε hε
    rcases ht.eq_or_lt with rfl | ht
    · -- `0 = 0 • (X + 1)` lies in the cone `A`, and so does the larger `0 • X + ε`.
      refine hA (fun _ => ?_) (hcone 0 le_rfl _ (hX 1 one_pos))
      simpa using hε.le
    · have heq : t • X + Function.const Ω ε = t • (X + Function.const Ω (ε / t)) := by
        rw [smul_add, Function.smul_const, smul_eq_mul, mul_div_cancel₀ ε ht.ne']
      rw [heq]
      exact hcone t ht.le _ (hX _ (div_pos hε ht))

end riskMeasureOf

/-! ### The worst-case risk measure -/

/-- For a position bounded below on a nonempty set, the constants that make it nonnegative are
those at least `-⨅ ω, X ω`. -/
private theorem setOf_add_const_mem_Ici_zero [Nonempty Ω] (hX : BddBelow (range X)) :
    {m : ℝ | X + Function.const Ω m ∈ Ici 0} = Ici (-⨅ ω, X ω) := by
  ext m
  simp only [mem_ofPred_eq, mem_Ici, Pi.le_def, Pi.zero_apply, Pi.add_apply, Function.const_apply,
    neg_le, le_ciInf_iff hX]
  exact forall_congr' fun ω => by constructor <;> intro <;> linarith

/-- The worst-case risk measure `X ↦ -⨅ ω, X ω` is the risk measure of the nonnegative
positions. -/
theorem riskMeasureOf_Ici_zero (X : Ω → ℝ) : riskMeasureOf (Ici 0) X = -⨅ ω, X ω := by
  rw [riskMeasureOf_def]
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · -- On an empty set both sides are the junk value `0`.
    have huniv : {m : ℝ | X + Function.const Ω m ∈ Ici 0} = univ :=
      eq_univ_of_forall fun _ => by simp
    rw [huniv, Real.sInf_univ, Real.iInf_of_isEmpty, neg_zero]
  by_cases hX : BddBelow (range X)
  · rw [setOf_add_const_mem_Ici_zero hX, csInf_Ici]
  · -- A position unbounded below is made nonnegative by no constant; both sides are `0`.
    have hempty : {m : ℝ | X + Function.const Ω m ∈ Ici 0} = ∅ :=
      eq_empty_of_forall_notMem fun m hm =>
        hX ⟨-m, forall_mem_range.2 fun ω => by
          have hm : 0 ≤ X + Function.const Ω m := hm
          have := hm ω
          simp only [Pi.zero_apply, Pi.add_apply, Function.const_apply] at this
          linarith⟩
    rw [hempty, Real.sInf_empty, Real.iInf_of_not_bddBelow hX, neg_zero]

/-- On a finite nonempty set, the worst-case risk measure `X ↦ -⨅ ω, X ω` is coherent. -/
theorem isCoherentRiskMeasure_neg_iInf [Finite Ω] [Nonempty Ω] :
    IsCoherentRiskMeasure fun X : Ω → ℝ => -⨅ ω, X ω := by
  have hset (X : Ω → ℝ) := setOf_add_const_mem_Ici_zero (Set.finite_range X).bddBelow
  have h := isCoherentRiskMeasure_riskMeasureOf (A := Ici (0 : Ω → ℝ))
    (fun X => by rw [hset]; exact nonempty_Ici) (fun X => by rw [hset]; exact bddBelow_Ici)
    (IsUpperSet.Ici 0) (convex_Ici 0) fun _ ht _ hX => mem_Ici.2 (smul_nonneg ht hX)
  simpa only [funext riskMeasureOf_Ici_zero] using h

end TauCeti.Finance
