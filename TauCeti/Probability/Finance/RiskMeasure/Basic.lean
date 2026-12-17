/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Analysis.Convex.Topology

/-!
# Monetary, convex and coherent risk measures and acceptance sets

A *position* is a function `X : Ω → ℝ` on a type `Ω` of scenarios, read as a discounted payoff,
so that larger is better. A *risk measure* is a function `ρ : (Ω → ℝ) → ℝ`, read as a capital
requirement.

## Main definitions

* `TauCeti.Finance.IsMonetaryRiskMeasure ρ`: `ρ` is antitone for the pointwise order and cash
  invariant, `ρ (X + m) = ρ X - m` for every constant `m`.
* `TauCeti.Finance.IsConvexRiskMeasure ρ`: a monetary risk measure that is convex.
* `TauCeti.Finance.IsCoherentRiskMeasure ρ`: a convex risk measure that is positively
  homogeneous, `ρ (t • X) = t * ρ X` for `t ≥ 0`.
* `TauCeti.Finance.acceptanceSet ρ`: the positions `X` with `ρ X ≤ 0`.
* `TauCeti.Finance.riskMeasureOf A`: the risk measure of a set `A` of positions,
  `X ↦ sInf {m | X + m ∈ A}`.

## Main results

* `TauCeti.Finance.IsMonetaryRiskMeasure.abs_sub_le`: a monetary risk measure is `1`-Lipschitz
  for the supremum distance, `|ρ X - ρ Y| ≤ c` whenever `|X ω - Y ω| ≤ c` for all `ω`; on a
  finite type it is `LipschitzWith 1` (`IsMonetaryRiskMeasure.lipschitzWith`) and continuous
  (`IsMonetaryRiskMeasure.continuous`).
* `TauCeti.Finance.IsMonetaryRiskMeasure.isLeast_setOf_add_const_mem_acceptanceSet` and
  `TauCeti.Finance.IsMonetaryRiskMeasure.riskMeasureOf_acceptanceSet`: `ρ X` is the least
  constant `m` that makes `X + m` acceptable, so `riskMeasureOf (acceptanceSet ρ) = ρ`.
* `TauCeti.Finance.IsCoherentRiskMeasure.map_zero` and
  `TauCeti.Finance.IsCoherentRiskMeasure.map_add_le_add`: a coherent risk measure vanishes at `0`
  and is subadditive; conversely `TauCeti.Finance.IsMonetaryRiskMeasure.isCoherentRiskMeasure`: a
  monetary risk measure that is positively homogeneous and subadditive is coherent.
* `TauCeti.Finance.convexOn_iff_convex_acceptanceSet`: a monetary risk measure is convex exactly
  when its acceptance set is convex.
* `TauCeti.Finance.homogeneous_iff_cone_acceptanceSet`: a monetary risk measure is positively
  homogeneous exactly when its acceptance set is a cone.
* `TauCeti.Finance.riskMeasureOf_isMonetary_and_acceptanceSet_eq`: on a finite type, a set `A`
  of positions that contains a constant, is closed under increase and makes every
  `{m | X + m ∈ A}` bounded below defines a monetary risk measure `riskMeasureOf A`, whose
  acceptance set is the closure of `A`. It is convex when `A` is convex
  (`TauCeti.Finance.isConvexRiskMeasure_riskMeasureOf`) and coherent when `A` is moreover a cone
  (`TauCeti.Finance.isCoherentRiskMeasure_riskMeasureOf`).
* `TauCeti.Finance.riskMeasureOf_Ici_zero` and
  `TauCeti.Finance.isCoherentRiskMeasure_neg_iInf`: the worst-case risk measure
  `X ↦ -⨅ ω, X ω` is the risk measure of the nonnegative positions, and on a finite nonempty type
  it is coherent.

Risk measures here are real valued, and monotonicity is for the pointwise order on all functions
`Ω → ℝ`. On an empty type every function is `0 = X + m`, so no function is a monetary risk
measure there.

## References

* H. Föllmer, A. Schied, *Convex and coherent risk measures*, in Encyclopedia of Quantitative
  Finance, Wiley, 2010, Definitions 2.1, 2.2 and 2.3, and §3, (3.1)–(3.5).
* P. Artzner, F. Delbaen, J.-M. Eber, D. Heath, *Coherent measures of risk*, Math. Finance 9
  (1999), 203–228, Definition 2.4 and Propositions 2.1 and 2.2.
-/

public section

open Set Filter Topology
open scoped Pointwise

namespace TauCeti.Finance

variable {Ω : Type*}

/-- A **monetary risk measure**: a function of positions that is antitone for the pointwise
order and cash invariant, `ρ (X + m) = ρ X - m` for every constant `m`. -/
def IsMonetaryRiskMeasure (ρ : (Ω → ℝ) → ℝ) : Prop :=
  Antitone ρ ∧ ∀ (X : Ω → ℝ) (m : ℝ), ρ (X + Function.const Ω m) = ρ X - m

/-- A **convex risk measure**: a monetary risk measure that is a convex function. -/
def IsConvexRiskMeasure (ρ : (Ω → ℝ) → ℝ) : Prop :=
  IsMonetaryRiskMeasure ρ ∧ ConvexOn ℝ Set.univ ρ

/-- A **coherent risk measure**: a convex risk measure that is positively homogeneous,
`ρ (t • X) = t * ρ X` for `t ≥ 0`. -/
def IsCoherentRiskMeasure (ρ : (Ω → ℝ) → ℝ) : Prop :=
  IsConvexRiskMeasure ρ ∧ ∀ t : ℝ, 0 ≤ t → ∀ X : Ω → ℝ, ρ (t • X) = t * ρ X

/-- The **acceptance set** of `ρ`: the positions `X` with `ρ X ≤ 0`, which need no added
capital. -/
def acceptanceSet (ρ : (Ω → ℝ) → ℝ) : Set (Ω → ℝ) :=
  {X | ρ X ≤ 0}

/-- The **risk measure of a set `A` of positions**: the infimum of the constants `m` with
`X + m ∈ A`. It is the junk value `0` when no constant or every constant works. -/
noncomputable def riskMeasureOf (A : Set (Ω → ℝ)) (X : Ω → ℝ) : ℝ :=
  sInf {m : ℝ | X + Function.const Ω m ∈ A}

variable {ρ : (Ω → ℝ) → ℝ} {A : Set (Ω → ℝ)} {X Y : Ω → ℝ}

/-- Unfolding `IsMonetaryRiskMeasure`. -/
theorem isMonetaryRiskMeasure_iff : IsMonetaryRiskMeasure ρ ↔
    Antitone ρ ∧ ∀ (X : Ω → ℝ) (m : ℝ), ρ (X + Function.const Ω m) = ρ X - m :=
  Iff.rfl

/-- Unfolding `IsConvexRiskMeasure`. -/
theorem isConvexRiskMeasure_iff :
    IsConvexRiskMeasure ρ ↔ IsMonetaryRiskMeasure ρ ∧ ConvexOn ℝ Set.univ ρ :=
  Iff.rfl

/-- Unfolding `IsCoherentRiskMeasure`. -/
theorem isCoherentRiskMeasure_iff : IsCoherentRiskMeasure ρ ↔
    IsConvexRiskMeasure ρ ∧ ∀ t : ℝ, 0 ≤ t → ∀ X : Ω → ℝ, ρ (t • X) = t * ρ X :=
  Iff.rfl

/-- A position is acceptable exactly when `ρ X ≤ 0`. -/
@[simp]
theorem mem_acceptanceSet : X ∈ acceptanceSet ρ ↔ ρ X ≤ 0 :=
  Iff.rfl

/-- Unfolding `riskMeasureOf`. -/
theorem riskMeasureOf_def (A : Set (Ω → ℝ)) (X : Ω → ℝ) :
    riskMeasureOf A X = sInf {m : ℝ | X + Function.const Ω m ∈ A} := by
  rw [riskMeasureOf]

namespace IsMonetaryRiskMeasure

/-- A monetary risk measure is antitone. -/
theorem antitone (hρ : IsMonetaryRiskMeasure ρ) : Antitone ρ :=
  hρ.1

/-- Cash invariance: adding the constant `m` lowers a monetary risk measure by `m`. -/
theorem map_add_const (hρ : IsMonetaryRiskMeasure ρ) (X : Ω → ℝ) (m : ℝ) :
    ρ (X + Function.const Ω m) = ρ X - m :=
  hρ.2 X m

/-- A monetary risk measure at a constant position: `ρ m = ρ 0 - m`. -/
theorem map_const (hρ : IsMonetaryRiskMeasure ρ) (m : ℝ) :
    ρ (Function.const Ω m) = ρ 0 - m := by
  simpa using hρ.map_add_const 0 m

/-- If `X ≤ Y + c` pointwise, then `ρ Y - c ≤ ρ X`. -/
theorem sub_le_of_le_add_const (hρ : IsMonetaryRiskMeasure ρ) {c : ℝ}
    (h : X ≤ Y + Function.const Ω c) : ρ Y - c ≤ ρ X :=
  hρ.map_add_const Y c ▸ hρ.antitone h

/-- A monetary risk measure is `1`-Lipschitz for the supremum distance: if
`|X ω - Y ω| ≤ c` for every `ω`, then `|ρ X - ρ Y| ≤ c`. -/
theorem abs_sub_le (hρ : IsMonetaryRiskMeasure ρ) {c : ℝ} (h : ∀ ω, |X ω - Y ω| ≤ c) :
    |ρ X - ρ Y| ≤ c := by
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · refine sub_le_comm.1 (hρ.sub_le_of_le_add_const fun ω => ?_)
    have := (abs_le.1 (h ω)).1
    simp only [Pi.add_apply, Function.const_apply]
    linarith
  · refine sub_le_comm.1 (hρ.sub_le_of_le_add_const fun ω => ?_)
    have := (abs_le.1 (h ω)).2
    simp only [Pi.add_apply, Function.const_apply]
    linarith

/-- On a finite type, a monetary risk measure is `1`-Lipschitz for the supremum distance. -/
theorem lipschitzWith [Fintype Ω] (hρ : IsMonetaryRiskMeasure ρ) : LipschitzWith 1 ρ :=
  LipschitzWith.of_le_add fun X Y =>
    sub_le_iff_le_add'.1 (le_abs_self _ |>.trans
      (hρ.abs_sub_le fun ω => Real.dist_eq (X ω) (Y ω) ▸ dist_le_pi_dist X Y ω))

/-- On a finite type, a monetary risk measure is continuous. -/
theorem continuous [Finite Ω] (hρ : IsMonetaryRiskMeasure ρ) : Continuous ρ :=
  have := Fintype.ofFinite Ω
  hρ.lipschitzWith.continuous

/-- A position plus a constant `m` is acceptable for a monetary risk measure exactly when
`ρ X ≤ m`. -/
theorem add_const_mem_acceptanceSet_iff (hρ : IsMonetaryRiskMeasure ρ) {m : ℝ} :
    X + Function.const Ω m ∈ acceptanceSet ρ ↔ ρ X ≤ m := by
  rw [mem_acceptanceSet, hρ.map_add_const, sub_nonpos]

/-- For a monetary risk measure, `ρ X` is the least constant `m` that makes `X + m`
acceptable. -/
theorem isLeast_setOf_add_const_mem_acceptanceSet (hρ : IsMonetaryRiskMeasure ρ) (X : Ω → ℝ) :
    IsLeast {m : ℝ | X + Function.const Ω m ∈ acceptanceSet ρ} (ρ X) := by
  have : {m : ℝ | X + Function.const Ω m ∈ acceptanceSet ρ} = Ici (ρ X) :=
    Set.ext fun _ => hρ.add_const_mem_acceptanceSet_iff
  exact this ▸ isLeast_Ici

/-- For a monetary risk measure, the constants that make `X + m` acceptable are bounded
below. -/
theorem bddBelow_setOf_add_const_mem_acceptanceSet (hρ : IsMonetaryRiskMeasure ρ) (X : Ω → ℝ) :
    BddBelow {m : ℝ | X + Function.const Ω m ∈ acceptanceSet ρ} :=
  (hρ.isLeast_setOf_add_const_mem_acceptanceSet X).bddBelow

/-- A monetary risk measure is the risk measure of its acceptance set. -/
theorem riskMeasureOf_acceptanceSet (hρ : IsMonetaryRiskMeasure ρ) :
    riskMeasureOf (acceptanceSet ρ) = ρ :=
  funext fun X => (hρ.isLeast_setOf_add_const_mem_acceptanceSet X).csInf_eq

/-- The acceptance set of a monetary risk measure contains a constant, namely `ρ 0`. -/
theorem const_mem_acceptanceSet (hρ : IsMonetaryRiskMeasure ρ) :
    Function.const Ω (ρ 0) ∈ acceptanceSet ρ := by
  simp [hρ.map_const]

/-- The acceptance set of a monetary risk measure is closed under increase. -/
theorem mem_acceptanceSet_of_le (hρ : IsMonetaryRiskMeasure ρ) (hX : X ∈ acceptanceSet ρ)
    (hXY : X ≤ Y) : Y ∈ acceptanceSet ρ :=
  (hρ.antitone hXY).trans hX

/-- On a finite type, the acceptance set of a monetary risk measure is closed. -/
theorem isClosed_acceptanceSet [Finite Ω] (hρ : IsMonetaryRiskMeasure ρ) :
    IsClosed (acceptanceSet ρ) :=
  isClosed_le hρ.continuous continuous_const

/-- A monetary risk measure that is positively homogeneous and subadditive is coherent. -/
theorem isCoherentRiskMeasure (hρ : IsMonetaryRiskMeasure ρ)
    (hsmul : ∀ t : ℝ, 0 ≤ t → ∀ X : Ω → ℝ, ρ (t • X) = t * ρ X)
    (hadd : ∀ X Y : Ω → ℝ, ρ (X + Y) ≤ ρ X + ρ Y) : IsCoherentRiskMeasure ρ := by
  refine ⟨⟨hρ, convex_univ, fun X _ Y _ a b ha hb _ => ?_⟩, hsmul⟩
  simpa only [smul_eq_mul, hsmul a ha, hsmul b hb] using hadd (a • X) (b • Y)

end IsMonetaryRiskMeasure

/-- A convex risk measure is monetary. -/
theorem IsConvexRiskMeasure.isMonetaryRiskMeasure (hρ : IsConvexRiskMeasure ρ) :
    IsMonetaryRiskMeasure ρ :=
  hρ.1

/-- A convex risk measure is a convex function. -/
theorem IsConvexRiskMeasure.convexOn (hρ : IsConvexRiskMeasure ρ) : ConvexOn ℝ Set.univ ρ :=
  hρ.2

namespace IsCoherentRiskMeasure

/-- A coherent risk measure is convex. -/
theorem isConvexRiskMeasure (hρ : IsCoherentRiskMeasure ρ) : IsConvexRiskMeasure ρ :=
  hρ.1

/-- A coherent risk measure is monetary. -/
theorem isMonetaryRiskMeasure (hρ : IsCoherentRiskMeasure ρ) : IsMonetaryRiskMeasure ρ :=
  hρ.1.1

/-- Positive homogeneity of a coherent risk measure. -/
theorem map_smul (hρ : IsCoherentRiskMeasure ρ) {t : ℝ} (ht : 0 ≤ t) (X : Ω → ℝ) :
    ρ (t • X) = t * ρ X :=
  hρ.2 t ht X

/-- A coherent risk measure vanishes at the zero position. -/
theorem map_zero (hρ : IsCoherentRiskMeasure ρ) : ρ 0 = 0 := by
  simpa using hρ.map_smul le_rfl (0 : Ω → ℝ)

/-- A coherent risk measure is subadditive. -/
theorem map_add_le_add (hρ : IsCoherentRiskMeasure ρ) (X Y : Ω → ℝ) :
    ρ (X + Y) ≤ ρ X + ρ Y := by
  -- Apply convexity at weights ½, ½ to 2 • X, 2 • Y, then use homogeneity.
  have h := hρ.1.2.2 (mem_univ ((2 : ℝ) • X)) (mem_univ ((2 : ℝ) • Y))
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul, smul_eq_mul,
    hρ.map_smul zero_le_two] at h
  linarith

end IsCoherentRiskMeasure

/-- A monetary risk measure is convex exactly when its acceptance set is convex. -/
theorem convexOn_iff_convex_acceptanceSet (hρ : IsMonetaryRiskMeasure ρ) :
    ConvexOn ℝ Set.univ ρ ↔ Convex ℝ (acceptanceSet ρ) := by
  refine ⟨fun h => by simpa [acceptanceSet] using h.convex_le 0, fun h => ?_⟩
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab => ?_⟩
  have hX := (hρ.add_const_mem_acceptanceSet_iff (X := X)).2 le_rfl
  have hY := (hρ.add_const_mem_acceptanceSet_iff (X := Y)).2 le_rfl
  have hcomb : a • (X + Function.const Ω (ρ X)) + b • (Y + Function.const Ω (ρ Y)) =
      a • X + b • Y + Function.const Ω (a * ρ X + b * ρ Y) := by
    ext ω
    simp only [Pi.add_apply, Pi.smul_apply, Function.const_apply, smul_eq_mul]
    ring
  have := h hX hY ha hb hab
  rwa [hcomb, hρ.add_const_mem_acceptanceSet_iff] at this

/-- If the acceptance set of a monetary risk measure is closed under multiplication by a
positive scalar `t`, then `ρ (t • X) ≤ t * ρ X`. -/
private theorem IsMonetaryRiskMeasure.map_smul_le (hρ : IsMonetaryRiskMeasure ρ) {t : ℝ}
    (hA : ∀ X ∈ acceptanceSet ρ, t • X ∈ acceptanceSet ρ) (X : Ω → ℝ) :
    ρ (t • X) ≤ t * ρ X := by
  have := hA _ ((hρ.add_const_mem_acceptanceSet_iff (X := X)).2 le_rfl)
  rwa [smul_add, Function.smul_const, smul_eq_mul, hρ.add_const_mem_acceptanceSet_iff] at this

/-- A monetary risk measure is positively homogeneous exactly when its acceptance set is a
cone. -/
theorem homogeneous_iff_cone_acceptanceSet (hρ : IsMonetaryRiskMeasure ρ) :
    (∀ t : ℝ, 0 ≤ t → ∀ X : Ω → ℝ, ρ (t • X) = t * ρ X) ↔
      ∀ t : ℝ, 0 ≤ t → ∀ X ∈ acceptanceSet ρ, t • X ∈ acceptanceSet ρ := by
  refine ⟨fun h t ht X hX => ?_, fun h t ht X => ?_⟩
  · rw [mem_acceptanceSet, h t ht]
    exact mul_nonpos_of_nonneg_of_nonpos ht hX
  rcases ht.eq_or_lt with rfl | ht
  · -- `ρ 0 ≤ 0` since `0 = 0 • ρ 0` is acceptable, and `ρ 0 ≥ 0` since `2 • ρ 0` is acceptable
    have h0 := h 0 le_rfl _ hρ.const_mem_acceptanceSet
    have h2 := h 2 zero_le_two _ hρ.const_mem_acceptanceSet
    rw [Function.smul_const, smul_eq_mul, mem_acceptanceSet, hρ.map_const] at h2
    rw [zero_smul, mem_acceptanceSet] at h0
    rw [zero_smul, zero_mul]
    linarith
  · refine le_antisymm (hρ.map_smul_le (h t ht.le) X) ?_
    have := hρ.map_smul_le (h t⁻¹ (inv_nonneg.2 ht.le)) (t • X)
    rw [inv_smul_smul₀ ht.ne'] at this
    rwa [← le_inv_mul_iff₀ ht]

section riskMeasureOf

/-- If `A` is closed under increase, so is the set of constants that make `X + m` lie in `A`. -/
private theorem add_const_mem_of_le (hmono : ∀ X ∈ A, ∀ Y : Ω → ℝ, X ≤ Y → Y ∈ A) {m n : ℝ}
    (hm : X + Function.const Ω m ∈ A) (hmn : m ≤ n) : X + Function.const Ω n ∈ A :=
  hmono _ hm _ fun ω => by simpa using hmn

/-- On a finite type, if `A` contains a constant and is closed under increase, then some
constant `m` brings every position `X` into `A`. -/
private theorem nonempty_setOf_add_const_mem [Finite Ω] (hconst : ∃ c : ℝ, Function.const Ω c ∈ A)
    (hmono : ∀ X ∈ A, ∀ Y : Ω → ℝ, X ≤ Y → Y ∈ A) (X : Ω → ℝ) :
    {m : ℝ | X + Function.const Ω m ∈ A}.Nonempty := by
  obtain ⟨c, hc⟩ := hconst
  obtain ⟨M, hM⟩ := (Set.finite_range fun ω => c - X ω).bddAbove
  refine ⟨M, hmono _ hc _ fun ω => ?_⟩
  have := hM (Set.mem_range_self ω)
  simp only [Function.const_apply, Pi.add_apply]
  linarith

/-- On a finite type, a set `A` of positions that contains a constant, makes every
`{m | X + m ∈ A}` bounded below and is closed under increase defines a monetary risk
measure. -/
theorem isMonetaryRiskMeasure_riskMeasureOf [Finite Ω]
    (hconst : ∃ c : ℝ, Function.const Ω c ∈ A)
    (hbdd : ∀ X : Ω → ℝ, BddBelow {m : ℝ | X + Function.const Ω m ∈ A})
    (hmono : ∀ X ∈ A, ∀ Y : Ω → ℝ, X ≤ Y → Y ∈ A) : IsMonetaryRiskMeasure (riskMeasureOf A) := by
  refine ⟨fun X Y hXY => csInf_le_csInf (hbdd Y) (nonempty_setOf_add_const_mem hconst hmono X)
    fun m hm => hmono _ hm _ (add_le_add_left hXY _), fun X m => ?_⟩
  have hset : {k : ℝ | X + Function.const Ω m + Function.const Ω k ∈ A} =
      {k : ℝ | X + Function.const Ω k ∈ A} + ({-m} : Set ℝ) := by
    ext k
    simp only [mem_ofPred_eq, add_singleton, image_add_right, neg_neg, mem_preimage]
    rw [add_assoc, add_comm (Function.const Ω m), Function.const_add]
  rw [riskMeasureOf_def, hset, csInf_add (nonempty_setOf_add_const_mem hconst hmono X) (hbdd X)
    (singleton_nonempty _) (bddBelow_singleton (a := -m)), csInf_singleton, riskMeasureOf_def,
    ← sub_eq_add_neg]

/-- Under the hypotheses of `isMonetaryRiskMeasure_riskMeasureOf`, the acceptance set of
`riskMeasureOf A` is the closure of `A`. -/
theorem acceptanceSet_riskMeasureOf [Finite Ω] (hconst : ∃ c : ℝ, Function.const Ω c ∈ A)
    (hbdd : ∀ X : Ω → ℝ, BddBelow {m : ℝ | X + Function.const Ω m ∈ A})
    (hmono : ∀ X ∈ A, ∀ Y : Ω → ℝ, X ≤ Y → Y ∈ A) :
    acceptanceSet (riskMeasureOf A) = closure A := by
  have hρ := isMonetaryRiskMeasure_riskMeasureOf hconst hbdd hmono
  refine Subset.antisymm (fun X hX => ?_) (closure_minimal (fun X hX => ?_)
    hρ.isClosed_acceptanceSet)
  · -- `X + ε ∈ A` for every `ε > 0`, and `X + ε → X` as `ε → 0`
    have hcont : Continuous fun ε : ℝ => X + Function.const Ω ε :=
      continuous_const.add (continuous_pi fun _ => continuous_id)
    have ht : Tendsto (fun ε : ℝ => X + Function.const Ω ε) (𝓝[>] 0) (𝓝 X) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    obtain ⟨m, hm, hmε⟩ := exists_lt_of_csInf_lt (nonempty_setOf_add_const_mem hconst hmono X)
      (lt_of_le_of_lt hX hε)
    exact add_const_mem_of_le hmono hm hmε.le
  · rw [mem_acceptanceSet, riskMeasureOf_def]
    exact csInf_le (hbdd X) (by simpa using hX)

/-- On a finite type, a set `A` of positions that contains a constant, makes every
`{m | X + m ∈ A}` bounded below and is closed under increase defines a monetary risk measure
`riskMeasureOf A`, whose acceptance set is the closure of `A`. -/
theorem riskMeasureOf_isMonetary_and_acceptanceSet_eq [Finite Ω]
    (hconst : ∃ c : ℝ, Function.const Ω c ∈ A)
    (hbdd : ∀ X : Ω → ℝ, BddBelow {m : ℝ | X + Function.const Ω m ∈ A})
    (hmono : ∀ X ∈ A, ∀ Y : Ω → ℝ, X ≤ Y → Y ∈ A) :
    IsMonetaryRiskMeasure (riskMeasureOf A) ∧ acceptanceSet (riskMeasureOf A) = closure A :=
  ⟨isMonetaryRiskMeasure_riskMeasureOf hconst hbdd hmono,
    acceptanceSet_riskMeasureOf hconst hbdd hmono⟩

/-- Under the hypotheses of `isMonetaryRiskMeasure_riskMeasureOf`, `riskMeasureOf A` is a convex
risk measure when `A` is convex. -/
theorem isConvexRiskMeasure_riskMeasureOf [Finite Ω] (hconst : ∃ c : ℝ, Function.const Ω c ∈ A)
    (hbdd : ∀ X : Ω → ℝ, BddBelow {m : ℝ | X + Function.const Ω m ∈ A})
    (hmono : ∀ X ∈ A, ∀ Y : Ω → ℝ, X ≤ Y → Y ∈ A) (hA : Convex ℝ A) :
    IsConvexRiskMeasure (riskMeasureOf A) := by
  have hρ := isMonetaryRiskMeasure_riskMeasureOf hconst hbdd hmono
  refine ⟨hρ, (convexOn_iff_convex_acceptanceSet hρ).2 ?_⟩
  rw [acceptanceSet_riskMeasureOf hconst hbdd hmono]
  exact hA.closure

/-- Under the hypotheses of `isMonetaryRiskMeasure_riskMeasureOf`, `riskMeasureOf A` is a
coherent risk measure when `A` is a convex cone. -/
theorem isCoherentRiskMeasure_riskMeasureOf [Finite Ω]
    (hconst : ∃ c : ℝ, Function.const Ω c ∈ A)
    (hbdd : ∀ X : Ω → ℝ, BddBelow {m : ℝ | X + Function.const Ω m ∈ A})
    (hmono : ∀ X ∈ A, ∀ Y : Ω → ℝ, X ≤ Y → Y ∈ A) (hA : Convex ℝ A)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ X ∈ A, t • X ∈ A) : IsCoherentRiskMeasure (riskMeasureOf A) := by
  have hρ := isConvexRiskMeasure_riskMeasureOf hconst hbdd hmono hA
  refine ⟨hρ, (homogeneous_iff_cone_acceptanceSet hρ.1).2 fun t ht X hX => ?_⟩
  rw [acceptanceSet_riskMeasureOf hconst hbdd hmono] at hX ⊢
  exact closure_mono (Set.smul_set_subset_iff.2 fun Y hY => hcone t ht Y hY)
    (smul_closure_subset t A (smul_mem_smul_set hX))

end riskMeasureOf

/-! ### The worst-case risk measure -/

/-- A constant `m` makes a position nonnegative exactly when `-m` is a lower bound of it. -/
private theorem mem_setOf_add_const_mem_Ici_zero {m : ℝ} :
    m ∈ {m : ℝ | X + Function.const Ω m ∈ Ici 0} ↔ ∀ ω, -m ≤ X ω := by
  simp only [mem_ofPred_eq, mem_Ici, Pi.le_def, Pi.zero_apply, Pi.add_apply, Function.const_apply]
  exact forall_congr' fun ω => by constructor <;> intro <;> linarith

/-- For a position bounded below on a nonempty type, the constants that make it nonnegative are
those at least `-⨅ ω, X ω`. -/
private theorem setOf_add_const_mem_Ici_zero [Nonempty Ω] (hX : BddBelow (range X)) :
    {m : ℝ | X + Function.const Ω m ∈ Ici 0} = Ici (-⨅ ω, X ω) := by
  ext m
  rw [mem_setOf_add_const_mem_Ici_zero, mem_Ici, neg_le, le_ciInf_iff hX]

/-- The worst-case risk measure `X ↦ -⨅ ω, X ω` is the risk measure of the nonnegative
positions. -/
theorem riskMeasureOf_Ici_zero (X : Ω → ℝ) : riskMeasureOf (Ici 0) X = -⨅ ω, X ω := by
  rw [riskMeasureOf_def]
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · -- On an empty type both sides are the junk value `0`.
    have huniv : {m : ℝ | X + Function.const Ω m ∈ Ici 0} = univ :=
      eq_univ_of_forall fun _ => by simp
    rw [huniv, Real.sInf_univ, Real.iInf_of_isEmpty, neg_zero]
  by_cases hX : BddBelow (range X)
  · rw [setOf_add_const_mem_Ici_zero hX, csInf_Ici]
  · -- A position unbounded below is made nonnegative by no constant; both sides are `0`.
    have hempty : {m : ℝ | X + Function.const Ω m ∈ Ici 0} = ∅ :=
      eq_empty_of_forall_notMem fun _ hm =>
        hX ⟨_, forall_mem_range.2 (mem_setOf_add_const_mem_Ici_zero.1 hm)⟩
    rw [hempty, Real.sInf_empty, Real.iInf_of_not_bddBelow hX, neg_zero]

/-- On a finite nonempty type, the worst-case risk measure `X ↦ -⨅ ω, X ω` is coherent. -/
theorem isCoherentRiskMeasure_neg_iInf [Finite Ω] [Nonempty Ω] :
    IsCoherentRiskMeasure fun X : Ω → ℝ => -⨅ ω, X ω := by
  have hbdd (X : Ω → ℝ) : BddBelow {m : ℝ | X + Function.const Ω m ∈ Ici 0} := by
    rw [setOf_add_const_mem_Ici_zero (Set.finite_range X).bddBelow]
    exact bddBelow_Ici
  have h := isCoherentRiskMeasure_riskMeasureOf (A := Ici (0 : Ω → ℝ)) ⟨0, by simp⟩ hbdd
    (fun _ hX _ hXY => le_trans hX hXY) (convex_Ici 0) fun _ ht _ hX =>
      mem_Ici.2 (smul_nonneg ht hX)
  simpa only [funext riskMeasureOf_Ici_zero] using h

end TauCeti.Finance
