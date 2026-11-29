/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Basic
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.UniformOn
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Uniform measures on torus tilings

For `n₁, n₂ ≥ 1` and an attainable height change `(a, b)` (that is, `n₂ a + n₁ b ≤ n₁ n₂`), the
torus measure `μ^{(a,b)}_{n₁,n₂}` is the uniform measure on the configurations
`ω : TriEdge → Bool` whose edge set is an `n₁ × n₂` torus tiling with height change `(a, b)`.
There are finitely many of them, and at least one (the floor tiling), so it is a probability
measure. For `n ≥ 1` and `(s, t)` in the closed slope triangle
(`0 ≤ s`, `0 ≤ t`, `s + t ≤ 1`), `μ^{s,t}_n = μ^{(⌊ns⌋,⌊nt⌋)}_{n,n}` is defined because
`⌊ns⌋ + ⌊nt⌋ ≤ n`.

Translating a torus tiling gives a torus tiling with the same height change, so the torus
measures are invariant under all of `ℤ²`. Under `μ^{(a,b)}_{n₁,n₂}` the edge `(0, 1)` (of
direction `e₁` at the origin) has probability `a / n₁` and the edge `(0, 2)` probability `b / n₂`:
by invariance every edge `((x, 0), 1)` with `x ∈ [0, n₁)` has the same probability, and every
configuration in the support has exactly `a` of these edges. These are the two coordinates of the
slope of `μ^{(a,b)}_{n₁,n₂}`.

## Main definitions

* `TauCeti.torusConfigurations n₁ n₂ a b`: the configurations whose edge set is a torus tiling of
  the `n₁ × n₂` torus with height change `(a, b)`.
* `TauCeti.torusHeightMeasure n₁ n₂ a b`: the uniform measure `μ^{(a,b)}_{n₁,n₂}` on them.
* `TauCeti.torusMeasure n s t`: the measure `μ^{s,t}_n = μ^{(⌊ns⌋,⌊nt⌋)}_{n,n}`.

## Main statements

* `TauCeti.finite_torusConfigurations`, `TauCeti.torusConfigurations_nonempty_iff`: for
  `n₁, n₂ ≥ 1` there are finitely many such configurations, and some exist iff
  `n₂ a + n₁ b ≤ n₁ n₂`.
* `TauCeti.isProbabilityMeasure_torusHeightMeasure`, `TauCeti.isProbabilityMeasure_torusMeasure`:
  they are probability measures.
* `TauCeti.instVAddInvariantMeasureTorusHeightMeasure`,
  `TauCeti.instVAddInvariantMeasureTorusMeasure`: they are invariant under all of `ℤ²`.
* `TauCeti.torusHeightMeasure_real_edge_zero`, `TauCeti.torusHeightMeasure_real_edge_one`: the
  edges `(0, 1)` and `(0, 2)` have probabilities `a / n₁` and `b / n₂`.

## References

* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Section 5.4.
* R. Kenyon, A. Okounkov, S. Sheffield, *Dimers and amoebae*, Ann. of Math. 163 (2006),
  Section 2.2.2.
-/

public section

open MeasureTheory ProbabilityTheory Pointwise

namespace TauCeti

variable {M : Set TriEdge} {n₁ n₂ a b : ℕ}

/-! ### Translates of torus tilings -/

/-- **Translates of torus tilings are torus tilings.** -/
theorem IsTorusTiling.vadd (h : IsTorusTiling n₁ n₂ M) (w : ℤ × ℤ) :
    IsTorusTiling n₁ n₂ (w +ᵥ M) := by
  refine isTorusTiling_def.2 ⟨?_, ?_, ?_⟩
  · simpa using (isTiling_vadd_iff (R := Set.univ) w).2 h.isTiling
  · rw [vadd_vadd, add_comm, ← vadd_vadd, h.vadd_fst]
  · rw [vadd_vadd, add_comm, ← vadd_vadd, h.vadd_snd]

/-- **Translating a torus tiling keeps its height change.** -/
theorem IsTorusTiling.heightChange_vadd (h : IsTorusTiling n₁ n₂ M) (w : ℤ × ℤ) :
    heightChange n₁ n₂ (w +ᵥ M) = heightChange n₁ n₂ M := by
  classical
  have h₁ := h.card_filter_range_eq_heightChange_fst (-w.1) (-w.2)
  have h₂ := h.card_filter_range_eq_heightChange_snd (-w.1) (-w.2)
  refine Prod.ext ?_ ?_
  · rw [← h₁, heightChange_def]
    dsimp only
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, TriEdge.vadd_mk, Prod.neg_mk, Prod.mk_add_mk,
      add_zero]
  · rw [← h₂, heightChange_def]
    dsimp only
    refine congrArg Finset.card (Finset.filter_congr fun y _ => ?_)
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, TriEdge.vadd_mk, Prod.neg_mk, Prod.mk_add_mk,
      add_zero]

/-! ### Torus configurations -/

/-- The configurations `ω : TriEdge → Bool` whose edge set is a torus tiling of the `n₁ × n₂`
torus with height change `(a, b)`. -/
def torusConfigurations (n₁ n₂ a b : ℕ) : Set (TriEdge → Bool) :=
  {ω | IsTorusTiling n₁ n₂ {e | ω e = true} ∧ heightChange n₁ n₂ {e | ω e = true} = (a, b)}

theorem mem_torusConfigurations {ω : TriEdge → Bool} :
    ω ∈ torusConfigurations n₁ n₂ a b ↔
      IsTorusTiling n₁ n₂ {e | ω e = true} ∧ heightChange n₁ n₂ {e | ω e = true} = (a, b) :=
  Iff.rfl

/-- The torus configurations are invariant under all translations. -/
@[simp] theorem vadd_mem_torusConfigurations_iff (w : ℤ × ℤ) {ω : TriEdge → Bool} :
    w +ᵥ ω ∈ torusConfigurations n₁ n₂ a b ↔ ω ∈ torusConfigurations n₁ n₂ a b := by
  have key : ∀ (w : ℤ × ℤ) (ω : TriEdge → Bool), ω ∈ torusConfigurations n₁ n₂ a b →
      w +ᵥ ω ∈ torusConfigurations n₁ n₂ a b := fun w ω ⟨h, hc⟩ => by
    rw [mem_torusConfigurations, setOf_vadd_eq_true]
    exact ⟨h.vadd w, (h.heightChange_vadd w).trans hc⟩
  refine ⟨fun h => ?_, key w ω⟩
  simpa using key (-w) _ h

/-- **There are finitely many torus configurations** for `n₁, n₂ ≥ 1`. -/
theorem finite_torusConfigurations (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (a b : ℕ) :
    (torusConfigurations n₁ n₂ a b).Finite := by
  classical
  refine ((finite_setOf_isTorusTiling hn₁ hn₂).image fun M e => decide (e ∈ M)).subset ?_
  intro ω hω
  refine ⟨{e | ω e = true}, hω.1, ?_⟩
  funext e
  simp

/-- **Torus configurations exist exactly for the attainable height changes**:
`n₂ a + n₁ b ≤ n₁ n₂`. -/
theorem torusConfigurations_nonempty_iff (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    (torusConfigurations n₁ n₂ a b).Nonempty ↔ n₂ * a + n₁ * b ≤ n₁ * n₂ := by
  classical
  rw [← exists_isTorusTiling_heightChange_eq_iff hn₁ hn₂]
  refine ⟨fun ⟨ω, hω⟩ => ⟨_, hω⟩, fun ⟨M, hM⟩ => ⟨fun e => decide (e ∈ M), ?_⟩⟩
  have hset : {e | decide (e ∈ M) = true} = M := by
    ext e
    simp
  rw [mem_torusConfigurations, hset]
  exact hM

/-! ### Torus measures -/

/-- The torus measure `μ^{(a,b)}_{n₁,n₂}`: the uniform measure on the configurations whose edge set
is a torus tiling of the `n₁ × n₂` torus with height change `(a, b)`. -/
noncomputable def torusHeightMeasure (n₁ n₂ a b : ℕ) : Measure (TriEdge → Bool) :=
  uniformOn (torusConfigurations n₁ n₂ a b)

theorem torusHeightMeasure_def (n₁ n₂ a b : ℕ) :
    torusHeightMeasure n₁ n₂ a b = uniformOn (torusConfigurations n₁ n₂ a b) :=
  (rfl)

/-- **`μ^{(a,b)}_{n₁,n₂}` is a probability measure** for `n₁, n₂ ≥ 1` and
`n₂ a + n₁ b ≤ n₁ n₂`. -/
theorem isProbabilityMeasure_torusHeightMeasure (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hab : n₂ * a + n₁ * b ≤ n₁ * n₂) : IsProbabilityMeasure (torusHeightMeasure n₁ n₂ a b) :=
  isProbabilityMeasure_uniformOn (finite_torusConfigurations hn₁ hn₂ a b)
    ((torusConfigurations_nonempty_iff hn₁ hn₂).2 hab)

/-- The uniform measure on a finite set, evaluated on a measurable set, as a ratio of
cardinalities. -/
private theorem uniformOn_real_eq {s t : Set (TriEdge → Bool)} (hs : s.Finite)
    [DecidablePred (· ∈ t)] :
    (uniformOn s).real t = ((hs.toFinset.filter (· ∈ t)).card : ℝ) / hs.toFinset.card := by
  rw [measureReal_def, uniformOn, cond_apply hs.measurableSet,
    Measure.count_apply_finite _ hs, Measure.count_apply_finite _ (hs.inter_of_left t),
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  have : (hs.inter_of_left t).toFinset = hs.toFinset.filter (· ∈ t) := by
    ext ω
    simp
  simp [this]

/-- **The torus measures are invariant under all of `ℤ²`.** -/
instance instVAddInvariantMeasureTorusHeightMeasure (n₁ n₂ a b : ℕ) :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (torusHeightMeasure n₁ n₂ a b) := by
  classical
  refine ⟨fun w t _ => ?_⟩
  set s := torusConfigurations n₁ n₂ a b
  by_cases hs : s.Finite
  · have hpre : s ∩ (w +ᵥ ·) ⁻¹' t = (w +ᵥ ·) ⁻¹' (s ∩ t) := by
      ext ω
      simp [s]
    rw [torusHeightMeasure_def, uniformOn, cond_apply hs.measurableSet, cond_apply
      hs.measurableSet, hpre, Measure.count_apply_finite _ (hs.inter_of_left t)]
    have hfin : ((w +ᵥ ·) ⁻¹' (s ∩ t)).Finite := by
      rw [← hpre]
      exact hs.inter_of_left _
    rw [Measure.count_apply_finite _ hfin]
    congr 2
    have := Set.ncard_preimage_of_injective_subset_range (s := s ∩ t)
      (f := ((w +ᵥ ·) : (TriEdge → Bool) → TriEdge → Bool)) (AddAction.injective w)
      (fun ω _ => ⟨-w +ᵥ ω, vadd_neg_vadd w ω⟩)
    rw [Set.ncard_eq_toFinset_card _ hfin,
      Set.ncard_eq_toFinset_card _ (hs.inter_of_left t)] at this
    exact_mod_cast this
  · rw [torusHeightMeasure_def, uniformOn_eq_zero.2 (Or.inl hs)]
    rfl

/-- The event that a configuration contains the edge `e` is measurable. -/
theorem measurableSet_setOf_apply_eq_true (e : TriEdge) :
    MeasurableSet {ω : TriEdge → Bool | ω e = true} :=
  measurableSet_eq_fun (measurable_pi_apply e) measurable_const

/-- Translating the edge `e` to `w +ᵥ e` keeps its probability under `μ^{(a,b)}_{n₁,n₂}`. -/
theorem torusHeightMeasure_real_vadd_edge (w : ℤ × ℤ) (e : TriEdge) :
    (torusHeightMeasure n₁ n₂ a b).real {ω | ω (w +ᵥ e) = true} =
      (torusHeightMeasure n₁ n₂ a b).real {ω | ω e = true} := by
  rw [measureReal_def, measureReal_def, ← VAddInvariantMeasure.measure_preimage_vadd (-w)
    (measurableSet_setOf_apply_eq_true e) (μ := torusHeightMeasure n₁ n₂ a b)]
  congr 2
  ext ω
  simp

/-- Summing the probabilities of the edges `((x, 0), 1)`, `x ∈ [0, n₁)`, gives `a`. -/
private theorem sum_torusHeightMeasure_real_edge_zero (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hab : n₂ * a + n₁ * b ≤ n₁ * n₂) :
    ∑ x ∈ Finset.range n₁,
      (torusHeightMeasure n₁ n₂ a b).real {ω | ω ⟨((x : ℤ), 0), 0⟩ = true} = a := by
  classical
  have hs := finite_torusConfigurations hn₁ hn₂ a b
  have hne : (hs.toFinset.card : ℝ) ≠ 0 := by
    have := ((torusConfigurations_nonempty_iff hn₁ hn₂).2 hab)
    exact_mod_cast (Finset.card_pos.2 (hs.toFinset_nonempty.2 this)).ne'
  simp_rw [torusHeightMeasure_def, fun x : ℕ => uniformOn_real_eq hs
    (t := {ω : TriEdge → Bool | ω ⟨((x : ℤ), 0), 0⟩ = true}), ← Finset.sum_div]
  rw [div_eq_iff hne]
  have : ∀ ω ∈ hs.toFinset, ((Finset.range n₁).filter
      fun x : ℕ => ω ⟨((x : ℤ), 0), 0⟩ = true).card = a := fun ω hω => by
    have := congrArg Prod.fst ((Set.Finite.mem_toFinset hs).1 hω).2
    simpa [heightChange_def] using this
  have key : ∑ x ∈ Finset.range n₁,
      ((hs.toFinset.filter (· ∈ {ω : TriEdge → Bool | ω ⟨((x : ℤ), 0), 0⟩ = true})).card : ℝ) =
      ∑ ω ∈ hs.toFinset,
        (((Finset.range n₁).filter fun x : ℕ => ω ⟨((x : ℤ), 0), 0⟩ = true).card : ℝ) := by
    simp only [Finset.card_filter, Set.mem_ofPred_eq]
    push_cast
    exact Finset.sum_comm
  rw [key, Finset.sum_congr rfl fun ω hω => by rw [this ω hω]]
  simp [mul_comm]

/-- Summing the probabilities of the edges `((0, y), 2)`, `y ∈ [0, n₂)`, gives `b`. -/
private theorem sum_torusHeightMeasure_real_edge_one (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hab : n₂ * a + n₁ * b ≤ n₁ * n₂) :
    ∑ y ∈ Finset.range n₂,
      (torusHeightMeasure n₁ n₂ a b).real {ω | ω ⟨(0, (y : ℤ)), 1⟩ = true} = b := by
  classical
  have hs := finite_torusConfigurations hn₁ hn₂ a b
  have hne : (hs.toFinset.card : ℝ) ≠ 0 := by
    have := ((torusConfigurations_nonempty_iff hn₁ hn₂).2 hab)
    exact_mod_cast (Finset.card_pos.2 (hs.toFinset_nonempty.2 this)).ne'
  simp_rw [torusHeightMeasure_def, fun y : ℕ => uniformOn_real_eq hs
    (t := {ω : TriEdge → Bool | ω ⟨(0, (y : ℤ)), 1⟩ = true}), ← Finset.sum_div]
  rw [div_eq_iff hne]
  have : ∀ ω ∈ hs.toFinset, ((Finset.range n₂).filter
      fun y : ℕ => ω ⟨(0, (y : ℤ)), 1⟩ = true).card = b := fun ω hω => by
    have := congrArg Prod.snd ((Set.Finite.mem_toFinset hs).1 hω).2
    simpa [heightChange_def] using this
  have key : ∑ y ∈ Finset.range n₂,
      ((hs.toFinset.filter (· ∈ {ω : TriEdge → Bool | ω ⟨(0, (y : ℤ)), 1⟩ = true})).card : ℝ) =
      ∑ ω ∈ hs.toFinset,
        (((Finset.range n₂).filter fun y : ℕ => ω ⟨(0, (y : ℤ)), 1⟩ = true).card : ℝ) := by
    simp only [Finset.card_filter, Set.mem_ofPred_eq]
    push_cast
    exact Finset.sum_comm
  rw [key, Finset.sum_congr rfl fun ω hω => by rw [this ω hω]]
  simp [mul_comm]

/-- **The first slope coordinate of `μ^{(a,b)}_{n₁,n₂}`**: the edge `(0, 1)` of direction `e₁` at
the origin has probability `a / n₁`. -/
theorem torusHeightMeasure_real_edge_zero (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hab : n₂ * a + n₁ * b ≤ n₁ * n₂) :
    (torusHeightMeasure n₁ n₂ a b).real {ω | ω ⟨0, 0⟩ = true} = a / n₁ := by
  have h := sum_torusHeightMeasure_real_edge_zero hn₁ hn₂ hab
  have hx : ∀ x : ℕ, (torusHeightMeasure n₁ n₂ a b).real {ω | ω ⟨((x : ℤ), 0), 0⟩ = true} =
      (torusHeightMeasure n₁ n₂ a b).real {ω | ω ⟨0, 0⟩ = true} := fun x => by
    simpa using torusHeightMeasure_real_vadd_edge (n₁ := n₁) (n₂ := n₂) (a := a) (b := b)
      ((x : ℤ), 0) ⟨0, 0⟩
  simp only [hx, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [eq_div_iff (by positivity), mul_comm, h]

/-- **The second slope coordinate of `μ^{(a,b)}_{n₁,n₂}`**: the edge `(0, 2)` of direction `e₂` at
the origin has probability `b / n₂`. -/
theorem torusHeightMeasure_real_edge_one (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hab : n₂ * a + n₁ * b ≤ n₁ * n₂) :
    (torusHeightMeasure n₁ n₂ a b).real {ω | ω ⟨0, 1⟩ = true} = b / n₂ := by
  have h := sum_torusHeightMeasure_real_edge_one hn₁ hn₂ hab
  have hy : ∀ y : ℕ, (torusHeightMeasure n₁ n₂ a b).real {ω | ω ⟨(0, (y : ℤ)), 1⟩ = true} =
      (torusHeightMeasure n₁ n₂ a b).real {ω | ω ⟨0, 1⟩ = true} := fun y => by
    simpa using torusHeightMeasure_real_vadd_edge (n₁ := n₁) (n₂ := n₂) (a := a) (b := b)
      (0, (y : ℤ)) ⟨0, 1⟩
  simp only [hy, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [eq_div_iff (by positivity), mul_comm, h]

/-! ### The measures `μ^{s,t}_n` -/

/-- The torus measure `μ^{s,t}_n = μ^{(⌊ns⌋,⌊nt⌋)}_{n,n}` on the `n × n` torus. It is a probability
measure for `n ≥ 1` and `(s, t)` in the closed slope triangle
(`isProbabilityMeasure_torusMeasure`). -/
noncomputable def torusMeasure (n : ℕ) (s t : ℝ) : Measure (TriEdge → Bool) :=
  torusHeightMeasure n n ⌊n * s⌋₊ ⌊n * t⌋₊

theorem torusMeasure_def (n : ℕ) (s t : ℝ) :
    torusMeasure n s t = torusHeightMeasure n n ⌊n * s⌋₊ ⌊n * t⌋₊ :=
  (rfl)

/-- For `(s, t)` in the closed slope triangle, `⌊ns⌋ + ⌊nt⌋ ≤ n`. -/
theorem floor_mul_add_floor_mul_le {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ 1) : ⌊n * s⌋₊ + ⌊n * t⌋₊ ≤ n := by
  have h₁ := Nat.floor_le (a := (n : ℝ) * s) (by positivity)
  have h₂ := Nat.floor_le (a := (n : ℝ) * t) (by positivity)
  have : (n : ℝ) * s + n * t ≤ n := by nlinarith [n.cast_nonneg (α := ℝ)]
  exact_mod_cast (add_le_add h₁ h₂).trans this

/-- **`μ^{s,t}_n` is a probability measure** for `n ≥ 1` and `(s, t)` in the closed slope
triangle. -/
theorem isProbabilityMeasure_torusMeasure {n : ℕ} (hn : 0 < n) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t ≤ 1) : IsProbabilityMeasure (torusMeasure n s t) :=
  isProbabilityMeasure_torusHeightMeasure hn hn (by
    rw [← mul_add]
    exact Nat.mul_le_mul_left n (floor_mul_add_floor_mul_le hs ht hst))

/-- **The measures `μ^{s,t}_n` are invariant under all of `ℤ²`.** -/
instance instVAddInvariantMeasureTorusMeasure (n : ℕ) (s t : ℝ) :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (torusMeasure n s t) :=
  instVAddInvariantMeasureTorusHeightMeasure _ _ _ _

end TauCeti
