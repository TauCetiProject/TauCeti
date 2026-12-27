/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Analysis.MeanInequalities.LogSum
import TauCeti.Data.Finset.Pi
import TauCeti.InformationTheory.KullbackLeibler.KLFun
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Independence.Basic

/-!
# Entropy of a finite label

For a measure `μ` on `Ω` and a label `X : Ω → A` into a finite type, the label entropy is
`labelEntropy μ X = ∑ a, negMulLog (μ.real (X ⁻¹' {a}))`, with natural logarithms; values of
mass zero contribute zero. For a second label `Y : Ω → B`, the conditional entropy is
`condLabelEntropy μ X Y = ∑ a, ∑ b, p_ab * log (p_b / p_ab)`, where
`p_ab = μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b})` and `p_b = μ.real (Y ⁻¹' {b})`. Cells of mass zero
contribute zero through Mathlib's conventions `0 * x = 0` and `log 0 = 0`. No hypothesis on the
measurable structure of `Ω` (standard Borel, countably generated) is needed.

## Main results

* `TauCeti.labelEntropy_pair_eq_add`: the chain rule `H((X, Y)) = H(Y) + H(X | Y)` for the joint
  label `ω ↦ (X ω, Y ω)`, for a finite measure and a measurable `X`.
* `TauCeti.condLabelEntropy_pair_le_left`: `H(X | (Y, Z)) ≤ H(X | Y)` for a finite measure and
  measurable fibres of `Z`, with no measurability assumptions on `X` or `Y`.
* `TauCeti.condLabelEntropy_le_labelEntropy`: conditioning reduces entropy, `H(X | Y) ≤ H(X)`
  under a probability (or zero) measure when `Y` has measurable fibres.
* `TauCeti.labelEntropy_nonneg_le_log_card`: for a probability measure and a measurable `X`,
  `0 ≤ H(X) ≤ log |A|`.
* `TauCeti.labelEntropy_pair_of_indepFun`: independent labels have additive entropy.
* `TauCeti.labelEntropy_pair_le_add`: subadditivity, `H((X, Y)) ≤ H(X) + H(Y)` under a
  probability (or zero) measure for measurable labels.
* `TauCeti.labelEntropy_pair_eq_add_iff_indepFun`: conversely, under a probability (or zero)
  measure, measurable labels with `H((X, Y)) = H(X) + H(Y)` are independent
  (`TauCeti.indepFun_of_labelEntropy_pair_eq_add`).
* `TauCeti.labelEntropy_add_sub_pair_eq_sum_klFun`: under a probability (or zero) measure, the
  gap `H(X) + H(Y) - H((X, Y))` as a sum of cell terms `P_a Q_b klFun (p_ab / (P_a Q_b))`.
* `TauCeti.labelEntropy_comp_of_injective`: relabeling by an injection, in particular enlarging
  the alphabet by unused values, leaves the entropy unchanged.
* `ProbabilityTheory.IdentDistrib.labelEntropy_eq`: identically distributed labels on an
  alphabet with measurable singletons have the same entropy.
* `TauCeti.condLabelEntropy_self`: a label conditioned on itself has entropy zero.
* `TauCeti.labelEntropy_pair_pair_add_le`: `H(X, Y, Z) + H(Y) ≤ H(X, Y) + H(Y, Z)`
  under a finite measure when `X` and `Z` have measurable fibres.
* `TauCeti.labelEntropy_restrict_eq_pair`: the joint label on a finite set has the same
  entropy as the paired labels on two subsets that cover it.
* `TauCeti.labelEntropy_le_labelEntropy_pair` and `TauCeti.labelEntropy_restrict_mono`:
  monotonicity, `H(Y) ≤ H((X, Y))` and `H(X_S) ≤ H(X_T)` for `S ⊆ T`, under a finite measure.
* `TauCeti.labelEntropy_restrict_union_add_inter_le`: the entropy of `Finset.restrict` joint
  labels satisfies `H(S ∪ T) + H(S ∩ T) ≤ H(S) + H(T)` under a finite measure when the labels
  on `S \ T` and `T \ S` have measurable fibres.

Writing `p_ab`, `P_a`, `Q_b` for the masses of the cells `X ⁻¹' {a} ∩ Y ⁻¹' {b}` and of the
atoms `X ⁻¹' {a}`, `Y ⁻¹' {b}`, the gap `H(X) + H(Y) - H((X, Y))` is the sum over the cells of
`P_a Q_b * klFun (p_ab / (P_a Q_b))`, with Mathlib's `InformationTheory.klFun`
(`TauCeti.labelEntropy_add_sub_pair_eq_sum_klFun`). Each term is nonnegative and vanishes only
when `p_ab = P_a Q_b`, which is the equality case.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, Proposition 4.3, p. 106.
* T. Tao, The logarithmically averaged Chowla and Elliott conjectures for two-point
  correlations, Forum Math. Pi 4 (2016), arXiv:1509.05422, §3, (3.1)–(3.5).
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
  Cambridge University Press, 2025, §1.4 (Theorem 1.6 in the authors' online draft).
-/

public section

open MeasureTheory ProbabilityTheory Real InformationTheory

namespace TauCeti

variable {Ω A B C : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section Definitions

variable [Fintype A] [Fintype B]

/-- The Shannon entropy, in natural units, of a label `X : Ω → A` into a finite type under the
measure `μ`: the sum of `negMulLog` of the masses of the fibres of `X`. -/
noncomputable def labelEntropy (μ : Measure Ω) (X : Ω → A) : ℝ :=
  ∑ a, negMulLog (μ.real (X ⁻¹' {a}))

/-- The conditional entropy of the label `X` given the label `Y`: the sum over the cells
`X ⁻¹' {a} ∩ Y ⁻¹' {b}` of `p_ab * log (p_b / p_ab)`, where `p_ab` is the mass of the cell and
`p_b` the mass of `Y ⁻¹' {b}`. Cells of mass zero contribute zero. -/
noncomputable def condLabelEntropy (μ : Measure Ω) (X : Ω → A) (Y : Ω → B) : ℝ :=
  ∑ a, ∑ b, μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b}) *
    log (μ.real (Y ⁻¹' {b}) / μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b}))

theorem labelEntropy_def (μ : Measure Ω) (X : Ω → A) :
    labelEntropy μ X = ∑ a, negMulLog (μ.real (X ⁻¹' {a})) :=
  (rfl)

theorem condLabelEntropy_def (μ : Measure Ω) (X : Ω → A) (Y : Ω → B) :
    condLabelEntropy μ X Y = ∑ a, ∑ b, μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b}) *
      log (μ.real (Y ⁻¹' {b}) / μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b})) :=
  (rfl)

end Definitions

section Basic

variable [Fintype A] [Fintype B]

/-- A constant label has entropy zero under a probability measure (or the zero measure). -/
@[simp]
theorem labelEntropy_const [IsZeroOrProbabilityMeasure μ] (a₀ : A) :
    labelEntropy μ (fun _ : Ω ↦ a₀) = 0 := by
  classical
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases h : a₀ = a
  · obtain rfl | _ := eq_zero_or_isProbabilityMeasure (μ := μ) <;> simp [h]
  · simp [Set.preimage_const_of_notMem (Set.notMem_singleton_iff.mpr h)]

/-- Under the zero measure every label has entropy zero. -/
@[simp]
theorem labelEntropy_zero_measure (X : Ω → A) : labelEntropy (0 : Measure Ω) X = 0 := by
  simp [labelEntropy]

/-- Under a probability measure or the zero measure, the label entropy is nonnegative. -/
theorem labelEntropy_nonneg [IsZeroOrProbabilityMeasure μ] (X : Ω → A) :
    0 ≤ labelEntropy μ X :=
  Finset.sum_nonneg fun _ _ ↦ negMulLog_nonneg measureReal_nonneg measureReal_le_one

/-- Relabeling by an injection does not change the entropy. In particular, enlarging the
alphabet by values that the label does not take leaves the entropy unchanged. -/
theorem labelEntropy_comp_of_injective [Fintype C] (X : Ω → A) {e : A → C}
    (he : Function.Injective e) : labelEntropy μ (e ∘ X) = labelEntropy μ X := by
  classical
  unfold labelEntropy
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)) fun c _ hc ↦ ?_,
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Set.preimage_comp]
    rw [show e ⁻¹' {e a} = {a} from Set.ext fun _ ↦ he.eq_iff]
  · have : (e ∘ X) ⁻¹' {c} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦
      hc (Finset.mem_map.mpr ⟨X ω, Finset.mem_univ _, hω⟩)
    simp [this]

/-- Identically distributed labels on a finite alphabet with measurable singletons have the
same entropy, even when they live on different measure spaces. -/
theorem _root_.ProbabilityTheory.IdentDistrib.labelEntropy_eq [MeasurableSpace A]
    [MeasurableSingletonClass A] {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {X : Ω → A} {Y : Ω' → A} (h : IdentDistrib X Y μ ν) :
    labelEntropy μ X = labelEntropy ν Y := by
  simp only [labelEntropy_def, measureReal_def, h.measure_preimage_eq (measurableSet_singleton _)]

/-- The entropy of the joint label is the double sum over cells. -/
theorem labelEntropy_pair (μ : Measure Ω) (X : Ω → A) (Y : Ω → B) :
    labelEntropy μ (fun ω ↦ (X ω, Y ω)) =
      ∑ a, ∑ b, negMulLog (μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b})) := by
  simp only [labelEntropy, ← Set.singleton_prod_singleton, Set.mk_preimage_prod,
    Fintype.sum_prod_type]

/-- A label joined with itself has the same entropy: `H((X, X)) = H(X)`. -/
@[simp]
theorem labelEntropy_pair_self (μ : Measure Ω) (X : Ω → A) :
    labelEntropy μ (fun ω ↦ (X ω, X ω)) = labelEntropy μ X :=
  labelEntropy_comp_of_injective (e := fun a ↦ (a, a)) X fun _ _ h ↦ (Prod.mk.inj h).1

/-- A label conditioned on itself has conditional entropy zero. -/
@[simp]
theorem condLabelEntropy_self (μ : Measure Ω) (X : Ω → A) : condLabelEntropy μ X X = 0 := by
  classical
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases h : a = b
  · subst h
    simp only [Set.inter_self]
    rcases eq_or_ne (μ.real (X ⁻¹' {a})) 0 with h0 | h0
    · simp [h0]
    · simp [div_self h0]
  · simp [((Set.disjoint_singleton.mpr h).preimage X).inter_eq]

/-- Under the zero measure every conditional entropy is zero. -/
@[simp]
theorem condLabelEntropy_zero_measure (X : Ω → A) (Y : Ω → B) :
    condLabelEntropy (0 : Measure Ω) X Y = 0 := by
  simp [condLabelEntropy]

/-- A cell term `μ.real (s ∩ t) * log (μ.real t / μ.real (s ∩ t))` of a conditional entropy is
nonnegative, for every measure. -/
theorem measureReal_inter_mul_log_div_nonneg (μ : Measure Ω) (s t : Set Ω) :
    0 ≤ μ.real (s ∩ t) * log (μ.real t / μ.real (s ∩ t)) := by
  -- If `t` has infinite mass then `μ.real t = 0` and the term vanishes through `log 0 = 0`;
  -- otherwise `μ.real (s ∩ t) ≤ μ.real t`.
  rcases eq_or_ne (μ t) ⊤ with h | h
  · simp [measureReal_def, h]
  rcases (measureReal_nonneg (μ := μ) (s := s ∩ t)).eq_or_lt with h0 | h0
  · simp [← h0]
  exact mul_nonneg h0.le
    (log_nonneg ((one_le_div h0).mpr (measureReal_mono Set.inter_subset_right h)))

/-- The conditional entropy is nonnegative, for every measure. -/
theorem condLabelEntropy_nonneg (μ : Measure Ω) (X : Ω → A) (Y : Ω → B) :
    0 ≤ condLabelEntropy μ X Y :=
  Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
    measureReal_inter_mul_log_div_nonneg μ (X ⁻¹' {a}) (Y ⁻¹' {b})

/-- Conditioning on the joint label `(Y, Z)` cannot increase the conditional entropy of `X`
relative to conditioning on `Y`, for a finite measure and measurable fibres of `Z`.
This is the conditional form of Cover and Thomas, *Elements of Information Theory*, §2.6. -/
theorem condLabelEntropy_pair_le_left [Fintype C] [IsFiniteMeasure μ]
    (X : Ω → A) (Y : Ω → B) {Z : Ω → C} (hZ : ∀ c, MeasurableSet (Z ⁻¹' {c})) :
    condLabelEntropy μ X (fun ω ↦ (Y ω, Z ω)) ≤ condLabelEntropy μ X Y := by
  simp only [condLabelEntropy_def, Fintype.sum_prod_type, ← Set.singleton_prod_singleton,
    Set.mk_preimage_prod]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  let s := X ⁻¹' {a}
  let t := Y ⁻¹' {b}
  simp only [← Set.inter_assoc]
  set p : C → ℝ := fun c ↦ μ.real ((s ∩ t) ∩ Z ⁻¹' {c}) with p_def
  set q : C → ℝ := fun c ↦ μ.real (t ∩ Z ⁻¹' {c}) with q_def
  have hsum (S : Set Ω) : ∑ c, μ.real (S ∩ Z ⁻¹' {c}) = μ.real S := calc
    ∑ c, μ.real (S ∩ Z ⁻¹' {c}) = ∑ c, μ.real (Z ⁻¹' {c} ∩ S) :=
      Finset.sum_congr rfl fun c _ ↦ by rw [Set.inter_comm S]
    _ = μ.real S := sum_measureReal_preimage_singleton_inter hZ S
  have hp : ∑ c, p c = μ.real (s ∩ t) := by simpa only [p_def] using hsum (s ∩ t)
  have hq : ∑ c, q c = μ.real t := by simpa only [q_def] using hsum t
  have hpq (c : C) : p c ≤ q c :=
    measureReal_mono (Set.inter_subset_inter_left _ Set.inter_subset_right)
  have h := neg_le_neg (sum_mul_log_div_le_of_nonneg (s := Finset.univ) (a := p) (b := q)
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_nonneg)
    (fun c _ hc ↦ le_antisymm (hc ▸ hpq c) measureReal_nonneg))
  have hflip (x y : ℝ) : -(x * log (x / y)) = x * log (y / x) := by
    rw [← mul_neg, ← log_inv, inv_div]
  simpa only [← Finset.sum_neg_distrib, hflip, hp, hq] using h

/-- **Conditioning reduces entropy.** Under a probability measure (or the zero measure),
`H(X | Y) ≤ H(X)` if `Y` has measurable fibres, with no measurability assumption on `X`. -/
theorem condLabelEntropy_le_labelEntropy [IsZeroOrProbabilityMeasure μ] (X : Ω → A) {Y : Ω → B}
    (hY : ∀ b, MeasurableSet (Y ⁻¹' {b})) : condLabelEntropy μ X Y ≤ labelEntropy μ X := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure (μ := μ)
  · simp
  -- Conditioning on `Y` is conditioning on a constant label joined with `Y`.
  have h := condLabelEntropy_pair_le_left (μ := μ) X (fun _ ↦ ()) hY
  simpa [condLabelEntropy_def, labelEntropy_def, negMulLog, ← Set.singleton_prod_singleton,
    Set.mk_preimage_prod, Fintype.sum_prod_type] using h

end Basic

section Additivity

variable [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- **Chain rule.** For a finite measure and a measurable label `X`, the entropy of the joint
label is `H((X, Y)) = H(Y) + H(X | Y)`. -/
theorem labelEntropy_pair_eq_add [IsFiniteMeasure μ] {X : Ω → A} (hX : Measurable X)
    (Y : Ω → B) :
    labelEntropy μ (fun ω ↦ (X ω, Y ω)) = labelEntropy μ Y + condLabelEntropy μ X Y := by
  have hcell : ∀ a b, negMulLog (μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b})) =
      μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b}) * -log (μ.real (Y ⁻¹' {b})) +
        μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b}) *
          log (μ.real (Y ⁻¹' {b}) / μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b})) := fun a b ↦ by
    set p := μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b})
    set q := μ.real (Y ⁻¹' {b})
    rcases eq_or_ne p 0 with hp | hp
    · simp [hp]
    have hq : q ≠ 0 := by
      refine ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)) ?_)
      exact measureReal_mono Set.inter_subset_right
    rw [log_div hq hp, negMulLog]
    ring
  rw [labelEntropy_pair]
  simp only [hcell, Finset.sum_add_distrib]
  rw [labelEntropy_def, condLabelEntropy_def]
  congr 1
  -- Summing the cells over `a` recovers the mass of `Y ⁻¹' {b}`.
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_mul,
    sum_measureReal_preimage_singleton_inter (hX <| measurableSet_singleton ·) (Y ⁻¹' {b}),
    negMulLog]
  ring

/-- **Alphabet bound.** For a probability measure and a measurable label,
`0 ≤ H(X) ≤ log |A|`. -/
theorem labelEntropy_nonneg_le_log_card [IsProbabilityMeasure μ] {X : Ω → A}
    (hX : Measurable X) :
    0 ≤ labelEntropy μ X ∧ labelEntropy μ X ≤ log (Fintype.card A) := by
  refine ⟨labelEntropy_nonneg X, ?_⟩
  rcases isEmpty_or_nonempty A with hA | hA
  · simp [labelEntropy]
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hJ := concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : A ↦ (Fintype.card A : ℝ)⁻¹) (p := fun a ↦ μ.real (X ⁻¹' {a}))
    (fun _ _ ↦ inv_nonneg.mpr hn.le) (by simp [Finset.card_univ, hn.ne'])
    (fun _ _ ↦ Set.mem_Ici.mpr measureReal_nonneg)
  simp only [smul_eq_mul, ← Finset.mul_sum,
    sum_measureReal_preimage_singleton_eq_one (hX <| measurableSet_singleton ·), mul_one] at hJ
  rw [negMulLog, log_inv, neg_mul_neg] at hJ
  exact le_of_mul_le_mul_left hJ (inv_pos.mpr hn)

/-- **Independence.** If the measurable labels `X` and `Y` are independent under a probability
measure, the entropy of the joint label is `H((X, Y)) = H(X) + H(Y)`. -/
theorem labelEntropy_pair_of_indepFun [IsProbabilityMeasure μ] [MeasurableSpace B]
    [MeasurableSingletonClass B] {X : Ω → A} {Y : Ω → B} (hX : Measurable X)
    (hY : Measurable Y) (hXY : IndepFun X Y μ) :
    labelEntropy μ (fun ω ↦ (X ω, Y ω)) = labelEntropy μ X + labelEntropy μ Y := by
  have hcell : ∀ a b, μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b}) =
      μ.real (X ⁻¹' {a}) * μ.real (Y ⁻¹' {b}) := fun a b ↦ by
    simp only [measureReal_def, hXY.measure_inter_preimage_eq_mul _ _
      (measurableSet_singleton a) (measurableSet_singleton b), ENNReal.toReal_mul]
  rw [labelEntropy_pair, labelEntropy_def, labelEntropy_def]
  simp only [hcell, negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_measureReal_preimage_singleton_eq_one (hX <| measurableSet_singleton ·),
    sum_measureReal_preimage_singleton_eq_one (hY <| measurableSet_singleton ·),
    one_mul]

/-- **The subadditivity gap.** Under a probability measure (or the zero measure), for measurable
labels `X`, `Y` the gap `H(X) + H(Y) - H((X, Y))` is the sum over the cells of
`P_a Q_b klFun (p_ab / (P_a Q_b))`, where `p_ab`, `P_a`, `Q_b` are the masses of
`X ⁻¹' {a} ∩ Y ⁻¹' {b}`, `X ⁻¹' {a}` and `Y ⁻¹' {b}`. -/
theorem labelEntropy_add_sub_pair_eq_sum_klFun [IsZeroOrProbabilityMeasure μ] [MeasurableSpace B]
    [MeasurableSingletonClass B] {X : Ω → A} {Y : Ω → B} (hX : Measurable X) (hY : Measurable Y) :
    labelEntropy μ X + labelEntropy μ Y - labelEntropy μ (fun ω ↦ (X ω, Y ω)) =
      ∑ a, ∑ b, μ.real (X ⁻¹' {a}) * μ.real (Y ⁻¹' {b}) *
        klFun (μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b}) / (μ.real (X ⁻¹' {a}) * μ.real (Y ⁻¹' {b}))) := by
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure (μ := μ)
  · simp
  set p : A → B → ℝ := fun a b ↦ μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b})
  set P : A → ℝ := fun a ↦ μ.real (X ⁻¹' {a})
  set Q : B → ℝ := fun b ↦ μ.real (Y ⁻¹' {b})
  have hA : ∀ a, MeasurableSet (X ⁻¹' {a}) := fun a ↦ hX (measurableSet_singleton a)
  have hB : ∀ b, MeasurableSet (Y ⁻¹' {b}) := fun b ↦ hY (measurableSet_singleton b)
  have hrow : ∀ a, ∑ b, p a b = P a := fun a ↦ by
    simp only [p, P, Set.inter_comm (X ⁻¹' _)]
    exact sum_measureReal_preimage_singleton_inter hB _
  have hcol : ∀ b, ∑ a, p a b = Q b := fun b ↦ sum_measureReal_preimage_singleton_inter hA _
  have hPsum : ∑ a, P a = 1 := sum_measureReal_preimage_singleton_eq_one hA
  have hQsum : ∑ b, Q b = 1 := sum_measureReal_preimage_singleton_eq_one hB
  have e1 : ∑ a, ∑ b, p a b * log (P a) = ∑ a, P a * log (P a) := by
    simp_rw [← Finset.sum_mul, hrow]
  have e2 : ∑ a, ∑ b, p a b * log (Q b) = ∑ b, Q b * log (Q b) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol]
  have e3 : ∑ a, ∑ b, P a * Q b = 1 := by
    simp_rw [← Finset.mul_sum, hQsum, mul_one, hPsum]
  have hcell : ∀ a b, p a b * log (p a b) - p a b * log (P a) - p a b * log (Q b) - p a b +
      P a * Q b = P a * Q b * klFun (p a b / (P a * Q b)) := fun a b ↦ by
    rcases (show 0 ≤ p a b from measureReal_nonneg).eq_or_lt with h0 | hp
    · simp [← h0, klFun_zero]
    have hPa := (hp.trans_le (measureReal_mono Set.inter_subset_left)).ne'
    have hQb := (hp.trans_le (measureReal_mono Set.inter_subset_right)).ne'
    rw [mul_klFun_div (mul_ne_zero hPa hQb), log_mul hPa hQb]
    ring
  rw [labelEntropy_pair, labelEntropy_def, labelEntropy_def]
  -- `set` folds only syntactic occurrences, so it cannot abstract the masses under the sum
  -- binders; restate the goal through the local definitions `p`, `P`, `Q`.
  change ∑ a, negMulLog (P a) + ∑ b, negMulLog (Q b) - ∑ a, ∑ b, negMulLog (p a b) =
    ∑ a, ∑ b, P a * Q b * klFun (p a b / (P a * Q b))
  simp only [← hcell, Finset.sum_add_distrib, Finset.sum_sub_distrib, e1, e2, e3, hrow, hPsum,
    negMulLog, neg_mul, Finset.sum_neg_distrib]
  ring

/-- **Subadditivity.** Under a probability measure (or the zero measure), measurable labels
satisfy `H((X, Y)) ≤ H(X) + H(Y)`. -/
theorem labelEntropy_pair_le_add [IsZeroOrProbabilityMeasure μ] [MeasurableSpace B]
    [MeasurableSingletonClass B] {X : Ω → A} {Y : Ω → B} (hX : Measurable X) (hY : Measurable Y) :
    labelEntropy μ (fun ω ↦ (X ω, Y ω)) ≤ labelEntropy μ X + labelEntropy μ Y := by
  -- The gap is a sum of nonnegative cell terms `P Q klFun (p / (P Q))`.
  have hgap := labelEntropy_add_sub_pair_eq_sum_klFun (μ := μ) hX hY
  have hnn : 0 ≤ ∑ a, ∑ b, μ.real (X ⁻¹' {a}) * μ.real (Y ⁻¹' {b}) *
      klFun (μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b}) / (μ.real (X ⁻¹' {a}) * μ.real (Y ⁻¹' {b}))) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by positivity) (klFun_nonneg (by positivity))
  linarith

/-- **Equality in subadditivity.** Under a probability measure (or the zero measure), measurable
labels with `H((X, Y)) = H(X) + H(Y)` are independent. -/
theorem indepFun_of_labelEntropy_pair_eq_add [IsZeroOrProbabilityMeasure μ] [MeasurableSpace B]
    [MeasurableSingletonClass B] {X : Ω → A} {Y : Ω → B} (hX : Measurable X) (hY : Measurable Y)
    (h : labelEntropy μ (fun ω ↦ (X ω, Y ω)) = labelEntropy μ X + labelEntropy μ Y) :
    IndepFun X Y μ := by
  -- The cell gaps `P Q klFun (p / (P Q))` are nonnegative and sum to
  -- `H(X) + H(Y) - H((X, Y)) = 0`, so each vanishes.
  have hgap := labelEntropy_add_sub_pair_eq_sum_klFun (μ := μ) hX hY
  rw [h, sub_self] at hgap
  set p : A → B → ℝ := fun a b ↦ μ.real (X ⁻¹' {a} ∩ Y ⁻¹' {b})
  set P : A → ℝ := fun a ↦ μ.real (X ⁻¹' {a})
  set Q : B → ℝ := fun b ↦ μ.real (Y ⁻¹' {b})
  have hpP : ∀ a b, p a b ≤ P a := fun _ _ ↦ measureReal_mono Set.inter_subset_left
  have hpQ : ∀ a b, p a b ≤ Q b := fun _ _ ↦ measureReal_mono Set.inter_subset_right
  have hnn : ∀ a b, 0 ≤ P a * Q b * klFun (p a b / (P a * Q b)) := fun _ _ ↦
    mul_nonneg (by positivity) (klFun_nonneg (by positivity))
  refine Probability.indepFun_of_measureReal_preimage_singleton_inter_eq_mul hX hY fun a b ↦ ?_
  have hab := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnn a b).mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnn a b).mp
      hgap.symm a (Finset.mem_univ a)) b (Finset.mem_univ b)
  rcases eq_or_ne (P a * Q b) 0 with h0 | h0
  · have : 0 ≤ p a b := measureReal_nonneg
    rcases mul_eq_zero.mp h0 with h1 | h1 <;> rw [h0] <;> linarith [hpP a b, hpQ a b]
  · exact (div_eq_one_iff_eq h0).mp
      ((klFun_eq_zero_iff (by positivity)).mp ((mul_eq_zero.mp hab).resolve_left h0))

/-- **Equality in subadditivity.** Under a probability measure (or the zero measure), measurable
labels satisfy `H((X, Y)) = H(X) + H(Y)` exactly when they are independent. -/
theorem labelEntropy_pair_eq_add_iff_indepFun [IsZeroOrProbabilityMeasure μ] [MeasurableSpace B]
    [MeasurableSingletonClass B] {X : Ω → A} {Y : Ω → B} (hX : Measurable X)
    (hY : Measurable Y) :
    labelEntropy μ (fun ω ↦ (X ω, Y ω)) = labelEntropy μ X + labelEntropy μ Y ↔
      IndepFun X Y μ := by
  refine ⟨indepFun_of_labelEntropy_pair_eq_add hX hY, fun hXY ↦ ?_⟩
  obtain rfl | _ := eq_zero_or_isProbabilityMeasure (μ := μ)
  · simp
  · exact labelEntropy_pair_of_indepFun hX hY hXY

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- **Three-label submodularity.** Under a finite measure,
`H(X, Y, Z) + H(Y) ≤ H(X, Y) + H(Y, Z)` if `X` and `Z` have measurable fibres. -/
theorem labelEntropy_pair_pair_add_le [Fintype C] [IsFiniteMeasure μ]
    {X : Ω → A} (hX : ∀ a, MeasurableSet (X ⁻¹' {a})) (Y : Ω → B)
    {Z : Ω → C} (hZ : ∀ c, MeasurableSet (Z ⁻¹' {c})) :
    labelEntropy μ (fun ω ↦ (X ω, (Y ω, Z ω))) + labelEntropy μ Y ≤
      labelEntropy μ (fun ω ↦ (X ω, Y ω)) + labelEntropy μ (fun ω ↦ (Y ω, Z ω)) := by
  -- The discrete measurable space turns the fibre hypothesis into measurability for the chain rule.
  let : MeasurableSpace A := ⊤
  let : MeasurableSingletonClass A := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hXm : Measurable X := measurable_to_countable' hX
  rw [labelEntropy_pair_eq_add hXm (fun ω ↦ (Y ω, Z ω)), labelEntropy_pair_eq_add hXm Y]
  have hCond : condLabelEntropy μ X (fun ω ↦ (Y ω, Z ω)) ≤ condLabelEntropy μ X Y :=
    condLabelEntropy_pair_le_left X Y hZ
  linarith only [hCond]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- **Monotonicity.** Joining a label `X` to `Y` cannot decrease the entropy:
`H(Y) ≤ H((X, Y))` under a finite measure if `X` has measurable fibres. -/
theorem labelEntropy_le_labelEntropy_pair [IsFiniteMeasure μ] {X : Ω → A}
    (hX : ∀ a, MeasurableSet (X ⁻¹' {a})) (Y : Ω → B) :
    labelEntropy μ Y ≤ labelEntropy μ (fun ω ↦ (X ω, Y ω)) := by
  -- The discrete measurable space turns the fibre hypothesis into measurability for the chain rule.
  let : MeasurableSpace A := ⊤
  rw [labelEntropy_pair_eq_add (measurable_to_countable' hX) Y]
  exact le_add_of_nonneg_right (condLabelEntropy_nonneg μ X Y)

end Additivity

section JointLabels

variable {ι : Type*} {L : ι → Type*}

/-- The entropy of a joint label on `R` equals that of the paired labels on two subsets
`P` and `Q` that cover `R`. No measurability assumptions on the labels are needed. -/
theorem labelEntropy_restrict_eq_pair [DecidableEq ι] [∀ i, Fintype (L i)]
    (X : (i : ι) → Ω → L i) {P Q R : Finset ι} (hP : P ⊆ R) (hQ : Q ⊆ R) (hR : R ⊆ P ∪ Q) :
    labelEntropy μ (fun ω ↦ (P.restrict (fun i ↦ X i ω), Q.restrict (fun i ↦ X i ω))) =
      labelEntropy μ (fun ω ↦ R.restrict (fun i ↦ X i ω)) := by
  simpa only [Function.comp_def, Finset.restrict₂_def, Finset.restrict_def] using
    (labelEntropy_comp_of_injective (μ := μ) (fun ω ↦ R.restrict (fun i ↦ X i ω))
      (Finset.restrict₂_pair_injective hP hQ hR))

/-- The joint label of the empty subfamily is constant, so it has entropy zero under a probability
(or zero) measure. -/
@[simp]
theorem labelEntropy_restrict_empty [∀ i, Fintype (L i)] [IsZeroOrProbabilityMeasure μ]
    (X : (i : ι) → Ω → L i) :
    labelEntropy μ (fun ω ↦ (∅ : Finset ι).restrict (fun i ↦ X i ω)) = 0 := by
  -- A family indexed by the empty set `(∅ : Finset ι)` is unique, so the label is the constant
  -- `isEmptyElim`, which puts it in the form of `labelEntropy_const`.
  rw [show (fun ω ↦ (∅ : Finset ι).restrict (fun i ↦ X i ω)) = fun _ ↦ isEmptyElim from
    funext fun _ ↦ Subsingleton.elim _ _]
  exact labelEntropy_const _

/-- The joint label on the whole of a finite index type has the entropy of the full family. -/
@[simp]
theorem labelEntropy_restrict_univ [Fintype ι] [DecidableEq ι] [∀ i, Fintype (L i)]
    (X : (i : ι) → Ω → L i) :
    labelEntropy μ (fun ω ↦ (Finset.univ : Finset ι).restrict (fun i ↦ X i ω)) =
      labelEntropy μ (fun ω i ↦ X i ω) :=
  labelEntropy_comp_of_injective (fun ω i ↦ X i ω) (e := (Finset.univ : Finset ι).restrict)
    fun _ _ h ↦ funext fun i ↦ congrFun h ⟨i, Finset.mem_univ i⟩

/-- **Monotonicity.** Under a finite measure, the entropy of the joint label of a finite subfamily
does not decrease when the subfamily grows from `S` to `T`, if the joint label of `T \ S` has
measurable fibres. -/
theorem labelEntropy_restrict_mono [DecidableEq ι] [∀ i, Fintype (L i)] [IsFiniteMeasure μ]
    (X : (i : ι) → Ω → L i) {S T : Finset ι} (hST : S ⊆ T)
    (hX : ∀ a, MeasurableSet ((fun ω ↦ (T \ S).restrict (fun i ↦ X i ω)) ⁻¹' {a})) :
    labelEntropy μ (fun ω ↦ S.restrict (fun i ↦ X i ω)) ≤
      labelEntropy μ (fun ω ↦ T.restrict (fun i ↦ X i ω)) := by
  rw [← labelEntropy_restrict_eq_pair X Finset.sdiff_subset hST
    (Finset.sdiff_union_of_subset hST).ge]
  exact labelEntropy_le_labelEntropy_pair hX _

/-- Entropy is submodular on the finite subfamilies of `X` under a finite measure.
Only the joint labels of `S \ T` and `T \ S` need measurable fibres.
See Polyanskiy and Wu, *Information Theory: From Coding to Learning*, Theorem 1.6 (online draft). -/
theorem labelEntropy_restrict_union_add_inter_le [DecidableEq ι] [∀ i, Fintype (L i)]
    [IsFiniteMeasure μ] (X : (i : ι) → Ω → L i) (S T : Finset ι)
    (hS : ∀ a, MeasurableSet ((fun ω ↦ (S \ T).restrict (fun i ↦ X i ω)) ⁻¹' {a}))
    (hT : ∀ a, MeasurableSet ((fun ω ↦ (T \ S).restrict (fun i ↦ X i ω)) ⁻¹' {a})) :
    labelEntropy μ (fun ω ↦ (S ∪ T).restrict (fun i ↦ X i ω)) +
      labelEntropy μ (fun ω ↦ (S ∩ T).restrict (fun i ↦ X i ω)) ≤
      labelEntropy μ (fun ω ↦ S.restrict (fun i ↦ X i ω)) +
        labelEntropy μ (fun ω ↦ T.restrict (fun i ↦ X i ω)) := by
  let A := fun ω ↦ (S \ T).restrict (fun i ↦ X i ω)
  let B := fun ω ↦ (S ∩ T).restrict (fun i ↦ X i ω)
  let C := fun ω ↦ (T \ S).restrict (fun i ↦ X i ω)
  -- Decompose the labels into the left difference, the intersection and the right difference.
  have hCoverT : T ⊆ (S ∩ T) ∪ (T \ S) := by
    rw [Finset.union_comm, Finset.inter_comm, Finset.sdiff_union_inter]
  have hUnionSplit : labelEntropy μ (fun ω ↦ (A ω, (B ω, C ω))) =
      labelEntropy μ (fun ω ↦ (S ∪ T).restrict (fun i ↦ X i ω)) := calc
    _ = labelEntropy μ (fun ω ↦ (A ω, T.restrict (fun i ↦ X i ω))) := by
      have h := Finset.restrict₂_pair_injective («π» := L) Finset.inter_subset_right
        Finset.sdiff_subset hCoverT
      simpa only [Function.comp_def, Prod.map_apply, id_eq, B, C,
        Finset.restrict₂_def, Finset.restrict_def] using
        (labelEntropy_comp_of_injective (μ := μ)
          (fun ω ↦ (A ω, T.restrict (fun i ↦ X i ω))) (Function.injective_id.prodMap h))
    _ = _ := labelEntropy_restrict_eq_pair X (Finset.sdiff_subset.trans Finset.subset_union_left)
      Finset.subset_union_right (Finset.sdiff_union_self_eq_union (s := S) (t := T)).ge
  -- Apply three-label submodularity, which combines the chain rule with conditioning monotonicity.
  rw [← hUnionSplit,
    ← labelEntropy_restrict_eq_pair X Finset.sdiff_subset Finset.inter_subset_left
      (Finset.sdiff_union_inter S T).ge,
    ← labelEntropy_restrict_eq_pair X Finset.inter_subset_right Finset.sdiff_subset hCoverT]
  exact labelEntropy_pair_pair_add_le hS B hT

end JointLabels

end TauCeti
