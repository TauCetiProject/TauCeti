/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Comparison
public import TauCeti.Probability.MarkovChain.RandomWalk

/-!
# Comparison of random walks on finite groups by words

Represent each target increment `a` by a random word of source increments with product `a`.
Starting at `x`, its partial products route the transition from `x` to `x * a`. Each occurrence
of a letter `s` traverses a fixed edge `(z, z * s)` from exactly one starting point. Under a
left-invariant measure, the resulting load is therefore controlled by the expected number of
occurrences of `s` weighted by word length. Identity steps need no bound since they contribute
zero to the Dirichlet form. Neither symmetry nor generation of the group is required.

## Main declarations

* `List.sum_count_consecutivePairs_scanl_mul` counts traversals over all starting points.
* `MeasureTheory.Measure.edgeLoad_multiplicativeWalk_wordPathFlow` evaluates the path load.
* `MeasureTheory.Measure.dirichletForm_multiplicativeWalk_le` and
  `MeasureTheory.Measure.spectralGap_multiplicativeWalk_le` compare walks using weighted words.
* `MeasureTheory.Measure.dirichletForm_multiplicativeWalk_le_of_word` and
  `MeasureTheory.Measure.spectralGap_multiplicativeWalk_le_of_word` use one word per increment.

The corresponding additive statements use partial sums and `additiveWalk`.

## References

* P. Diaconis and L. Saloff-Coste, *Comparison techniques for random walk on finite groups*,
  Annals of Probability 21 (1993), 2131–2156.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Corollary 13.24 and Remark 13.25.
* M. Dyer, L. A. Goldberg, M. Jerrum and R. Martin, *Markov chain comparison*,
  Probability Surveys 3 (2006), 89–111, Section 2.1 and Theorem 1.
-/

public section

variable {G : Type*}

namespace List

/-- The partial products start at the chosen point. -/
@[to_additive /-- The partial sums start at the chosen point. -/]
theorem head?_scanl_mul [Mul G] (x : G) (w : List G) :
    (w.scanl (· * ·) x).head? = some x :=
  head?_scanl

/-- Left cancellation recovers the letters from successive partial products. -/
@[to_additive /-- Left cancellation recovers the letters from successive partial sums. -/]
theorem scanl_mul_injective [Mul G] [IsLeftCancelMul G] (x : G) :
    Function.Injective (scanl (· * ·) x) := by
  intro w v h
  induction w generalizing x v with
  | nil => simpa using h.symm
  | cons t w ih =>
    cases v with
    | nil => simp at h
    | cons u v =>
      simp only [scanl_cons, cons.injEq, true_and] at h
      have htu := congrArg List.head? h
      simp only [head?_scanl_mul, Option.some.injEq, mul_right_inj] at htu
      subst u
      rw [ih _ h]

/-- The final partial product multiplies the starting point by the word product. -/
@[to_additive /-- The final partial sum adds the word sum to the starting point. -/]
theorem getLast?_scanl_mul [Monoid G] (x : G) (w : List G) :
    (w.scanl (· * ·) x).getLast? = some (x * w.prod) := by
  rw [getLast?_scanl]
  induction w generalizing x with
  | nil => simp
  | cons t w ih => rw [foldl_cons, ih, prod_cons, mul_assoc]

/-- A partial-product path has one edge per letter. -/
@[to_additive /-- A partial-sum path has one edge per letter. -/]
theorem consecutivePairs_scanl_mul_length [Mul G] (x : G) (w : List G) :
    (w.scanl (· * ·) x).consecutivePairs.length = w.length := by
  simp [consecutivePairs]

@[to_additive]
private theorem consecutivePairs_scanl_mul_cons [Mul G] (x t : G) (w : List G) :
    ((t :: w).scanl (· * ·) x).consecutivePairs =
      (x, x * t) :: (w.scanl (· * ·) (x * t)).consecutivePairs := by
  cases w <;> simp only [scanl_cons, scanl_nil, consecutivePairs_cons_cons]

/-- Each occurrence of a letter traverses a given translated edge from exactly one start. -/
@[to_additive /-- Each occurrence of a summand traverses a given edge from exactly one start. -/]
theorem sum_count_consecutivePairs_scanl_mul [Group G] [Fintype G] [DecidableEq G]
    (w : List G) (z s : G) :
    ∑ x : G, (w.scanl (· * ·) x).consecutivePairs.count (z, z * s) = w.count s := by
  induction w with
  | nil => simp [consecutivePairs]
  | cons t w ih =>
    simp only [consecutivePairs_scanl_mul_cons, count_cons, beq_iff_eq, Finset.sum_add_distrib]
    congr 1
    · exact (Fintype.sum_equiv (Equiv.mulRight t) _ (fun x =>
        (w.scanl (· * ·) x).consecutivePairs.count (z, z * s)) (fun _ => rfl)).trans ih
    · rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)]
      · simp
      · intro x _ hx
        simp [hx]

/-- Partial products form a chain if every letter gives an allowed step from every point. -/
@[to_additive /-- Partial sums form a chain if each summand gives an allowed step everywhere. -/]
theorem isChain_scanl_mul [Mul G] {R : G → G → Prop} (x : G) (w : List G)
    (h : ∀ s ∈ w, ∀ z, R z (z * s)) : (w.scanl (· * ·) x).IsChain R := by
  induction w generalizing x with
  | nil => simp
  | cons t w ih =>
    rw [scanl_cons, isChain_cons, head?_scanl_mul]
    exact ⟨by simpa using h t (by simp) x, ih _ fun s hs => h s (mem_cons_of_mem _ hs)⟩

end List

open ProbabilityTheory Kernel

namespace MeasureTheory.Measure

variable [Group G]

/-- Route a transition by translating the partial products of words for its increment. -/
@[to_additive addWordPathFlow
  /-- Route a transition by translating the partial sums of words for its increment. -/]
noncomputable def wordPathFlow (ν : G → List G →₀ ℝ) (x y : G) : List G →₀ ℝ :=
  (ν (x⁻¹ * y)).mapDomain (List.scanl (· * ·) x)

/-- The defining formula of `wordPathFlow`. -/
@[to_additive addWordPathFlow_apply /-- The defining formula of `addWordPathFlow`. -/]
theorem wordPathFlow_apply (ν : G → List G →₀ ℝ) (x y : G) :
    wordPathFlow ν x y = (ν (x⁻¹ * y)).mapDomain (List.scanl (· * ·) x) :=
  (rfl)

variable [MeasurableSpace G] [MeasurableMul₂ G]
  (μ μ' π : Measure G) [π.IsMulLeftInvariant]

@[to_additive]
private theorem real_singleton_eq_real_one_of_isMulLeftInvariant (x : G) :
    π.real {x} = π.real {1} := by
  simpa only [measureReal_def, Set.preimage_mul_left_singleton, inv_inv, mul_one] using
    congrArg ENNReal.toReal (measure_preimage_mul π x⁻¹ {1})

variable [MeasurableSingletonClass G]

@[to_additive additiveWalk_real_singleton]
private theorem multiplicativeWalk_real_singleton [SFinite μ] (x y : G) :
    (multiplicativeWalk μ x).real {y} = μ.real {x⁻¹ * y} := by
  rw [measureReal_def, multiplicativeWalk_apply' _ _ (measurableSet_singleton _),
    Set.preimage_mul_left_singleton, measureReal_def]

variable (ν : G → List G →₀ ℝ) (word : G → List G) (B : ℝ)
  (hν : ∀ a, 0 < μ'.real {a} →
    (∀ w ∈ (ν a).support, w.prod = a ∧ (∀ s ∈ w, 0 < μ.real {s}) ∧ 0 ≤ ν a w) ∧
      (ν a).sum (fun _ c => c) = 1)

include hν in
/-- Normalized weights on words in charged letters give a flow between the two walks. -/
@[to_additive isPathFlow_addWordPathFlow
  /-- Normalized weights on words in charged letters give a flow between walks. -/]
theorem isPathFlow_wordPathFlow [SFinite μ] [SFinite μ'] :
    IsPathFlow (multiplicativeWalk μ) π (multiplicativeWalk μ') π (wordPathFlow ν) := by
  classical
  rw [isPathFlow_iff]
  intro x y hxy
  rw [real_singleton_eq_real_one_of_isMulLeftInvariant, multiplicativeWalk_real_singleton] at hxy
  have hx := pos_of_mul_pos_left hxy measureReal_nonneg
  obtain ⟨hw, hsum⟩ := hν _ (pos_of_mul_pos_right hxy measureReal_nonneg)
  unfold wordPathFlow
  constructor
  · intro l hl
    obtain ⟨w, hw', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hl)
    obtain ⟨hp, hs, hc⟩ := hw w hw'
    rw [Finsupp.mapDomain_apply_of_injective (List.scanl_mul_injective x), isChainPath_iff]
    refine ⟨⟨List.head?_scanl_mul x w, ?_, List.isChain_scanl_mul x w ?_⟩, hc⟩
    · rw [List.getLast?_scanl_mul, hp, mul_inv_cancel_left]
    · intro s hsw z
      rw [real_singleton_eq_real_one_of_isMulLeftInvariant, multiplicativeWalk_real_singleton,
        inv_mul_cancel_left]
      exact mul_pos hx (hs s hsw)
  · rw [Finsupp.sum_mapDomain_index_inj (List.scanl_mul_injective x)]
    exact hsum

variable [Fintype G] [DecidableEq G]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSingletonClass G] in
@[to_additive sum_addWordPathFlow_count]
private theorem sum_wordPathFlow_count (a z s : G) :
    ∑ x, (wordPathFlow ν x (x * a)).sum (fun l c =>
      c * (l.consecutivePairs.count (z, z * s) : ℝ) * (l.consecutivePairs.length : ℝ)) =
    (ν a).sum (fun w c => c * ((w.count s : ℝ) * (w.length : ℝ))) := by
  simp only [wordPathFlow, inv_mul_cancel_left,
    Finsupp.sum_mapDomain_index_inj (List.scanl_mul_injective _),
    List.consecutivePairs_scanl_mul_length]
  unfold Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum,
    List.sum_count_consecutivePairs_scanl_mul, mul_assoc]

/-- The load of a translated edge is its starting mass times the length-weighted letter count
averaged over target increments and words. -/
@[to_additive edgeLoad_additiveWalk_addWordPathFlow
  /-- The load of a translated edge is its starting mass times the length-weighted
  letter count averaged over target increments and words. -/]
theorem edgeLoad_multiplicativeWalk_wordPathFlow [SFinite μ'] (z s : G) :
    edgeLoad (multiplicativeWalk μ') π (wordPathFlow ν) z (z * s) =
      π.real {1} * ∑ a, μ'.real {a} *
        (ν a).sum (fun w c => c * ((w.count s : ℝ) * (w.length : ℝ))) := by
  rw [edgeLoad_def]
  -- Exchange the sums over increments and starting points, then put y = x * a.
  simp_rw [← sum_wordPathFlow_count ν _ z s, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun a => ?_
  rw [Equiv.coe_mulLeft, multiplicativeWalk_real_singleton, inv_mul_cancel_left,
    real_singleton_eq_real_one_of_isMulLeftInvariant π x, mul_assoc]

variable (hB : ∀ s, s ≠ 1 → 0 < μ.real {s} →
    ∑ a, μ'.real {a} * (ν a).sum (fun w c => c * ((w.count s : ℝ) * (w.length : ℝ))) ≤
      B * μ.real {s})

include hν hB in
/-- Diaconis–Saloff-Coste comparison of Dirichlet forms by weighted words. -/
@[to_additive dirichletForm_additiveWalk_le
  /-- Comparison of Dirichlet forms on an additive group by weighted words. -/]
theorem dirichletForm_multiplicativeWalk_le [SFinite μ] [SFinite μ'] (f : G → ℝ) :
    (multiplicativeWalk μ').dirichletForm π f ≤ B * (multiplicativeWalk μ).dirichletForm π f := by
  refine dirichletForm_le_of_edgeLoad_le (isPathFlow_wordPathFlow μ μ' π ν hν) ?_ f
  intro z y hne hpos
  obtain ⟨s, rfl⟩ := (Equiv.mulLeft z).surjective y
  rw [Equiv.coe_mulLeft, real_singleton_eq_real_one_of_isMulLeftInvariant,
    multiplicativeWalk_real_singleton, inv_mul_cancel_left] at hpos ⊢
  rw [edgeLoad_multiplicativeWalk_wordPathFlow, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left
    (hB s (by rintro rfl; simp at hne) (pos_of_mul_pos_right hpos measureReal_nonneg))
    measureReal_nonneg

private theorem spectralGap_le_mul_of_dirichletForm_le {S : Type*} [Fintype S]
    [MeasurableSpace S] {κ κ' : Kernel S S} {π : Measure S} {B : ℝ}
    (hE : ∀ f, κ'.dirichletForm π f ≤ B * κ.dirichletForm π f) :
    κ'.spectralGap π ≤ B * κ.spectralGap π := by
  rcases lt_trichotomy B 0 with hB | rfl | hB
  · obtain ⟨hform, hform'⟩ := dirichletForms_eq_zero_of_neg hB hE
    rw [spectralGap_eq_zero_of_forall_dirichletForm_eq_zero hform,
      spectralGap_eq_zero_of_forall_dirichletForm_eq_zero hform', mul_zero]
  · have hform' (f : S → ℝ) : κ'.dirichletForm π f = 0 :=
      le_antisymm (by simpa using hE f) (κ'.dirichletForm_nonneg π f)
    rw [spectralGap_eq_zero_of_forall_dirichletForm_eq_zero hform', zero_mul]
  · by_cases h : ∃ f : S → ℝ, Var[f; π] ≠ 0
    · refine (div_le_iff₀' hB).mp (le_spectralGap h fun f hf => ?_)
      have hV : 0 < Var[f; π] := (variance_nonneg f π).lt_of_ne' hf
      refine (div_le_div_of_nonneg_right (spectralGap_le_dirichletForm_div_variance hf) hB.le).trans
        ?_
      rw [div_div, div_le_div_iff₀ (mul_pos hV hB) hV]
      calc κ'.dirichletForm π f * Var[f; π]
          ≤ (B * κ.dirichletForm π f) * Var[f; π] := mul_le_mul_of_nonneg_right (hE f) hV.le
        _ = κ.dirichletForm π f * (Var[f; π] * B) := by ring
    · push Not at h
      rw [spectralGap_eq_zero_of_forall_variance_eq_zero h,
        spectralGap_eq_zero_of_forall_variance_eq_zero h, mul_zero]

include hν hB in
/-- Diaconis–Saloff-Coste comparison of spectral gaps by weighted words. -/
@[to_additive spectralGap_additiveWalk_le
  /-- Comparison of spectral gaps on an additive group by weighted words. -/]
theorem spectralGap_multiplicativeWalk_le [SFinite μ] [SFinite μ'] :
    (multiplicativeWalk μ').spectralGap π ≤ B * (multiplicativeWalk μ).spectralGap π :=
  spectralGap_le_mul_of_dirichletForm_le (dirichletForm_multiplicativeWalk_le μ μ' π ν B hν hB)

variable (hw : ∀ a, 0 < μ'.real {a} → (word a).prod = a ∧ ∀ s ∈ word a, 0 < μ.real {s})
  (hbound : ∀ s, s ≠ 1 → 0 < μ.real {s} →
    ∑ a, μ'.real {a} * (((word a).count s : ℝ) * ((word a).length : ℝ)) ≤ B * μ.real {s})

include hw hbound in
/-- Compare Dirichlet forms using a single word for each target increment. -/
@[to_additive dirichletForm_additiveWalk_le_of_word
  /-- Compare Dirichlet forms using one sum for each target increment. -/]
theorem dirichletForm_multiplicativeWalk_le_of_word [SFinite μ] [SFinite μ'] (f : G → ℝ) :
    (multiplicativeWalk μ').dirichletForm π f ≤ B * (multiplicativeWalk μ).dirichletForm π f := by
  refine dirichletForm_multiplicativeWalk_le μ μ' π (fun a => Finsupp.single (word a) 1) B
    (fun a ha => ?_) ?_ f
  · simpa using hw a ha
  · simpa using hbound

include hw hbound in
/-- Compare spectral gaps using a single word for each target increment. -/
@[to_additive spectralGap_additiveWalk_le_of_word
  /-- Compare spectral gaps using one sum for each target increment. -/]
theorem spectralGap_multiplicativeWalk_le_of_word [SFinite μ] [SFinite μ'] :
    (multiplicativeWalk μ').spectralGap π ≤ B * (multiplicativeWalk μ).spectralGap π :=
  spectralGap_le_mul_of_dirichletForm_le
    (dirichletForm_multiplicativeWalk_le_of_word μ μ' π word B hw hbound)

end MeasureTheory.Measure
