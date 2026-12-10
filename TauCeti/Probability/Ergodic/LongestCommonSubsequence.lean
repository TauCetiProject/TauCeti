/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Data.List.LongestCommonSubsequence
public import TauCeti.Probability.Process.PathLaw.Basic
import TauCeti.Data.List.Range
import TauCeti.Probability.Ergodic.Bernoulli.Shift
import TauCeti.Probability.Ergodic.Kingman
import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Probability.StrongLaw

/-!
# The Chvátal–Sankoff constant of longest common subsequences

For a path `ω : ℕ → α × α` of letter pairs, `TauCeti.lcsPrefix ω n` is the length `L_n(ω)` of a
longest common subsequence of the two words formed by the first and the second coordinates of
`ω 0, …, ω (n - 1)`. Concatenation makes `L` superadditive along the shift, so Kingman's
subadditive ergodic theorem applied to `-L` gives the almost sure convergence of `L_n / n` for a
shift-ergodic law of the letter pairs, with limit the Chvátal–Sankoff constant
`γ = sup_{n ≥ 1} E L_n / n`. For two independent i.i.d. words with letter law `ν`, `γ` lies
between `ν {a}` (for every letter `a`) and `1`.

## Main results

* `TauCeti.lcsPrefix`: the longest common subsequence of the first `n` letters of the two words.
* `TauCeti.lcsPrefix_add_le`: superadditivity, `L_m(ω) + L_n(shift^m ω) ≤ L_{m+n}(ω)`.
* `TauCeti.measurable_lcsPrefix`, `TauCeti.integrable_lcsPrefix`: for a countable alphabet with
  measurable singletons, each `L_n` is measurable and integrable for a finite measure.
* `TauCeti.tendsto_lcsPrefix_div`: **the Chvátal–Sankoff limit**. For a countable alphabet and a
  shift-ergodic probability law of the letter pairs, `L_n / n → sup_{n ≥ 1} E L_n / n` almost
  surely.
* `TauCeti.lcs_constant_bounds`: for two independent i.i.d. words with letter law `ν`, the
  constant satisfies `ν {a} ≤ γ ≤ 1` for every letter `a`.

## References

* V. Chvátal, D. Sankoff, *Longest common subsequences of two random sequences*, J. Appl.
  Probability 12 (1975), 306–315.
* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019,
  Example 6.4.4, p. 297.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TauCeti.Probability

namespace TauCeti

variable {α : Type*} [DecidableEq α]

/-- The length `L_n(ω)` of a longest common subsequence of the words `(ω 0).1, …, (ω (n-1)).1`
and `(ω 0).2, …, (ω (n-1)).2` formed by the first `n` letter pairs of `ω`. -/
def lcsPrefix (ω : ℕ → α × α) (n : ℕ) : ℕ :=
  lcsLength ((List.range n).map fun i ↦ (ω i).1) ((List.range n).map fun i ↦ (ω i).2)

/-- Unfolding lemma for `lcsPrefix`. -/
theorem lcsPrefix_def (ω : ℕ → α × α) (n : ℕ) :
    lcsPrefix ω n =
      lcsLength ((List.range n).map fun i ↦ (ω i).1) ((List.range n).map fun i ↦ (ω i).2) :=
  (rfl)

/-- The empty prefix has no nonempty common subsequence. -/
@[simp]
theorem lcsPrefix_zero (ω : ℕ → α × α) : lcsPrefix ω 0 = 0 := by
  simp [lcsPrefix_def]

/-- A longest common subsequence of two words of length `n` has length at most `n`. -/
theorem lcsPrefix_le (ω : ℕ → α × α) (n : ℕ) : lcsPrefix ω n ≤ n := by
  simpa only [lcsPrefix_def, List.length_map, List.length_range] using
    lcsLength_le_length_left ((List.range n).map fun i ↦ (ω i).1)
      ((List.range n).map fun i ↦ (ω i).2)

/-- **Superadditivity of the longest common subsequence along the shift**:
`L_m(ω) + L_n(shift^m ω) ≤ L_{m+n}(ω)`. -/
theorem lcsPrefix_add_le (ω : ℕ → α × α) (m n : ℕ) :
    lcsPrefix ω m + lcsPrefix ((shift (α × α))^[m] ω) n ≤ lcsPrefix ω (m + n) := by
  -- `List.range_add` indexes the second block by `m + i`, the shift by `i + m`
  simp only [lcsPrefix_def, shift_iterate_apply, List.range_add, List.map_append, List.map_map,
    Function.comp_def, Nat.add_comm _ m]
  exact lcsLength_add_lcsLength_le _ _ _ _

/-- A letter occurring `k` times among the first coordinates and `l` times among the second
coordinates of the first `n` pairs gives `min k l ≤ L_n`. -/
theorem min_count_le_lcsPrefix (ω : ℕ → α × α) (n : ℕ) (a : α) :
    min (((List.range n).map fun i ↦ (ω i).1).count a)
        (((List.range n).map fun i ↦ (ω i).2).count a) ≤ lcsPrefix ω n :=
  min_count_le_lcsLength a _ _

variable [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

/-- For a countable alphabet with measurable singletons, `L_n` is measurable: it depends only on
the first `n` letter pairs, which range over a countable discrete space. -/
@[fun_prop]
theorem measurable_lcsPrefix (n : ℕ) : Measurable fun ω : ℕ → α × α ↦ lcsPrefix ω n := by
  have hl (g : ℕ → α) : List.ofFn (fun i : Fin n ↦ g i) = (List.range n).map g := by
    apply List.ext_getElem <;> simp
  have h : (fun ω : ℕ → α × α ↦ lcsPrefix ω n) = (fun x : Fin n → α × α ↦
      lcsLength (List.ofFn fun i ↦ (x i).1) (List.ofFn fun i ↦ (x i).2)) ∘
        prefixProj (α × α) n := by
    funext ω
    exact congrArg₂ lcsLength (hl _).symm (hl _).symm
  rw [h]
  exact Measurable.of_discrete.comp (measurable_prefixProj n)

/-- For a countable alphabet with measurable singletons and a finite measure, `L_n` is
integrable. -/
theorem integrable_lcsPrefix (μ : Measure (ℕ → α × α)) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun ω ↦ (lcsPrefix ω n : ℝ)) μ :=
  .of_bound (by fun_prop : Measurable fun ω ↦ (lcsPrefix ω n : ℝ)).aestronglyMeasurable n
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_natCast, Nat.cast_le] using lcsPrefix_le ω n)

/-- For a zero or probability measure, `E L_n ≤ n`. -/
private theorem integral_lcsPrefix_le (μ : Measure (ℕ → α × α)) [IsZeroOrProbabilityMeasure μ]
    (n : ℕ) : ∫ ω, (lcsPrefix ω n : ℝ) ∂μ ≤ n := by
  refine (integral_mono (integrable_lcsPrefix μ n) (integrable_const (n : ℝ))
    fun ω ↦ Nat.cast_le.mpr (lcsPrefix_le ω n)).trans ?_
  rw [integral_const, smul_eq_mul]
  exact mul_le_of_le_one_left n.cast_nonneg measureReal_le_one

/-- For a zero or probability measure, `0 ≤ E L_n / n ≤ 1`. -/
private theorem integral_lcsPrefix_div_mem (μ : Measure (ℕ → α × α))
    [IsZeroOrProbabilityMeasure μ] (n : ℕ) :
    0 ≤ (∫ ω, (lcsPrefix ω n : ℝ) ∂μ) / n ∧ (∫ ω, (lcsPrefix ω n : ℝ) ∂μ) / n ≤ 1 :=
  ⟨div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) n.cast_nonneg,
    div_le_one_of_le₀ (integral_lcsPrefix_le μ n) n.cast_nonneg⟩

/-- For a zero or probability measure, the supremum `sup_{n ≥ 1} E L_n / n` is at most `1`. -/
private theorem iSup_integral_lcsPrefix_div_le_one (μ : Measure (ℕ → α × α))
    [IsZeroOrProbabilityMeasure μ] :
    ⨆ (n : ℕ) (_ : 0 < n), (∫ ω, (lcsPrefix ω n : ℝ) ∂μ) / n ≤ 1 :=
  Real.iSup_le (fun n ↦ Real.iSup_le (fun _ ↦ (integral_lcsPrefix_div_mem μ n).2) zero_le_one)
    zero_le_one

/-- The subadditive rate of `-L` is `-sup_{n ≥ 1} E L_n / n`. -/
private theorem subadditiveRate_neg_lcsPrefix (μ : Measure (ℕ → α × α))
    [IsZeroOrProbabilityMeasure μ] :
    subadditiveRate μ (fun n ω ↦ -(lcsPrefix ω n : ℝ)) =
      ((-⨆ (n : ℕ) (_ : 0 < n), (∫ ω, (lcsPrefix ω n : ℝ) ∂μ) / n : ℝ) : EReal) := by
  set a : ℕ → ℝ := fun n ↦ (∫ ω, (lcsPrefix ω n : ℝ) ∂μ) / n
  have ha : ∀ n, 0 ≤ a n ∧ a n ≤ 1 := integral_lcsPrefix_div_mem μ
  have hfa : ∀ n, (∫ ω, -(lcsPrefix ω n : ℝ) ∂μ) / n = -a n := fun n ↦ by
    rw [integral_neg, neg_div]
  have hbdd : BddAbove (Set.range fun n ↦ ⨆ (_ : 0 < n), a n) :=
    ⟨1, Set.forall_mem_range.mpr fun n ↦ Real.iSup_le (fun _ ↦ (ha n).2) zero_le_one⟩
  have hle : ∀ n, 0 < n → a n ≤ ⨆ (k : ℕ) (_ : 0 < k), a k := fun n hn ↦
    le_ciSup_of_le hbdd n (ciSup_pos (f := fun _ ↦ a n) hn).ge
  refine le_antisymm ?_ (le_subadditiveRate_iff.mpr fun n hn ↦
    EReal.coe_le_coe_iff.mpr ((hfa n).symm ▸ neg_le_neg (hle n hn)))
  have hbot : ⊥ < subadditiveRate μ (fun n ω ↦ -(lcsPrefix ω n : ℝ)) :=
    bot_lt_subadditiveRate_of_eventually_mul_le_integral (c := -1) (Eventually.of_forall fun n ↦
      by rw [integral_neg]; linarith [integral_lcsPrefix_le μ n])
  rw [← coe_toReal_subadditiveRate hbot, EReal.coe_le_coe_iff]
  have hr : ∀ n, 0 < n → (subadditiveRate μ (fun n ω ↦ -(lcsPrefix ω n : ℝ))).toReal ≤ -a n :=
    fun n hn ↦ EReal.coe_le_coe_iff.mp
      ((coe_toReal_subadditiveRate hbot).trans_le ((subadditiveRate_le_div hn).trans_eq
        (by rw [hfa n])))
  have h0 : 0 ≤ -(subadditiveRate μ (fun n ω ↦ -(lcsPrefix ω n : ℝ))).toReal := by
    linarith [hr 1 one_pos, (ha 1).1]
  have hγ : ⨆ (k : ℕ) (_ : 0 < k), a k ≤
      -(subadditiveRate μ (fun n ω ↦ -(lcsPrefix ω n : ℝ))).toReal :=
    Real.iSup_le (fun n ↦ Real.iSup_le (fun hn ↦ by linarith [hr n hn]) h0) h0
  linarith

/-- **The Chvátal–Sankoff limit.** For a countable alphabet with measurable singletons and a
shift-ergodic probability law `m` of the letter pairs, `L_n / n` converges almost surely to
`sup_{n ≥ 1} E L_n / n`. (For the zero measure the statement is vacuous.) -/
theorem tendsto_lcsPrefix_div (m : Measure (ℕ → α × α)) [IsZeroOrProbabilityMeasure m]
    (hm : Ergodic (shift (α × α)) m) :
    ∀ᵐ ω ∂m, Tendsto (fun n : ℕ ↦ (lcsPrefix ω n : ℝ) / n) atTop
      (𝓝 (⨆ (n : ℕ) (_ : 0 < n), (∫ ω, (lcsPrefix ω n : ℝ) ∂m) / n)) := by
  have hf : IsSubadditiveProcess m (shift (α × α)) (fun n ω ↦ -(lcsPrefix ω n : ℝ)) :=
    { aestronglyMeasurable := fun _ _ ↦ Measurable.aestronglyMeasurable (by fun_prop)
      ae_le := fun k n _ _ ↦ ae_of_all _ fun ω ↦ by
        have : (lcsPrefix ω k : ℝ) + lcsPrefix ((shift (α × α))^[k] ω) n ≤
            lcsPrefix ω (k + n) := by exact_mod_cast lcsPrefix_add_le ω k n
        linarith }
  filter_upwards [hf.ae_tendsto_subadditiveRate_of_ergodic hm
    fun n _ ↦ (integrable_lcsPrefix m n).neg] with ω hω
  rw [subadditiveRate_neg_lcsPrefix] at hω
  simpa only [neg_div, neg_neg] using (EReal.tendsto_coe.mp hω).neg

/-- **Bounds for the Chvátal–Sankoff constant.** For two independent i.i.d. words with letter law
`ν` on a countable alphabet with measurable singletons, the constant
`γ = sup_{n ≥ 1} E L_n / n` satisfies `ν {a} ≤ γ ≤ 1` for every letter `a`. -/
theorem lcs_constant_bounds (ν : Measure α) [IsProbabilityMeasure ν] (a : α) :
    (ν {a}).toReal ≤ ⨆ (n : ℕ) (_ : 0 < n),
        (∫ ω, (lcsPrefix ω n : ℝ) ∂(Measure.infinitePi fun _ : ℕ ↦ ν.prod ν)) / n ∧
      ⨆ (n : ℕ) (_ : 0 < n),
        (∫ ω, (lcsPrefix ω n : ℝ) ∂(Measure.infinitePi fun _ : ℕ ↦ ν.prod ν)) / n ≤ 1 := by
  set μ := Measure.infinitePi fun _ : ℕ ↦ ν.prod ν
  refine ⟨?_, iSup_integral_lcsPrefix_div_le_one μ⟩
  -- the frequency of `a` among the first or second letters tends to `ν {a}` (strong law)
  have hfreq (g : α × α → α) (hg : MeasurePreserving g (ν.prod ν) ν) :
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ((((List.range n).map fun i ↦ g (ω i)).count a : ℕ) : ℝ) / n)
        atTop (𝓝 (ν {a}).toReal) := by
    have hs : MeasurableSet (g ⁻¹' {a}) := hg.measurable (measurableSet_singleton a)
    filter_upwards [strong_law_ae_infinitePi (ν.prod ν)
      ((integrable_const (1 : ℝ)).indicator hs)] with ω hω
    rw [integral_indicator_const _ hs, smul_eq_mul, mul_one,
      hg.measureReal_preimage (measurableSet_singleton a).nullMeasurableSet] at hω
    refine hω.congr fun n ↦ ?_
    rw [smul_eq_mul, inv_mul_eq_div]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.count_append, Finset.sum_range_succ, ih]
      by_cases h : g (ω n) = a <;> simp [h]
  obtain ⟨ω, hω, h1, h2⟩ := ((tendsto_lcsPrefix_div μ
    (Measure.ergodic_shift_infinitePi_const (ν.prod ν))).and
      ((hfreq Prod.fst measurePreserving_fst).and (hfreq Prod.snd measurePreserving_snd))).exists
  refine le_of_tendsto_of_tendsto' (by simpa only [min_self] using h1.min h2) hω fun n ↦ ?_
  rw [min_div_div_right n.cast_nonneg]
  gcongr
  exact_mod_cast min_count_le_lcsPrefix ω n a

end TauCeti
