/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Rademacher.Khintchine

/-!
# The Marcinkiewicz–Zygmund inequality for even moments

Let `X i` be independent random vectors of a real inner product space with mean zero and
finite moment of order `2m`. The **Marcinkiewicz–Zygmund inequality** bounds the even moment of
their sum by the corresponding moment of their square function:
`𝔼 ‖∑ i ∈ s, X i‖ ^ (2m) ≤ (4m) ^ m 𝔼 (∑ i ∈ s, ‖X i‖ ^ 2) ^ m`.
Complex random variables are the case `E = ℂ`. The inequality controls the `L^{2m}` deviation of
an empirical average of independent samples from its mean, which is how it enters the proof of
the Croot–Sisask lemma on almost periodicity of convolutions.

The proof is by symmetrisation. Under the product law `Measure.pi ν` of the `X i`, take an
independent copy `y` of `x`. Since `y` has mean zero, `∑ i, x i` is the average over `y` of
`∑ i, (x i - y i)`, so Jensen's inequality bounds the moment of `∑ i, x i` by that of
`∑ i, (x i - y i)`. Exchanging `x i` and `y i` preserves the law of the pair, so this moment is
unchanged when each difference `x i - y i` is multiplied by a sign. Averaging over independent
Rademacher signs and applying Khintchine's inequality
(`TauCeti.Probability.integral_norm_sum_smul_pow_le_pow_mul`) for each fixed `(x, y)` bounds it by
`m ^ m 𝔼 (∑ i, ‖x i - y i‖ ^ 2) ^ m`. Finally `‖x i - y i‖ ^ 2 ≤ 2 ‖x i‖ ^ 2 + 2 ‖y i‖ ^ 2` and
the convexity bound `(a + b) ^ m ≤ 2 ^ (m - 1) (a ^ m + b ^ m)`, applied with the two equal
contributions of `x` and `y`, give the constant `m ^ m 2 ^ m 2 ^ (m - 1) 2 = (4m) ^ m`.

## Main declarations

* `TauCeti.Probability.integral_norm_sum_pow_le_pow_mul_integral_pi`: the inequality for the
  coordinates of a finite product of probability measures on `E` with mean zero.
* `TauCeti.Probability.integral_norm_sum_pow_le_pow_mul_integral`: the inequality for independent
  random vectors with mean zero, stated with `ProbabilityTheory.iIndepFun`.

## References

* J. Marcinkiewicz and A. Zygmund, *Sur les fonctions indépendantes*, Fund. Math. 29 (1937),
  60–90.
* T. Sanders, *The structure theory of set addition revisited*, Bull. Amer. Math. Soc. 50 (2013),
  93–127, §7, Theorems 7.2 and 7.3.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti.Probability

/-- A real function dominated by the `n`-th power of a finite sum of norms of functions in `L^n`
is integrable. -/
private theorem integrable_of_abs_le_sum_norm_pow {α κ F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace α] {P : Measure α} [IsFiniteMeasure P] {f : α → ℝ}
    (hf : AEStronglyMeasurable f P) (t : Finset κ) {g : κ → α → F} {n : ℕ}
    (hg : ∀ j ∈ t, MemLp (g j) n P)
    (hle : ∀ᵐ a ∂P, |f a| ≤ (∑ j ∈ t, ‖g j a‖) ^ n) : Integrable f P :=
  (memLp_finsetSum t fun j hj ↦ (hg j hj).norm).integrable_norm_pow' |>.mono' hf <| by
    filter_upwards [hle] with a ha
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

section Pi

variable [Fintype ι] {ν : ι → Measure E} [∀ i, IsProbabilityMeasure (ν i)]

/-- Symmetrisation against an independent copy: for coordinates with mean zero, the moment of
`∑ i, x i` is at most that of `∑ i, (x i - y i)` for an independent copy `y` of `x`. -/
private theorem integral_norm_sum_pow_le_integral_prod [CompleteSpace E] {n : ℕ} (hn : n ≠ 0)
    (hmean : ∀ i, ∫ x, x ∂ν i = 0) (hmem : ∀ i, MemLp id n (ν i)) :
    ∫ x, ‖∑ i, x i‖ ^ n ∂Measure.pi ν ≤
      ∫ q, ‖∑ i, (q.1 i - q.2 i)‖ ^ n ∂(Measure.pi ν).prod (Measure.pi ν) := by
  have hc (i : ι) : MemLp (fun x : ι → E ↦ x i) n (Measure.pi ν) :=
    (hmem i).comp_measurePreserving (measurePreserving_eval ν i)
  have hdiff (x : ι → E) : MemLp (fun y : ι → E ↦ ∑ i, (x i - y i)) n (Measure.pi ν) :=
    memLp_finsetSum _ fun i _ ↦ (memLp_const (x i)).sub (hc i)
  have hprod : Integrable (fun q : (ι → E) × (ι → E) ↦ ‖∑ i, (q.1 i - q.2 i)‖ ^ n)
      ((Measure.pi ν).prod (Measure.pi ν)) :=
    (memLp_finsetSum _ fun i _ ↦ ((hc i).comp_measurePreserving measurePreserving_fst).sub
      ((hc i).comp_measurePreserving measurePreserving_snd)).integrable_norm_pow'
  rw [integral_prod _ hprod]
  refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) hprod.integral_prod_left
    (.of_forall fun x ↦ ?_)
  -- `∑ i, x i` is the average over `y` of `∑ i, (x i - y i)`, since each `y i` has mean zero.
  have hx : ∑ i, x i = ∫ y, ∑ i, (x i - y i) ∂Measure.pi ν := by
    have hint (i : ι) : Integrable (fun y : ι → E ↦ y i) (Measure.pi ν) :=
      (hc i).integrable (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
    rw [integral_finsetSum (f := fun i (y : ι → E) ↦ x i - y i) _ fun i _ ↦
      (integrable_const (x i)).sub (hint i)]
    refine sum_congr rfl fun i _ ↦ ?_
    have h0 : ∫ y : ι → E, y i ∂Measure.pi ν = 0 := by
      simpa [hmean] using integral_comp_eval (μ := ν) (i := i) (f := id) aestronglyMeasurable_id
    rw [integral_sub (integrable_const _) (hint i), h0, integral_const, probReal_univ, one_smul,
      sub_zero]
  have hconv : ConvexOn ℝ Set.univ (fun v : E ↦ ‖v‖ ^ n) :=
    (convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) n
  dsimp only
  rw [hx]
  exact hconv.map_integral_le (by fun_prop) isClosed_univ (.of_forall fun _ ↦ trivial)
    ((hdiff x).integrable (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn))
    (hdiff x).integrable_norm_pow'

/-- Exchanging the coordinates `x i` and `y i` of a pair of independent copies preserves its law,
so the moment of `∑ i, (x i - y i)` is unchanged when each difference is multiplied by a sign. -/
private theorem integral_norm_sum_smul_sub_pow_eq {σ : ι → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (n : ℕ) :
    ∫ q, ‖∑ i, σ i • (q.1 i - q.2 i)‖ ^ n ∂(Measure.pi ν).prod (Measure.pi ν) =
      ∫ q, ‖∑ i, (q.1 i - q.2 i)‖ ^ n ∂(Measure.pi ν).prod (Measure.pi ν) := by
  classical
  have he := measurePreserving_arrowProdEquivProdArrow E E ι ν ν
  rw [← he.integral_comp', ← he.integral_comp']
  -- `φ` swaps the two entries of each coordinate pair at which the sign is `-1`.
  have hφ := measurePreserving_pi (fun i ↦ (ν i).prod (ν i)) (fun i ↦ (ν i).prod (ν i))
    (f := fun i ↦ if σ i = 1 then id else Prod.swap) fun i ↦ by
      split_ifs
      exacts [MeasurePreserving.id _, Measure.measurePreserving_swap]
  have key := integral_map hφ.aemeasurable
    (f := fun p : ι → E × E ↦ ‖∑ i, ((p i).1 - (p i).2)‖ ^ n)
    (by rw [hφ.map_eq]; exact (by fun_prop : Continuous _).aestronglyMeasurable)
  rw [hφ.map_eq] at key
  refine (Eq.trans (integral_congr_ae (.of_forall fun p ↦ ?_)) key.symm)
  simp only [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  congr 2
  refine sum_congr rfl fun i _ ↦ ?_
  rcases hσ i with h | h
  · simp [h]
  · simp [h, neg_sub, show (-1 : ℝ) ≠ 1 by norm_num]

/-- Randomisation of the symmetrised sum: averaging over independent Rademacher signs and
applying Khintchine's inequality for each fixed pair `(x, y)` bounds the moment of
`∑ i, (x i - y i)` by the corresponding moment of its square function. -/
private theorem integral_norm_sum_sub_pow_le {m : ℕ} (hmem : ∀ i, MemLp id (2 * m : ℕ) (ν i)) :
    ∫ q, ‖∑ i, (q.1 i - q.2 i)‖ ^ (2 * m) ∂(Measure.pi ν).prod (Measure.pi ν) ≤
      m ^ m * ∫ q, (∑ i, ‖q.1 i - q.2 i‖ ^ 2) ^ m ∂(Measure.pi ν).prod (Measure.pi ν) := by
  set P := (Measure.pi ν).prod (Measure.pi ν)
  set R := Measure.pi fun _ : ι ↦ rademacherMeasure
  have hz (i : ι) : MemLp (fun q : (ι → E) × (ι → E) ↦ q.1 i - q.2 i) (2 * m : ℕ) P :=
    have hc := (hmem i).comp_measurePreserving (measurePreserving_eval ν i)
    (hc.comp_measurePreserving measurePreserving_fst).sub
      (hc.comp_measurePreserving measurePreserving_snd)
  -- The coordinates of `R` are independent random signs.
  have hsign : ∀ᵐ r ∂R, ∀ i, r i = 1 ∨ r i = -1 := ae_all_iff.2 fun i ↦
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (measurePreserving_eval _ i).map_eq
  have hlaw (i : ι) : HasLaw (fun r : ι → ℝ ↦ r i) rademacherMeasure R :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hind : iIndepFun (fun i (r : ι → ℝ) ↦ r i) R :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hH : Integrable (fun p : (ι → ℝ) × ((ι → E) × (ι → E)) ↦
      ‖∑ i, p.1 i • (p.2.1 i - p.2.2 i)‖ ^ (2 * m)) (R.prod P) := by
    refine integrable_of_abs_le_sum_norm_pow (by fun_prop : Continuous _).aestronglyMeasurable
      univ (g := fun i p ↦ p.2.1 i - p.2.2 i)
      (fun i _ ↦ (hz i).comp_measurePreserving measurePreserving_snd) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsign] with p hp
    rw [abs_of_nonneg (by positivity)]
    gcongr
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rcases hp i with h | h <;> simp [h, norm_sub_rev]
  have hQ : Integrable (fun q : (ι → E) × (ι → E) ↦ (∑ i, ‖q.1 i - q.2 i‖ ^ 2) ^ m) P := by
    refine integrable_of_abs_le_sum_norm_pow (by fun_prop : Continuous _).aestronglyMeasurable
      univ (fun i _ ↦ hz i) (.of_forall fun q ↦ ?_)
    rw [abs_of_nonneg (by positivity), pow_mul]
    gcongr
    exact sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  calc ∫ q, ‖∑ i, (q.1 i - q.2 i)‖ ^ (2 * m) ∂P
      = ∫ r, ∫ q, ‖∑ i, r i • (q.1 i - q.2 i)‖ ^ (2 * m) ∂P ∂R := by
        rw [integral_congr_ae (hsign.mono fun r hr ↦ integral_norm_sum_smul_sub_pow_eq hr _),
          integral_const, probReal_univ, one_smul]
    _ = ∫ q, ∫ r, ‖∑ i, r i • (q.1 i - q.2 i)‖ ^ (2 * m) ∂R ∂P := integral_integral_swap hH
    _ ≤ ∫ q, m ^ m * (∑ i, ‖q.1 i - q.2 i‖ ^ 2) ^ m ∂P :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity)
          (hQ.const_mul _) (.of_forall fun q ↦
            integral_norm_sum_smul_pow_le_pow_mul hind univ (fun i _ ↦ hlaw i) _ m)
    _ = m ^ m * ∫ q, (∑ i, ‖q.1 i - q.2 i‖ ^ 2) ^ m ∂P := integral_const_mul _ _

/-- The **Marcinkiewicz–Zygmund inequality** for the coordinates of a finite product of
probability measures: if each `ν i` is a probability measure on `E` with mean zero and finite
moment of order `2m`, then under `Measure.pi ν`,
`𝔼 ‖∑ i, x i‖ ^ (2m) ≤ (4m) ^ m 𝔼 (∑ i, ‖x i‖ ^ 2) ^ m`. -/
theorem integral_norm_sum_pow_le_pow_mul_integral_pi [CompleteSpace E]
    (hmean : ∀ i, ∫ x, x ∂ν i = 0) (m : ℕ) (hmem : ∀ i, MemLp id (2 * m) (ν i)) :
    ∫ x, ‖∑ i, x i‖ ^ (2 * m) ∂Measure.pi ν ≤
      (4 * m) ^ m * ∫ x, (∑ i, ‖x i‖ ^ 2) ^ m ∂Measure.pi ν := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hmem' (i : ι) : MemLp id (2 * m : ℕ) (ν i) := by exact_mod_cast hmem i
  set N := Measure.pi ν
  have hQ : Integrable (fun x : ι → E ↦ (∑ i, ‖x i‖ ^ 2) ^ m) N := by
    refine integrable_of_abs_le_sum_norm_pow (by fun_prop : Continuous _).aestronglyMeasurable
      univ (fun i _ ↦ (hmem' i).comp_measurePreserving (measurePreserving_eval ν i))
      (.of_forall fun x ↦ ?_)
    rw [abs_of_nonneg (by positivity), pow_mul]
    gcongr
    exact sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  calc ∫ x, ‖∑ i, x i‖ ^ (2 * (k + 1)) ∂N
      ≤ ∫ q, ‖∑ i, (q.1 i - q.2 i)‖ ^ (2 * (k + 1)) ∂N.prod N :=
        integral_norm_sum_pow_le_integral_prod (by omega) hmean hmem'
    _ ≤ (k + 1 : ℕ) ^ (k + 1) * ∫ q, (∑ i, ‖q.1 i - q.2 i‖ ^ 2) ^ (k + 1) ∂N.prod N :=
        integral_norm_sum_sub_pow_le hmem'
    _ ≤ (k + 1 : ℕ) ^ (k + 1) * ∫ q, 2 ^ (k + 1) * 2 ^ k *
          ((∑ i, ‖q.1 i‖ ^ 2) ^ (k + 1) + (∑ i, ‖q.2 i‖ ^ 2) ^ (k + 1)) ∂N.prod N := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (.of_forall fun _ ↦ by positivity) (((hQ.comp_fst N).add (hQ.comp_snd N)).const_mul _)
          (.of_forall fun q ↦ ?_)) (by positivity)
        -- `‖x i - y i‖ ^ 2 ≤ 2 ‖x i‖ ^ 2 + 2 ‖y i‖ ^ 2`, then convexity of `t ↦ t ^ (k + 1)`.
        have hsq : ∑ i, ‖q.1 i - q.2 i‖ ^ 2 ≤ 2 * (∑ i, ‖q.1 i‖ ^ 2 + ∑ i, ‖q.2 i‖ ^ 2) := by
          rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_le_sum fun i _ ↦ ?_
          nlinarith [norm_sub_le (q.1 i) (q.2 i), norm_nonneg (q.1 i - q.2 i),
            sq_nonneg (‖q.1 i‖ - ‖q.2 i‖)]
        have hpow := add_pow_le (a := ∑ i, ‖q.1 i‖ ^ 2) (b := ∑ i, ‖q.2 i‖ ^ 2) (by positivity)
          (by positivity) (k + 1)
        rw [Nat.add_sub_cancel] at hpow
        calc (∑ i, ‖q.1 i - q.2 i‖ ^ 2) ^ (k + 1)
            ≤ (2 * (∑ i, ‖q.1 i‖ ^ 2 + ∑ i, ‖q.2 i‖ ^ 2)) ^ (k + 1) := by gcongr
          _ ≤ 2 ^ (k + 1) * (2 ^ k * ((∑ i, ‖q.1 i‖ ^ 2) ^ (k + 1) +
              (∑ i, ‖q.2 i‖ ^ 2) ^ (k + 1))) := by
            rw [mul_pow]
            gcongr
          _ = _ := by ring
    _ = (4 * ((k + 1 : ℕ) : ℝ)) ^ (k + 1) * ∫ x, (∑ i, ‖x i‖ ^ 2) ^ (k + 1) ∂N := by
        rw [integral_const_mul, integral_add (hQ.comp_fst N) (hQ.comp_snd N),
          integral_fun_fst (fun x : ι → E ↦ (∑ i, ‖x i‖ ^ 2) ^ (k + 1)),
          integral_fun_snd (fun x : ι → E ↦ (∑ i, ‖x i‖ ^ 2) ^ (k + 1))]
        simp only [probReal_univ, one_smul]
        rw [mul_pow, show (4 : ℝ) ^ (k + 1) = 2 ^ (k + 1) * 2 ^ k * 2 by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
          ring]
        ring

end Pi

/-- The **Marcinkiewicz–Zygmund inequality** for even moments: if the random vectors `X i` of a
real inner product space are independent, with mean zero and finite moment of order `2m` for
`i ∈ s`, then `𝔼 ‖∑ i ∈ s, X i‖ ^ (2m) ≤ (4m) ^ m 𝔼 (∑ i ∈ s, ‖X i‖ ^ 2) ^ m`. -/
theorem integral_norm_sum_pow_le_pow_mul_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [CompleteSpace E] {X : ι → Ω → E} (hindep : iIndepFun X μ)
    (s : Finset ι) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) (m : ℕ)
    (hmem : ∀ i ∈ s, MemLp (X i) (2 * m) μ) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ (2 * m) ∂μ ≤ (4 * m) ^ m * ∫ ω, (∑ i ∈ s, ‖X i ω‖ ^ 2) ^ m ∂μ := by
  have hX (i : s) : AEMeasurable (X i) μ := (hmem i i.property).aestronglyMeasurable.aemeasurable
  have hXs : AEMeasurable (fun ω (i : s) ↦ X i ω) μ := AEMeasurable.of_eval hX
  -- The joint law of the `X i`, `i ∈ s`, is the product of their laws.
  have hlaw := (iIndepFun_iff_map_fun_eq_pi_map hX).1 (hindep.precomp Subtype.val_injective)
  have key := integral_norm_sum_pow_le_pow_mul_integral_pi (ν := fun i : s ↦ μ.map (X i))
    (fun i ↦ (integral_map (hX i) (f := fun x ↦ x) aestronglyMeasurable_id).trans
      (hmean i i.property)) m
    (fun i ↦ (memLp_map_measure_iff aestronglyMeasurable_id (hX i)).2 (hmem i i.property))
  rw [← hlaw, integral_map hXs (by fun_prop : Continuous _).aestronglyMeasurable,
    integral_map hXs (by fun_prop : Continuous _).aestronglyMeasurable] at key
  have h₁ (ω : Ω) : ∑ i : s, X i ω = ∑ i ∈ s, X i ω := sum_coe_sort s fun i ↦ X i ω
  have h₂ (ω : Ω) : ∑ i : s, ‖X i ω‖ ^ 2 = ∑ i ∈ s, ‖X i ω‖ ^ 2 :=
    sum_coe_sort s fun i ↦ ‖X i ω‖ ^ 2
  simpa only [h₁, h₂] using key

end TauCeti.Probability
