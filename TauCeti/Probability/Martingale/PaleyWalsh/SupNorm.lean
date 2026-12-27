/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
import TauCeti.Analysis.Normed.Module.RademacherSum.SimpleRandomWalk
import TauCeti.Probability.Distributions.Rademacher.PartialSum
import TauCeti.Algebra.BigOperators.Fin

/-!
# Binary witnesses for growth of supremum-norm transform bounds

In the supremum-norm space of real functions on the leaves of a depth `n` binary tree,
there is a zero-start Paley–Walsh path whose terminal norm is at most two, while its
alternating deterministic sign transform has terminal norm at least `n` at every sample.
Consequently every uniform transform bound on this space is at least `n / 2`, at every
positive exponent, including infinity. Starting the path at the constant vector `-1/2`
instead centers its active coordinates at `±1/2` and reduces the terminal bound to `3/2`.

Each leaf coordinate is active until the first disagreement with the sampled path.
Before that disagreement its increments alternate between one and minus one. At the
first disagreement the next increment is reversed, and all later increments vanish.
The alternating transform instead adds one at every step in the sampled leaf coordinate.

Independent real-sign randomization places a scalar random walk on that diagonal. Its mean
absolute value is at least `√(n / 2)`, by
`TauCeti.sqrt_card_div_two_le_expect_abs_sum_units`. The randomized Lᵖ seminorm therefore has
that lower bound for every exponent at least one, under any probability law on the leaves.
Lévy's reflection inequality and Kahane's moment comparison give a matching square-root upper
bound, with a constant depending only on the finite exponent. This upper estimate also controls
the randomization of the alternating witness, since fixed signs preserve its law.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, proof of Theorem 4.2.19, pp. 294–296, and §4.3, pp. 306–309.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

namespace TauCeti

/-- Alternating predictable amplitudes in the real supremum-norm space on binary leaves.
A coordinate is active exactly while its leaf agrees with the observed prefix. -/
def paleyWalshSupAmplitudes (n k : ℕ) (e : Fin k → Bool) (t : Fin n → Bool) : ℝ :=
  if e = bitPrefix (finiteWordBits n) k t then
    (-1) ^ k * (if finiteWordBits n k t then 1 else -1) else 0

/-- The active leaf coordinates of the supremum-norm witness. -/
@[simp]
theorem paleyWalshSupAmplitudes_apply (n k : ℕ) (e : Fin k → Bool) (t : Fin n → Bool) :
    paleyWalshSupAmplitudes n k e t =
      if e = bitPrefix (finiteWordBits n) k t then
        (-1) ^ k * (if finiteWordBits n k t then 1 else -1) else 0 := (rfl)

private theorem sup_increment (n k : ℕ) (w t : Fin n → Bool) :
    paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) k w t =
      if bitPrefix (finiteWordBits n) k w = bitPrefix (finiteWordBits n) k t then
        if finiteWordBits n k w = finiteWordBits n k t then (-1 : ℝ) ^ k
        else -((-1 : ℝ) ^ k) else 0 := by
  simp only [paleyWalshIncrement_apply, ite_apply, Pi.neg_apply,
    paleyWalshSupAmplitudes_apply]
  by_cases h : bitPrefix (finiteWordBits n) k w = bitPrefix (finiteWordBits n) k t
  · cases finiteWordBits n k w <;> cases finiteWordBits n k t <;> simp [h]
  · simp [h]

private theorem sup_smul_state (n : ℕ) (c : ℕ → ℝ) (a K : ℝ)
    (hc : ∀ i < n, ‖c i‖ ≤ 1)
    (hpartial : ∀ k ≤ n, ‖a + ∑ j ∈ range k, c j * (-1 : ℝ) ^ j‖ ≤ K)
    (k : ℕ) (hk : k ≤ n) (w t : Fin n → Bool) :
    let X := paleyWalshProcess (finiteWordBits n) 0
      (fun j e ↦ c j • paleyWalshSupAmplitudes n j e)
    (bitPrefix (finiteWordBits n) k w = bitPrefix (finiteWordBits n) k t →
      X k w t = ∑ j ∈ range k, c j * (-1 : ℝ) ^ j) ∧ ‖a + X k w t‖ ≤ K + 1 := by
  dsimp only
  induction k with
  | zero =>
    have ha : ‖a‖ ≤ K := by simpa using hpartial 0 (Nat.zero_le n)
    simpa using ha.trans (le_add_of_nonneg_right zero_le_one)
  | succ k ih =>
    obtain ⟨heq, hbound⟩ := ih (by omega)
    have hstep : paleyWalshProcess (finiteWordBits n) 0
        (fun j e ↦ c j • paleyWalshSupAmplitudes n j e) (k + 1) w t =
        paleyWalshProcess (finiteWordBits n) 0
          (fun j e ↦ c j • paleyWalshSupAmplitudes n j e) k w t +
        paleyWalshIncrement (finiteWordBits n)
          (fun j e ↦ c j • paleyWalshSupAmplitudes n j e) k w t := by
      simpa only [paleyWalshIncrement_apply, Pi.add_apply] using congrFun
        (paleyWalshProcess_natCast_add_one (r := finiteWordBits n)
          (x := (0 : (Fin n → Bool) → ℝ))
          (v := fun j e ↦ c j • paleyWalshSupAmplitudes n j e) k w) t
    have hinc : paleyWalshIncrement (finiteWordBits n)
        (fun j e ↦ c j • paleyWalshSupAmplitudes n j e) k w t =
        c k * paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) k w t := by
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun
        (paleyWalshIncrement_smul (finiteWordBits n) (paleyWalshSupAmplitudes n) c k w) t
    rw [Nat.cast_succ, hstep, hinc, sup_increment]
    by_cases h : bitPrefix (finiteWordBits n) k w = bitPrefix (finiteWordBits n) k t
    · simp only [h, ite_true, heq h]
      constructor
      · intro hs
        simp only [bitPrefix_succ, Fin.snoc_inj] at hs
        simp [hs.2, sum_range_succ]
      · rw [← add_assoc]
        refine (norm_add_le _ _).trans (add_le_add (hpartial k (by omega)) ?_)
        split <;> simpa using hc k (by omega)
    · simp only [h, ite_false, mul_zero, add_zero]
      refine ⟨fun hs ↦ ?_, hbound⟩
      simp only [bitPrefix_succ, Fin.snoc_inj] at hs
      exact (h hs.1).elim

/-- The untransformed binary witness has terminal supremum norm at most two. -/
theorem norm_paleyWalshProcess_sup_le (n : ℕ) (w : Fin n → Bool) :
    ‖paleyWalshProcess (finiteWordBits n) 0 (paleyWalshSupAmplitudes n) n w‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
  intro t
  have h := (sup_smul_state n (fun _ ↦ 1) 0 1 (by simp)
    (fun k _ ↦ by simpa only [one_mul, zero_add] using norm_sum_neg_one_pow_le k) n le_rfl w t).2
  simpa only [one_smul, zero_add, one_add_one_eq_two] using h

/-- Starting at the constant vector `-1/2`, the untransformed binary witness has terminal
supremum norm at most `3/2`. -/
theorem norm_paleyWalshProcess_sup_shift_le (n : ℕ) (w : Fin n → Bool) :
    ‖paleyWalshProcess (finiteWordBits n) (fun _ ↦ -(1 / 2 : ℝ))
      (paleyWalshSupAmplitudes n) n w‖ ≤ 3 / 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
  intro t
  have h := (sup_smul_state n (fun _ ↦ 1) (-(1 / 2)) (1 / 2) (by simp)
    (fun k _ ↦ by
      simp only [one_mul, neg_one_geom_sum]
      split <;> norm_num) n le_rfl w t).2
  norm_num [paleyWalshProcess_apply, Pi.add_apply] at h ⊢
  exact h

/-- The alternating transform equals the depth in its sampled leaf coordinate. -/
theorem paleyWalshProcess_sup_alternating_diagonal (n : ℕ) (w : Fin n → Bool) :
    paleyWalshProcess (finiteWordBits n) 0
      (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e) n w w = n := by
  rw [paleyWalshProcess_zero_smul_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply]
  simp [sup_increment, smul_eq_mul, ← pow_add]

/-- At every sample the alternating transform has supremum norm at least the depth. -/
theorem le_norm_paleyWalshProcess_sup_alternating (n : ℕ) (w : Fin n → Bool) :
    (n : ℝ) ≤ ‖paleyWalshProcess (finiteWordBits n) 0
      (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e) n w‖ := by
  have h := norm_le_pi_norm
    (paleyWalshProcess (finiteWordBits n) 0
      (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e) n w) w
  simpa [paleyWalshProcess_sup_alternating_diagonal] using h

/-- The untransformed witness has Lᵖ seminorm at most two under any probability law
on the finite words, including the uniform law. -/
theorem eLpNorm_paleyWalshProcess_sup_le (n : ℕ)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] (p : ℝ≥0∞) :
    eLpNorm (paleyWalshProcess (finiteWordBits n) 0 (paleyWalshSupAmplitudes n) n) p μ ≤ 2 := by
  simpa using eLpNorm_le_of_ae_bound (p := p) (μ := μ)
    (f := paleyWalshProcess (finiteWordBits n) 0 (paleyWalshSupAmplitudes n) n)
    StronglyMeasurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_paleyWalshProcess_sup_le n))

/-- The alternating witness has Lᵖ seminorm at least the depth at every positive exponent,
including infinity, under any probability law on the finite words. -/
theorem le_eLpNorm_paleyWalshProcess_sup_alternating (n : ℕ)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : p ≠ 0) :
    (n : ℝ≥0∞) ≤ eLpNorm (paleyWalshProcess (finiteWordBits n) 0
      (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e) n) p μ := by
  have h := eLpNorm_mono (p := p) (μ := μ)
    (f := fun _ : Fin n → Bool ↦ (n : ℝ)) aestronglyMeasurable_const
    (fun w ↦ by simpa using le_norm_paleyWalshProcess_sup_alternating n w)
  simpa [eLpNorm_const _ hp (NeZero.ne μ), Real.eNorm_eq_ofReal] using h

private theorem sup_randomized_diagonal (n : ℕ) (ε : Fin n → ℤˣ)
    (w : Fin n → Bool) :
    (∑ i : Fin n, ε i •
      paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) i w) w =
        ∑ i : Fin n, ε i • ((-1 : ℝ) ^ (i : ℕ)) := by
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Units.smul_def, Pi.smul_apply, sup_increment]
  simp [Units.smul_def]

/-- Independent sign randomization of the bounded supremum-norm witness has Lᵖ seminorm
at least `√(n / 2)` for every `1 ≤ p`, under any probability law on the sampled leaves. -/
theorem sqrt_le_rademacherELpNorm_paleyWalshSupAmplitudes (n : ℕ)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ENNReal.ofReal (Real.sqrt (n / 2)) ≤
      rademacherELpNorm (fun i : Fin n ↦
        paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) i) p μ := by
  let S (ε : Fin n → ℤˣ) : ℝ := ∑ i, ε i • ((-1 : ℝ) ^ (i : ℕ))
  have havg : Real.sqrt (n / 2) ≤ 𝔼 ε : Fin n → ℤˣ, ‖S ε‖ := by
    have hflip : (𝔼 ε : Fin n → ℤˣ, ‖S ε‖) =
        𝔼 ε : Fin n → ℤˣ, |∑ i, ((ε i : ℤ) : ℝ)| := by
      simpa [S, Units.smul_def, zsmul_eq_mul, Real.norm_eq_abs] using
        expect_sum_units_smul_units_smul (fun i : Fin n ↦ (-1 : ℤˣ) ^ (i : ℕ))
          (fun x : ℝ ↦ ‖x‖) (fun _ ↦ (1 : ℝ))
    rw [hflip]
    simpa only [Fintype.card_fin] using sqrt_card_div_two_le_expect_abs_sum_units (ι := Fin n)
  have hscalar : ENNReal.ofReal (Real.sqrt (n / 2)) ≤
      eLpNorm S p (uniformOn Set.univ) := by
    calc
      _ ≤ ENNReal.ofReal (𝔼 ε : Fin n → ℤˣ, ‖S ε‖) := ENNReal.ofReal_le_ofReal havg
      _ = eLpNorm S 1 (uniformOn Set.univ) := by
        rw [eLpNorm_one_eq_lintegral_eNorm (.of_discrete : AEStronglyMeasurable S _),
          ← ofReal_integral_norm_eq_lintegral_eNorm (Set.integrable_uniformOn _ S),
          Probability.integral_uniformOn_univ_eq_expect]
      _ ≤ _ := eLpNorm_le_eLpNorm_of_exponent_le hp
  refine hscalar.trans ?_
  rw [rademacherELpNorm_def]
  refine eLpNorm_mono_eNorm .of_discrete fun ε ↦ ?_
  have hdiag (w : Fin n → Bool) : ‖S ε‖ ≤
      ‖∑ i : Fin n, ε i •
        paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) i w‖ := by
    dsimp only [S]
    rw [← sup_randomized_diagonal n ε w]
    exact norm_le_pi_norm _ w
  have h := eLpNorm_mono (p := p) (μ := μ) (f := fun _ : Fin n → Bool ↦ S ε)
    aestronglyMeasurable_const hdiag
  rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (NeZero.ne μ)] at h
  simpa only [measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self] using h

/-- Fixed alternating signs preserve the randomized seminorm of the binary witness,
for every exponent and every measure on the sampled leaves. -/
theorem rademacherELpNorm_paleyWalshIncrement_sup_alternating_eq (n : ℕ)
    (p : ℝ≥0∞) (μ : Measure (Fin n → Bool)) :
    rademacherELpNorm (fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n)
      (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e) i) p μ =
      rademacherELpNorm (fun i : Fin n ↦
        paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) i) p μ := by
  have hinc (i : Fin n) : paleyWalshIncrement (finiteWordBits n)
      (fun k e ↦ (-1 : ℝ) ^ k • paleyWalshSupAmplitudes n k e) i =
      (-1 : ℤˣ) ^ (i : ℕ) •
        paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) i := by
    ext ω t
    rw [paleyWalshIncrement_smul]
    simp [Pi.smul_apply, Units.smul_def, zsmul_eq_mul]
  simp_rw [hinc]
  simpa only [Pi.smul_def] using rademacherELpNorm_units_smul
    (fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) i)
    p μ (fun i ↦ (-1 : ℤˣ) ^ (i : ℕ))

/-- Every random sign transform of the bounded binary witness is controlled pointwise by
one plus the largest partial sum of its scalar diagonal walk. -/
theorem norm_sum_units_smul_paleyWalshIncrement_sup_le (n : ℕ) (ε : Fin n → ℤˣ)
    (w : Fin n → Bool) :
    ‖∑ i : Fin n, ε i •
      paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) i w‖ ≤
      ‖fun k : Fin n ↦ ∑ j ∈ Iic k, ε j • ((-1 : ℝ) ^ (j : ℕ))‖ + 1 := by
  let c (j : ℕ) : ℝ := if h : j < n then ((ε ⟨j, h⟩ : ℤ) : ℝ) else 0
  let K := ‖fun k : Fin n ↦ ∑ j ∈ Iic k, ε j • ((-1 : ℝ) ^ (j : ℕ))‖
  have hpartial (k : ℕ) (hk : k ≤ n) : ‖∑ j ∈ range k, c j * (-1 : ℝ) ^ j‖ ≤ K := by
    rcases k with _ | k
    · simp only [range_zero, sum_empty, norm_zero]
      exact norm_nonneg _
    · have heq : ∑ j ∈ Iic (⟨k, by omega⟩ : Fin n), ε j • ((-1 : ℝ) ^ (j : ℕ)) =
          ∑ j ∈ range (k + 1), c j * (-1 : ℝ) ^ j := by
        rw [← Fin.sum_Iic_eq_sum_range (fun j ↦ c j * (-1 : ℝ) ^ j)
          (⟨k, by omega⟩ : Fin n)]
        apply sum_congr rfl
        intro j _
        simp [c, j.isLt, Units.smul_def, zsmul_eq_mul]
      rw [← heq]
      exact norm_le_pi_norm
        (fun k : Fin n ↦ ∑ j ∈ Iic k, ε j • ((-1 : ℝ) ^ (j : ℕ))) ⟨k, by omega⟩
  have hbound := sup_smul_state n c 0 K (fun i hi ↦ by
    rcases Int.units_eq_one_or (ε ⟨i, hi⟩) with h | h <;> simp [c, hi, h])
    (by simpa only [zero_add] using hpartial) n le_rfl
  have heq : paleyWalshProcess (finiteWordBits n) 0
      (fun j e ↦ c j • paleyWalshSupAmplitudes n j e) n w =
      ∑ i : Fin n, ε i •
        paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) i w := by
    rw [paleyWalshProcess_zero_smul_eq_sum, Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    simp [c, i.isLt, Units.smul_def, Int.cast_smul_eq_zsmul]
  rw [← heq]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun t ↦ by
    simpa only [zero_add] using (hbound w t).2

private theorem randomized_sup_le_max_add_one (n : ℕ)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) :
    rademacherELpNorm (fun i : Fin n ↦
      paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) i) (.ofReal p) μ ≤
      eLpNorm (fun ε : Fin n → ℤˣ ↦ fun k : Fin n ↦
        ∑ j ∈ Iic k, ε j • ((-1 : ℝ) ^ (j : ℕ))) (.ofReal p) (uniformOn Set.univ) + 1 := by
  let M (ε : Fin n → ℤˣ) : Fin n → ℝ :=
    fun k ↦ ∑ j ∈ Iic k, ε j • ((-1 : ℝ) ^ (j : ℕ))
  rw [rademacherELpNorm_def]
  calc
    _ ≤ eLpNorm (fun ε ↦ ENNReal.ofReal (‖M ε‖ + 1)) (.ofReal p) (uniformOn Set.univ) := by
      apply eLpNorm_mono_eNorm .of_discrete
      intro ε
      simpa only [eNorm_eq_self, measure_univ, ENNReal.one_rpow, one_mul, M] using
        eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p)
        (μ := μ) .of_discrete (.of_forall (norm_sum_units_smul_paleyWalshIncrement_sup_le n ε))
    _ = eLpNorm (fun ε ↦ ‖M ε‖ + 1) (.ofReal p) (uniformOn Set.univ) :=
      eLpNorm_ofReal _ (.of_forall fun _ ↦ by positivity)
    _ ≤ eLpNorm M (.ofReal p) (uniformOn Set.univ) + 1 := by
      have hp' : (1 : ℝ≥0∞) ≤ .ofReal p := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
      have htri := eLpNorm_add_le (μ := uniformOn (Set.univ : Set (Fin n → ℤˣ)))
        (f := fun ε ↦ ‖M ε‖) (g := fun _ ↦ (1 : ℝ)) hp'
      rw [eLpNorm_norm M .of_discrete, eLpNorm_const _ (by positivity :
        ENNReal.ofReal p ≠ 0) (NeZero.ne _)] at htri
      simpa only [Pi.add_def, Real.eNorm_eq_ofReal_abs, abs_one,
        ENNReal.ofReal_one, measure_univ, ENNReal.one_rpow, mul_one] using htri

/-- The randomization of the bounded supremum-norm witness has norm at most a constant
(depending only on the finite exponent) times the square root of the depth, plus one.
This holds for any probability law on the sampled leaves. -/
theorem rademacherELpNorm_paleyWalshSupAmplitudes_le (n : ℕ)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) :
    rademacherELpNorm (fun i : Fin n ↦
      paleyWalshIncrement (finiteWordBits n) (paleyWalshSupAmplitudes n) i) (.ofReal p) μ ≤
      ENNReal.ofReal (2 ^ (1 / p) * kahaneConst 2 p * Real.sqrt n + 1) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let M (ε : Fin n → ℤˣ) : Fin n → ℝ :=
    fun k ↦ ∑ j ∈ Iic k, ε j • ((-1 : ℝ) ^ (j : ℕ))
  have hscalar : rademacherMoment p (fun i : Fin n ↦ (-1 : ℝ) ^ (i : ℕ)) ≤
      kahaneConst 2 p * Real.sqrt n := by
    have h := rademacherMoment_le_kahaneConst_mul_rademacherSecondMoment hp0
      (fun _ : Fin n ↦ (1 : ℝ))
    rw [rademacherSecondMoment_const] at h
    simpa [← rademacherMoment_units_smul (fun i : Fin n ↦ (-1 : ℤˣ) ^ (i : ℕ)) p
      (fun _ ↦ (1 : ℝ)), Units.smul_def, zsmul_eq_mul] using h
  have hmax : eLpNorm M (.ofReal p) (uniformOn Set.univ) ≤
      ENNReal.ofReal (2 ^ (1 / p) * kahaneConst 2 p * Real.sqrt n) := by
    refine (eLpNorm_partial_sum_units_smul_le p (fun i : Fin n ↦ (-1 : ℝ) ^ (i : ℕ))).trans ?_
    have h2 : (2 : ℝ≥0∞) ^ (1 / p) = ENNReal.ofReal ((2 : ℝ) ^ (1 / p)) := by
      simpa only [ENNReal.ofReal_ofNat] using
        ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ 1 / p)
    rw [h2, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hscalar (by positivity))
  exact (randomized_sup_le_max_add_one n μ hp).trans (by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
    exact add_le_add hmax le_rfl)

/-- A uniform real-sign Paley–Walsh transform bound on the real supremum-norm space
with `2 ^ n` coordinates is at least `n / 2`. The tests may use any probability law on
`Fin n → Bool` and any positive exponent, including infinity. -/
theorem div_two_le_of_paleyWalsh_sup_bound (n : ℕ)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp : p ≠ 0)
    {C : ℝ≥0}
    (hC : ∀ (v : (k : ℕ) → (Fin k → Bool) → ((Fin n → Bool) → ℝ)) (c : ℕ → ℝ),
      (∀ k, ‖c k‖ = 1) →
      eLpNorm (paleyWalshProcess (finiteWordBits n) 0 (fun k e ↦ c k • v k e) n)
        p μ ≤
      C * eLpNorm (paleyWalshProcess (finiteWordBits n) 0 v n)
        p μ) :
    (n : ℝ) / 2 ≤ C := by
  have hbound := hC (paleyWalshSupAmplitudes n) (fun k ↦ (-1 : ℝ) ^ k)
    (fun k ↦ by simp)
  have h : (n : ℝ≥0∞) ≤ (C : ℝ≥0∞) * 2 := by
    refine (le_eLpNorm_paleyWalshProcess_sup_alternating n μ hp).trans
      (hbound.trans ?_)
    gcongr
    exact eLpNorm_paleyWalshProcess_sup_le n μ p
  have hreal : (n : ℝ) ≤ (C : ℝ) * 2 := by exact_mod_cast h
  linarith

end TauCeti
