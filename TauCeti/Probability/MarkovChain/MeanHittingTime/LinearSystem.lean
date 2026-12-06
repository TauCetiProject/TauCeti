/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Kernel.Matrix.Transition

/-!
# The real linear system for mean hitting times

On a finite state space `S`, let `A` be a set of states that is reachable from every state: for
every `x` some power of the kernel charges `A`, `0 < κ^n(x, A)`. Then every mean hitting time
`E_x τ_A` is finite, and `x ↦ E_x τ_A`, read in `ℝ`, is the unique real solution `h : S → ℝ` of the
first-step equations

* `h a = 0` for `a ∈ A`, and
* `h x = 1 + ∑ y, κ(x, y) h y` for `x ∉ A`.

This turns the least-solution characterization of mean hitting times
(`ProbabilityTheory.Kernel.isLeast_meanHittingTime`) into a square linear system over `ℝ`, the form
in which mean hitting times are computed and compared with the fundamental matrix of the chain.

*Finiteness.* By the least-solution characterization, it suffices to exhibit a finite real
supersolution (`ProbabilityTheory.Kernel.meanHittingTime_dirac_le_ofReal`). Let `d y` be the least
number of steps after which the chain started at `y` charges `A`. From `y ∉ A` some state charged
in one step has a smaller `d`; if every such step has probability at least `p > 0`, then with
`q = p / 2` and `N` the largest value of `d`, the function `(1 - q ^ d y) / q ^ N` is a
supersolution.

*Uniqueness.* The difference of two real solutions vanishes on `A` and is harmonic off `A`. By the
maximum principle (`ProbabilityTheory.Kernel.nonpos_of_forall_le_sum_measureReal_mul`), a function
that is nonpositive on `A` and subharmonic off `A` is nonpositive: its positive part is subharmonic
everywhere, so at a maximum it is at most its average over the law of the chain after `n` steps,
which charges `A`, where the positive part vanishes.

Reachability cannot be dropped: for a chain absorbed at a state outside `A`, the mean hitting time
from that state is `⊤` (`ProbabilityTheory.Kernel.meanHittingTime_dirac_eq_top_of_apply_eq_dirac`),
and the first-step equation there, `h x = 1 + h x`, has no real solution.

## Main results

* `ProbabilityTheory.Kernel.meanHittingTime_dirac_le_ofReal`: a real function, nonnegative on `A`,
  that satisfies `1 + ∑ y, κ(x, y) h y ≤ h x` off `A` bounds the mean hitting times.
* `ProbabilityTheory.Kernel.meanHittingTime_dirac_ne_top`: if `A` is reachable from every state,
  every `E_x τ_A` is finite.
* `ProbabilityTheory.Kernel.toReal_meanHittingTime_dirac_of_notMem`: the first-step equation for
  the real number `E_x τ_A`, when it is finite.
* `ProbabilityTheory.Kernel.nonpos_of_forall_le_sum_measureReal_mul`: the maximum principle for
  functions subharmonic off a set that is reachable from every state.
* `ProbabilityTheory.Kernel.eq_toReal_meanHittingTime_iff`: the real mean hitting times are the
  unique real solution of the first-step equations;
  `ProbabilityTheory.Kernel.meanHittingTime_ne_top_and_eq_iff` combines it with finiteness.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §1.3.
* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, Exercise 10.22.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] {A : Set S}

/-- **Real supersolutions bound the mean hitting times.** On a finite state space, if
`h : S → ℝ` is nonnegative on `A` and `1 + ∑ y, κ(x, y) h y ≤ h x` for every state `x ∉ A`, then
`E_x τ_A ≤ h x` for every state `x`. In particular every `E_x τ_A` is then finite. -/
theorem meanHittingTime_dirac_le_ofReal {h : S → ℝ} (hA0 : ∀ a ∈ A, 0 ≤ h a)
    (hh : ∀ x ∉ A, 1 + ∑ y, (κ x).real {y} * h y ≤ h x) (x : S) :
    κ.meanHittingTime (Measure.dirac x) A ≤ ENNReal.ofReal (h x) := by
  have : Nonempty S := ⟨x⟩
  -- A supersolution is nonnegative: at a negative minimum, necessarily outside `A`, it would be
  -- at least `1` more than its average after one step.
  have h0 (y : S) : 0 ≤ h y := by
    obtain ⟨y₀, hy₀⟩ := Finite.exists_min h
    refine le_trans ?_ (hy₀ y)
    by_contra hneg
    have hy₀A : y₀ ∉ A := fun hy => hneg (hA0 y₀ hy)
    have havg := le_transitionMatrix_mulVec_apply_of_forall_le (κ := κ) hy₀ y₀
    simp only [Matrix.mulVec, dotProduct, transitionMatrix_apply] at havg
    linarith [hh y₀ hy₀A]
  have hterm (y z : S) : 0 ≤ (κ y).real {z} * h z := mul_nonneg measureReal_nonneg (h0 z)
  refine meanHittingTime_dirac_le (κ := κ) (h := fun z => ENNReal.ofReal (h z))
    A.toFinite.measurableSet (fun y hy => ?_) x
  calc 1 + ∫⁻ z, ENNReal.ofReal (h z) ∂κ y
      = ENNReal.ofReal (1 + ∑ z, (κ y).real {z} * h z) := by
        rw [lintegral_fintype,
          ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun z _ => hterm y z),
          ENNReal.ofReal_one,
          ENNReal.ofReal_sum_of_nonneg fun z _ => hterm y z]
        refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
        rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (μ := κ y), mul_comm]
    _ ≤ ENNReal.ofReal (h y) := ENNReal.ofReal_le_ofReal (hh y hy)

/-- **A supersolution from a lower bound on the steps.** Let `d : S → ℕ` be bounded by `N` and
`0 < q ≤ 1`. If from `y` the chain moves with probability at least `2 q` to a state `z` with
`d z < d y`, then the function `(1 - q ^ d ·) / q ^ N` satisfies the first-step inequality at
`y`. -/
private theorem one_add_sum_le_of_lt {d : S → ℕ} {N : ℕ} (hdN : ∀ y, d y ≤ N) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) {y z : S} (hz : 2 * q ≤ (κ y).real {z}) (hzy : d z < d y) :
    1 + ∑ w, (κ y).real {w} * ((1 - q ^ d w) / q ^ N) ≤ (1 - q ^ d y) / q ^ N := by
  have hqN : 0 < q ^ N := pow_pos hq0 N
  -- The mean of `q ^ d` after one step from `y` is at least `2 q ^ d y`.
  set T : ℝ := ∑ w, (κ y).real {w} * q ^ d w
  have hT : 2 * q ^ d y ≤ T :=
    calc 2 * q ^ d y ≤ 2 * q * q ^ d z := by
          rw [mul_assoc, ← pow_succ']
          gcongr 2 * ?_
          exact pow_le_pow_of_le_one hq0.le hq1 hzy
      _ ≤ (κ y).real {z} * q ^ d z := by gcongr
      _ ≤ T := Finset.single_le_sum (f := fun w => (κ y).real {w} * q ^ d w)
          (fun w _ => mul_nonneg measureReal_nonneg (pow_nonneg hq0.le _)) (Finset.mem_univ _)
  have hsum : ∑ w, (κ y).real {w} * ((1 - q ^ d w) / q ^ N) = (1 - T) / q ^ N := by
    have hone : ∑ w, (κ y).real {w} = 1 := by simp
    calc ∑ w, (κ y).real {w} * ((1 - q ^ d w) / q ^ N)
        = ∑ w, ((κ y).real {w} - (κ y).real {w} * q ^ d w) / q ^ N :=
          Finset.sum_congr rfl fun w _ => by ring
      _ = (1 - T) / q ^ N := by rw [← Finset.sum_div, Finset.sum_sub_distrib, hone]
  have hkey : q ^ N + (1 - T) ≤ 1 - q ^ d y := by
    linarith [pow_le_pow_of_le_one hq0.le hq1 (hdN y)]
  calc 1 + ∑ w, (κ y).real {w} * ((1 - q ^ d w) / q ^ N)
      = (q ^ N + (1 - T)) / q ^ N := by rw [hsum, add_div, div_self hqN.ne']
    _ ≤ (1 - q ^ d y) / q ^ N := by gcongr

omit [Fintype S] in
/-- **Mean hitting times are finite when the target is reachable.** On a finite state space, if
some power of the kernel charges `A` from every state, then `E_x τ_A` is finite for every state
`x`. -/
theorem meanHittingTime_dirac_ne_top [Finite S] (hA : ∀ x, ∃ n : ℕ, 0 < (κ ^ n) x A) (x : S) :
    κ.meanHittingTime (Measure.dirac x) A ≠ ⊤ := by
  classical
  have := Fintype.ofFinite S
  have : Nonempty S := ⟨x⟩
  -- `d y` is the least number of steps after which the chain started at `y` charges `A`. From
  -- `y ∉ A` some state `s y` charged in one step has `d (s y) < d y`.
  set d : S → ℕ := fun y => Nat.find (hA y)
  have hstep (y : S) (hy : y ∉ A) : ∃ z, 0 < (κ y).real {z} ∧ d z < d y := by
    have hspec : 0 < (κ ^ d y) y A := Nat.find_spec (hA y)
    obtain ⟨n, hn⟩ : ∃ n, d y = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      rw [h0, pow_zero, one_def, id_apply, Measure.dirac_apply' _ A.toFinite.measurableSet,
        Set.indicator_of_notMem hy] at hspec
      exact lt_irrefl 0 hspec
    -- Some state `z` charged in one step charges `A` after `n` more steps.
    rw [hn, add_comm, pow_add_apply_eq_lintegral κ 1 n y A.toFinite.measurableSet, pow_one,
      lintegral_fintype] at hspec
    obtain ⟨z, -, hz⟩ := Finset.sum_pos_iff.1 hspec
    obtain ⟨hzA, hyz⟩ := ENNReal.mul_pos_iff.1 hz
    refine ⟨z, ?_, hn ▸ Nat.lt_succ_of_le (Nat.find_min' _ hzA)⟩
    rw [measureReal_def]
    exact ENNReal.toReal_pos hyz.ne' (measure_ne_top _ _)
  choose! s hs using hstep
  -- A uniform lower bound `p ∈ (0, 1]` for the probabilities of these steps.
  obtain ⟨p, hp0, hp1, hp⟩ : ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ y ∉ A, p ≤ (κ y).real {s y} := by
    obtain ⟨y₀, hy₀⟩ := Finite.exists_min fun y => if y ∈ A then 1 else (κ y).real {s y}
    refine ⟨if y₀ ∈ A then 1 else (κ y₀).real {s y₀}, ?_, ?_, fun y hy => ?_⟩
    · split_ifs with h
      exacts [zero_lt_one, (hs y₀ h).1]
    · split_ifs
      exacts [le_rfl, measureReal_le_one]
    · simpa [hy] using hy₀ y
  -- With `q = p / 2` and `N` the largest value of `d`, `(1 - q ^ d ·) / q ^ N` is a finite
  -- supersolution.
  have hq0 : 0 < p / 2 := half_pos hp0
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (meanHittingTime_dirac_le_ofReal
      (h := fun y => (1 - (p / 2) ^ d y) / (p / 2) ^ Finset.univ.sup d)
      (fun a _ => div_nonneg (sub_nonneg.2 (pow_le_one₀ hq0.le (by linarith)))
        (pow_pos hq0 _).le)
      (fun y hy => one_add_sum_le_of_lt (fun y => Finset.le_sup (Finset.mem_univ y)) hq0
        (by linarith) (by linarith [hp y hy]) (hs y hy).2) x)

/-- **The real first-step equation.** If the mean hitting time of `A` from a state `x ∉ A` is
finite, then, read in `ℝ`, `E_x τ_A = 1 + ∑ y, κ(x, y) E_y τ_A`. -/
theorem toReal_meanHittingTime_dirac_of_notMem {x : S} (hx : x ∉ A)
    (hfin : κ.meanHittingTime (Measure.dirac x) A ≠ ⊤) :
    (κ.meanHittingTime (Measure.dirac x) A).toReal =
      1 + ∑ y, (κ x).real {y} * (κ.meanHittingTime (Measure.dirac y) A).toReal := by
  rw [meanHittingTime_dirac_of_notMem A.toFinite.measurableSet hx, lintegral_fintype] at hfin ⊢
  have hsum := (ENNReal.add_ne_top.1 hfin).2
  rw [ENNReal.toReal_add ENNReal.one_ne_top hsum, ENNReal.toReal_one,
    ENNReal.toReal_sum fun y _ => ENNReal.sum_ne_top.1 hsum y (Finset.mem_univ y)]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  rw [ENNReal.toReal_mul, mul_comm, measureReal_def]

/-- **The maximum principle off a reachable set.** On a finite state space, let `A` be reachable
from every state. A function `u : S → ℝ` that is nonpositive on `A` and subharmonic off `A`,
`u x ≤ ∑ y, κ(x, y) u y` for every state `x ∉ A`, is nonpositive everywhere. -/
theorem nonpos_of_forall_le_sum_measureReal_mul (hA : ∀ x, ∃ n : ℕ, 0 < (κ ^ n) x A)
    {u : S → ℝ} (hA0 : ∀ a ∈ A, u a ≤ 0) (hu : ∀ x ∉ A, u x ≤ ∑ y, (κ x).real {y} * u y)
    (x : S) : u x ≤ 0 := by
  classical
  have : Nonempty S := ⟨x⟩
  -- One step of the chain is monotone.
  have hmono {g g' : S → ℝ} (hg : g ≤ g') (y : S) :
      (κ.transitionMatrix *ᵥ g) y ≤ (κ.transitionMatrix *ᵥ g') y :=
    dotProduct_le_dotProduct_of_nonneg_left hg (transitionMatrix_nonneg κ y)
  -- The positive part `f` of `u` is subharmonic everywhere, hence for every power of the chain.
  set f : S → ℝ := fun y => max (u y) 0 with hf
  have hsub (y : S) : f y ≤ (κ.transitionMatrix *ᵥ f) y := by
    have hnn : 0 ≤ (κ.transitionMatrix *ᵥ f) y :=
      le_transitionMatrix_mulVec_apply_of_forall_le (fun z => le_max_right _ _) y
    by_cases hy : y ∈ A
    · exact (max_eq_right (hA0 y hy)).trans_le hnn
    · refine max_le ((hu y hy).trans ?_) hnn
      simpa only [Matrix.mulVec, dotProduct, transitionMatrix_apply] using
        hmono (g := u) (fun z => le_max_left _ _) y
  have hpow (n : ℕ) (y : S) : f y ≤ ((κ ^ n).transitionMatrix *ᵥ f) y := by
    rw [transitionMatrix_pow]
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (hsub y).trans (hmono ih y)
  -- At a maximum `x₀` of `f`, the law after `n` steps charges `A`, where `f` vanishes.
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max f
  obtain ⟨n, hn⟩ := hA x₀
  have hAm : MeasurableSet A := A.toFinite.measurableSet
  have hle : f x₀ ≤ f x₀ - ((κ ^ n) x₀).real A * f x₀ :=
    calc f x₀ ≤ ((κ ^ n).transitionMatrix *ᵥ f) x₀ := hpow n x₀
      _ = ∫ y, f y ∂(κ ^ n) x₀ := by rw [transitionMatrix_mulVec]
      _ ≤ ∫ y, (f x₀ - A.indicator (fun _ => f x₀) y) ∂(κ ^ n) x₀ := by
          refine integral_mono Integrable.of_finite Integrable.of_finite fun y => ?_
          by_cases hy : y ∈ A
          · simp only [Set.indicator_of_mem hy, sub_self, hf, max_eq_right (hA0 y hy), le_rfl]
          · simpa only [Set.indicator_of_notMem hy, sub_zero] using hx₀ y
      _ = f x₀ - ((κ ^ n) x₀).real A * f x₀ := by
          rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
            integral_indicator_const _ hAm, probReal_univ, one_smul, smul_eq_mul]
  have hpos : 0 < ((κ ^ n) x₀).real A := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  have hmax : f x₀ ≤ 0 := by nlinarith
  exact (le_max_left _ _).trans ((hx₀ x).trans hmax)

/-- **The real mean hitting times are the unique real solution of the first-step equations.** On
a finite state space, if `A` is reachable from every state, a function `h : S → ℝ` is
`x ↦ E_x τ_A`, read in `ℝ`, exactly when `h a = 0` for `a ∈ A` and
`h x = 1 + ∑ y, κ(x, y) h y` for `x ∉ A`. -/
theorem eq_toReal_meanHittingTime_iff (hA : ∀ x, ∃ n : ℕ, 0 < (κ ^ n) x A) {h : S → ℝ} :
    h = (fun x => (κ.meanHittingTime (Measure.dirac x) A).toReal) ↔
      (∀ a ∈ A, h a = 0) ∧ ∀ x ∉ A, h x = 1 + ∑ y, (κ x).real {y} * h y := by
  -- The difference of two solutions is nonpositive, by the maximum principle.
  have hdiff {v w : S → ℝ} (hvA : ∀ a ∈ A, v a = 0)
      (hv : ∀ x ∉ A, v x = 1 + ∑ y, (κ x).real {y} * v y) (hwA : ∀ a ∈ A, w a = 0)
      (hw : ∀ x ∉ A, w x = 1 + ∑ y, (κ x).real {y} * w y) (x : S) : v x ≤ w x := by
    refine sub_nonpos.1 (nonpos_of_forall_le_sum_measureReal_mul (u := v - w) hA
      (fun a ha => by simp [hvA a ha, hwA a ha]) (fun y hy => ?_) x)
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    linarith [hv y hy, hw y hy]
  have hmA (a : S) (ha : a ∈ A) : (κ.meanHittingTime (Measure.dirac a) A).toReal = 0 := by
    rw [meanHittingTime_dirac_of_mem A.toFinite.measurableSet ha, ENNReal.toReal_zero]
  have hm (x : S) (hx : x ∉ A) := toReal_meanHittingTime_dirac_of_notMem hx
    (meanHittingTime_dirac_ne_top hA x)
  refine ⟨fun h => h ▸ ⟨hmA, hm⟩, fun ⟨hhA, hh⟩ => funext fun x => ?_⟩
  exact le_antisymm (hdiff hhA hh hmA hm x) (hdiff hmA hm hhA hh x)

/-- **The linear system for mean hitting times.** On a finite state space, if `A` is reachable
from every state, every `E_x τ_A` is finite, and `x ↦ E_x τ_A`, read in `ℝ`, is the unique real
function vanishing on `A` with `h x = 1 + ∑ y, κ(x, y) h y` for every state `x ∉ A`. -/
theorem meanHittingTime_ne_top_and_eq_iff (hA : ∀ x, ∃ n : ℕ, 0 < (κ ^ n) x A) :
    (∀ x, κ.meanHittingTime (Measure.dirac x) A ≠ ⊤) ∧
      ∀ h : S → ℝ, ((∀ a ∈ A, h a = 0) ∧ ∀ x ∉ A, h x = 1 + ∑ y, (κ x).real {y} * h y) ↔
        h = fun x => (κ.meanHittingTime (Measure.dirac x) A).toReal :=
  ⟨meanHittingTime_dirac_ne_top hA, fun _ => (eq_toReal_meanHittingTime_iff hA).symm⟩

end ProbabilityTheory.Kernel
