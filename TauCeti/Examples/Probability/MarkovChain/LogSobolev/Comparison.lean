/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.MarkovChain.EigenvalueComparison
public import TauCeti.Probability.MarkovChain.LogSobolev.Comparison
public import TauCeti.Probability.MarkovChain.LogSobolev.TwoPoint
public import Mathlib.Probability.UniformOn
import Mathlib.Tactic.NormNum
import TauCeti.MeasureTheory.Integral.Entropy.Finite.Basic
import TauCeti.MeasureTheory.Integral.Entropy.Finite.Comparison
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Kernel.OfFunOfCountable
import TauCeti.Probability.MarkovChain.Examples.TwoState.SpectralGap
import TauCeti.Probability.Moments.Variance

/-!
# Examples: comparing the logarithmic Sobolev constants of two chains

Worked cases of the comparison of entropies
`MeasureTheory.Measure.entropy_le_iSup_measureReal_div_mul_entropy`,
`Ent_π(g) ≤ (max_x π(x) / π'(x)) Ent_π'(g)`, and of the comparison of logarithmic Sobolev
constants `ProbabilityTheory.Kernel.logSobolevConstant_le_of_dirichletForm_le`,
`α' ≤ (max_x π(x) / π'(x)) · a · α` when `π` is stationary for `κ`, `π ≪ π'` and `E' ≤ a E`, and
of its hypotheses.

* *Two states.* The chain moving from `false` to `true` with probability `3/10` and back with
  probability `1/10`, with its stationary law `π = (1/4, 3/4)`, has `α = (2/5) c(1/4)
  = 1 / (5 log 3) ≈ 0.182`, where `c` is the two-point constant. The chain redrawing from the
  uniform law `π'` has `α' = c(1/2) = 1/2`. With `E' = (10/3) E` and mass ratio `3/2` the
  comparison reads `1/2 ≤ (3/2) (10/3) / (5 log 3) = 1 / log 3 ≈ 0.910`.
* *Entropies.* For the indicator of `false`, both `Ent_π` and `Ent_π'` are `(log 2) / 2`, and the
  constant of the comparison of entropies is `3/2`.
* *Stationarity is needed.* Under the point mass at `false`, the chain sending both states to
  `true` has `E(f) = (f(false) - f(true))² / 2` and `α = 0`; against the uniform redrawing chain,
  `E' = E / 2`, the mass ratio is `2`, and `α' = 1/2`, so the bound would read `1/2 ≤ 0`. The
  point mass is not stationary.
* *Absolute continuity is needed.* On `Fin 3`, the chain redrawing uniformly from `{0, 1}` at `0`
  and at `1` and fixing `2` has the uniform law `π` as a stationary law. Against the same chain
  with the law `π' = (1/2, 1/2, 0)`, `E' = (3/2) E` and the mass ratio is `2/3` (the quotient at
  `2` being the junk value `0`). But `α = 0`, since the indicator of `2` has `E = 0` and positive
  entropy, while `α' = c(1/2) = 1/2`: the bound would read `1/2 ≤ 0`. Here `π` is not absolutely
  continuous with respect to `π'`. The same pair has spectral gaps `γ = 0` and `γ' = 1`.

## References

* D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on Graphs*, 2002,
  Chapter 8, Lemma 8.38 and Corollary 8.39.
* P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Ann. Appl. Probab. 6 (1996), 695–750, for the two-point constant.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval
open TauCeti.Examples.Dobrushin TauCeti.Examples.EigenvalueComparison

namespace TauCeti.Examples.LogSobolevComparison

/-! ### The two-state chain against the uniform redrawing chain -/

/-- The uniform redrawing chain on `Bool` has logarithmic Sobolev constant `c(1/2) = 1/2`. -/
theorem logSobolevConstant_twoStateChain_half_half :
    (twoStateChain half half).logSobolevConstant (twoStateEquilibrium half half) = 1 / 2 := by
  rw [Kernel.logSobolevConstant_bool, twoStateEquilibrium_half_half_real,
    twoStateEquilibrium_half_half_real, twoStateChain_false_real_true,
    twoStateChain_true_real_false, coe_half, Real.twoPointConstant_half]
  norm_num

/-- The two-state chain with `a = 3/10` and `b = 1/10` and its stationary law `(1/4, 3/4)` has
logarithmic Sobolev constant `(2/5) c(1/4) = 1 / (5 log 3)`. -/
theorem logSobolevConstant_twoStateChain_threeTenths_oneTenth :
    (twoStateChain threeTenths oneTenth).logSobolevConstant
      (twoStateEquilibrium threeTenths oneTenth) = 1 / (5 * Real.log 3) := by
  rw [Kernel.logSobolevConstant_bool, twoStateEquilibrium_threeTenths_oneTenth_real_false,
    twoStateEquilibrium_threeTenths_oneTenth_real_true, twoStateChain_false_real_true,
    twoStateChain_true_real_false, coe_threeTenths, coe_oneTenth,
    Real.twoPointConstant_of_ne (by norm_num)]
  norm_num
  ring

/-- The two-state chain with `a = 3/10` and `b = 1/10` and its stationary law `(1/4, 3/4)` has
spectral gap `a + b = 2/5`. -/
theorem spectralGap_twoStateChain_threeTenths_oneTenth :
    (twoStateChain threeTenths oneTenth).spectralGap (twoStateEquilibrium threeTenths oneTenth) =
      2 / 5 :=
  (twoStateChain_spectralGap (by simp [← Subtype.coe_ne_coe])
    (by simp [← Subtype.coe_ne_coe])).trans (by norm_num)

/-- The comparison of logarithmic Sobolev constants for the two-state pair, from
`E' = (10/3) E`: the bound is `(3/2) (10/3) / (5 log 3) = 1 / log 3`. -/
theorem logSobolevConstant_half_half_le :
    (twoStateChain half half).logSobolevConstant (twoStateEquilibrium half half) ≤
      1 / Real.log 3 := by
  have h := Kernel.logSobolevConstant_le_of_dirichletForm_le (twoStateChain threeTenths oneTenth)
    (twoStateChain half half) _ _ (twoStateChain_invariant_twoStateEquilibrium _ _)
    (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun x =>
      (twoStateEquilibrium_half_half_pos x).ne') fun f =>
      (dirichletForm_half_half_eq_mul_threeTenths_oneTenth f).le
  rw [iSup_measureReal_div_threeTenths_oneTenth_half_half,
    logSobolevConstant_twoStateChain_threeTenths_oneTenth] at h
  convert h using 1
  field_simp
  norm_num

/-- `log 3 < 2`, so that `1/2 < 1 / log 3`: the comparison for the two-state pair is not an
equality. -/
theorem half_lt_one_div_log_three : 1 / 2 < 1 / Real.log 3 := by
  have h0 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : Real.log 3 < 2 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
    linarith
  exact one_div_lt_one_div_of_lt h0 h1

/-! ### The comparison of entropies -/

/-- The indicator of `false` has entropy `(log 2) / 2` under `(1/4, 3/4)`. -/
theorem entropy_indicator_false_threeTenths_oneTenth :
    (twoStateEquilibrium threeTenths oneTenth).entropy (({false} : Set Bool).indicator 1) =
      Real.log 2 / 2 := by
  rw [Measure.entropy_indicator_one _ (measurableSet_singleton false),
    twoStateEquilibrium_threeTenths_oneTenth_real_false,
    show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
  ring

/-- The indicator of `false` has entropy `(log 2) / 2` under the uniform law. -/
theorem entropy_indicator_false_half_half :
    (twoStateEquilibrium half half).entropy (({false} : Set Bool).indicator 1) =
      Real.log 2 / 2 := by
  rw [Measure.entropy_indicator_one _ (measurableSet_singleton false),
    twoStateEquilibrium_half_half_real, one_div, Real.log_inv]
  ring

-- The comparison of entropies for the indicator of `false`: `(log 2) / 2 ≤ (3/2) (log 2) / 2`.
example :
    (twoStateEquilibrium threeTenths oneTenth).entropy (({false} : Set Bool).indicator 1) ≤
      3 / 2 * (twoStateEquilibrium half half).entropy (({false} : Set Bool).indicator 1) := by
  have h := (twoStateEquilibrium threeTenths oneTenth).entropy_le_iSup_measureReal_div_mul_entropy
    (twoStateEquilibrium half half) (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero
      fun x => (twoStateEquilibrium_half_half_pos x).ne')
    (g := ({false} : Set Bool).indicator 1)
    (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  rwa [iSup_measureReal_div_threeTenths_oneTenth_half_half] at h

/-! ### Stationarity is needed -/

/-- The chain sending both states of `Bool` to `true` is not stationary for the point mass at
`false`. -/
theorem not_invariant_twoStateChain_one_zero_dirac_false :
    ¬ (twoStateChain 1 0).Invariant (Measure.dirac false) := by
  rw [twoStateChain_invariant_iff 1 0 (by simp)]
  intro h
  have h' := congrArg (fun μ : Measure Bool => μ.real {true}) h
  simp at h'

/-- The Dirichlet form of the uniform redrawing chain under the uniform law is half that of the
chain sending both states to `true` under the point mass at `false`. -/
theorem dirichletForm_half_half_eq_half_mul_one_zero (f : Bool → ℝ) :
    (twoStateChain half half).dirichletForm (twoStateEquilibrium half half) f =
      1 / 2 * (twoStateChain 1 0).dirichletForm (Measure.dirac false) f := by
  rw [Kernel.dirichletForm_bool, Kernel.dirichletForm_bool, twoStateEquilibrium_half_half_real,
    twoStateEquilibrium_half_half_real]
  simp [measureReal_def]
  ring

/-- The largest mass ratio of the point mass at `false` against the uniform law is `2`. -/
theorem iSup_dirac_false_div_half_half :
    ⨆ x, (Measure.dirac false).real {x} / (twoStateEquilibrium half half).real {x} = 2 := by
  refine le_antisymm (ciSup_le fun x => ?_) (le_ciSup_of_le (Set.finite_range _).bddAbove false ?_)
  · cases x <;> rw [twoStateEquilibrium_half_half_real] <;> simp [measureReal_def]
  · rw [twoStateEquilibrium_half_half_real]
    simp [measureReal_def]

-- Apart from stationarity, the hypotheses of the comparison hold, with `a = 1/2`.
example : Measure.dirac false ≪ twoStateEquilibrium half half ∧
    ∀ f, (twoStateChain half half).dirichletForm (twoStateEquilibrium half half) f ≤
      1 / 2 * (twoStateChain 1 0).dirichletForm (Measure.dirac false) f :=
  ⟨TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun x =>
    (twoStateEquilibrium_half_half_pos x).ne',
    fun f => (dirichletForm_half_half_eq_half_mul_one_zero f).le⟩

-- Without stationarity the comparison fails: `α' = 1/2`, while the bound
-- `2 · (1/2) · α` vanishes, since `α = 0` for a point mass.
example :
    ¬ (twoStateChain half half).logSobolevConstant (twoStateEquilibrium half half) ≤
      (⨆ x, (Measure.dirac false).real {x} / (twoStateEquilibrium half half).real {x}) * (1 / 2) *
        (twoStateChain 1 0).logSobolevConstant (Measure.dirac false) := by
  rw [logSobolevConstant_twoStateChain_half_half, Kernel.logSobolevConstant_dirac]
  norm_num

/-! ### Absolute continuity is needed -/

/-- The uniform law on the two states `0` and `1` of `Fin 3`; it does not charge `2`. -/
def pairLaw : Measure (Fin 3) := uniformOn ((({0, 1} : Finset (Fin 3))) : Set (Fin 3))

instance : IsProbabilityMeasure pairLaw :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨0, by simp⟩

/-- The law `pairLaw` charges `0` and `1` with `1/2` each, and not `2`. -/
theorem pairLaw_real (i : Fin 3) : pairLaw.real {i} = if i = 2 then 0 else 1 / 2 := by
  rw [pairLaw, measureReal_def, Finset.uniformOn_coe_finset_apply_singleton]
  fin_cases i <;> simp

/-- The chain on `Fin 3` that redraws from `pairLaw` at `0` and at `1` and fixes `2`. -/
def pairRedrawChain : Kernel (Fin 3) (Fin 3) :=
  Kernel.ofFunOfCountable fun x => if x = 2 then Measure.dirac 2 else pairLaw

/-- The chain `pairRedrawChain` fixes `2` and redraws from `pairLaw` elsewhere. -/
theorem pairRedrawChain_apply (x : Fin 3) :
    pairRedrawChain x = if x = 2 then Measure.dirac 2 else pairLaw :=
  Kernel.ofFunOfCountable_apply _ _

instance : IsMarkovKernel pairRedrawChain :=
  Kernel.isMarkovKernel_ofFunOfCountable fun x => by split_ifs <;> infer_instance

/-- The transition probabilities of `pairRedrawChain`. -/
theorem pairRedrawChain_real (x y : Fin 3) :
    (pairRedrawChain x).real {y} =
      if x = 2 then (if y = 2 then 1 else 0) else pairLaw.real {y} := by
  rw [pairRedrawChain_apply]
  split_ifs with hx hy
  · simp [hy]
  · simp [measureReal_def, Ne.symm hy]
  · rfl

/-- The Dirichlet form of `pairRedrawChain` under any measure `μ` is
`(μ(0) + μ(1)) (f(0) - f(1))² / 4`: only the transitions between `0` and `1` count. -/
theorem dirichletForm_pairRedrawChain (μ : Measure (Fin 3)) (f : Fin 3 → ℝ) :
    pairRedrawChain.dirichletForm μ f = (μ.real {0} + μ.real {1}) * (f 0 - f 1) ^ 2 / 4 := by
  rw [Kernel.dirichletForm_def]
  simp only [Fin.sum_univ_three, pairRedrawChain_real, pairLaw_real]
  norm_num
  ring

/-- Under any measure, the indicator of `2` has zero Dirichlet form for `pairRedrawChain`. -/
theorem dirichletForm_pairRedrawChain_indicator_two (μ : Measure (Fin 3)) :
    pairRedrawChain.dirichletForm μ (fun i => if i = 2 then 1 else 0) = 0 := by
  simp [dirichletForm_pairRedrawChain]

/-- The uniform law on `Fin 3` is stationary for `pairRedrawChain`, which is symmetric. -/
theorem pairRedrawChain_invariant_uniformOn_univ :
    pairRedrawChain.Invariant (uniformOn (Set.univ : Set (Fin 3))) := by
  refine ((Kernel.isReversible_iff_measureReal_mul_transitionMatrix _ _).2 fun x y => ?_).invariant
  simp only [Kernel.transitionMatrix_apply, uniformOn_univ_real_singleton, pairRedrawChain_real,
    pairLaw_real]
  fin_cases x <;> fin_cases y <;> simp

/-- The uniform law on `Fin 3` is not absolutely continuous with respect to `pairLaw`. -/
theorem not_uniformOn_univ_absolutelyContinuous_pairLaw :
    ¬ (uniformOn (Set.univ : Set (Fin 3))) ≪ pairLaw := by
  intro h
  have h2 : pairLaw {2} = 0 := by
    have := pairLaw_real 2
    simp only [↓reduceIte] at this
    rwa [measureReal_eq_zero_iff] at this
  have := uniformOn_univ_real_singleton (2 : Fin 3)
  rw [measureReal_def, h h2] at this
  norm_num at this

/-- The Dirichlet forms of the pair: `E' = (f(0) - f(1))² / 4` under `pairLaw` is `3/2` times
`E = (f(0) - f(1))² / 6` under the uniform law. -/
theorem dirichletForm_pairLaw_eq_mul_uniformOn_univ (f : Fin 3 → ℝ) :
    pairRedrawChain.dirichletForm pairLaw f =
      3 / 2 * pairRedrawChain.dirichletForm (uniformOn (Set.univ : Set (Fin 3))) f := by
  simp only [dirichletForm_pairRedrawChain, pairLaw_real, uniformOn_univ_real_singleton,
    Fintype.card_fin]
  norm_num
  ring

/-- The largest mass ratio of the uniform law on `Fin 3` against `pairLaw` is `2/3`: the
quotient at `2` is the junk value `0`. -/
theorem iSup_uniformOn_univ_div_pairLaw :
    ⨆ i, (uniformOn (Set.univ : Set (Fin 3))).real {i} / pairLaw.real {i} = 2 / 3 := by
  refine le_antisymm (ciSup_le fun i => ?_) (le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_)
  · fin_cases i <;> simp [uniformOn_univ_real_singleton, Fintype.card_fin, pairLaw_real] <;>
      norm_num
  · simp [uniformOn_univ_real_singleton, Fintype.card_fin, pairLaw_real]
    norm_num

/-- The square of the indicator of `2` has entropy `(log 3) / 3` under the uniform law on
`Fin 3`. -/
theorem entropy_indicator_two_sq :
    (uniformOn (Set.univ : Set (Fin 3))).entropy
      (fun i => (if i = 2 then (1 : ℝ) else 0) ^ 2) = Real.log 3 / 3 := by
  have hsq : (fun i : Fin 3 => (if i = 2 then (1 : ℝ) else 0) ^ 2) =
      ({2} : Set (Fin 3)).indicator 1 :=
    funext fun i => by by_cases hi : i = 2 <;> simp [hi]
  rw [hsq, Measure.entropy_indicator_one _ (measurableSet_singleton 2),
    uniformOn_univ_real_singleton, Fintype.card_fin, Nat.cast_ofNat, Real.log_inv]
  ring

/-- Under the uniform law on `Fin 3`, `pairRedrawChain` has logarithmic Sobolev constant `0`: the
indicator of `2` has `E = 0` and positive entropy. -/
theorem logSobolevConstant_pairRedrawChain_uniformOn_univ :
    pairRedrawChain.logSobolevConstant (uniformOn (Set.univ : Set (Fin 3))) = 0 := by
  refine le_antisymm ?_ (Kernel.logSobolevConstant_nonneg _ _)
  have h := Kernel.logSobolevConstant_le_dirichletForm_div_entropy_sq pairRedrawChain
    (uniformOn (Set.univ : Set (Fin 3)))
    (by rw [entropy_indicator_two_sq]; positivity)
  rwa [dirichletForm_pairRedrawChain_indicator_two, zero_div] at h

/-- The embedding of `Bool` onto the two states `0` and `1` of `Fin 3`. -/
private def boolToFin : Bool → Fin 3 := fun b => if b then 1 else 0

/-- Under `pairLaw` the entropy of a function on `Fin 3` is that of its restriction to `{0, 1}`
under the uniform law on `Bool`. -/
private theorem entropy_pairLaw (h : Fin 3 → ℝ) :
    pairLaw.entropy h = (twoStateEquilibrium half half).entropy (h ∘ boolToFin) := by
  rw [Measure.entropy_bool, Measure.entropy_def, integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite]
  simp only [Fin.sum_univ_three, smul_eq_mul, pairLaw_real, twoStateEquilibrium_half_half_real,
    Function.comp_apply, boolToFin]
  norm_num

/-- Under `pairLaw` the Dirichlet form of `pairRedrawChain` at a function on `Fin 3` is that of
the uniform redrawing chain on `Bool` at its restriction to `{0, 1}`. -/
private theorem dirichletForm_pairLaw_eq_comp_boolToFin (f : Fin 3 → ℝ) :
    pairRedrawChain.dirichletForm pairLaw f =
      (twoStateChain half half).dirichletForm (twoStateEquilibrium half half) (f ∘ boolToFin) := by
  rw [dirichletForm_pairRedrawChain, Kernel.dirichletForm_bool, pairLaw_real, pairLaw_real,
    twoStateEquilibrium_half_half_real, twoStateEquilibrium_half_half_real]
  simp only [twoStateChain_false_real_true, twoStateChain_true_real_false, coe_half,
    Function.comp_apply, boolToFin]
  norm_num
  ring

/-- Under `pairLaw`, `pairRedrawChain` has logarithmic Sobolev constant `c(1/2) = 1/2`, that of
the uniform redrawing chain on `Bool`: both its Dirichlet form and the entropy see only the
restriction of a function to `{0, 1}`. -/
theorem logSobolevConstant_pairRedrawChain_pairLaw :
    pairRedrawChain.logSobolevConstant pairLaw = 1 / 2 := by
  rw [← logSobolevConstant_twoStateChain_half_half]
  refine le_antisymm ?_ ?_
  · -- Every quotient on `Bool` is a quotient on `Fin 3`, for the extension `g ∘ boolToFin⁻¹`.
    obtain ⟨g₀, hg₀⟩ := Measure.exists_entropy_sq_ne_zero_of_forall_measureReal_singleton_lt_one
      (twoStateEquilibrium half half) fun x => by rw [twoStateEquilibrium_half_half_real]; norm_num
    refine (twoStateChain half half).le_logSobolevConstant _ ⟨g₀, hg₀⟩ fun g hg => ?_
    let f : Fin 3 → ℝ := fun i => if i = 1 then g true else g false
    have hfg : f ∘ boolToFin = g := funext fun b => by cases b <;> simp [f, boolToFin]
    have hsq : (fun i => f i ^ 2) ∘ boolToFin = fun b => g b ^ 2 :=
      funext fun b => by simp [← hfg]
    have hf : pairLaw.entropy (fun i => f i ^ 2) ≠ 0 := by
      rwa [entropy_pairLaw, hsq]
    have h := pairRedrawChain.logSobolevConstant_le_dirichletForm_div_entropy_sq pairLaw hf
    rwa [dirichletForm_pairLaw_eq_comp_boolToFin, entropy_pairLaw, hfg, hsq] at h
  · -- Every function on `Fin 3` satisfies the inequality on `Bool` through its restriction.
    refine pairRedrawChain.le_logSobolevConstant_of_mul_entropy_sq_le_dirichletForm pairLaw
      ⟨fun i => if i = 0 then 1 else 0, ?_⟩ fun f => ?_
    · have hsq : (fun i : Fin 3 => (if i = 0 then (1 : ℝ) else 0) ^ 2) ∘ boolToFin =
          ({false} : Set Bool).indicator 1 :=
        funext fun b => by cases b <;> simp [boolToFin]
      rw [entropy_pairLaw, hsq, entropy_indicator_false_half_half]
      exact div_ne_zero (Real.log_pos one_lt_two).ne' two_ne_zero
    · rw [entropy_pairLaw, dirichletForm_pairLaw_eq_comp_boolToFin]
      exact (twoStateChain half half).logSobolevConstant_mul_entropy_sq_le_dirichletForm _
        (f ∘ boolToFin)

-- Apart from absolute continuity, the hypotheses of the comparison hold, with `a = 3/2`.
example : pairRedrawChain.Invariant (uniformOn (Set.univ : Set (Fin 3))) ∧
    ∀ f, pairRedrawChain.dirichletForm pairLaw f ≤
      3 / 2 * pairRedrawChain.dirichletForm (uniformOn (Set.univ : Set (Fin 3))) f :=
  ⟨pairRedrawChain_invariant_uniformOn_univ,
    fun f => (dirichletForm_pairLaw_eq_mul_uniformOn_univ f).le⟩

-- Without absolute continuity the comparison fails: `α' = 1/2`, while the bound vanishes,
-- since `α = 0`.
example :
    ¬ pairRedrawChain.logSobolevConstant pairLaw ≤
      (⨆ i, (uniformOn (Set.univ : Set (Fin 3))).real {i} / pairLaw.real {i}) * (3 / 2) *
        pairRedrawChain.logSobolevConstant (uniformOn (Set.univ : Set (Fin 3))) := by
  rw [logSobolevConstant_pairRedrawChain_pairLaw, logSobolevConstant_pairRedrawChain_uniformOn_univ]
  norm_num

/-- Under `pairLaw` the variance of a function on `Fin 3` is `(f(0) - f(1))² / 4`. -/
theorem variance_pairLaw (f : Fin 3 → ℝ) : Var[f; pairLaw] = (f 0 - f 1) ^ 2 / 4 := by
  rw [TauCeti.variance_fintype, integral_fintype Integrable.of_finite]
  simp only [Fin.sum_univ_three, smul_eq_mul, pairLaw_real]
  norm_num
  ring

/-- Under `pairLaw`, `pairRedrawChain` has spectral gap `1`: its Dirichlet form is the variance. -/
theorem spectralGap_pairRedrawChain_pairLaw : pairRedrawChain.spectralGap pairLaw = 1 := by
  have hE (f : Fin 3 → ℝ) : pairRedrawChain.dirichletForm pairLaw f = Var[f; pairLaw] := by
    rw [dirichletForm_pairRedrawChain, variance_pairLaw, pairLaw_real, pairLaw_real]
    norm_num
  have hv : Var[fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0; pairLaw] ≠ 0 := by
    rw [variance_pairLaw]
    norm_num
  refine le_antisymm ?_ (Kernel.le_spectralGap ⟨_, hv⟩ fun g hg => ?_)
  · simpa [hE, div_self hv] using Kernel.spectralGap_le_dirichletForm_div_variance
      (κ := pairRedrawChain) hv
  · rw [hE, div_self hg]

/-- Under the uniform law on `Fin 3`, `pairRedrawChain` has spectral gap `0`: the indicator of
`2` has `E = 0` and positive variance. -/
theorem spectralGap_pairRedrawChain_uniformOn_univ :
    pairRedrawChain.spectralGap (uniformOn (Set.univ : Set (Fin 3))) = 0 := by
  have hv : Var[fun i : Fin 3 => if i = 2 then (1 : ℝ) else 0;
      uniformOn (Set.univ : Set (Fin 3))] ≠ 0 := by
    rw [TauCeti.variance_fintype, integral_fintype Integrable.of_finite]
    simp only [Fin.sum_univ_three, smul_eq_mul, uniformOn_univ_real_singleton, Fintype.card_fin]
    norm_num
  refine le_antisymm ?_ Kernel.spectralGap_nonneg
  have h := Kernel.spectralGap_le_dirichletForm_div_variance (κ := pairRedrawChain) hv
  rwa [dirichletForm_pairRedrawChain_indicator_two, zero_div] at h

end TauCeti.Examples.LogSobolevComparison
