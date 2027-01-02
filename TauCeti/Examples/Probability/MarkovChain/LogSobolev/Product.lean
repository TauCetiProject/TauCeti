/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.MarkovChain.LogSobolev.Comparison
public import TauCeti.Probability.MarkovChain.Product.LogSobolev
public import TauCeti.Probability.MarkovChain.Product.SpectralGap
import Mathlib.Tactic.NormNum
import TauCeti.Examples.Probability.MarkovChain.Comparison
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.MarkovChain.LogSobolev.Redraw

/-!
# Examples: logarithmic Sobolev constants of redrawing chains and of products

Write `α` for the logarithmic Sobolev constant, `γ` for the spectral gap, `c` for the two-point
constant `Real.twoPointConstant` and `π_min` for the least mass of a state.

* *States of mass zero.* The chain redrawing from the law `(0, 3/10, 7/10)` on `Fin 3` has
  `α = c(3/10) = (2/5) / log (7/3)`, while `π_min = 0` and `c(0) = 0`. So the formula
  `α = c(π_min)` for redrawing chains needs every state to have positive mass.
* *A product.* On `Fin 3 × Bool`, move the first coordinate with probability `7/25` by redrawing it
  uniformly, and the second with probability `18/25` by the two-state chain with switching
  probabilities `3/10` and `1/10`. The logarithmic Sobolev constant is that of the second
  coordinate, `α = (18/25) / (5 log 3)`, and the spectral gap is that of the first, `γ = 7/25`. So
  `α` and `γ` of a product can come from different coordinates.
* *A point mass among the factors.* On `Bool × Bool`, let both coordinates be redrawn with
  probability `1/2`, the first from the point mass at `false` and the second from the uniform law.
  Then `α = 1/4`, while the least of the two numbers `α_i / 2` is `0`. So the formula
  `α = min_i w_i α_i` needs factor laws that are not point masses. In general the least is taken
  over the coordinates whose law is not a point mass.
* *A coordinate that never moves.* If some coordinate has weight `0` and its factor law is not a
  point mass, then `α = 0`.

## References

* D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on Graphs*, 2002,
  Chapter 8, Examples 28 to 30 and Theorem 36.
* P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Ann. Appl. Probab. 6 (1996), 695–750.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval
open TauCeti.Examples.Dobrushin TauCeti.Examples.EigenvalueComparison
open TauCeti.Examples.LogSobolevComparison
open scoped NNReal

namespace TauCeti.Examples.LogSobolevProduct

/-! ### States of mass zero -/

/-- The law `(0, 3/10, 7/10)` on `Fin 3`. -/
def zeroMassLaw : Measure (Fin 3) := bernoulliMeasure 1 2 threeTenths

instance : IsProbabilityMeasure zeroMassLaw := by
  unfold zeroMassLaw; infer_instance

/-- The masses of `zeroMassLaw` are `0`, `3/10` and `7/10`. -/
theorem zeroMassLaw_real (i : Fin 3) : zeroMassLaw.real {i} = ![0, 3 / 10, 7 / 10] i := by
  rw [zeroMassLaw, bernoulliMeasure_real_apply _ (measurableSet_singleton i)]
  fin_cases i <;> simp
  norm_num

/-- The chain redrawing from `(0, 3/10, 7/10)` has logarithmic Sobolev constant
`c(3/10) = (2/5) / log (7/3)`: the state of mass zero does not count. -/
theorem logSobolevConstant_const_zeroMassLaw :
    (Kernel.const (Fin 3) zeroMassLaw).logSobolevConstant zeroMassLaw =
      2 / 5 / Real.log (7 / 3) := by
  rw [Kernel.logSobolevConstant_const_of_forall_le _ (x := 1) (by norm_num [zeroMassLaw_real])
    fun y hy ↦ ?_, zeroMassLaw_real, Real.twoPointConstant_of_ne (by norm_num)]
  · norm_num
  · simp only [zeroMassLaw_real] at hy ⊢
    fin_cases y
    · simp at hy
    all_goals norm_num

/-- The formula `α = c(π_min)` for the redrawing chain fails for the law `(0, 3/10, 7/10)`, which
does not charge every state: the right side is `c(0) = 0`. -/
example : Real.twoPointConstant (⨅ x, zeroMassLaw.real {x}) <
    (Kernel.const (Fin 3) zeroMassLaw).logSobolevConstant zeroMassLaw := by
  have h0 : ⨅ x, zeroMassLaw.real {x} = 0 :=
    le_antisymm ((ciInf_le (Set.finite_range _).bddBelow 0).trans_eq (by simp [zeroMassLaw_real]))
      (Real.iInf_nonneg fun _ ↦ measureReal_nonneg)
  rw [h0, Real.twoPointConstant_zero, logSobolevConstant_const_zeroMassLaw]
  have := Real.log_pos (by norm_num : (1 : ℝ) < 7 / 3)
  positivity

/-! ### A product of a redrawing chain and a two-state chain -/

/-- The two state spaces of the product: three points and two points. -/
abbrev Factor : Bool → Type
  | false => Fin 3
  | true => Bool

instance : ∀ i, Fintype (Factor i)
  | false => inferInstanceAs (Fintype (Fin 3))
  | true => inferInstanceAs (Fintype Bool)

instance : ∀ i, MeasurableSpace (Factor i)
  | false => inferInstanceAs (MeasurableSpace (Fin 3))
  | true => inferInstanceAs (MeasurableSpace Bool)

instance : ∀ i, MeasurableSingletonClass (Factor i)
  | false => inferInstanceAs (MeasurableSingletonClass (Fin 3))
  | true => inferInstanceAs (MeasurableSingletonClass Bool)

/-- The factor laws: the uniform law on three points and the law `(1/4, 3/4)` on two points. -/
def factorLaw : ∀ i, Measure (Factor i)
  | false => uniformOn (Set.univ : Set (Fin 3))
  | true => twoStateEquilibrium threeTenths oneTenth

instance : ∀ i, IsProbabilityMeasure (factorLaw i)
  | false => inferInstanceAs (IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 3))))
  | true => inferInstanceAs (IsProbabilityMeasure (twoStateEquilibrium threeTenths oneTenth))

/-- The factor chains: the chain redrawing uniformly from three points, and the two-state chain with
switching probabilities `3/10` and `1/10`. -/
def factorChain : ∀ i, Kernel (Factor i) (Factor i)
  | false => Kernel.const (Fin 3) (uniformOn Set.univ)
  | true => twoStateChain threeTenths oneTenth

instance : ∀ i, IsMarkovKernel (factorChain i)
  | false => inferInstanceAs (IsMarkovKernel (Kernel.const (Fin 3) (uniformOn Set.univ)))
  | true => inferInstanceAs (IsMarkovKernel (twoStateChain threeTenths oneTenth))

/-- The first factor law is the uniform law on three points. -/
@[simp]
theorem factorLaw_false : factorLaw false = uniformOn (Set.univ : Set (Fin 3)) := (rfl)

/-- The second factor law is the law `(1/4, 3/4)` on two points. -/
@[simp]
theorem factorLaw_true : factorLaw true = twoStateEquilibrium threeTenths oneTenth := (rfl)

/-- The first factor chain redraws uniformly from three points. -/
@[simp]
theorem factorChain_false :
    factorChain false = Kernel.const (Fin 3) (uniformOn (Set.univ : Set (Fin 3))) := (rfl)

/-- The second factor chain is the two-state chain with switching probabilities `3/10` and
`1/10`. -/
@[simp]
theorem factorChain_true : factorChain true = twoStateChain threeTenths oneTenth := (rfl)

/-- Neither factor law is a point mass. -/
theorem factorLaw_real_lt_one : ∀ i x, (factorLaw i).real {x} < 1
  | false, x => by
    rw [factorLaw_false, uniformOn_univ_real_singleton (x : Fin 3)]
    norm_num
  | true, false => by
    rw [factorLaw_true, twoStateEquilibrium_threeTenths_oneTenth_real_false]
    norm_num
  | true, true => by
    rw [factorLaw_true, twoStateEquilibrium_threeTenths_oneTenth_real_true]
    norm_num

/-- The chain redrawing uniformly from three points has logarithmic Sobolev constant
`c(1/3) = 1 / (3 log 2)`. -/
theorem logSobolevConstant_const_uniformOn_univ :
    (Kernel.const (Fin 3) (uniformOn Set.univ)).logSobolevConstant (uniformOn Set.univ) =
      1 / (3 * Real.log 2) := by
  rw [Kernel.logSobolevConstant_const _ fun x ↦ by norm_num [uniformOn_univ_real_singleton]]
  simp only [uniformOn_univ_real_singleton, ciInf_const, Fintype.card_fin]
  rw [Real.twoPointConstant_of_ne (by norm_num)]
  norm_num
  field

/-- The chain redrawing uniformly from three points has spectral gap `1`. -/
theorem spectralGap_const_uniformOn_univ :
    (Kernel.const (Fin 3) (uniformOn Set.univ)).spectralGap (uniformOn Set.univ) = 1 :=
  Kernel.spectralGap_const _ fun x ↦ by norm_num [uniformOn_univ_real_singleton]

/-- The product chain that moves the three-point coordinate with weight `u` and the two-point
coordinate with weight `v` has logarithmic Sobolev constant
`min (u / (3 log 2)) (v / (5 log 3))`. -/
theorem logSobolevConstant_coordinateKernel_factorChain (w : Bool → ℝ≥0) :
    (Kernel.coordinateKernel w factorChain).logSobolevConstant (Measure.pi factorLaw) =
      min (w false / (3 * Real.log 2)) (w true / (5 * Real.log 3)) := by
  rw [Kernel.logSobolevConstant_coordinateKernel _ _ _ factorLaw_real_lt_one,
    ← Finset.inf'_univ_eq_ciInf]
  simp [logSobolevConstant_const_uniformOn_univ,
    logSobolevConstant_twoStateChain_threeTenths_oneTenth, div_eq_mul_inv, min_comm]

/-- The product chain that moves the three-point coordinate with weight `u` and the two-point
coordinate with weight `v` has spectral gap `min u (2 v / 5)`. -/
theorem spectralGap_coordinateKernel_factorChain (w : Bool → ℝ≥0) :
    (Kernel.coordinateKernel w factorChain).spectralGap (Measure.pi factorLaw) =
      min (w false : ℝ) (2 * w true / 5) := by
  rw [Kernel.spectralGap_coordinateKernel _ _ _ factorLaw_real_lt_one,
    ← Finset.inf'_univ_eq_ciInf]
  simp [spectralGap_const_uniformOn_univ,
    MarkovChainComparison.spectralGap_threeTenths_oneTenth, min_comm]
  ring_nf

/-- The weights `7/25` for the three-point coordinate and `18/25` for the two-point one. -/
def factorWeight (i : Bool) : ℝ≥0 := if i then 18 / 25 else 7 / 25

/-- The three-point coordinate has weight `7/25`. -/
@[simp]
theorem factorWeight_false : factorWeight false = 7 / 25 := by simp [factorWeight]

/-- The two-point coordinate has weight `18/25`. -/
@[simp]
theorem factorWeight_true : factorWeight true = 18 / 25 := by simp [factorWeight]

instance : IsMarkovKernel (Kernel.coordinateKernel factorWeight factorChain) :=
  Kernel.isMarkovKernel_coordinateKernel _ _ <| by
    rw [← NNReal.coe_inj]
    norm_num

/-- With the weights `7/25` and `18/25` the logarithmic Sobolev constant of the product chain is
`(18/25) / (5 log 3)`, the weighted constant of the two-point coordinate. That of the three-point
coordinate, `(7/25) / (3 log 2)`, is larger. -/
example :
    (Kernel.coordinateKernel factorWeight factorChain).logSobolevConstant (Measure.pi factorLaw) =
        18 / 25 / (5 * Real.log 3) ∧
      18 / 25 / (5 * Real.log 3) < 7 / 25 / (3 * Real.log 2) := by
  have h : 18 / 25 / (5 * Real.log 3) < 7 / 25 / (3 * Real.log 2) := by
    -- `54 log 2 < 35 log 3`, as `2 ^ 54 < 3 ^ 35`.
    have h : Real.log (2 ^ 54) < Real.log (3 ^ 35) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast at h
    linarith
  refine ⟨?_, h⟩
  rw [logSobolevConstant_coordinateKernel_factorChain]
  simpa using h.le

/-- With the weights `7/25` and `18/25` the spectral gap of the product chain is `7/25`, the
weighted gap of the three-point coordinate. That of the two-point coordinate, `(18/25) (2/5)`, is
larger. So `α` and `γ` come from different coordinates. -/
example :
    (Kernel.coordinateKernel factorWeight factorChain).spectralGap (Measure.pi factorLaw) =
        7 / 25 ∧
      (7 / 25 : ℝ) < 18 / 25 * (2 / 5) := by
  rw [spectralGap_coordinateKernel_factorChain]
  norm_num

/-! ### A point mass among the factors -/

/-- The factor laws of the second product: the point mass at `false` and the uniform law on two
points. -/
def diracUniformLaw (i : Bool) : Measure Bool :=
  if i then twoStateEquilibrium half half else Measure.dirac false

instance (i : Bool) : IsProbabilityMeasure (diracUniformLaw i) := by
  unfold diracUniformLaw; split_ifs <;> infer_instance

/-- The first factor law of the second product is the point mass at `false`. -/
@[simp]
theorem diracUniformLaw_false : diracUniformLaw false = Measure.dirac false := by
  simp [diracUniformLaw]

/-- The second factor law of the second product is the uniform law on two points. -/
@[simp]
theorem diracUniformLaw_true : diracUniformLaw true = twoStateEquilibrium half half := by
  simp [diracUniformLaw]

/-- The chain redrawing from the uniform law on two points has logarithmic Sobolev constant
`1/2`. -/
theorem logSobolevConstant_const_diracUniformLaw_true :
    (Kernel.const Bool (diracUniformLaw true)).logSobolevConstant (diracUniformLaw true) =
      1 / 2 := by
  rw [diracUniformLaw_true,
    Kernel.logSobolevConstant_const _ fun x ↦ by norm_num [twoStateEquilibrium_half_half_real]]
  simp only [twoStateEquilibrium_half_half_real, ciInf_const, Real.twoPointConstant_half]

/-- The chain on `Bool × Bool` that redraws a coordinate chosen by a fair coin, the first from the
point mass at `false` and the second from the uniform law, has logarithmic Sobolev constant `1/4`:
the first coordinate is almost surely constant and plays no role. -/
theorem logSobolevConstant_coordinateKernel_diracUniformLaw :
    (Kernel.coordinateKernel (fun _ ↦ 1 / 2) fun i ↦
      Kernel.const Bool (diracUniformLaw i)).logSobolevConstant (Measure.pi diracUniformLaw) =
        1 / 4 := by
  have : Nonempty {i // ∀ x, (diracUniformLaw i).real {x} < 1} :=
    ⟨true, fun x ↦ by norm_num [twoStateEquilibrium_half_half_real]⟩
  rw [Kernel.logSobolevConstant_coordinateKernel_eq_iInf_subtype, iInf_congr (g := fun _ ↦ 1 / 4),
    ciInf_const]
  rintro ⟨i, hi⟩
  cases i
  · simpa using hi false
  · rw [logSobolevConstant_const_diracUniformLaw_true]
    norm_num

/-- The formula `α = min_i w_i α_i` for products fails when some factor law is a point mass: the
right side is `0` here. -/
example :
    ⨅ i, ((1 / 2 : ℝ≥0) : ℝ) *
        (Kernel.const Bool (diracUniformLaw i)).logSobolevConstant (diracUniformLaw i) <
      (Kernel.coordinateKernel (fun _ ↦ 1 / 2) fun i ↦
        Kernel.const Bool (diracUniformLaw i)).logSobolevConstant (Measure.pi diracUniformLaw) := by
  rw [logSobolevConstant_coordinateKernel_diracUniformLaw]
  exact (ciInf_le (Set.finite_range _).bddBelow false).trans_lt (by simp)

/-! ### A coordinate that never moves -/

/-- If a coordinate has weight `0` and its factor law is not a point mass, the logarithmic Sobolev
constant of the product chain is `0`. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*} [∀ i, Fintype (T i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)] (w : ι → ℝ≥0)
    (κ : ∀ i, Kernel (T i) (T i)) [∀ i, IsFiniteKernel (κ i)] (π : ∀ i, Measure (T i))
    [∀ i, IsProbabilityMeasure (π i)] {i : ι} (hπ : ∀ x, (π i).real {x} < 1) (hi : w i = 0) :
    (Kernel.coordinateKernel w κ).logSobolevConstant (Measure.pi π) = 0 := by
  refine le_antisymm ?_ (Kernel.logSobolevConstant_nonneg _ _)
  rw [Kernel.logSobolevConstant_coordinateKernel_eq_iInf_subtype]
  exact (ciInf_le (Set.finite_range _).bddBelow ⟨i, hπ⟩).trans_eq (by simp [hi])

end TauCeti.Examples.LogSobolevProduct
