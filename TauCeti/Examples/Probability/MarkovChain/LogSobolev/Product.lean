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
import TauCeti.MeasureTheory.Integral.Entropy.Finite.Basic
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
  `α = min_i w_i α_i` needs factor laws that are not point masses.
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
def degenerateLaw : Measure (Fin 3) := bernoulliMeasure 1 2 threeTenths

instance : IsProbabilityMeasure degenerateLaw := by
  unfold degenerateLaw; infer_instance

/-- The masses of `degenerateLaw` are `0`, `3/10` and `7/10`. -/
theorem degenerateLaw_real (i : Fin 3) : degenerateLaw.real {i} = ![0, 3 / 10, 7 / 10] i := by
  rw [degenerateLaw, bernoulliMeasure_real_apply _ (measurableSet_singleton i)]
  fin_cases i <;> simp
  norm_num

/-- The chain redrawing from `(0, 3/10, 7/10)` has logarithmic Sobolev constant
`c(3/10) = (2/5) / log (7/3)`: the state of mass zero does not count. -/
theorem logSobolevConstant_const_degenerateLaw :
    (Kernel.const (Fin 3) degenerateLaw).logSobolevConstant degenerateLaw =
      2 / 5 / Real.log (7 / 3) := by
  rw [Kernel.logSobolevConstant_const_of_forall_le _ (x := 1) (by norm_num [degenerateLaw_real])
    fun y hy ↦ ?_, degenerateLaw_real, Real.twoPointConstant_of_ne (by norm_num)]
  · norm_num
  · simp only [degenerateLaw_real] at hy ⊢
    fin_cases y
    · simp at hy
    all_goals norm_num

/-- The formula `α = c(π_min)` for the redrawing chain fails for the law `(0, 3/10, 7/10)`, which
does not charge every state: the right side is `c(0) = 0`. -/
example : Real.twoPointConstant (⨅ x, degenerateLaw.real {x}) <
    (Kernel.const (Fin 3) degenerateLaw).logSobolevConstant degenerateLaw := by
  have h0 : ⨅ x, degenerateLaw.real {x} = 0 :=
    le_antisymm ((ciInf_le (Set.finite_range _).bddBelow 0).trans_eq (by simp [degenerateLaw_real]))
      (Real.iInf_nonneg fun _ ↦ measureReal_nonneg)
  rw [h0, Real.twoPointConstant_zero, logSobolevConstant_const_degenerateLaw]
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

/-- Neither factor law is a point mass. -/
theorem factorLaw_real_lt_one : ∀ i x, (factorLaw i).real {x} < 1
  | false, x => by
    rw [factorLaw, uniformOn_univ_real_singleton (x : Fin 3)]
    norm_num
  | true, x => by
    cases x
    · exact twoStateEquilibrium_threeTenths_oneTenth_real_false.trans_lt (by norm_num)
    · exact twoStateEquilibrium_threeTenths_oneTenth_real_true.trans_lt (by norm_num)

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
  have h₀ : (factorChain false).logSobolevConstant (factorLaw false) = 1 / (3 * Real.log 2) :=
    logSobolevConstant_const_uniformOn_univ
  have h₁ : (factorChain true).logSobolevConstant (factorLaw true) = 1 / (5 * Real.log 3) :=
    logSobolevConstant_twoStateChain_threeTenths_oneTenth
  rw [Kernel.logSobolevConstant_coordinateKernel _ _ _ factorLaw_real_lt_one,
    ← Finset.inf'_univ_eq_ciInf]
  simp [h₀, h₁, div_eq_mul_inv, min_comm]

/-- The product chain that moves the three-point coordinate with weight `u` and the two-point
coordinate with weight `v` has spectral gap `min u (2 v / 5)`. -/
theorem spectralGap_coordinateKernel_factorChain (w : Bool → ℝ≥0) :
    (Kernel.coordinateKernel w factorChain).spectralGap (Measure.pi factorLaw) =
      min (w false : ℝ) (2 * w true / 5) := by
  have h₀ : (factorChain false).spectralGap (factorLaw false) = 1 :=
    spectralGap_const_uniformOn_univ
  have h₁ : (factorChain true).spectralGap (factorLaw true) = 2 / 5 :=
    MarkovChainComparison.spectralGap_threeTenths_oneTenth
  rw [Kernel.spectralGap_coordinateKernel _ _ _ factorLaw_real_lt_one,
    ← Finset.inf'_univ_eq_ciInf]
  simp [h₀, h₁, min_comm]
  ring_nf

/-- The weights `7/25` for the three-point coordinate and `18/25` for the two-point one. -/
def factorWeight (i : Bool) : ℝ≥0 := if i then 18 / 25 else 7 / 25

instance : IsMarkovKernel (Kernel.coordinateKernel factorWeight factorChain) :=
  Kernel.isMarkovKernel_coordinateKernel _ _ <| by
    rw [← NNReal.coe_inj]
    norm_num [factorWeight]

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
  simpa [factorWeight] using h.le

/-- With the weights `7/25` and `18/25` the spectral gap of the product chain is `7/25`, the
weighted gap of the three-point coordinate. That of the two-point coordinate, `(18/25) (2/5)`, is
larger. So `α` and `γ` come from different coordinates. -/
example :
    (Kernel.coordinateKernel factorWeight factorChain).spectralGap (Measure.pi factorLaw) =
        7 / 25 ∧
      (7 / 25 : ℝ) < 18 / 25 * (2 / 5) := by
  rw [spectralGap_coordinateKernel_factorChain]
  norm_num [factorWeight]

/-! ### A point mass among the factors -/

/-- The factor laws of the second product: the point mass at `false` and the uniform law on two
points. -/
def pointMassLaw (i : Bool) : Measure Bool :=
  if i then twoStateEquilibrium half half else Measure.dirac false

instance (i : Bool) : IsProbabilityMeasure (pointMassLaw i) := by
  unfold pointMassLaw; split_ifs <;> infer_instance

/-- The chain redrawing from the uniform law on two points has logarithmic Sobolev constant
`1/2`. -/
theorem logSobolevConstant_const_pointMassLaw_true :
    (Kernel.const Bool (pointMassLaw true)).logSobolevConstant (pointMassLaw true) = 1 / 2 := by
  have h (x : Bool) : (pointMassLaw true).real {x} = 1 / 2 :=
    twoStateEquilibrium_half_half_real x
  rw [Kernel.logSobolevConstant_const _ fun x ↦ by norm_num [h]]
  simp only [h, ciInf_const, Real.twoPointConstant_half]

/-- The chain on `Bool × Bool` that redraws a coordinate chosen by a fair coin, the first from the
point mass at `false` and the second from the uniform law, has logarithmic Sobolev constant `1/4`:
the first coordinate is almost surely constant and plays no role. -/
theorem logSobolevConstant_coordinateKernel_pointMassLaw :
    (Kernel.coordinateKernel (fun _ ↦ 1 / 2) fun i ↦
      Kernel.const Bool (pointMassLaw i)).logSobolevConstant (Measure.pi pointMassLaw) = 1 / 4 := by
  obtain ⟨g, hg⟩ := Measure.exists_entropy_sq_ne_zero_of_forall_measureReal_singleton_lt_one
    (pointMassLaw true) fun x ↦ (twoStateEquilibrium_half_half_real x).trans_lt (by norm_num)
  refine le_antisymm ?_ ?_
  · -- Functions of the second coordinate alone: twice the product constant is at most `1/2`.
    have h := (Kernel.forall_mul_entropy_sq_le_dirichletForm_coordinateKernel_iff _ _ _ _).1
      (Kernel.logSobolevConstant_mul_entropy_sq_le_dirichletForm
        (Kernel.coordinateKernel (fun _ ↦ 1 / 2) fun i ↦ Kernel.const Bool (pointMassLaw i))
        (Measure.pi pointMassLaw)) true
    have h2 := Kernel.le_logSobolevConstant_of_mul_entropy_sq_le_dirichletForm
      (Kernel.const Bool (pointMassLaw true)) (pointMassLaw true) ⟨g, hg⟩
      (c := 2 * (Kernel.coordinateKernel (fun _ ↦ 1 / 2) fun i ↦
        Kernel.const Bool (pointMassLaw i)).logSobolevConstant (Measure.pi pointMassLaw))
      fun f ↦ by have := h f; push_cast at this; linarith
    rw [logSobolevConstant_const_pointMassLaw_true] at h2
    linarith
  · refine Kernel.le_logSobolevConstant_of_mul_entropy_sq_le_dirichletForm _ _
      ⟨fun x ↦ g (x true), ?_⟩
      (Kernel.mul_entropy_sq_le_dirichletForm_coordinateKernel _ _ _ (Bool.forall_bool.2 ⟨?_, ?_⟩))
    · rwa [(measurePreserving_eval pointMassLaw true).entropy_comp (g := fun y ↦ g y ^ 2)
        Measurable.of_discrete.aemeasurable]
    · -- Entropy vanishes under a point mass.
      intro f
      simp [pointMassLaw]
    · intro f
      have := Kernel.logSobolevConstant_mul_entropy_sq_le_dirichletForm
        (Kernel.const Bool (pointMassLaw true)) (pointMassLaw true) f
      rw [logSobolevConstant_const_pointMassLaw_true] at this
      push_cast
      linarith

/-- The formula `α = min_i w_i α_i` for products fails when some factor law is a point mass: the
right side is `0` here. -/
example :
    ⨅ i, ((1 / 2 : ℝ≥0) : ℝ) *
        (Kernel.const Bool (pointMassLaw i)).logSobolevConstant (pointMassLaw i) <
      (Kernel.coordinateKernel (fun _ ↦ 1 / 2) fun i ↦
        Kernel.const Bool (pointMassLaw i)).logSobolevConstant (Measure.pi pointMassLaw) := by
  rw [logSobolevConstant_coordinateKernel_pointMassLaw]
  exact (ciInf_le (Set.finite_range _).bddBelow false).trans_lt (by simp [pointMassLaw])

/-! ### A coordinate that never moves -/

/-- If a coordinate has weight `0` and its factor law is not a point mass, the logarithmic Sobolev
constant of the product chain is `0`: a function of that coordinate alone has zero Dirichlet form
and can have positive entropy. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*} [∀ i, Fintype (T i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSingletonClass (T i)] (w : ι → ℝ≥0)
    (κ : ∀ i, Kernel (T i) (T i)) (π : ∀ i, Measure (T i)) [∀ i, IsProbabilityMeasure (π i)]
    {i : ι} (hπ : ∀ x, (π i).real {x} < 1) (hi : w i = 0) :
    (Kernel.coordinateKernel w κ).logSobolevConstant (Measure.pi π) = 0 := by
  obtain ⟨g, hg⟩ := (π i).exists_entropy_sq_ne_zero_of_forall_measureReal_singleton_lt_one hπ
  have hE : (Kernel.coordinateKernel w κ).dirichletForm (Measure.pi π) (fun x ↦ g (x i)) = 0 := by
    refine (Kernel.dirichletForm_eq_zero_iff _ _ _).2 fun x y ↦ ?_
    by_cases hxy : x i = y i
    · simp [hxy]
    -- No step leads from `x` to a state `y` with a different coordinate `i`.
    suffices h : Kernel.coordinateKernel w κ x {y} = 0 by
      rw [measureReal_def (μ := Kernel.coordinateKernel w κ x), h, ENNReal.toReal_zero, mul_zero]
    rw [Kernel.coordinateKernel_apply, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simp [hi]
    · have hempty : Function.update x j ⁻¹' {y} = ∅ :=
        Set.preimage_singleton_eq_empty.2 fun ⟨b, hb⟩ ↦ hxy <| by
          rw [← hb, Function.update_of_ne hj.symm]
      rw [smul_apply, Measure.map_apply (measurable_update x) (measurableSet_singleton y),
        hempty, measure_empty, smul_zero]
  refine le_antisymm ?_ (Kernel.logSobolevConstant_nonneg _ _)
  have h := (Kernel.coordinateKernel w κ).logSobolevConstant_le_dirichletForm_div_entropy_sq
    (Measure.pi π) (f := fun x ↦ g (x i)) (by
      rwa [(measurePreserving_eval π i).entropy_comp (g := fun y ↦ g y ^ 2)
        Measurable.of_discrete.aemeasurable])
  rwa [hE, zero_div] at h

end TauCeti.Examples.LogSobolevProduct
