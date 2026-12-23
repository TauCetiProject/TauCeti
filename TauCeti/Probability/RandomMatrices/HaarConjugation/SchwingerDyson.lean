/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Probability.RandomMatrices.HaarConjugation.Word
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Complex.Module
import TauCeti.Data.Matrix.Basis
import TauCeti.MeasureTheory.Group.LeftTranslationDeriv
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The Schwinger–Dyson equation for Haar conjugated matrices

Let `μ` be a finite left-invariant measure on the families `U : ι → U(n)` of unitary matrices, for
instance the joint law of independent Haar distributed ones, and let `w`, `v` be words of letters
`(i, X)`, evaluated as products of the conjugates `U i * X * star (U i)`
(`TauCeti.conjWord`). Write `w₁ | w₂` for a splitting of a word in two. Moving the unitary of one
label `i` along the one-parameter groups of `U(n)` and summing over the generators gives

`E [(∑ (tr w₁ * tr w₂ - tr w₁' * tr w₂')) * tr v + ∑ (tr (w v₂ v₁) - tr (w v₂' v₁'))] = 0`,

where the first sum is over the letters of `w` with label `i`, split just before (`w₁ | w₂`) and
just after (`w₁' | w₂'`) that letter, and the second one is the same over the letters of `v`.

The first sum contains products of two traces and the second one single traces. For normalized
traces the second sum therefore carries an extra factor `n⁻²`: this is the mechanism by which
traces of words in independent Haar conjugates concentrate, without any explicit integration
formula for the entries of a Haar unitary.

## Main results

* `TauCeti.integral_trace_conjWord_schwingerDyson`: the Schwinger–Dyson equation.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §5.4.
* B. Collins, A. Guionnet, E. Maurel-Segala, *Asymptotics of unitary and orthogonal matrix
  integrals*, Adv. Math. 222 (2009), 172–215.
-/

public section

open MeasureTheory Matrix Finset

namespace TauCeti

variable {n ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι]

/-- The derivative of `conjWord U w` when the unitary of label `i` is moved in the direction `Z` of
the Lie algebra: every letter of label `i` contributes the commutator of `Z` with it. -/
private def wordDeriv (i : ι) (U : ι → unitaryGroup n ℂ) (w : List (ι × Matrix n n ℂ))
    (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ k ∈ range w.length, if (w.map Prod.fst)[k]? = some i then
    conjWord U (w.take k) * Z * conjWord U (w.drop k) -
      conjWord U (w.take (k + 1)) * Z * conjWord U (w.drop (k + 1)) else 0

private theorem wordDeriv_cons (i : ι) (U : ι → unitaryGroup n ℂ) (x : ι × Matrix n n ℂ)
    (w : List (ι × Matrix n n ℂ)) (Z : Matrix n n ℂ) :
    wordDeriv i U (x :: w) Z =
      (if x.1 = i then Z * Unitary.conjStarAlgAut ℂ _ (U x.1) x.2 -
        Unitary.conjStarAlgAut ℂ _ (U x.1) x.2 * Z else 0) * conjWord U w +
      Unitary.conjStarAlgAut ℂ _ (U x.1) x.2 * wordDeriv i U w Z := by
  simp only [wordDeriv, List.length_cons, sum_range_succ', mul_sum]
  rw [add_comm]
  congr 1
  · by_cases h : x.1 = i <;> simp [h, sub_mul, mul_assoc]
  · refine sum_congr rfl fun k _ ↦ ?_
    simp only [List.map_cons, List.getElem?_cons_succ, List.take_succ_cons, List.drop_succ_cons,
      conjWord_cons, mul_ite, mul_zero, mul_sub, mul_assoc]

open scoped Matrix.Norms.L2Operator in
/-- `wordDeriv i U w (I • H)` is the derivative of the value of `w` along the one-parameter group
`exp (t • I • H)` acting on the unitary of label `i`. -/
private theorem hasDerivAt_conjWord (i : ι) (H : selfAdjoint (Matrix n n ℂ))
    (U : ι → unitaryGroup n ℂ) (w : List (ι × Matrix n n ℂ)) :
    HasDerivAt (fun t : ℝ ↦ conjWord (Pi.mulSingle i (selfAdjoint.expUnitary (t • H)) * U) w)
      (wordDeriv i U w (Complex.I • (H : Matrix n n ℂ))) 0 := by
  induction w with
  | nil => simpa [wordDeriv] using hasDerivAt_const (0 : ℝ) (1 : Matrix n n ℂ)
  | cons x w ih =>
    simp only [conjWord_cons]
    rw [wordDeriv_cons]
    have hexp : HasDerivAt (fun t : ℝ ↦ ((selfAdjoint.expUnitary (t • H) : unitary _) :
        Matrix n n ℂ)) (Complex.I • (H : Matrix n n ℂ)) 0 := by
      have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • (H : Matrix n n ℂ)) (0 : ℝ)
      rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
      refine h.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
      simp only [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, smul_comm t]
    have hstar := HasDerivAt.star hexp
    have hx : HasDerivAt (fun t : ℝ ↦ Unitary.conjStarAlgAut ℂ _
        ((Pi.mulSingle i (selfAdjoint.expUnitary (t • H)) * U : ι → unitaryGroup n ℂ) x.1) x.2)
        (if x.1 = i then (Complex.I • (H : Matrix n n ℂ)) *
            Unitary.conjStarAlgAut ℂ _ (U x.1) x.2 -
          Unitary.conjStarAlgAut ℂ _ (U x.1) x.2 * (Complex.I • (H : Matrix n n ℂ)) else 0) 0 := by
      by_cases h : x.1 = i
      · subst h
        set Y := Unitary.conjStarAlgAut ℂ _ (U x.1) x.2
        have hconj : (fun t : ℝ ↦ Unitary.conjStarAlgAut ℂ _
            ((Pi.mulSingle x.1 (selfAdjoint.expUnitary (t • H)) * U : ι → unitaryGroup n ℂ) x.1)
              x.2) = fun t ↦ (selfAdjoint.expUnitary (t • H) : Matrix n n ℂ) * Y *
            star (selfAdjoint.expUnitary (t • H) : Matrix n n ℂ) := by
          funext t
          rw [Pi.mul_apply, Pi.mulSingle_eq_same, Unitary.conjStarAlgAut_mul_apply,
            Unitary.conjStarAlgAut_apply]
        have hskew : star (Complex.I • (H : Matrix n n ℂ)) = -(Complex.I • (H : Matrix n n ℂ)) := by
          rw [star_smul, selfAdjoint.star_val_eq, Complex.star_def, Complex.conj_I, neg_smul]
        have h := (hexp.mul_const Y).fun_mul hstar
        simp only [zero_smul, selfAdjoint.expUnitary_zero, OneMemClass.coe_one, one_mul, star_one,
          mul_one, hskew, mul_neg, ← sub_eq_add_neg] at h
        rwa [hconj, ite_eq_left rfl]
      · simpa [h] using hasDerivAt_const (0 : ℝ) (Unitary.conjStarAlgAut ℂ _ (U x.1) x.2)
    simpa only [zero_smul, selfAdjoint.expUnitary_zero, Pi.mulSingle_one, one_mul] using
      HasDerivAt.fun_mul hx ih

private theorem continuous_wordDeriv (i : ι) (w : List (ι × Matrix n n ℂ)) (Z : Matrix n n ℂ) :
    Continuous fun U : ι → unitaryGroup n ℂ ↦ wordDeriv i U w Z := by
  refine continuous_finsetSum _ fun k _ ↦ ?_
  split_ifs
  · exact (((continuous_conjWord _).mul continuous_const).mul (continuous_conjWord _)).sub
      (((continuous_conjWord _).mul continuous_const).mul (continuous_conjWord _))
  · exact continuous_const

/-- The derivative of `conjWord U w a b * tr (conjWord U v)` in the direction `Z` depends
continuously on the unitaries. -/
private theorem continuous_wordDeriv_mul_trace_add (i : ι) (w v : List (ι × Matrix n n ℂ))
    (a b : n) (Z : Matrix n n ℂ) :
    Continuous fun U : ι → unitaryGroup n ℂ ↦
      wordDeriv i U w Z a b * (conjWord U v).trace +
        conjWord U w a b * (wordDeriv i U v Z).trace :=
  (((continuous_wordDeriv i w Z).matrix_elem a b).mul (continuous_conjWord v).matrix_trace).add
    (((continuous_conjWord w).matrix_elem a b).mul (continuous_wordDeriv i v Z).matrix_trace)

private theorem wordDeriv_add_smul (i : ι) (U : ι → unitaryGroup n ℂ)
    (w : List (ι × Matrix n n ℂ)) (Z₁ Z₂ : Matrix n n ℂ) (c : ℂ) :
    wordDeriv i U w (Z₁ + c • Z₂) = wordDeriv i U w Z₁ + c • wordDeriv i U w Z₂ := by
  simp only [wordDeriv, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  · simp

/-- Summing the entries of the derivatives over the matrix units splits a trace in two. -/
private theorem sum_wordDeriv_single_apply (i : ι) (U : ι → unitaryGroup n ℂ)
    (w : List (ι × Matrix n n ℂ)) :
    ∑ a, ∑ b, wordDeriv i U w (single a b 1) a b =
      ∑ k ∈ range w.length, if (w.map Prod.fst)[k]? = some i then
        (conjWord U (w.take k)).trace * (conjWord U (w.drop k)).trace -
          (conjWord U (w.take (k + 1))).trace * (conjWord U (w.drop (k + 1))).trace else 0 := by
  have h (P Q : Matrix n n ℂ) :
      ∑ a, ∑ b, (P * single a b 1 * Q : Matrix n n ℂ) a b = P.trace * Q.trace := by
    simp [Matrix.mul_single_mul_apply, Matrix.trace, sum_mul_sum]
  simp only [wordDeriv, Matrix.sum_apply]
  rw [sum_congr rfl fun a _ ↦ sum_comm, sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · simp only [Matrix.sub_apply, sum_sub_distrib, h]
  · simp

/-- Summing over the matrix units merges the traces of two words into one. -/
private theorem sum_mul_trace_wordDeriv_single (i : ι) (U : ι → unitaryGroup n ℂ)
    (w v : List (ι × Matrix n n ℂ)) :
    ∑ a, ∑ b, conjWord U w a b * (wordDeriv i U v (single a b 1)).trace =
      ∑ k ∈ range v.length, if (v.map Prod.fst)[k]? = some i then
        (conjWord U (w ++ v.drop k ++ v.take k)).trace -
          (conjWord U (w ++ v.drop (k + 1) ++ v.take (k + 1))).trace else 0 := by
  have h (P Q W : Matrix n n ℂ) :
      ∑ a, ∑ b, W a b * (P * single a b 1 * Q).trace = (W * Q * P).trace := by
    simp only [Matrix.trace_mul_comm (P * _) Q, ← mul_assoc, Matrix.trace_mul_single]
    simp [mul_assoc, Matrix.trace, Matrix.mul_apply (M := W)]
  simp only [wordDeriv, Matrix.trace_sum, mul_sum]
  rw [sum_congr rfl fun a _ ↦ sum_comm, sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · simp only [Matrix.trace_sub, mul_sub, sum_sub_distrib, h, conjWord_append]
  · simp

variable [Countable ι] {μ : Measure (ι → unitaryGroup n ℂ)} [IsFiniteMeasure μ]
  [μ.IsMulLeftInvariant]

open scoped Matrix.Norms.L2Operator in
/-- The derivative of `conjWord U w a b * tr (conjWord U v)` along a one-parameter group of
unitaries has integral zero. -/
private theorem integral_wordDeriv_selfAdjoint (i : ι) (w v : List (ι × Matrix n n ℂ)) (a b : n)
    (H : selfAdjoint (Matrix n n ℂ)) :
    ∫ U, (wordDeriv i U w (Complex.I • (H : Matrix n n ℂ)) a b * (conjWord U v).trace +
      conjWord U w a b * (wordDeriv i U v (Complex.I • (H : Matrix n n ℂ))).trace) ∂μ = 0 := by
  let γ (t : ℝ) : ι → unitaryGroup n ℂ := Pi.mulSingle i (selfAdjoint.expUnitary (t • H))
  have hγ : Continuous γ := (continuous_mulSingle i).comp
    (selfAdjoint.continuous_expUnitary.comp (continuous_id.smul continuous_const))
  have hγ_add (s t : ℝ) : γ (s + t) = γ s * γ t := by
    simp only [γ]
    rw [add_smul, Commute.expUnitary_add ((Commute.refl (H : Matrix n n ℂ)).smul_left s
      |>.smul_right t), Pi.mulSingle_mul]
  have hd (U : ι → unitaryGroup n ℂ) :
      HasDerivAt (fun t ↦ conjWord (γ t * U) w a b * (conjWord (γ t * U) v).trace)
        (wordDeriv i U w (Complex.I • (H : Matrix n n ℂ)) a b * (conjWord U v).trace +
          conjWord U w a b * (wordDeriv i U v (Complex.I • (H : Matrix n n ℂ))).trace) 0 := by
    have hentry := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_conjWord i H U w) a) b
    have htrace := HasDerivAt.fun_sum (u := univ) fun c _ ↦
      hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_conjWord i H U v) c) c
    simpa only [γ, zero_smul, selfAdjoint.expUnitary_zero, Pi.mulSingle_one, one_mul, Matrix.trace,
      Matrix.diag_apply] using HasDerivAt.fun_mul hentry htrace
  refine integral_eq_zero_of_hasDerivAt_mul_left hγ.measurable
    (F := fun U ↦ conjWord U w a b * (conjWord U v).trace)
    (((continuous_conjWord w).matrix_elem a b).mul
      (continuous_conjWord v).matrix_trace).integrable_of_compactSpace
    (.of_forall fun U t _ ↦ ?_)
  -- By the group law, the derivative at time `t` is the derivative at time `0` at `γ t * U`.
  have h := hd (γ t * U)
  rw [← sub_self t] at h
  simpa only [← mul_assoc, ← hγ_add, sub_add_cancel] using HasDerivAt.comp_sub_const t t h

/-- The form of `integral_wordDeriv_selfAdjoint` for an arbitrary matrix `Z`, which is a complex
combination of skew-adjoint ones. -/
private theorem integral_wordDeriv (i : ι) (w v : List (ι × Matrix n n ℂ)) (a b : n)
    (Z : Matrix n n ℂ) :
    ∫ U, (wordDeriv i U w Z a b * (conjWord U v).trace +
      conjWord U w a b * (wordDeriv i U v Z).trace) ∂μ = 0 := by
  have hint (Z : Matrix n n ℂ) : Integrable (fun U : ι → unitaryGroup n ℂ ↦
      wordDeriv i U w Z a b * (conjWord U v).trace +
        conjWord U w a b * (wordDeriv i U v Z).trace) μ :=
    (continuous_wordDeriv_mul_trace_add i w v a b _).integrable_of_compactSpace
  -- `Z = I • H₁ + I • (I • H₂)` with `H₁ = ℑ Z` and `H₂ = -ℜ Z`.
  have hZ : Z = Complex.I • ((imaginaryPart Z : selfAdjoint _) : Matrix n n ℂ) +
      Complex.I • (Complex.I • ((-realPart Z : selfAdjoint _) : Matrix n n ℂ)) := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart Z]
    simp [smul_smul, add_comm]
  set Z₁ : Matrix n n ℂ := Complex.I • ((imaginaryPart Z : selfAdjoint _) : Matrix n n ℂ)
  set Z₂ : Matrix n n ℂ := Complex.I • ((-realPart Z : selfAdjoint _) : Matrix n n ℂ)
  have h' (U : ι → unitaryGroup n ℂ) :
      wordDeriv i U w Z a b * (conjWord U v).trace + conjWord U w a b * (wordDeriv i U v Z).trace =
      (wordDeriv i U w Z₁ a b * (conjWord U v).trace +
          conjWord U w a b * (wordDeriv i U v Z₁).trace) +
        Complex.I * (wordDeriv i U w Z₂ a b * (conjWord U v).trace +
          conjWord U w a b * (wordDeriv i U v Z₂).trace) := by
    rw [hZ, wordDeriv_add_smul, wordDeriv_add_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul]
    ring
  rw [integral_congr_ae (.of_forall h')]
  rw [integral_add (hint _) ((hint _).const_mul _), integral_const_mul,
    integral_wordDeriv_selfAdjoint, integral_wordDeriv_selfAdjoint, mul_zero, add_zero]

/-- **The Schwinger–Dyson equation for Haar conjugated matrices.** Let `μ` be a finite
left-invariant measure on families of `n × n` unitary matrices, for instance a product of Haar
measures. For words `w` and `v` in the conjugates `U i * X * star (U i)` and a label `i`, the
splittings of `w` next to its letters of label `i`, multiplied by the trace of `v`, balance the
insertions into the trace of `w` of the cyclic rotations of `v` starting next to its letters of
label `i`. In both sums a letter contributes the splitting before it minus the splitting after
it. -/
theorem integral_trace_conjWord_schwingerDyson (i : ι) (w v : List (ι × Matrix n n ℂ)) :
    ∫ U, ((∑ k ∈ range w.length, if (w.map Prod.fst)[k]? = some i then
          (conjWord U (w.take k)).trace * (conjWord U (w.drop k)).trace -
            (conjWord U (w.take (k + 1))).trace * (conjWord U (w.drop (k + 1))).trace else 0) *
        (conjWord U v).trace +
      ∑ k ∈ range v.length, if (v.map Prod.fst)[k]? = some i then
        (conjWord U (w ++ v.drop k ++ v.take k)).trace -
          (conjWord U (w ++ v.drop (k + 1) ++ v.take (k + 1))).trace else 0) ∂μ = 0 := by
  -- Sum the entry form at `(a, b)` for the generator `single a b 1` over all entries.
  have key : ∑ a, ∑ b, ∫ U, (wordDeriv i U w (single a b 1) a b * (conjWord U v).trace +
      conjWord U w a b * (wordDeriv i U v (single a b 1)).trace) ∂μ = 0 :=
    sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ integral_wordDeriv i w v a b _
  have hint (a b : n) : Integrable (fun U : ι → unitaryGroup n ℂ ↦
      wordDeriv i U w (single a b 1) a b * (conjWord U v).trace +
        conjWord U w a b * (wordDeriv i U v (single a b 1)).trace) μ :=
    (continuous_wordDeriv_mul_trace_add i w v a b _).integrable_of_compactSpace
  simp_rw [← integral_finsetSum _ fun b _ ↦ hint _ b] at key
  rw [← integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b] at key
  refine (integral_congr_ae (.of_forall fun U ↦ ?_)).trans key
  simp only [sum_add_distrib, ← sum_mul, sum_wordDeriv_single_apply,
    sum_mul_trace_wordDeriv_single]

end TauCeti
