/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.MartingaleDecomposition
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.InitialValue
import Mathlib.Logic.Equiv.Bool

/-!
# Randomized UMD bounds for the Rademacher projection

An upper randomized Paley–Walsh bound controls the first-order Rademacher projection
on every finite Boolean cube, uniformly in its dimension and with the same constant.
Only the upper bound is needed. The input may have nonzero mean: suppressing the
randomized initial term retains the full terminal norm in the denominator.

The Walsh differences grouped by their greatest coordinate are represented as
Paley–Walsh increments. The randomized extraction inequality from
`TauCeti.Analysis.Fourier.BooleanCube.MartingaleDecomposition` then gives the estimate.
The optimal upper dyadic randomized constant also bounds the projection, including
when that constant is infinite. This is the finite-cube estimate underlying K-convexity.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 309–311.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

private def bitEquiv : Bool ≃ ZMod 2 :=
  Equiv.boolNot.trans (finTwoEquiv.symm.trans (ZMod.finEquiv 2).toEquiv)

private def wordEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ bitEquiv

private def prefixPoint (n k : ℕ) (e : Fin k → Bool) : Fin n → ZMod 2 :=
  fun i ↦ if h : i.val < k then bitEquiv (e ⟨i.val, h⟩) else 0

private def walshAmplitudes {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (f : (Fin n → ZMod 2) → E) (k : ℕ) (e : Fin k → Bool) : E :=
  if h : k < n then walshLastDifference ⟨k, h⟩ f (prefixPoint n k e) else 0

private theorem walshAmplitudes_increment {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (f : (Fin n → ZMod 2) → E) (i : Fin n) (e : Fin n → Bool) :
    paleyWalshIncrement (finiteWordBits n) (walshAmplitudes f) i e =
      walshLastDifference i f (wordEquiv n e) := by
  rw [paleyWalshIncrement_apply, finiteWordBits_apply i.isLt]
  simp only [walshAmplitudes, dite_eq_left i.isLt]
  let a := prefixPoint n i.val (bitPrefix (finiteWordBits n) i.val e)
  have hprefix (j : Fin n) (hj : j < i) : a j = wordEquiv n e j := by
    have hj' : j.val < i.val := hj
    simp [a, prefixPoint, hj', bitPrefix_apply,
      wordEquiv, Equiv.piCongrRight_apply, Pi.map_apply]
  have hi : a i = 0 := by simp [a, prefixPoint]
  have hbit (b : Bool) : bitEquiv b = if b then 0 else 1 := by cases b <;> decide
  cases he : e i
  · simp only [Bool.false_eq_true, ite_false]
    calc
      _ = walshLastDifference i f (a + Pi.single i 1) :=
        (walshLastDifference_add_single i f a).symm
      _ = _ := by
        apply walshLastDifference_eq_of_forall_le_eq
        intro j hj
        rcases lt_or_eq_of_le hj with hj | rfl
        · simp [Pi.add_apply, Pi.single_eq_of_ne hj.ne, hprefix j hj]
        · simp [Pi.add_apply, hi, wordEquiv, hbit, he, Pi.map_apply]
  · simp only [ite_true]
    apply walshLastDifference_eq_of_forall_le_eq
    intro j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact hprefix j hj
    · simp [prefixPoint, wordEquiv, hbit, he, Pi.map_apply]

private theorem walshAmplitudes_terminal {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (f : (Fin n → ZMod 2) → E) :
    paleyWalshCube (walshCoeff f ∅) (walshAmplitudes f) n = f ∘ wordEquiv n := by
  ext e
  rw [paleyWalshCube_apply]
  have hsum := congrFun (const_walshCoeff_empty_add_sum_walshLastDifference f) (wordEquiv n e)
  simp only [Finset.sum_apply, Pi.add_apply, ← walshAmplitudes_increment] at hsum
  have hprefix (i : Fin n) : bitPrefix (finiteWordBits n) i.val e =
      fun j ↦ e (Fin.castLE i.isLt.le j) := by
    ext j
    simp only [bitPrefix_apply, finiteWordBits_apply (j.isLt.trans i.isLt)]
    congr 1
  have hbit (i : Fin n) : finiteWordBits n i e = e i := finiteWordBits_apply i.isLt e
  simpa only [paleyWalshIncrement_apply, hprefix, hbit, Function.comp_apply] using hsum

private theorem randomized_walshLastDifference_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} {C : ℝ≥0} (hC : CubeRandomBound E true p C)
    (hp : 1 ≤ p) {n : ℕ} (f : (Fin n → ZMod 2) → E) :
    rademacherELpNorm (fun i ↦ walshLastDifference i f) p (uniformOn Set.univ) ≤
      C * eLpNorm f p (uniformOn Set.univ) := by
  have he (g : (Fin n → ZMod 2) → E) :
      eLpNorm (g ∘ wordEquiv n) p (uniformOn Set.univ) =
        eLpNorm g p (uniformOn Set.univ) :=
    eLpNorm_comp_measurePreserving .of_discrete
      ((wordEquiv n).measurePreserving_uniformOn_univ .of_discrete)
  have h := hC.rademacherELpNorm_le_with_initial_value hp n (walshCoeff f ∅)
    (walshAmplitudes f)
  rw [walshAmplitudes_terminal, he] at h
  have hrandom : rademacherELpNorm
      (fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n) (walshAmplitudes f) i) p
      (uniformOn Set.univ) =
      rademacherELpNorm (fun i ↦ walshLastDifference i f) p (uniformOn Set.univ) := by
    simp only [rademacherELpNorm_def]
    congr 1
    funext ε
    have hsum : (fun e ↦ ∑ i : Fin n,
        ε i • paleyWalshIncrement (finiteWordBits n) (walshAmplitudes f) i e) =
        (fun x ↦ ∑ i : Fin n, ε i • walshLastDifference i f x) ∘ wordEquiv n := by
      ext e
      simp only [Function.comp_apply, walshAmplitudes_increment]
    rw [hsum, he]
  rwa [hrandom] at h

/-- An upper randomized cube bound controls the first-order Rademacher projection,
uniformly over all finite coordinate types. The input need not have mean zero, and no lower
randomized bound or completeness of the fibre is required. -/
theorem CubeRandomBound.eLpNorm_rademacherProjection_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} {C : ℝ≥0} (hC : CubeRandomBound E true p C)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) → E) :
    eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
      C * eLpNorm f p (uniformOn Set.univ) := by
  let e := Equiv.piCongrLeft (fun _ ↦ ZMod 2) (Fintype.equivFin ι).symm
  have he (g : (ι → ZMod 2) → E) :
      eLpNorm (g ∘ e) p (uniformOn Set.univ) = eLpNorm g p (uniformOn Set.univ) :=
    eLpNorm_comp_measurePreserving .of_discrete
      (e.measurePreserving_uniformOn_univ .of_discrete)
  have h := (eLpNorm_rademacherProjection_le_rademacherELpNorm (f ∘ e) hp hptop).trans
    (randomized_walshLastDifference_le hC hp (f ∘ e))
  rw [(Fintype.equivFin ι).symm.rademacherProjection_comp_piCongrLeft, he, he] at h
  exact h

/-- The optimal upper dyadic randomized constant bounds every finite Rademacher
projection at the same exponent. Infinite constants and zero inputs are included. -/
theorem eLpNorm_rademacherProjection_le_betaCubeRandom_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) → E) :
    eLpNorm (rademacherProjection f) p (uniformOn Set.univ) ≤
      betaCubeRandom E true p * eLpNorm f p (uniformOn Set.univ) := by
  by_cases hf : eLpNorm f p (uniformOn Set.univ) = 0
  · have hfzero : f = 0 := by
      ext x
      exact ae_iff_of_countable.mp
        ((eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne').mp hf) x
        (by simp [uniformOn_univ])
    simp [hfzero]
  by_cases hβ : betaCubeRandom E true p = ∞
  · simp [hβ, ENNReal.top_mul hf]
  simpa only [ENNReal.coe_toNNReal hβ] using
    (cubeRandomBound_betaCubeRandom_toNNReal hβ).eLpNorm_rademacherProjection_le hp hptop f

end TauCeti.UMD
