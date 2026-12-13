/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Probability.Martingale.PaleyWalsh.Randomized
import Mathlib.Analysis.Normed.Ring.Int
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm

/-!
# Optimal randomized bounds on finite sign cubes

`TauCeti.UMD.CubeRandomBound` tests either direction of the comparison between a
Paley–Walsh sum and its independent real-sign randomization on the uniform finite cube.
The two optimal constants `betaCubeRandom E true p` and `betaCubeRandom E false p`
are kept separate. These are dyadic constants; no equality with the individual
weighted finite-probability constants is asserted.

Every finite upper bound on either optimal constant is admissible. Each randomized
constant is bounded by the deterministic real-sign constant, which in turn is bounded
by their product. Consequently the deterministic constant is finite exactly when both
randomized constants are finite. The constants depend only on the additive seminormed
space, so for complex spaces the comparison uses restriction to real scalars.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 282–286.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable (E : Type*) [SeminormedAddCommGroup E]

/-- An upper (`true`) or lower (`false`) randomized bound, tested on all zero-start
Paley–Walsh paths on uniform finite cubes. The auxiliary randomization always uses real signs,
including when the fibre is complex. -/
def CubeRandomBound (upper : Bool) (p : ℝ≥0∞) (C : ℝ≥0) : Prop :=
  ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E),
    let d := fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n) v i
    let D := eLpNorm (fun ω ↦ ∑ i, d i ω) p (uniformOn Set.univ)
    let R := rademacherELpNorm d p (uniformOn Set.univ)
    (if upper then R else D) ≤ C * (if upper then D else R)

/-- The optimal upper or lower dyadic randomized constant, with value infinity when no
finite bound exists. Only uniform finite cubes enter this infimum. -/
def betaCubeRandom (upper : Bool) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ C : {C : ℝ≥0 // CubeRandomBound E upper p C}, (C.val : ℝ≥0∞)

variable {E} {upper : Bool} {p : ℝ≥0∞} {C D : ℝ≥0}

/-- The finite-cube tests characterizing randomized admissibility. -/
theorem cubeRandomBound_iff : CubeRandomBound E upper p C ↔
    ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E),
      let d := fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n) v i
      let D := eLpNorm (fun ω ↦ ∑ i, d i ω) p (uniformOn Set.univ)
      let R := rademacherELpNorm d p (uniformOn Set.univ)
      (if upper then R else D) ≤ C * (if upper then D else R) := Iff.rfl

/-- Increasing the constant preserves either randomized bound. -/
theorem CubeRandomBound.mono (h : CubeRandomBound E upper p C) (hCD : C ≤ D) :
    CubeRandomBound E upper p D := by
  intro n v
  exact (h n v).trans (mul_le_mul_left (by exact_mod_cast hCD) _)

/-- The infimum defining either optimal dyadic randomized constant. -/
theorem betaCubeRandom_def : betaCubeRandom E upper p =
    ⨅ C : {C : ℝ≥0 // CubeRandomBound E upper p C}, (C.val : ℝ≥0∞) := (rfl)

/-- Every admissible randomized constant bounds the optimum. -/
theorem CubeRandomBound.betaCubeRandom_le (h : CubeRandomBound E upper p C) :
    betaCubeRandom E upper p ≤ C := by
  rw [betaCubeRandom_def]
  exact iInf_le_of_le ⟨C, h⟩ le_rfl

/-- Lower bounds on the optimum are precisely lower bounds on all admissible constants. -/
theorem le_betaCubeRandom_iff {b : ℝ≥0∞} : b ≤ betaCubeRandom E upper p ↔
    ∀ C : ℝ≥0, CubeRandomBound E upper p C → b ≤ C := by
  simp only [betaCubeRandom_def, le_iInf_iff, Subtype.forall]

/-- Every finite upper bound on the optimal randomized constant is admissible. Thus a
finite optimum is attained separately for each direction of the randomized comparison. -/
theorem cubeRandomBound_iff_betaCubeRandom_le :
    CubeRandomBound E upper p C ↔ betaCubeRandom E upper p ≤ C := by
  refine ⟨CubeRandomBound.betaCubeRandom_le, fun h ↦ ?_⟩
  rw [betaCubeRandom_def] at h
  obtain ⟨D, _⟩ := iInf_lt_iff.mp (h.trans_lt ENNReal.coe_lt_top :
    (⨅ D : {D : ℝ≥0 // CubeRandomBound E upper p D}, (D.val : ℝ≥0∞)) < ∞)
  have : Nonempty {D : ℝ≥0 // CubeRandomBound E upper p D} := ⟨D⟩
  intro n v
  let d := fun i : Fin n ↦ paleyWalshIncrement (finiteWordBits n) v i
  have hplain : eLpNorm (fun ω ↦ ∑ i, d i ω) p (uniformOn Set.univ) ≠ ∞ := by
    rw [← eLpNorm_norm_of_seminormedAddGroup _ .of_discrete]
    exact (eLpNorm_lt_top_of_finite .of_discrete).ne
  have hrand : rademacherELpNorm d p (uniformOn Set.univ) ≠ ∞ := by
    rw [rademacherELpNorm_eq_eLpNorm_prod _ _ _ (fun _ ↦ .of_discrete)]
    rw [← eLpNorm_norm_of_seminormedAddGroup _ .of_discrete]
    exact (eLpNorm_lt_top_of_finite .of_discrete).ne
  have hfinite : (if upper then eLpNorm (fun ω ↦ ∑ i, d i ω) p (uniformOn Set.univ)
      else rademacherELpNorm d p (uniformOn Set.univ)) ≠ ∞ := by
    cases upper <;> assumption
  calc
    _ ≤ (⨅ D : {D : ℝ≥0 // CubeRandomBound E upper p D}, (D.val : ℝ≥0∞)) *
        (if upper then eLpNorm (fun ω ↦ ∑ i, d i ω) p (uniformOn Set.univ)
        else rademacherELpNorm d p (uniformOn Set.univ)) := by
      rw [ENNReal.iInf_mul (by simp only [hfinite, false_implies])]
      exact le_iInf fun D ↦ D.property n v
    _ ≤ C * _ := mul_le_mul_left h _

/-- When finite, the nonnegative real value of either optimum is admissible. -/
theorem cubeRandomBound_betaCubeRandom_toNNReal (h : betaCubeRandom E upper p ≠ ∞) :
    CubeRandomBound E upper p (betaCubeRandom E upper p).toNNReal := by
  rw [cubeRandomBound_iff_betaCubeRandom_le, ENNReal.coe_toNNReal h]

/-- Finiteness of the optimum is equivalent to existence of a finite randomized bound. -/
theorem betaCubeRandom_ne_top_iff : betaCubeRandom E upper p ≠ ∞ ↔
    ∃ C : ℝ≥0, CubeRandomBound E upper p C := by
  refine ⟨fun h ↦ ⟨_, cubeRandomBound_betaCubeRandom_toNNReal h⟩, ?_⟩
  rintro ⟨C, hC⟩
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top hC.betaCubeRandom_le

/-- At exponent zero both randomized optimal constants vanish. -/
@[simp]
theorem betaCubeRandom_zero : betaCubeRandom E upper 0 = 0 := by
  apply le_antisymm _ zero_le
  exact CubeRandomBound.betaCubeRandom_le (C := 0) (by
    intro n v
    simp [eLpNorm_exponent_zero (.of_discrete : AEStronglyMeasurable _ _)])

/-- On a fibre with zero seminorm, both optimal randomized constants vanish. -/
@[simp]
theorem betaCubeRandom_of_indiscreteTopology [IndiscreteTopology E] :
    betaCubeRandom E upper p = 0 := by
  have hzero (n : ℕ) (f : (Fin n → Bool) → E) :
      eLpNorm f p (uniformOn Set.univ) = 0 :=
    eLpNorm_zero_of_ae_eNorm_zero' .of_discrete (.of_forall fun _ ↦ by
      simp [eNorm_eq_nnNorm, IndiscreteTopology.nnNorm_eq_zero])
  apply le_antisymm _ zero_le
  exact CubeRandomBound.betaCubeRandom_le (C := 0) (by
    intro n v
    simp [hzero, rademacherELpNorm_def])

/-- A one-step path forces either randomized bound to be at least one whenever the
fibre has a nonzero seminorm and the exponent is nonzero. -/
theorem CubeRandomBound.one_le [NontrivialTopology E]
    (h : CubeRandomBound E upper p C) (hp : p ≠ 0) : 1 ≤ C := by
  obtain ⟨x, hx⟩ := exists_nnNorm_ne_zero E
  have hnorm : eLpNorm (paleyWalshIncrement (finiteWordBits 1) (fun _ _ ↦ x) 0)
      p (uniformOn Set.univ) = (‖x‖₊ : ℝ≥0∞) := by
    rw [eLpNorm_eq_ofReal_of_ae_norm_eq .of_discrete (c := ‖x‖)
      (.of_forall fun e ↦ by simp only [paleyWalshIncrement_apply]; split <;> simp)
      hp (NeZero.ne _)]
    simp [eNorm_eq_nnNorm]
  have htest := h 1 (fun _ _ ↦ x)
  dsimp only at htest
  simp only [rademacherELpNorm_of_unique _ _ _ .of_discrete, Fin.sum_univ_one] at htest
  have hinc : paleyWalshIncrement (finiteWordBits 1) (fun _ _ ↦ x) 0 =
      (fun ω : Fin 1 → Bool ↦ if ω 0 then x else -x) := by
    funext ω
    simp
  rw [hinc] at hnorm
  simp only [Fin.default_eq_zero, Fin.val_zero, hinc, hnorm] at htest
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] at htest <;>
    exact_mod_cast (ENNReal.mul_le_mul_iff_left (by simpa using hx) ENNReal.coe_ne_top).mp
      (by simpa using htest : (1 : ℝ≥0∞) * ‖x‖₊ ≤ (C : ℝ≥0∞) * ‖x‖₊)

/-- On a fibre with a nonzero seminorm, either optimal randomized constant is at least
one at every nonzero exponent. -/
theorem one_le_betaCubeRandom [NontrivialTopology E] (hp : p ≠ 0) (upper : Bool) :
    1 ≤ betaCubeRandom E upper p :=
  le_betaCubeRandom_iff.mpr fun _ h ↦ by exact_mod_cast h.one_le hp

section Real

variable [NormedSpace ℝ E]

/-- The real-phase cube test is exactly the finite real-sign test on its coordinate bits. -/
private theorem cubeBound_iff_units_tests : CubeBound ℝ E p C ↔
    ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) (ε : Fin n → ℤˣ),
      eLpNorm (fun ω ↦ ∑ i, ε i • paleyWalshIncrement (finiteWordBits n) v i ω)
          p (uniformOn Set.univ) ≤
        C * eLpNorm (fun ω ↦ ∑ i : Fin n,
          paleyWalshIncrement (finiteWordBits n) v i ω) p (uniformOn Set.univ) := by
  rw [cubeBound_iff]
  have hsum {S : Type} [DistribSMul S E] (n : ℕ)
      (v : (k : ℕ) → (Fin k → Bool) → E) (a : ℕ → S) :
      (fun ω ↦ ∑ i : Fin n, a i • paleyWalshIncrement (finiteWordBits n) v i ω) =
        paleyWalshCube 0 (fun k e ↦ a k • v k e) n := by
    have h := paleyWalshProcess_zero_smul_eq_sum (finiteWordBits n) v a n
    funext ω
    simpa only [paleyWalshProcess_eq_comp_bitPrefix, Int.toNat_natCast,
      Function.comp_def, bitPrefix_finiteWordBits, Finset.sum_apply, Pi.smul_apply] using
      congrFun h.symm ω
  have hplain (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E) :
      (fun ω ↦ ∑ i : Fin n, paleyWalshIncrement (finiteWordBits n) v i ω) =
        paleyWalshCube 0 v n := by
    simpa using hsum n v (fun _ ↦ (1 : ℝ))
  constructor
  · intro h n v ε
    let a : ℕ → ℤˣ := Function.extend Fin.val ε 1
    have ha (i : Fin n) : a i = ε i := Fin.val_injective.extend_apply ε 1 i
    have htest := h n v (fun k ↦ ((a k : ℤ) : ℝ)) (fun k ↦ by
      rw [Int.norm_cast_real, Int.norm_coe_units])
    simpa only [← hsum, Int.cast_smul_eq_zsmul, ← Units.smul_def, ha, hplain] using htest
  · intro h n v c hc
    have hex (k : ℕ) : ∃ ε : ℤˣ, ((ε : ℤ) : ℝ) = c k := by
      have hk := hc k
      rw [Real.norm_eq_abs, abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at hk
      rcases hk with hk | hk
      · exact ⟨1, by simpa using hk.symm⟩
      · exact ⟨-1, by simpa using hk.symm⟩
    choose ε hε using hex
    have htest := h n v (fun i ↦ ε i)
    rw [← hplain n v, ← hsum n v c]
    simpa only [← hε, Int.cast_smul_eq_zsmul, Units.smul_def] using htest

/-- A deterministic real-sign bound gives either one-sided dyadic randomized bound with
the same constant, at every extended exponent. -/
theorem CubeBound.cubeRandomBound (h : CubeBound ℝ E p C) (upper : Bool) :
    CubeRandomBound E upper p C := by
  rcases eq_or_ne p 0 with rfl | hp
  · intro n v
    simp [eLpNorm_exponent_zero (.of_discrete : AEStronglyMeasurable _ _)]
  intro n v
  have htest := paleyWalsh_randomized_bounds_of_sign_bound (finiteWordBits n) n p
    (uniformOn Set.univ) hp (cubeBound_iff_units_tests.mp h n) v
  cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> tauto

/-- The product of the lower and upper dyadic randomized bounds controls every
deterministic real-sign transform. -/
theorem CubeRandomBound.cubeBound {A B : ℝ≥0}
    (hupper : CubeRandomBound E true p A) (hlower : CubeRandomBound E false p B) :
    CubeBound ℝ E p (B * A) := by
  rw [cubeBound_iff_units_tests]
  intro n v ε
  simpa only [ENNReal.coe_mul] using
    paleyWalsh_sign_bound_of_randomized_bounds (finiteWordBits n) n p (uniformOn Set.univ)
      (fun w ↦ ⟨hupper n w, hlower n w⟩) v ε

/-- Each optimal dyadic randomized constant is bounded by the deterministic real-sign
constant. -/
theorem betaCubeRandom_le_beta (upper : Bool) :
    betaCubeRandom E upper p ≤ beta ℝ E p :=
  le_beta_iff.mpr fun _ h ↦ (h.cubeRandomBound upper).betaCubeRandom_le

/-- The deterministic real-sign constant is at most the product of the two optimal
dyadic randomized constants, including when a constant is infinite. -/
theorem beta_le_betaCubeRandom_mul :
    beta ℝ E p ≤ betaCubeRandom E false p * betaCubeRandom E true p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rcases TopologicalSpace.indiscrete_or_nontrivial E with hE | hE
  · let := hE
    simp only [beta_of_indiscreteTopology, zero_le]
  let := hE
  have hpos (upper : Bool) : betaCubeRandom E upper p ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_betaCubeRandom hp upper))
  by_cases hA : betaCubeRandom E true p = ∞
  · simp [hA, ENNReal.mul_top, hpos false]
  by_cases hB : betaCubeRandom E false p = ∞
  · simp [hB, ENNReal.top_mul, hpos true]
  have hbound := (cubeRandomBound_betaCubeRandom_toNNReal hA).cubeBound
    (cubeRandomBound_betaCubeRandom_toNNReal hB)
  simpa only [ENNReal.coe_mul, ENNReal.coe_toNNReal hA, ENNReal.coe_toNNReal hB] using
    hbound.beta_le

/-- The deterministic real-sign constant is finite exactly when both one-sided dyadic
randomized constants are finite. -/
theorem beta_ne_top_iff_betaCubeRandom_ne_top :
    beta ℝ E p ≠ ∞ ↔ betaCubeRandom E true p ≠ ∞ ∧ betaCubeRandom E false p ≠ ∞ := by
  refine ⟨fun h ↦ ⟨ne_top_of_le_ne_top h (betaCubeRandom_le_beta true),
    ne_top_of_le_ne_top h (betaCubeRandom_le_beta false)⟩, ?_⟩
  rintro ⟨hA, hB⟩
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hB hA) beta_le_betaCubeRandom_mul

end Real

end TauCeti.UMD
