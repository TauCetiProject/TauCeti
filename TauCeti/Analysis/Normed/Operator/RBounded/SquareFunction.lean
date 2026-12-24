/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
public import TauCeti.Probability.RandomSums.SquareFunction.MomentBound
public import TauCeti.Probability.RandomSums.SquareFunction.Lp
import TauCeti.Probability.RandomSums.MomentBound.Rademacher
import TauCeti.Probability.RandomSums.MomentBound.Complex

/-!
# Square bounds for families between scalar Lᵖ spaces

The square bound of a family of operators from `Lᵖ(μ)` to `L^q(ν)` is the optimal constant in
the simultaneous square function inequality. Finite tests allow repeated operators, just as
the random tests defining `TauCeti.RBounded.familyBound` do.

At finite spatial exponents at least one, scalar moment comparisons give both inequalities
between the square bound and the family bound with output random moment `q` and input random
moment `p`. The factors are the scalar multipliers from `q` to two and from two to `p` in one
direction, and the reverse multipliers in the other. Thus square boundedness is equivalent to
the random test for real signs or complex phases. The spatial measures are arbitrary; in
particular they need not be σ-finite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.a, pp. 166–168.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.RBounded

variable {𝕜 A B : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {S S' : Set (Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν)}

/-- The least constant in all finite simultaneous square function tests for a family from
scalar `Lᵖ(μ)` to scalar `L^q(ν)`. Tuples may be empty and may repeat operators. -/
def squareBound (μ : Measure A) (ν : Measure B) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (S : Set (Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν)) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (T : Fin k → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) (_ : ∀ i, T i ∈ S)
    (x : Fin k → Lp 𝕜 p μ),
    squareFunctionNorm ν q (fun i ↦ T i (x i)) / squareFunctionNorm μ p (fun i ↦ x i)

/-- The supremum formula for the optimal square bound. -/
theorem squareBound_def : squareBound μ ν p q S =
    ⨆ (k : ℕ) (T : Fin k → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) (_ : ∀ i, T i ∈ S)
      (x : Fin k → Lp 𝕜 p μ),
      squareFunctionNorm ν q (fun i ↦ T i (x i)) / squareFunctionNorm μ p (fun i ↦ x i) := (rfl)

/-- Each finite square function test ratio is at most the square bound. -/
theorem div_le_squareBound {k : ℕ} {T : Fin k → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}
    (hT : ∀ i, T i ∈ S) (x : Fin k → Lp 𝕜 p μ) :
    squareFunctionNorm ν q (fun i ↦ T i (x i)) / squareFunctionNorm μ p (fun i ↦ x i) ≤
      squareBound μ ν p q S := by
  rw [squareBound_def]
  exact le_iSup_of_le k <| le_iSup_of_le T <| le_iSup_of_le hT <| le_iSup_of_le x le_rfl

/-- A constant passing every finite square function test bounds the optimal square bound. -/
theorem squareBound_le_of_forall {C : ℝ≥0∞}
    (h : ∀ (k : ℕ) (T : Fin k → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν), (∀ i, T i ∈ S) →
      ∀ x : Fin k → Lp 𝕜 p μ, squareFunctionNorm ν q (fun i ↦ T i (x i)) ≤
        C * squareFunctionNorm μ p (fun i ↦ x i)) : squareBound μ ν p q S ≤ C := by
  rw [squareBound_def]
  exact iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦
    ENNReal.div_le_of_le_mul (h k T hT x)

/-- The optimal square bound passes every finite test, even when it is infinite. -/
theorem squareFunctionNorm_le_squareBound_mul {k : ℕ}
    {T : Fin k → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} (hT : ∀ i, T i ∈ S)
    (x : Fin k → Lp 𝕜 p μ) :
    squareFunctionNorm ν q (fun i ↦ T i (x i)) ≤
      squareBound μ ν p q S * squareFunctionNorm μ p (fun i ↦ x i) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hzero : (fun i ↦ T i (0 : Lp 𝕜 p μ)) = 0 := by ext i; simp
    exact ((squareFunctionNorm_eq_zero_iff _).2 hzero).le.trans bot_le
  exact (ENNReal.div_le_iff_le_mul
    (.inl ((squareFunctionNorm_eq_zero_iff x).not.2 hx))
    (.inl (squareFunctionNorm_ne_top x))).1 (div_le_squareBound hT x)

/-- A constant bounds the square bound exactly when it passes every finite test.
There is no finiteness assumption on the constant. -/
theorem squareBound_le_iff {C : ℝ≥0∞} : squareBound μ ν p q S ≤ C ↔
    ∀ (k : ℕ) (T : Fin k → Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν), (∀ i, T i ∈ S) →
      ∀ x : Fin k → Lp 𝕜 p μ, squareFunctionNorm ν q (fun i ↦ T i (x i)) ≤
        C * squareFunctionNorm μ p (fun i ↦ x i) := by
  exact ⟨fun h _ _ hT x ↦ (squareFunctionNorm_le_squareBound_mul hT x).trans
    (mul_le_mul' h le_rfl), squareBound_le_of_forall⟩

/-- Enlarging the family increases its square bound. -/
@[gcongr]
theorem squareBound_mono (h : S ⊆ S') : squareBound μ ν p q S ≤ squareBound μ ν p q S' := by
  rw [squareBound_def]
  exact iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hT ↦ iSup_le fun x ↦
    div_le_squareBound (fun i ↦ h (hT i)) x

/-- The empty family has square bound zero. -/
@[simp]
theorem squareBound_empty : squareBound μ ν p q (∅ : Set (Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν)) = 0 := by
  refine le_antisymm (squareBound_le_of_forall fun k T hT x ↦ ?_) bot_le
  cases k with
  | zero => simp [squareFunctionNorm_def]
  | succ k => exact absurd (hT 0) (Set.notMem_empty _)

variable {ρ : Measure 𝕜} [IsProbabilityMeasure ρ]

/-- **Square bound from a random family bound.** The two scalar multipliers are from `q` to
two on the output and from two to `p` on the input. -/
theorem squareBound_le_mul_familyBound_mul (hρ : IsUnitLaw ρ) (hp : p ≠ ∞) (hq : q ≠ ∞)
    {a b : ℝ≥0} (ha : MomentBound ρ 𝕜 2 q a) (hb : MomentBound ρ 𝕜 p 2 b) :
    squareBound μ ν p q S ≤ a * familyBound ρ q p S * b := by
  have : ρ.IsNegInvariant := hρ.symmetricLaw.isNegInvariant
  refine squareBound_le_of_forall fun k T hT x ↦ ?_
  have hout := squareFunctionNorm_le_mul_lawNorm (p := q) hq hρ.integral_id hρ.integral_norm_sq
    (by simpa only [min_self] using ha) (fun i ↦ T i (x i))
  have hin := lawNorm_le_mul_squareFunctionNorm (p := p) hp hρ.integral_id hρ.integral_norm_sq
    (by simpa only [max_self] using hb) x
  calc
    _ ≤ a * lawNorm ρ q (fun i ↦ T i (x i)) := hout
    _ ≤ a * (familyBound ρ q p S * lawNorm ρ p x) := by
      gcongr
      exact lawNorm_le_familyBound_mul_of_memLp (hρ.memLp_id p)
        (by
          rw [hρ.eLpNorm_id (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne']
          exact one_ne_zero) hT x
    _ ≤ a * (familyBound ρ q p S * (b * squareFunctionNorm μ p (fun i ↦ x i))) := by
      gcongr
    _ = _ := by ring

/-- **Random family bound from a square bound.** The two scalar multipliers are from two to
`q` on the output and from `p` to two on the input. The coefficient law only needs to be
centered with second absolute moment one. -/
theorem familyBound_le_mul_squareBound_mul (h0 : ∫ z, z ∂ρ = 0)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ρ = 1) (hp : p ≠ ∞) (hq : q ≠ ∞)
    {a b : ℝ≥0} (ha : MomentBound ρ 𝕜 q 2 a) (hb : MomentBound ρ 𝕜 2 p b) :
    familyBound ρ q p S ≤ a * squareBound μ ν p q S * b := by
  refine familyBound_le_of_forall fun k T hT x ↦ ?_
  have hout := lawNorm_le_mul_squareFunctionNorm (p := q) hq h0 h2
    (by simpa only [max_self] using ha) (fun i ↦ T i (x i))
  have hin := squareFunctionNorm_le_mul_lawNorm (p := p) hp h0 h2
    (by simpa only [min_self] using hb) x
  calc
    _ ≤ a * squareFunctionNorm ν q (fun i ↦ T i (x i)) := hout
    _ ≤ a * (squareBound μ ν p q S * squareFunctionNorm μ p (fun i ↦ x i)) := by
      gcongr
      exact squareFunctionNorm_le_squareBound_mul hT x
    _ ≤ a * (squareBound μ ν p q S * (b * lawNorm ρ p x)) := by gcongr
    _ = _ := by ring

/-- Scalar moment comparisons in both directions identify finiteness of the square and
random family bounds. -/
theorem squareBound_lt_top_iff_familyBound_lt_top (hρ : IsUnitLaw ρ) (hp : p ≠ ∞) (hq : q ≠ ∞)
    {a b c d : ℝ≥0} (ha : MomentBound ρ 𝕜 2 q a) (hb : MomentBound ρ 𝕜 p 2 b)
    (hc : MomentBound ρ 𝕜 q 2 c) (hd : MomentBound ρ 𝕜 2 p d) :
    squareBound μ ν p q S < ∞ ↔ familyBound ρ q p S < ∞ := by
  constructor
  · intro h
    exact (familyBound_le_mul_squareBound_mul hρ.integral_id hρ.integral_norm_sq
      hp hq hc hd).trans_lt (by finiteness)
  · intro h
    exact (squareBound_le_mul_familyBound_mul hρ hp hq ha hb).trans_lt (by finiteness)

/-- At spatial and random exponent two the square and random tests have exactly the same
optimal bound. In particular there is no moment-comparison loss. -/
theorem squareBound_eq_familyBound_two (hρ : IsUnitLaw ρ)
    (S : Set (Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 ν)) :
    squareBound μ ν 2 2 S = familyBound ρ 2 2 S := by
  have h : MomentBound ρ 𝕜 2 2 1 := momentBound_iff.2 fun _ _ ↦ by simp
  apply le_antisymm
  · simpa using squareBound_le_mul_familyBound_mul (S := S) hρ (by norm_num) (by norm_num) h h
  · simpa using familyBound_le_mul_squareBound_mul (S := S) hρ.integral_id hρ.integral_norm_sq
      (by norm_num) (by norm_num) h h

/-- For real scalar `Lᵖ` to `L^q` operators at finite exponents at least one, square
boundedness is equivalent to the two-moment real-sign test. -/
theorem squareBound_lt_top_iff_familyBound_rademacherMeasure_lt_top
    {S : Set (Lp ℝ p μ →L[ℝ] Lp ℝ q ν)} (hp : p ≠ ∞) (hq : q ≠ ∞) :
    squareBound μ ν p q S < ∞ ↔ familyBound Probability.rademacherMeasure q p S < ∞ := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos
    (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
  apply squareBound_lt_top_iff_familyBound_lt_top isUnitLaw_rademacherMeasure hp hq
  · simpa only [ENNReal.ofReal_toReal hq, ENNReal.ofReal_ofNat] using
      (momentBound_rademacherMeasure (E := ℝ) hq0 (by norm_num : (0 : ℝ) < 2))
  · simpa only [ENNReal.ofReal_toReal hp, ENNReal.ofReal_ofNat] using
      (momentBound_rademacherMeasure (E := ℝ) (by norm_num : (0 : ℝ) < 2) hp0)
  · simpa only [ENNReal.ofReal_toReal hq, ENNReal.ofReal_ofNat] using
      (momentBound_rademacherMeasure (E := ℝ) (by norm_num : (0 : ℝ) < 2) hq0)
  · simpa only [ENNReal.ofReal_toReal hp, ENNReal.ofReal_ofNat] using
      (momentBound_rademacherMeasure (E := ℝ) hp0 (by norm_num : (0 : ℝ) < 2))

/-- For complex scalar `Lᵖ` to `L^q` operators at finite exponents at least one, square
boundedness is equivalent to the two-moment phase test. -/
theorem squareBound_lt_top_iff_familyBound_phaseLaw_lt_top
    {S : Set (Lp ℂ p μ →L[ℂ] Lp ℂ q ν)} (hp : p ≠ ∞) (hq : q ≠ ∞) :
    squareBound μ ν p q S < ∞ ↔ familyBound Probability.phaseLaw q p S < ∞ := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos
    (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
  have hK {a b : ℝ} (ha : 0 < a) :=
    momentBound_of_isUnitLaw_or_isStandardGaussianLaw (E := ℂ) (q := b)
      (Or.inl isUnitLaw_phaseLaw) (s := 1) ha le_rfl
  apply squareBound_lt_top_iff_familyBound_lt_top isUnitLaw_phaseLaw hp hq
  · simpa only [ENNReal.ofReal_toReal hq, ENNReal.ofReal_ofNat] using
      hK (b := 2) hq0
  · simpa only [ENNReal.ofReal_toReal hp, ENNReal.ofReal_ofNat] using
      hK (b := p.toReal) (by norm_num : (0 : ℝ) < 2)
  · simpa only [ENNReal.ofReal_toReal hq, ENNReal.ofReal_ofNat] using
      hK (b := q.toReal) (by norm_num : (0 : ℝ) < 2)
  · simpa only [ENNReal.ofReal_toReal hp, ENNReal.ofReal_ofNat] using
      hK (b := 2) hp0

end TauCeti.RBounded
