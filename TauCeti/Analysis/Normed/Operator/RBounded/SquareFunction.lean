/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.TupleBound
public import TauCeti.Probability.RandomSums.SquareFunction.MomentBound
public import TauCeti.Probability.RandomSums.SquareFunction.Lp
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.RandomSums.MomentBound.Complex
import TauCeti.Probability.RandomSums.MomentBound.Real

/-!
# Square bounds and families between Lᵖ spaces

`squareFunctionBound` is the optimal constant in the simultaneous square function inequality for a
family of operators from `Lᵖ(μ; H)` to `L^q(ν; K)`. It is the bound `TauCeti.RBounded.squareBound`
for the two square function norms, so its finite tests allow repeated operators, just as the random
tests defining `TauCeti.RBounded.familyBound` do.

For inner product spaces at finite spatial exponents at least one, moment comparisons give both
inequalities between the square bound and the family bound with output random moment `q` and
input random moment `p`. The factors are the moment multipliers from `q` to two and from two
to `p` in one direction, and the reverse multipliers in the other. Thus square boundedness is
equivalent to the random test for real signs or complex phases. The spatial measures are arbitrary;
in particular they need not be σ-finite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.a, pp. 166–168.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti.RBounded

variable {𝕜 A B H K : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSpace B]
  [NormedAddCommGroup H] [NormedAddCommGroup K]
  {μ : Measure A} {ν : Measure B} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

section NormedSpace

variable [NormedSpace 𝕜 H] [NormedSpace 𝕜 K]
  {S S' : Set (Lp H p μ →L[𝕜] Lp K q ν)}

/-- The least constant in all finite simultaneous square function tests for a family from
`Lᵖ(μ; H)` to `L^q(ν; K)`. Tuples may be empty and may repeat operators. -/
def squareFunctionBound (μ : Measure A) (ν : Measure B) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (S : Set (Lp H p μ →L[𝕜] Lp K q ν)) : ℝ≥0∞ :=
  squareBound (fun {k} (x : Fin k → Lp H p μ) ↦ squareFunctionNorm μ p (fun i ↦ x i))
    (fun {k} (x : Fin k → Lp K q ν) ↦ squareFunctionNorm ν q (fun i ↦ x i)) S

/-- The supremum formula for the optimal square bound. -/
theorem squareFunctionBound_def : squareFunctionBound μ ν p q S =
    ⨆ (k : ℕ) (T : Fin k → Lp H p μ →L[𝕜] Lp K q ν) (_ : ∀ i, T i ∈ S)
      (x : Fin k → Lp H p μ),
      squareFunctionNorm ν q (fun i ↦ T i (x i)) / squareFunctionNorm μ p (fun i ↦ x i) := by
  rw [squareFunctionBound, squareBound_def]

/-- Each finite square function test ratio is at most the square bound. -/
theorem div_le_squareFunctionBound {k : ℕ} {T : Fin k → Lp H p μ →L[𝕜] Lp K q ν}
    (hT : ∀ i, T i ∈ S) (x : Fin k → Lp H p μ) :
    squareFunctionNorm ν q (fun i ↦ T i (x i)) / squareFunctionNorm μ p (fun i ↦ x i) ≤
      squareFunctionBound μ ν p q S :=
  div_le_squareBound
    (QX := fun {k} (x : Fin k → Lp H p μ) ↦ squareFunctionNorm μ p (fun i ↦ x i))
    (QY := fun {k} (y : Fin k → Lp K q ν) ↦ squareFunctionNorm ν q (fun i ↦ y i)) hT x

/-- A constant passing every finite square function test bounds the optimal square bound. -/
theorem squareFunctionBound_le_of_forall {C : ℝ≥0∞}
    (h : ∀ (k : ℕ) (T : Fin k → Lp H p μ →L[𝕜] Lp K q ν), (∀ i, T i ∈ S) →
      ∀ x : Fin k → Lp H p μ, squareFunctionNorm ν q (fun i ↦ T i (x i)) ≤
        C * squareFunctionNorm μ p (fun i ↦ x i)) : squareFunctionBound μ ν p q S ≤ C :=
  squareBound_le_of_forall h

/-- The optimal square bound passes every finite test, even when it is infinite. -/
theorem squareFunctionNorm_le_squareFunctionBound_mul {k : ℕ}
    {T : Fin k → Lp H p μ →L[𝕜] Lp K q ν} (hT : ∀ i, T i ∈ S)
    (x : Fin k → Lp H p μ) :
    squareFunctionNorm ν q (fun i ↦ T i (x i)) ≤
      squareFunctionBound μ ν p q S * squareFunctionNorm μ p (fun i ↦ x i) := by
  apply le_squareBound_mul
    (QX := fun {k} (x : Fin k → Lp H p μ) ↦ squareFunctionNorm μ p (fun i ↦ x i))
    (QY := fun {k} (y : Fin k → Lp K q ν) ↦ squareFunctionNorm ν q (fun i ↦ y i))
    hT x (squareFunctionNorm_ne_top x)
  intro hx
  have hx0 := (squareFunctionNorm_eq_zero_iff
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' x).1 hx
  subst x
  have hzero : (fun i ↦ T i (0 : Lp H p μ)) = 0 := by ext i; simp
  exact (squareFunctionNorm_eq_zero_iff
    (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' _).2 hzero

/-- A constant bounds the square bound exactly when it passes every finite test.
There is no finiteness assumption on the constant. -/
theorem squareFunctionBound_le_iff {C : ℝ≥0∞} : squareFunctionBound μ ν p q S ≤ C ↔
    ∀ (k : ℕ) (T : Fin k → Lp H p μ →L[𝕜] Lp K q ν), (∀ i, T i ∈ S) →
      ∀ x : Fin k → Lp H p μ, squareFunctionNorm ν q (fun i ↦ T i (x i)) ≤
        C * squareFunctionNorm μ p (fun i ↦ x i) := by
  exact ⟨fun h _ _ hT x ↦ (squareFunctionNorm_le_squareFunctionBound_mul hT x).trans
    (mul_le_mul' h le_rfl), squareFunctionBound_le_of_forall⟩

/-- Enlarging the family increases its square bound. -/
@[gcongr]
theorem squareFunctionBound_mono (h : S ⊆ S') :
    squareFunctionBound μ ν p q S ≤ squareFunctionBound μ ν p q S' :=
  squareBound_mono h

/-- The empty family has square bound zero. -/
@[simp]
theorem squareFunctionBound_empty :
    squareFunctionBound μ ν p q (∅ : Set (Lp H p μ →L[𝕜] Lp K q ν)) = 0 := by
  exact squareBound_empty (by simp [squareFunctionNorm_def])

end NormedSpace

variable {ρ : Measure 𝕜} [IsProbabilityMeasure ρ]

section InnerProduct

variable [InnerProductSpace 𝕜 H] [InnerProductSpace 𝕜 K]
  {S : Set (Lp H p μ →L[𝕜] Lp K q ν)}

/-- **Square bound from a random family bound.** The two moment multipliers are from `q` to
two on the output and from two to `p` on the input. The coefficient law only needs to be
centered with second absolute moment one. -/
theorem squareFunctionBound_le_mul_familyBound_mul (h0 : ∫ z, z ∂ρ = 0)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ρ = 1) (hp : p ≠ ∞) (hq : q ≠ ∞)
    {a b : ℝ≥0} (ha : MomentBound ρ K 2 q a) (hb : MomentBound ρ H p 2 b) :
    squareFunctionBound μ ν p q S ≤ a * familyBound ρ q p S * b := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · refine (squareFunctionBound_le_of_forall fun k T _ x ↦ ?_).trans zero_le
    rw [(squareFunctionNorm_eq_zero_iff (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' _).2
      (funext fun i ↦ by
        rw [Lp.eq_zero_iff_ae_eq_zero.2 (.of_forall fun _ ↦ Subsingleton.elim (x i _) _), map_zero,
          Pi.zero_apply])]
    exact bot_le
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hL2 : MemLp id 2 ρ :=
    aestronglyMeasurable_id.memLp_two_of_integral_norm_sq_ne_zero (h2.trans_ne one_ne_zero)
  exact squareBound_le_mul_familyBound_mul (hb.memLp_id hL2 hp0) hp0
    (fun x ↦ lawNorm_le_mul_squareFunctionNorm hp h0 h2 (by simpa only [max_self] using hb) x)
    (fun y ↦ squareFunctionNorm_le_mul_lawNorm hq h0 h2 (by simpa only [min_self] using ha) y)

/-- **Random family bound from a square bound.** The two moment multipliers are from two to
`q` on the output and from `p` to two on the input. The coefficient law only needs to be
centered with second absolute moment one. -/
theorem familyBound_le_mul_squareFunctionBound_mul (h0 : ∫ z, z ∂ρ = 0)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ρ = 1) (hp : p ≠ ∞) (hq : q ≠ ∞)
    {a b : ℝ≥0} (ha : MomentBound ρ K q 2 a) (hb : MomentBound ρ H 2 p b) :
    familyBound ρ q p S ≤ a * squareFunctionBound μ ν p q S * b := by
  exact familyBound_le_mul_squareBound_mul
    (fun {_ x} ↦ (squareFunctionNorm_eq_zero_iff
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' x).1)
    (fun x ↦ squareFunctionNorm_le_mul_lawNorm hp h0 h2 (by simpa only [min_self] using hb) x)
    (fun y ↦ lawNorm_le_mul_squareFunctionNorm hq h0 h2 (by simpa only [max_self] using ha) y)

/-- Moment comparisons in both directions identify finiteness of the square and
random family bounds. -/
theorem squareFunctionBound_lt_top_iff_familyBound_lt_top (h0 : ∫ z, z ∂ρ = 0)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ρ = 1) (hp : p ≠ ∞) (hq : q ≠ ∞)
    {a b c d : ℝ≥0} (ha : MomentBound ρ K 2 q a) (hb : MomentBound ρ H p 2 b)
    (hc : MomentBound ρ K q 2 c) (hd : MomentBound ρ H 2 p d) :
    squareFunctionBound μ ν p q S < ∞ ↔ familyBound ρ q p S < ∞ := by
  constructor
  · intro h
    exact (familyBound_le_mul_squareFunctionBound_mul h0 h2 hp hq hc hd).trans_lt (by finiteness)
  · intro h
    exact (squareFunctionBound_le_mul_familyBound_mul h0 h2 hp hq ha hb).trans_lt (by finiteness)

/-- At spatial and random exponent two the square and random tests have exactly the same
optimal bound. In particular there is no moment-comparison loss. -/
theorem squareFunctionBound_eq_familyBound_two (h0 : ∫ z, z ∂ρ = 0)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ρ = 1)
    (S : Set (Lp H 2 μ →L[𝕜] Lp K 2 ν)) :
    squareFunctionBound μ ν 2 2 S = familyBound ρ 2 2 S := by
  have hH : MomentBound ρ H 2 2 1 := momentBound_iff.2 fun _ _ ↦ by simp
  have hK : MomentBound ρ K 2 2 1 := momentBound_iff.2 fun _ _ ↦ by simp
  apply le_antisymm
  · simpa using squareFunctionBound_le_mul_familyBound_mul (S := S) h0 h2
      (by norm_num) (by norm_num) hK hH
  · simpa using familyBound_le_mul_squareFunctionBound_mul (S := S) h0 h2
      (by norm_num) (by norm_num) hK hH

private theorem squareFunctionBound_lt_top_iff_of_momentBounds (hρ : IsUnitLaw ρ)
    (hH : ∀ {r s : ℝ≥0∞}, r ≠ 0 → s ≠ ∞ → ∃ C : ℝ≥0, MomentBound ρ H s r C)
    (hK : ∀ {r s : ℝ≥0∞}, r ≠ 0 → s ≠ ∞ → ∃ C : ℝ≥0, MomentBound ρ K s r C)
    (hp : p ≠ ∞) (hq : q ≠ ∞) :
    squareFunctionBound μ ν p q S < ∞ ↔ familyBound ρ q p S < ∞ := by
  obtain ⟨a, ha⟩ := hK (s := 2) (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' ENNReal.ofNat_ne_top
  obtain ⟨b, hb⟩ := hH two_ne_zero hp
  obtain ⟨c, hc⟩ := hK two_ne_zero hq
  obtain ⟨d, hd⟩ := hH (s := 2) (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' ENNReal.ofNat_ne_top
  exact squareFunctionBound_lt_top_iff_familyBound_lt_top hρ.integral_id hρ.integral_norm_sq hp hq
    ha hb hc hd

/-- For real inner-product-valued `Lᵖ` to `L^q` operators at finite exponents at least one, square
boundedness is equivalent to the two-moment real-sign test. -/
theorem squareFunctionBound_lt_top_iff_familyBound_rademacherMeasure_lt_top
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {S : Set (Lp H p μ →L[ℝ] Lp K q ν)} (hp : p ≠ ∞) (hq : q ≠ ∞) :
    squareFunctionBound μ ν p q S < ∞ ↔ familyBound Probability.rademacherMeasure q p S < ∞ := by
  exact squareFunctionBound_lt_top_iff_of_momentBounds isUnitLaw_rademacherMeasure
    (exists_momentBound_of_isUnitLaw_or_isStandardGaussianLaw_real
      (.inl isUnitLaw_rademacherMeasure))
    (exists_momentBound_of_isUnitLaw_or_isStandardGaussianLaw_real
      (.inl isUnitLaw_rademacherMeasure)) hp hq

/-- For complex inner-product-valued `Lᵖ` to `L^q` operators at finite exponents at least one,
square boundedness is equivalent to the two-moment phase test. -/
theorem squareFunctionBound_lt_top_iff_familyBound_phaseLaw_lt_top
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {S : Set (Lp H p μ →L[ℂ] Lp K q ν)} (hp : p ≠ ∞) (hq : q ≠ ∞) :
    squareFunctionBound μ ν p q S < ∞ ↔ familyBound Probability.phaseLaw q p S < ∞ := by
  exact squareFunctionBound_lt_top_iff_of_momentBounds isUnitLaw_phaseLaw
    (exists_momentBound_of_isUnitLaw_or_isStandardGaussianLaw (.inl isUnitLaw_phaseLaw))
    (exists_momentBound_of_isUnitLaw_or_isStandardGaussianLaw (.inl isUnitLaw_phaseLaw)) hp hq

end InnerProduct

end TauCeti.RBounded
