/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Constants
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Cube
import TauCeti.Analysis.Normed.Module.UMD.Martingale
import TauCeti.Probability.Martingale.PaleyWalsh.FiniteFiltration

/-!
# Comparing weighted and dyadic randomized UMD constants

Each randomized bound tested on finite probability filtrations with arbitrary atom masses
controls the corresponding bound on uniform binary cubes, with the same constant. Thus the
deterministic real-sign UMD constant is at most the product of the lower and upper weighted
randomized constants. Conversely, a deterministic cube bound gives both weighted randomized
bounds with the same constant at every finite exponent at least one. Thus finiteness of both
weighted constants characterizes UMD at these exponents.

The two one-sided comparisons are independent: this does not identify either weighted
constant with its dyadic counterpart. The tests and comparisons include every extended
exponent, the zero space, and infinite optimal constants.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 282–286.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Each weighted finite-probability randomized bound controls its dyadic counterpart
with the same constant. This holds separately in either direction at every exponent. -/
theorem RandomBound.cubeRandomBound {upper : Bool} {p : ℝ≥0∞} {C : ℝ≥0}
    (h : RandomBound E upper p C) : CubeRandomBound E upper p C := by
  rw [cubeRandomBound_iff]
  intro n v
  let Ω := Fin n → Bool
  let e := (Fintype.equivFin Ω).symm
  let μ : Measure (Fin (Fintype.card Ω)) := uniformOn Set.univ
  let ν : Measure Ω := uniformOn Set.univ
  let F := (binaryFiltration (fun _ ↦ Measurable.of_discrete :
    ∀ k, Measurable (finiteWordBits n k))).comp Nat.mono_cast
  let d (i : Fin n) := paleyWalshIncrement (finiteWordBits n) v i
  have he := e.measurePreserving_uniformOn_univ Measurable.of_discrete
  have hd := lpDifferences_paleyWalshIncrement_finiteWordBits n v p
  have hd' : LpDifferences μ (F.comap (f := e) Measurable.of_discrete) p
      (fun i ω ↦ d i (e ω)) :=
    hd.comap_of_measurePreserving he
  have hnorm (a : Fin n → ℤˣ) :
      eLpNorm (fun ω ↦ ∑ i, a i • d i (e ω)) p μ =
        eLpNorm (fun ω ↦ ∑ i, a i • d i ω) p ν :=
    eLpNorm_comp_measurePreserving (g := fun ω ↦ ∑ i, a i • d i ω) .of_discrete he
  have hplain : eLpNorm (fun ω ↦ ∑ i, d i (e ω)) p μ =
      eLpNorm (fun ω ↦ ∑ i, d i ω) p ν :=
    eLpNorm_comp_measurePreserving (g := fun ω ↦ ∑ i, d i ω) .of_discrete he
  have hrandom : rademacherELpNorm (fun i ω ↦ d i (e ω)) p μ =
      rademacherELpNorm d p ν := by
    simp only [rademacherELpNorm_def, hnorm]
  have htest := (randomBound_iff upper p C).mp h _ μ _ n _ hd'
  cases upper <;> simpa only [Bool.false_eq_true, ↓reduceIte, hrandom, hplain] using htest

/-- The optimal dyadic randomized constant is at most the corresponding optimal
weighted finite-probability constant, independently for each direction. -/
theorem betaCubeRandom_le_betaRandom (upper : Bool) (p : ℝ≥0∞) :
    betaCubeRandom E upper p ≤ betaRandom E upper p :=
  le_betaRandom_iff.mpr fun _ h ↦ h.cubeRandomBound.betaCubeRandom_le

/-- A deterministic cube bound gives both weighted finite-probability randomized bounds
with the same constant. Randomization uses real signs even when the cube bound uses
complex phases. -/
theorem CubeBound.randomBound {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} {C : ℝ≥0} (h : CubeBound 𝕜 E p C) (hp : 1 ≤ p) (hptop : p ≠ ∞)
    (upper : Bool) : RandomBound E upper p C := by
  rw [randomBound_iff]
  intro N μ _ F n d hd
  let : SigmaFiniteFiltration μ F := hd.sigmaFiniteFiltration
  have hsign (f : Fin n → Fin N → E) (hf : LpDifferences μ F p f) (ε : Fin n → ℤˣ) :
      eLpNorm (fun ω ↦ ∑ i, ε i • f i ω) p μ ≤
        C * eLpNorm (fun ω ↦ ∑ i, f i ω) p μ := by
    simpa only [Int.cast_smul_eq_zsmul, ← Units.smul_def] using
      h.eLpNorm_sum_smul_le_of_lpDifferences hf hp hptop
        (fun i ↦ ((ε i : ℤ) : 𝕜)) (fun i ↦ by
          rcases Int.units_eq_one_or (ε i) with hi | hi <;> simp [hi])
  have hclosed (f : Fin n → Fin N → E) (hf : LpDifferences μ F p f) (ε : Fin n → ℤˣ) :
      LpDifferences μ F p (fun i ω ↦ ε i • f i ω) := by
    rw [lpDifferences_iff] at hf ⊢
    intro i
    rcases Int.units_eq_one_or (ε i) with hi | hi
    · simpa [hi] using hf i
    · simp only [hi, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
      refine ⟨(hf i).1.neg, (hf i).2.1.neg, fun A hA hμA ↦ ?_⟩
      obtain ⟨hint, hz⟩ := (hf i).2.2 A hA hμA
      exact ⟨hint.neg, by simp only [integral_neg, hz, neg_zero]⟩
  have hb := rademacherELpNorm_bounds_of_sign_bound d p μ
    (zero_lt_one.trans_le hp).ne'
    (S := {f | LpDifferences μ F p f}) hclosed hsign hd
  cases upper
  · exact hb.2
  · exact hb.1

/-- Either optimal weighted randomized constant is at most the deterministic cube
constant at the same finite exponent at least one. Infinite constants are included. -/
theorem betaRandom_le_beta {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) (upper : Bool) :
    betaRandom E upper p ≤ beta 𝕜 E p :=
  le_beta_iff.mpr fun _ h ↦ (h.randomBound hp hptop upper).betaRandom_le

/-- The product of finite lower and upper weighted randomized bounds controls every
deterministic real-sign transform on the binary cube. -/
theorem RandomBound.cubeBound {p : ℝ≥0∞} {A B : ℝ≥0}
    (hupper : RandomBound E true p A) (hlower : RandomBound E false p B) :
    CubeBound ℝ E p (B * A) :=
  hupper.cubeRandomBound.cubeBound hlower.cubeRandomBound

/-- The deterministic real-sign UMD constant is bounded by the product of the lower
and upper weighted randomized constants, also when a constant is infinite. -/
theorem beta_le_betaRandom_mul (p : ℝ≥0∞) :
    beta ℝ E p ≤ betaRandom E false p * betaRandom E true p :=
  beta_le_betaCubeRandom_mul.trans
    (mul_le_mul' (betaCubeRandom_le_betaRandom false p) (betaCubeRandom_le_betaRandom true p))

/-- Finiteness of both weighted randomized constants implies finiteness of the
deterministic real-sign UMD constant. -/
theorem beta_ne_top_of_betaRandom_ne_top {p : ℝ≥0∞}
    (hupper : betaRandom E true p ≠ ∞) (hlower : betaRandom E false p ≠ ∞) :
    beta ℝ E p ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hlower hupper) (beta_le_betaRandom_mul p)

/-- At every finite exponent at least one, UMD is equivalent to finiteness of both
weighted randomized constants. Neither one-sided bound is assumed to imply the other. -/
theorem beta_ne_top_iff_betaRandom_ne_top {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    beta ℝ E p ≠ ∞ ↔ betaRandom E true p ≠ ∞ ∧ betaRandom E false p ≠ ∞ := by
  constructor
  · intro h
    exact ⟨ne_top_of_le_ne_top h (betaRandom_le_beta hp hptop true),
      ne_top_of_le_ne_top h (betaRandom_le_beta hp hptop false)⟩
  · rintro ⟨hupper, hlower⟩
    exact beta_ne_top_of_betaRandom_ne_top hupper hlower

end TauCeti.UMD
