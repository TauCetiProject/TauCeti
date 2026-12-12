/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Duality
public import TauCeti.Probability.Martingale.ScalarTransform
import TauCeti.MeasureTheory.Function.Lp.BochnerDual

/-!
# Duality of finite deterministic martingale transforms

On a finite measure space, deterministic scalar multipliers define bounded operators
on Bochner `Lᵖ` by transforming the conditional expectations of the input. The same
coefficients on dual-valued `L^q`, for conjugate exponents, give the transposed operator
under the integral pairing. Their operator norms are equal, without any reflexivity
assumption on the fibre. In particular this applies to all finite probability models,
with arbitrary atom masses, used to test unconditional martingale differences.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 292–294.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Filtration

variable {Ω 𝕜 X : Type*} [RCLike 𝕜] {m : MeasurableSpace Ω}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
  [CompleteSpace X]
  {μ : Measure Ω} [IsFiniteMeasure μ] {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The finite deterministic scalar transform of the conditional expectations of a
Bochner `Lᵖ` input, including a multiplier on the initial conditional expectation. -/
def scalarTransformLpCLM (F : Filtration ℕ m) (μ : Measure Ω) [IsFiniteMeasure μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℕ → 𝕜) (n : ℕ) : Lp X p μ →L[𝕜] Lp X p μ :=
  c 0 • condExpLpCLM 𝕜 p (F 0) μ +
    ∑ j ∈ Finset.range n, c (j + 1) •
      (condExpLpCLM 𝕜 p (F (j + 1)) μ - condExpLpCLM 𝕜 p (F j) μ)

/-- The transformed class is the finite sum of its conditional-difference classes. -/
theorem scalarTransformLpCLM_apply (F : Filtration ℕ m) (c : ℕ → 𝕜) (n : ℕ)
    (f : Lp X p μ) :
    F.scalarTransformLpCLM μ p c n f = c 0 • condExpLpCLM 𝕜 p (F 0) μ f +
      ∑ j ∈ Finset.range n, c (j + 1) •
        (condExpLpCLM 𝕜 p (F (j + 1)) μ f - condExpLpCLM 𝕜 p (F j) μ f) := by
  simp [scalarTransformLpCLM, sum_apply]

/-- At time zero only the transformed initial expectation remains. -/
@[simp]
theorem scalarTransformLpCLM_zero (F : Filtration ℕ m) (c : ℕ → 𝕜) :
    (F.scalarTransformLpCLM μ p c 0 : Lp X p μ →L[𝕜] Lp X p μ) =
      c 0 • condExpLpCLM 𝕜 p (F 0) μ := by
  simp [scalarTransformLpCLM]

/-- A new step adds the corresponding scalar multiple of the conditional difference. -/
theorem scalarTransformLpCLM_succ (F : Filtration ℕ m) (c : ℕ → 𝕜) (n : ℕ) :
    (F.scalarTransformLpCLM μ p c (n + 1) : Lp X p μ →L[𝕜] Lp X p μ) =
      F.scalarTransformLpCLM μ p c n + c (n + 1) •
        (condExpLpCLM 𝕜 p (F (n + 1)) μ - condExpLpCLM 𝕜 p (F n) μ) := by
  simp [scalarTransformLpCLM, Finset.sum_range_succ, add_assoc]

/-- Vanishing coefficients give the zero transform. -/
@[simp]
theorem scalarTransformLpCLM_zero_coefficients (F : Filtration ℕ m) (n : ℕ) :
    (F.scalarTransformLpCLM μ p (0 : ℕ → 𝕜) n : Lp X p μ →L[𝕜] Lp X p μ) = 0 := by
  ext f
  simp [scalarTransformLpCLM_apply]

/-- With every coefficient equal to one, the transform is the terminal conditional
expectation. -/
@[simp]
theorem scalarTransformLpCLM_one_coefficients (F : Filtration ℕ m) (n : ℕ) :
    (F.scalarTransformLpCLM μ p (1 : ℕ → 𝕜) n : Lp X p μ →L[𝕜] Lp X p μ) =
      condExpLpCLM 𝕜 p (F n) μ := by
  induction n with
  | zero => simp
  | succ n ih => simp [scalarTransformLpCLM_succ, ih]

/-- The bounded transform agrees almost everywhere with the function-level scalar
transform of the conditional-expectation martingale. -/
theorem coeFn_scalarTransformLpCLM (F : Filtration ℕ m) (c : ℕ → 𝕜) (n : ℕ)
    (f : Lp X p μ) :
    F.scalarTransformLpCLM μ p c n f =ᵐ[μ]
      TauCeti.scalarTransform (fun j _ ↦ c j) (fun j ↦ μ[f | F j]) n := by
  induction n with
  | zero =>
    filter_upwards [Lp.coeFn_smul (c 0) (condExpLpCLM 𝕜 p (F 0) μ f),
      coeFn_condExpLpCLM (𝕜 := 𝕜) (m := F 0) f] with ω hsmul hf
    simp only [scalarTransformLpCLM_zero, smul_apply, TauCeti.scalarTransform_zero]
    rw [hsmul]
    simp only [Pi.smul_apply, hf]
  | succ n ih =>
    rw [scalarTransformLpCLM_succ]
    filter_upwards [Lp.coeFn_add (F.scalarTransformLpCLM μ p c n f)
      (c (n + 1) • (condExpLpCLM 𝕜 p (F (n + 1)) μ f - condExpLpCLM 𝕜 p (F n) μ f)),
      Lp.coeFn_smul (c (n + 1))
        (condExpLpCLM 𝕜 p (F (n + 1)) μ f - condExpLpCLM 𝕜 p (F n) μ f),
      Lp.coeFn_sub (condExpLpCLM 𝕜 p (F (n + 1)) μ f) (condExpLpCLM 𝕜 p (F n) μ f),
      coeFn_condExpLpCLM (𝕜 := 𝕜) (m := F (n + 1)) f, coeFn_condExpLpCLM (𝕜 := 𝕜) (m := F n) f, ih]
      with ω hadd hsmul hsub hnext hprev hih
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at hadd hsmul hsub
    simp only [add_apply, smul_apply, sub_apply, TauCeti.scalarTransform_succ]
    rw [hadd, hsmul, hsub, hnext, hprev, hih]

variable [IsScalarTower ℝ 𝕜 X] [q.HolderConjugate p]

/-- A finite deterministic transform transposes to the same scalar transform on the
Bochner space with dual fibre and conjugate exponent. No complex conjugation is needed
because the dual pairing is bilinear. -/
theorem bochnerDualMap_scalarTransformLpCLM (F : Filtration ℕ m) (c : ℕ → 𝕜) (n : ℕ)
    (g : Lp (StrongDual 𝕜 X) q μ) (f : Lp X p μ) :
    TauCeti.bochnerDualMap 𝕜 X μ p q (F.scalarTransformLpCLM μ q c n g) f =
      TauCeti.bochnerDualMap 𝕜 X μ p q g (F.scalarTransformLpCLM μ p c n f) := by
  simp only [scalarTransformLpCLM_apply, map_add, map_sum, map_smul, map_sub,
    add_apply, sum_apply, smul_apply, sub_apply]
  simp_rw [TauCeti.bochnerDualMap_condExpLpCLM (F.le _)]

/-- Finite deterministic transforms have equal operator norms on a fibre and its
continuous dual at conjugate exponents, including the endpoints. Reflexivity of the
fibre and identification of the full Bochner dual are unnecessary. -/
theorem norm_scalarTransformLpCLM_dual (F : Filtration ℕ m) (c : ℕ → 𝕜) (n : ℕ) :
    ‖(F.scalarTransformLpCLM μ q c n : Lp (StrongDual 𝕜 X) q μ →L[𝕜] _)‖ =
      ‖(F.scalarTransformLpCLM μ p c n : Lp X p μ →L[𝕜] _)‖ := by
  let T : Lp X p μ →L[𝕜] Lp X p μ := F.scalarTransformLpCLM μ p c n
  let S : Lp (StrongDual 𝕜 X) q μ →L[𝕜] Lp (StrongDual 𝕜 X) q μ :=
    F.scalarTransformLpCLM μ q c n
  have hpair (g : Lp (StrongDual 𝕜 X) q μ) (f : Lp X p μ) :
      TauCeti.bochnerDualMap 𝕜 X μ p q (S g) f =
        TauCeti.bochnerDualMap 𝕜 X μ p q g (T f) :=
    F.bochnerDualMap_scalarTransformLpCLM c n g f
  apply le_antisymm
  · apply S.opNorm_le_bound (norm_nonneg T)
    intro g
    rw [← TauCeti.norm_bochnerDualMap (p := p) (S g)]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro f
    rw [hpair]
    calc _ ≤ ‖TauCeti.bochnerDualMap 𝕜 X μ p q g‖ * ‖T f‖ :=
          (TauCeti.bochnerDualMap 𝕜 X μ p q g).le_opNorm _
      _ ≤ ‖g‖ * (‖T‖ * ‖f‖) := mul_le_mul
          (TauCeti.norm_bochnerDualMap_apply_le g) (T.le_opNorm f)
          (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  · apply T.opNorm_le_bound (norm_nonneg S)
    intro f
    apply TauCeti.norm_le_of_dual_pairing_bound (𝕜 := 𝕜) (q := q) (T f) (by positivity)
    intro g
    rw [← hpair]
    calc _ ≤ ‖TauCeti.bochnerDualMap 𝕜 X μ p q (S g)‖ * ‖f‖ :=
          (TauCeti.bochnerDualMap 𝕜 X μ p q (S g)).le_opNorm f
      _ ≤ (‖S‖ * ‖g‖) * ‖f‖ := by
          gcongr
          exact (TauCeti.norm_bochnerDualMap_apply_le (S g)).trans (S.le_opNorm g)
      _ = _ := by ring

end MeasureTheory.Filtration
