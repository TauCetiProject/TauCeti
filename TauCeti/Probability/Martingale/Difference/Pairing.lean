/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.Martingale.TypeCotype
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.L1Space.Finite

/-!
# Pairing of martingale differences

Let `f` be an `X`-valued and `G` an `X⋆`-valued martingale for the same filtration. At each step
the mixed terms `G n (f (n + 1) - f n)` and `(G (n + 1) - G n) (f n)` integrate to zero, because
the differences have vanishing conditional expectations. Hence the integral of the pairing
`G n (f n)` splits along the differences:

`∫ G n (f n) = ∫ (G 0 (f 0) + ∑_{j < n} (G (j + 1) - G j) (f (j + 1) - f j))`.

Hölder's inequality in `ℓˢ` and in `Lʳ` then bounds the pairing by the jump norms of the two
martingales. On a finite space, pairing `G n` with a conditional expectation `E_k w`, `k ≤ n`, is
pairing `G k` with `w`; hence pairing `G n` with the synthesis
`E₀ v₀ + ∑_{s < n} (E_{s + 1} - E_s) v_{s + 1}` of an arbitrary sequence `v` pairs each difference
of `G` with the corresponding `v`. This is the starting point of the duality between martingale
type and cotype.

## Main results

* `MeasureTheory.Martingale.integral_apply_eq_integral_add_sum`: the pairing of an `X⋆`-valued
  and an `X`-valued martingale splits along their differences.
* `MeasureTheory.Martingale.eNorm_integral_apply_le`: Hölder's inequality for the pairing, in
  terms of the jump norms.
* `MeasureTheory.Martingale.integral_apply_condExp_of_finite`: pairing with a conditional
  expectation at an earlier time.
* `MeasureTheory.Martingale.integral_apply_synthesis_of_finite`: pairing with the synthesis of
  conditional differences.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 3.5, pp. 238–244.
-/

public section

open Finset TauCeti
open scoped ENNReal

namespace MeasureTheory.Martingale

variable {Ω X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m₀ : MeasurableSpace Ω}
  {μ : Measure Ω} {f : ℕ → Ω → X} {G : ℕ → Ω → StrongDual ℝ X}

/-- The pairing of two differences is integrable when the pairings of the levels are. -/
private theorem integrable_apply_sub_sub {j : ℕ}
    (hint : ∀ i ≤ j + 1, ∀ k ≤ j + 1, Integrable (fun ω ↦ G i ω (f k ω)) μ) :
    Integrable (fun ω ↦ (G (j + 1) ω - G j ω) (f (j + 1) ω - f j ω)) μ := by
  refine (((hint (j + 1) le_rfl (j + 1) le_rfl).sub (hint (j + 1) le_rfl j j.le_succ)).sub
    ((hint j j.le_succ (j + 1) le_rfl).sub (hint j j.le_succ j j.le_succ))).congr
    (.of_forall fun ω ↦ ?_)
  simp only [Pi.sub_apply, map_sub, sub_apply]
  abel

variable {ℱ : Filtration ℕ m₀} [SigmaFiniteFiltration μ ℱ] [CompleteSpace X]

/-- One step of the pairing identity: the pairing at time `n + 1` is the pairing at time `n` plus
the pairing of the differences, because the mixed terms `G n (f (n + 1) - f n)` and
`(G (n + 1) - G n) (f n)` integrate to zero. -/
private theorem integral_apply_succ (hG : Martingale G ℱ μ) (hf : Martingale f ℱ μ) {n : ℕ}
    (hint : ∀ i ≤ n + 1, ∀ j ≤ n + 1, Integrable (fun ω ↦ G i ω (f j ω)) μ) :
    ∫ ω, G (n + 1) ω (f (n + 1) ω) ∂μ = ∫ ω, G n ω (f n ω) ∂μ +
      ∫ ω, (G (n + 1) ω - G n ω) (f (n + 1) ω - f n ω) ∂μ := by
  have h₀ : ∫ ω, G n ω (f (n + 1) ω - f n ω) ∂μ = 0 := by
    rw [← TauCeti.MeasureTheory.integral_bilin_sub_condExp
      (ContinuousLinearMap.id ℝ (StrongDual ℝ X)) (ℱ.le n)
      (hG.stronglyMeasurable n).aestronglyMeasurable (hf.integrable (n + 1))]
    refine integral_congr_ae ?_
    filter_upwards [hf.condExp_ae_eq n.le_succ] with ω hω
    simp [hω]
  have h₁ : ∫ ω, (G (n + 1) ω - G n ω) (f n ω) ∂μ = 0 := by
    rw [← TauCeti.MeasureTheory.integral_bilin_sub_condExp
      (ContinuousLinearMap.id ℝ (StrongDual ℝ X)).flip (ℱ.le n)
      (hf.stronglyMeasurable n).aestronglyMeasurable (hG.integrable (n + 1))]
    refine integral_congr_ae ?_
    filter_upwards [hG.condExp_ae_eq n.le_succ] with ω hω
    simp [hω]
  have hnn := hint n n.le_succ n n.le_succ
  have hG₀ : Integrable (fun ω ↦ G n ω (f (n + 1) ω - f n ω)) μ :=
    ((hint n n.le_succ (n + 1) le_rfl).sub hnn).congr (.of_forall fun ω ↦ by simp)
  have hG₁ : Integrable (fun ω ↦ (G (n + 1) ω - G n ω) (f n ω)) μ :=
    ((hint (n + 1) le_rfl n n.le_succ).sub hnn).congr (.of_forall fun ω ↦ by simp)
  have h₂ : Integrable (fun ω ↦ G n ω (f n ω) + G n ω (f (n + 1) ω - f n ω)) μ := hnn.add hG₀
  have h₃ : Integrable (fun ω ↦ G n ω (f n ω) + G n ω (f (n + 1) ω - f n ω) +
      (G (n + 1) ω - G n ω) (f n ω)) μ := h₂.add hG₁
  calc ∫ ω, G (n + 1) ω (f (n + 1) ω) ∂μ
      = ∫ ω, G n ω (f n ω) ∂μ + ∫ ω, G n ω (f (n + 1) ω - f n ω) ∂μ +
          ∫ ω, (G (n + 1) ω - G n ω) (f n ω) ∂μ +
          ∫ ω, (G (n + 1) ω - G n ω) (f (n + 1) ω - f n ω) ∂μ := by
        rw [← integral_add hnn hG₀, ← integral_add h₂ hG₁,
          ← integral_add h₃ (integrable_apply_sub_sub hint)]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        simp only [map_sub, sub_apply]
        abel
    _ = _ := by rw [h₀, h₁, add_zero, add_zero]

/-- **Pairing of martingale differences.** Let `f` be an `X`-valued and `G` an `X⋆`-valued
martingale for the same filtration, and suppose that the pairings `G i (f j)`, `i, j ≤ n`, are
integrable. Then the integral of the pairing at time `n` splits along the differences:

`∫ G n (f n) = ∫ (G 0 (f 0) + ∑_{j < n} (G (j + 1) - G j) (f (j + 1) - f j))`. -/
theorem integral_apply_eq_integral_add_sum
    (hG : Martingale G ℱ μ) (hf : Martingale f ℱ μ) {n : ℕ}
    (hint : ∀ i ≤ n, ∀ j ≤ n, Integrable (fun ω ↦ G i ω (f j ω)) μ) :
    ∫ ω, G n ω (f n ω) ∂μ =
      ∫ ω, (G 0 ω (f 0 ω) + ∑ j ∈ range n, (G (j + 1) ω - G j ω) (f (j + 1) ω - f j ω)) ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrest : Integrable (fun ω ↦ G 0 ω (f 0 ω) +
        ∑ j ∈ range n, (G (j + 1) ω - G j ω) (f (j + 1) ω - f j ω)) μ :=
      (hint 0 (by omega) 0 (by omega)).add (integrable_finsetSum _ fun j hj ↦
        integrable_apply_sub_sub fun i hi k hk ↦ hint i (by simp at hj; omega) k
          (by simp at hj; omega))
    simp_rw [sum_range_succ, ← add_assoc]
    rw [integral_add hrest (integrable_apply_sub_sub hint),
      ← ih fun i hi j hj ↦ hint i (by omega) j (by omega), integral_apply_succ hG hf hint]

/-- **Hölder's inequality for paired martingales.** Let `f` be an `X`-valued and `G` an
`X⋆`-valued martingale for the same filtration whose pairings `G i (f j)`, `i, j ≤ n`, are
integrable. For Hölder conjugate pairs `(s, s')` and `(r, r')`,

`‖∫ G n (f n)‖ ≤ ‖jumpNorm G n s'‖_{r'} ‖jumpNorm f n s‖_r`:

the pairing at time `n` is controlled by the mixed `L^{r'}(ℓ^{s'})` norm of the differences of
`G` and the mixed `Lʳ(ℓˢ)` norm of the differences of `f`. -/
theorem eNorm_integral_apply_le
    (hG : Martingale G ℱ μ) (hf : Martingale f ℱ μ) {n : ℕ}
    (hint : ∀ i ≤ n, ∀ j ≤ n, Integrable (fun ω ↦ G i ω (f j ω)) μ) {s s' r r' : ℝ}
    (hs : s.HolderConjugate s') (hr : r.HolderConjugate r') :
    ‖∫ ω, G n ω (f n ω) ∂μ‖ₑ ≤
      eLpNorm (jumpNorm G n s') (.ofReal r') μ * eLpNorm (jumpNorm f n s) (.ofReal r) μ := by
  have hpt (ω : Ω) :
      ‖G 0 ω (f 0 ω) + ∑ j ∈ range n, (G (j + 1) ω - G j ω) (f (j + 1) ω - f j ω)‖ₑ ≤
        jumpNorm G n s' ω * jumpNorm f n s ω := by
    -- Collect the initial values and the differences into families indexed by `range (n + 1)`.
    let a : ℕ → ℝ≥0∞ := fun
      | 0 => ‖G 0 ω‖ₑ
      | j + 1 => ‖G (j + 1) ω - G j ω‖ₑ
    let b : ℕ → ℝ≥0∞ := fun
      | 0 => ‖f 0 ω‖ₑ
      | j + 1 => ‖f (j + 1) ω - f j ω‖ₑ
    have hsum (c : ℕ → ℝ≥0∞) : ∑ i ∈ range (n + 1), c i = c 0 + ∑ j ∈ range n, c (j + 1) := by
      rw [sum_range_succ', add_comm]
    calc _ ≤ ‖G 0 ω (f 0 ω)‖ₑ + ∑ j ∈ range n, ‖(G (j + 1) ω - G j ω) (f (j + 1) ω - f j ω)‖ₑ :=
          (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_sum_le _ _))
      _ ≤ ∑ i ∈ range (n + 1), a i * b i := by
          rw [hsum]
          exact add_le_add ((G 0 ω).le_opENorm _)
            (sum_le_sum fun j _ ↦ (_ : StrongDual ℝ X).le_opENorm _)
      _ ≤ (∑ i ∈ range (n + 1), a i ^ s') ^ (1 / s') * (∑ i ∈ range (n + 1), b i ^ s) ^ (1 / s) :=
          ENNReal.inner_le_Lp_mul_Lq _ a b hs.symm
      _ = jumpNorm G n s' ω * jumpNorm f n s ω := by
          rw [hsum, hsum, jumpNorm_def, jumpNorm_def]
  have hJG : AEMeasurable (jumpNorm G n s') μ := aemeasurable_jumpNorm
    (fun k _ ↦ ((hG.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable) s'
  have hJf : AEMeasurable (jumpNorm f n s) μ := aemeasurable_jumpNorm
    (fun k _ ↦ ((hf.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable) s
  have := hr.symm.ennrealOfReal
  rw [hG.integral_apply_eq_integral_add_sum hf hint]
  calc _ ≤ ∫⁻ ω, jumpNorm G n s' ω * jumpNorm f n s ω ∂μ :=
        (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono hpt)
    _ = eLpNorm (fun ω ↦ jumpNorm G n s' ω * jumpNorm f n s ω) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm]
        · simp
        · exact (hJG.mul hJf).aestronglyMeasurable
    _ ≤ 1 * eLpNorm (jumpNorm G n s') (.ofReal r') μ * eLpNorm (jumpNorm f n s) (.ofReal r) μ :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun a b : ℝ≥0∞ ↦ a * b) 1
          (fun ha hb ↦ (ha.aemeasurable.mul hb.aemeasurable).aestronglyMeasurable)
          hJG.aestronglyMeasurable hJf.aestronglyMeasurable (.of_forall fun ω ↦ by simp)
    _ = _ := by rw [one_mul]

section Finite

variable {S : Type*} [Finite S] {a : MeasurableSpace S} {ν : Measure S} [IsFiniteMeasure ν]
  {F : Filtration ℕ a} {H : ℕ → S → StrongDual ℝ X}

/-- On a finite space, pairing an `X⋆`-valued martingale at time `n` with a conditional
expectation at an earlier time `k` is pairing it at time `k` with the function itself. -/
theorem integral_apply_condExp_of_finite (hH : Martingale H F ν) {w : S → X}
    (hw : AEStronglyMeasurable w ν) {k n : ℕ} (hkn : k ≤ n) :
    ∫ ω, H n ω (ν[w | F k] ω) ∂ν = ∫ ω, H k ω (w ω) ∂ν := by
  have hHm (i : ℕ) : AEStronglyMeasurable (H i) ν :=
    ((hH.stronglyMeasurable i).mono (F.le i)).aestronglyMeasurable
  have hE : AEStronglyMeasurable (ν[w | F k]) ν :=
    (stronglyMeasurable_condExp.mono (F.le k)).aestronglyMeasurable
  -- Replace `H n` by `H k = E_k (H n)`, then `E_k w` by `w`.
  have h₁ := TauCeti.MeasureTheory.integral_bilin_sub_condExp
    (ContinuousLinearMap.id ℝ (StrongDual ℝ X)).flip (F.le k)
    stronglyMeasurable_condExp.aestronglyMeasurable (hH.integrable n) (g := H n) (f := ν[w | F k])
  have h₂ := TauCeti.MeasureTheory.integral_bilin_sub_condExp
    (ContinuousLinearMap.id ℝ (StrongDual ℝ X))
    (F.le k) (hH.stronglyMeasurable k).aestronglyMeasurable ⟨hw, .of_finite⟩
  have h₁' : ∫ ω, (H n ω (ν[w | F k] ω) - H k ω (ν[w | F k] ω)) ∂ν = 0 := by
    rw [← h₁]
    refine integral_congr_ae ?_
    filter_upwards [hH.condExp_ae_eq hkn] with ω hω
    simp [hω]
  simp only [ContinuousLinearMap.id_apply, map_sub] at h₂
  rw [integral_sub ((hHm n).integrable_apply_of_finite hE)
    ((hHm k).integrable_apply_of_finite hE), sub_eq_zero] at h₁'
  rw [integral_sub ((hHm k).integrable_apply_of_finite hw)
    ((hHm k).integrable_apply_of_finite hE), sub_eq_zero] at h₂
  rw [h₁', h₂]

/-- On a finite space, pairing an `X⋆`-valued martingale at time `n` with the synthesis
`E₀ v₀ + ∑_{s < n} (E_{s + 1} - E_s) v_{s + 1}` of an arbitrary sequence `v` pairs each
difference of the martingale with the corresponding `v`. -/
theorem integral_apply_synthesis_of_finite (hH : Martingale H F ν) {v : ℕ → S → X}
    (hv : ∀ j, AEStronglyMeasurable (v j) ν) (n : ℕ) :
    ∫ ω, H n ω (ν[v 0 | F 0] ω +
        ∑ s ∈ range n, (ν[v (s + 1) | F (s + 1)] ω - ν[v (s + 1) | F s] ω)) ∂ν =
      ∫ ω, H 0 ω (v 0 ω) ∂ν + ∑ s ∈ range n, ∫ ω, (H (s + 1) ω - H s ω) (v (s + 1) ω) ∂ν := by
  have hHm (i : ℕ) : AEStronglyMeasurable (H i) ν :=
    ((hH.stronglyMeasurable i).mono (F.le i)).aestronglyMeasurable
  have hE (j k : ℕ) : AEStronglyMeasurable (ν[v j | F k]) ν :=
    (stronglyMeasurable_condExp.mono (F.le k)).aestronglyMeasurable
  have hI (i j k : ℕ) := (hHm i).integrable_apply_of_finite (hE j k)
  simp only [map_add, map_sum, map_sub]
  have hD (s : ℕ) : Integrable (fun ω ↦
      H n ω (ν[v (s + 1) | F (s + 1)] ω) - H n ω (ν[v (s + 1) | F s] ω)) ν :=
    (hI n (s + 1) (s + 1)).sub (hI n (s + 1) s)
  rw [integral_add (hI n 0 0) (integrable_finsetSum _ fun s _ ↦ hD s),
    integral_finsetSum _ fun s _ ↦ hD s, hH.integral_apply_condExp_of_finite (hv 0) n.zero_le]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  have hsn : s + 1 ≤ n := mem_range.1 hs
  rw [integral_sub (hI _ _ _) (hI _ _ _), hH.integral_apply_condExp_of_finite (hv _) hsn,
    hH.integral_apply_condExp_of_finite (hv _) (by omega), ← integral_sub
      ((hHm _).integrable_apply_of_finite (hv _)) ((hHm _).integrable_apply_of_finite (hv _))]
  simp [sub_apply]

end Finite

end MeasureTheory.Martingale
