/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.TypeCotype
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.StronglyMeasurable.CountablyValued
import TauCeti.Probability.Martingale.Difference.Projection
import TauCeti.Probability.Martingale.Difference.Series

/-!
# Duality between martingale type and cotype

For a Hölder conjugate pair `(t, t')`, a real Banach space `X` has martingale type `t` exactly when
its dual `X⋆ = StrongDual ℝ X` has martingale cotype `t'`, both with equal inner and outer
exponents.
The best constants satisfy `τ_{t, X} ≤ c_{t', X⋆} ≤ 2 τ_{t, X}`.

Both directions rest on pairing an `X`-valued martingale `f` with an `X⋆`-valued martingale `G`
for the same filtration. The pairing at time `n` splits along the differences
(`MeasureTheory.Martingale.integral_apply_eq_integral_add_sum`), so Hölder's inequality in `ℓˢ`
and in `Lʳ` bounds it by the jump norms of the two martingales
(`MeasureTheory.Martingale.eNorm_integral_apply_le`).

* *Cotype of `X⋆` gives type of `X`*, with the same constant and for any outer exponents
  (`TauCeti.martingaleTypeBound_of_martingaleCotypeBound_strongDual`). The `Lʳ` norm of the
  terminal value `f n` is normed by simple `X⋆`-valued functions `g`
  (`MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top`), and the
  pairing with `g` is the pairing with the martingale `Eₖ g`.
* *Type of `X` gives cotype of `X⋆`*, with constant `2 τ`
  (`TauCeti.MartingaleTypeBound.martingaleCotypeBound_strongDual`). The `L^{t'}(ℓ^{t'})` norm of
  the differences of `G` is tested against almost norming vectors `vⱼ` of the differences. Here
  the test sequence need not be a martingale difference sequence: the pairing with it is the
  pairing of `G n` with the synthesis `E₀ v₀ + ∑_{s < n} (E_{s + 1} - E_s) v_{s + 1}`, which is the
  terminal value of a martingale (`TauCeti.martingale_condExp_add_sum_condExp_sub`). The type bound
  controls it, with the factor `2` of the conditional difference projection on `Lᵗ(ℓᵗ)`
  (`TauCeti.MartingaleTypeBound.eLpNorm_condExp_add_sum_condExp_sub_le`).

## Main results

* `MeasureTheory.Martingale.integral_apply_eq_integral_add_sum`: the pairing of an `X⋆`-valued
  and an `X`-valued martingale splits along their differences.
* `MeasureTheory.Martingale.eNorm_integral_apply_le`: Hölder's inequality for the pairing, in
  terms of the jump norms.
* `TauCeti.martingale_condExp_add_sum_condExp_sub`: the synthesis of conditional differences is a
  martingale.
* `TauCeti.MartingaleTypeBound.eLpNorm_condExp_add_sum_condExp_sub_le`: a type bound controls the
  synthesis of conditional differences in `Lʳ(ℓᵗ)`, `1 ≤ t ≤ r`.
* `TauCeti.martingaleTypeBound_of_martingaleCotypeBound_strongDual`: cotype `t'` of `X⋆` with
  outer exponent `r'` gives type `t` of `X` with outer exponent `r` and the same constant.
* `TauCeti.MartingaleTypeBound.martingaleCotypeBound_strongDual`: type `t` of `X` gives cotype
  `t'` of `X⋆` with twice the constant.
* `TauCeti.exists_martingaleTypeBound_iff_exists_martingaleCotypeBound_strongDual`: `X` has
  martingale type `t` if and only if `X⋆` has martingale cotype `t'`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 3.5, pp. 238–244.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On a finite space with a finite measure, the pairing of an a.e. strongly measurable
`X⋆`-valued function with an a.e. strongly measurable `X`-valued one is integrable. -/
private theorem integrable_apply_of_finite {S : Type*} [Finite S] [MeasurableSpace S]
    {ν : Measure S} [IsFiniteMeasure ν] {φ : S → StrongDual ℝ X} {x : S → X}
    (hφ : AEStronglyMeasurable φ ν) (hx : AEStronglyMeasurable x ν) :
    Integrable (fun ω ↦ φ ω (x ω)) ν :=
  ⟨(ContinuousLinearMap.id ℝ (StrongDual ℝ X)).aestronglyMeasurable_comp₂ hφ hx, .of_finite⟩

/-- For `c < 1` and `p > 1`, every functional `φ ∈ X⋆` is almost normed by a vector `w φ` of
norm at most `‖φ‖ ^ (p - 1)`: `c ‖φ‖ ^ p ≤ φ (w φ)`. These are the test vectors that norm the
`L^p(ℓ^p)` norm of a sequence of functionals. -/
private theorem exists_almost_norming {c : ℝ} (hc : c < 1) {p : ℝ} (hp : 1 < p) :
    ∃ w : StrongDual ℝ X → X, ∀ φ, ‖w φ‖ₑ ≤ ‖φ‖ₑ ^ (p - 1) ∧ c * ‖φ‖ ^ p ≤ φ (w φ) := by
  have (φ : StrongDual ℝ X) : ∃ x : X, ‖x‖ ≤ 1 ∧ c * ‖φ‖ ≤ φ x := by
    rcases (norm_nonneg φ).eq_or_lt with h₀ | hpos
    · exact ⟨0, by simp, by simp [← h₀]⟩
    obtain ⟨x, hx, hφx⟩ := φ.exists_lt_apply_of_lt_opNorm (mul_lt_of_lt_one_left hpos hc)
    rcases le_total 0 (φ x) with h | h
    · exact ⟨x, hx.le, by rw [Real.norm_of_nonneg h] at hφx; exact hφx.le⟩
    · exact ⟨-x, by simpa using hx.le, by rw [Real.norm_of_nonpos h] at hφx; simpa using hφx.le⟩
  choose ψ hψ using this
  refine ⟨fun φ ↦ (‖φ‖ ^ (p - 1)) • ψ φ, fun φ ↦ ⟨?_, ?_⟩⟩
  · rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg φ) _)] using
      mul_le_of_le_one_right (by positivity) (hψ φ).1
  · have := mul_le_mul_of_nonneg_left (hψ φ).2 (by positivity : 0 ≤ ‖φ‖ ^ (p - 1))
    calc c * ‖φ‖ ^ p = ‖φ‖ ^ (p - 1) * (c * ‖φ‖) := by
          conv_lhs => rw [← sub_add_cancel p 1, Real.rpow_add_one' (norm_nonneg _) (by linarith)]
          ring
      _ ≤ _ := by simpa using this

/-- The pairing of two differences is integrable when the pairings of the levels are. -/
private theorem integrable_apply_sub_sub {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {f : ℕ → Ω → X}
    {G : ℕ → Ω → StrongDual ℝ X} {j : ℕ}
    (hint : ∀ i ≤ j + 1, ∀ k ≤ j + 1, Integrable (fun ω ↦ G i ω (f k ω)) μ) :
    Integrable (fun ω ↦ (G (j + 1) ω - G j ω) (f (j + 1) ω - f j ω)) μ := by
  refine (((hint (j + 1) le_rfl (j + 1) le_rfl).sub (hint (j + 1) le_rfl j j.le_succ)).sub
    ((hint j j.le_succ (j + 1) le_rfl).sub (hint j j.le_succ j j.le_succ))).congr
    (.of_forall fun ω ↦ ?_)
  simp only [Pi.sub_apply, map_sub, sub_apply]
  abel

section Pairing

variable {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  [SigmaFiniteFiltration μ ℱ] [CompleteSpace X] {f : ℕ → Ω → X} {G : ℕ → Ω → StrongDual ℝ X}

/-- One step of the pairing identity: the pairing at time `n + 1` is the pairing at time `n` plus
the pairing of the differences, because the mixed terms `G n (f (n + 1) - f n)` and
`(G (n + 1) - G n) (f n)` integrate to zero. -/
private theorem integral_apply_succ (hG : Martingale G ℱ μ) (hf : Martingale f ℱ μ) {n : ℕ}
    (hint : ∀ i ≤ n + 1, ∀ j ≤ n + 1, Integrable (fun ω ↦ G i ω (f j ω)) μ) :
    ∫ ω, G (n + 1) ω (f (n + 1) ω) ∂μ = ∫ ω, G n ω (f n ω) ∂μ +
      ∫ ω, (G (n + 1) ω - G n ω) (f (n + 1) ω - f n ω) ∂μ := by
  have h₀ : ∫ ω, G n ω (f (n + 1) ω - f n ω) ∂μ = 0 := by
    rw [← MeasureTheory.integral_bilin_sub_condExp (ContinuousLinearMap.id ℝ (StrongDual ℝ X))
      (ℱ.le n) (hG.stronglyMeasurable n).aestronglyMeasurable (hf.integrable (n + 1))]
    refine integral_congr_ae ?_
    filter_upwards [hf.condExp_ae_eq n.le_succ] with ω hω
    simp [hω]
  have h₁ : ∫ ω, (G (n + 1) ω - G n ω) (f n ω) ∂μ = 0 := by
    rw [← MeasureTheory.integral_bilin_sub_condExp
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
theorem _root_.MeasureTheory.Martingale.integral_apply_eq_integral_add_sum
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
theorem _root_.MeasureTheory.Martingale.eNorm_integral_apply_le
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

end Pairing

section Synthesis

variable {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀} [IsFiniteMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Synthesis of conditional differences.** For any sequence `v` of functions, the process

`k ↦ E₀ v₀ + ∑_{s < k} (E_{s + 1} - E_s) v_{s + 1}`

is a martingale: its differences are the conditional differences of the `v`s. -/
theorem martingale_condExp_add_sum_condExp_sub (v : ℕ → Ω → E) :
    Martingale (fun k ω ↦ μ[v 0 | ℱ 0] ω +
      ∑ s ∈ range k, (μ[v (s + 1) | ℱ (s + 1)] ω - μ[v (s + 1) | ℱ s] ω)) ℱ μ := by
  refine martingale_of_condExp_sub_eq_zero_nat (fun k ↦ ?_) (fun k ↦ ?_) fun k ↦ ?_
  · exact (stronglyMeasurable_condExp.mono (ℱ.mono k.zero_le)).add
      (MeasureTheory.stronglyMeasurable_sum_range_of_succ (fun s ↦ stronglyMeasurable_condExp.sub
        (stronglyMeasurable_condExp.mono (ℱ.mono s.le_succ))) k)
  · exact integrable_condExp.add
      (integrable_finsetSum _ fun s _ ↦ integrable_condExp.sub integrable_condExp)
  · have hdiff : ((fun ω ↦ μ[v 0 | ℱ 0] ω +
          ∑ s ∈ range (k + 1), (μ[v (s + 1) | ℱ (s + 1)] ω - μ[v (s + 1) | ℱ s] ω)) -
        fun ω ↦ μ[v 0 | ℱ 0] ω +
          ∑ s ∈ range k, (μ[v (s + 1) | ℱ (s + 1)] ω - μ[v (s + 1) | ℱ s] ω)) =
        μ[v (k + 1) | ℱ (k + 1)] - μ[v (k + 1) | ℱ k] := by
      ext ω
      simp only [Pi.sub_apply, sum_range_succ]
      abel
    rw [hdiff]
    filter_upwards [condExp_sub (m := ℱ k) (integrable_condExp (m := ℱ (k + 1)) (f := v (k + 1)))
      (integrable_condExp (m := ℱ k) (f := v (k + 1))),
      condExp_condExp_of_le (f := v (k + 1)) (μ := μ) (ℱ.mono k.le_succ) (ℱ.le (k + 1))]
      with ω h₁ h₂
    rw [h₁, Pi.sub_apply, h₂, condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp
      integrable_condExp, sub_self, Pi.zero_apply]

end Synthesis

/-- **Type bounds control the synthesis of conditional differences.** If `X` has martingale type
`t` with outer exponent `r ≥ t ≥ 1` and constant `C`, then on every finite probability space

`‖E₀ v₀ + ∑_{s < n} (E_{s + 1} - E_s) v_{s + 1}‖_r ≤ 2 C (r / t) ^ (1 / t) ‖‖v‖_{ℓᵗ}‖_r`,

where `‖v‖_{ℓᵗ} = (∑ⱼ ‖vⱼ‖ ^ t) ^ (1 / t)`, with the series summed in `ℝ≥0∞`. The factor
`2 (r / t) ^ (1 / t)`, which is `2` when `r = t`, is the bound of the conditional difference
projection on `Lʳ(ℓᵗ)`. -/
theorem MartingaleTypeBound.eLpNorm_condExp_add_sum_condExp_sub_le [CompleteSpace X] {t r : ℝ}
    {C : ℝ≥0} (h : MartingaleTypeBound X t r C) (ht : 1 ≤ t) (htr : t ≤ r) {S : Type} [Finite S]
    [a : MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν] {F : Filtration ℕ a}
    {v : ℕ → S → X} (hv : ∀ j, AEStronglyMeasurable (v j) ν) (n : ℕ) :
    eLpNorm (fun ω ↦ ν[v 0 | F 0] ω +
        ∑ s ∈ range n, (ν[v (s + 1) | F (s + 1)] ω - ν[v (s + 1) | F s] ω)) (.ofReal r) ν ≤
      C * (2 * (ENNReal.ofReal r / ENNReal.ofReal t) ^ (1 / t)) *
        eLpNorm (fun ω ↦ (∑' j, ‖v j ω‖ₑ ^ t) ^ (1 / t)) (.ofReal r) ν := by
  have hvi (j : ℕ) : Integrable (v j) ν := ⟨hv j, .of_finite⟩
  refine (h.eLpNorm_le (martingale_condExp_add_sum_condExp_sub v) n).trans ?_
  rw [mul_assoc]
  gcongr
  refine le_trans (eLpNorm_mono_eNorm ?_ fun ω ↦ ?_)
    (eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp hv
      (fun j ↦ (hvi j).isRelativeCondExp_condExp (hm := F.le j))
      (fun j ↦ (hvi (j + 1)).isRelativeCondExp_condExp (hm := F.le j))
      ht (ENNReal.ofReal_le_ofReal htr))
  · exact (aemeasurable_jumpNorm (fun k _ ↦
      (((martingale_condExp_add_sum_condExp_sub v).stronglyMeasurable k).mono
        (F.le k)).aestronglyMeasurable) t).aestronglyMeasurable
  · simp only [eNorm_eq_self, jumpNorm_def, range_zero, sum_empty, add_zero, sum_range_succ,
      ← add_assoc, add_sub_cancel_left]
    gcongr
    exact sum_le_tsum _

/-- Let `v` be a sequence of functions with `‖v₀‖ ≤ ‖G₀‖ ^ (t' - 1)`,
`‖v_{j + 1}‖ ≤ ‖G_{j + 1} - G_j‖ ^ (t' - 1)` for `j < n` and `v_{j + 1} = 0` for `j ≥ n`. Then the
`Lᵗ(ℓᵗ)` norm of `v` is at most the `(t' - 1)`-th power of the `L^{t'}` norm of the jump norm of
`G` with exponent `t'`. -/
private theorem eLpNorm_tsum_rpow_le {S E : Type*} [MeasurableSpace S]
    {ν : Measure S} [NormedAddCommGroup E] {G : ℕ → S → E}
    (hG : ∀ k, AEStronglyMeasurable (G k) ν) {t t' : ℝ} (ht : t.HolderConjugate t') {n : ℕ}
    {Y : Type*} [NormedAddCommGroup Y] {v : ℕ → S → Y} (hv : ∀ j, AEStronglyMeasurable (v j) ν)
    (h₀ : ∀ ω, ‖v 0 ω‖ₑ ≤ ‖G 0 ω‖ₑ ^ (t' - 1))
    (hs : ∀ j < n, ∀ ω, ‖v (j + 1) ω‖ₑ ≤ ‖G (j + 1) ω - G j ω‖ₑ ^ (t' - 1))
    (hz : ∀ j, n ≤ j → ∀ ω, v (j + 1) ω = 0) :
    eLpNorm (fun ω ↦ (∑' j, ‖v j ω‖ₑ ^ t) ^ (1 / t)) (.ofReal t) ν ≤
      eLpNorm (jumpNorm G n t') (.ofReal t') ν ^ (t' - 1) := by
  have ht₀ : 0 < t := ht.pos
  have ht'₁ : 1 < t' := ht.symm.lt
  have hle {x y : ℝ≥0∞} (hxy : x ≤ y ^ (t' - 1)) : x ^ t ≤ y ^ t' := by
    calc x ^ t ≤ (y ^ (t' - 1)) ^ t := ENNReal.rpow_le_rpow hxy ht₀.le
      _ = y ^ t' := by rw [← ENNReal.rpow_mul, ht.symm.sub_one_mul_conj]
  have hpt (ω : S) : (∑' j, ‖v j ω‖ₑ ^ t) ^ (1 / t) ≤ jumpNorm G n t' ω ^ (t' - 1) := by
    have hsum : ∑' j, ‖v j ω‖ₑ ^ t ≤ jumpNorm G n t' ω ^ t' := by
      rw [jumpNorm_rpow _ _ (by linarith), tsum_eq_zero_add' CompleteLattice.summable,
        tsum_eq_sum (s := range n) fun j hj ↦ by
          simp [hz j (not_lt.1 (mem_range.not.1 hj)), ENNReal.zero_rpow_of_pos ht₀]]
      exact add_le_add (hle (h₀ ω)) (sum_le_sum fun j hj ↦ hle (hs j (mem_range.1 hj) ω))
    calc (∑' j, ‖v j ω‖ₑ ^ t) ^ (1 / t) ≤ (jumpNorm G n t' ω ^ t') ^ (1 / t) :=
          ENNReal.rpow_le_rpow hsum (by positivity)
      _ = jumpNorm G n t' ω ^ (t' - 1) := by
          rw [← ENNReal.rpow_mul, mul_one_div, ht.symm.div_conj_eq_sub_one]
  have hJ : AEStronglyMeasurable (jumpNorm G n t') ν :=
    (aemeasurable_jumpNorm (fun k _ ↦ hG k) t').aestronglyMeasurable
  have hrpow := eLpNorm_eNorm_rpow (jumpNorm G n t') hJ (by linarith : 0 < t' - 1)
    (p := .ofReal t) (μ := ν)
  simp only [eNorm_eq_self] at hrpow
  rw [← ENNReal.ofReal_mul ht₀.le, show t * (t' - 1) = t' by linarith [ht.mul_eq_add]] at hrpow
  rw [← hrpow]
  exact eLpNorm_mono_eNorm ((AEMeasurable.tsum fun j ↦
    AEMeasurable.pow_const (hv j).eNorm t).pow_const _).aestronglyMeasurable
    fun ω ↦ by simpa using hpt ω

section Duality

variable [CompleteSpace X]

/-- Pairing an `X⋆`-valued martingale at time `n` with a conditional expectation at an earlier
time `k` is pairing it at time `k` with the function itself. -/
private theorem integral_apply_condExp_of_finite {S : Type*} [Finite S] {a : MeasurableSpace S}
    {ν : Measure S} [IsFiniteMeasure ν] {F : Filtration ℕ a} {G : ℕ → S → StrongDual ℝ X}
    (hG : Martingale G F ν) {w : S → X} (hw : AEStronglyMeasurable w ν) {k n : ℕ} (hkn : k ≤ n) :
    ∫ ω, G n ω (ν[w | F k] ω) ∂ν = ∫ ω, G k ω (w ω) ∂ν := by
  have hGm (i : ℕ) : AEStronglyMeasurable (G i) ν :=
    ((hG.stronglyMeasurable i).mono (F.le i)).aestronglyMeasurable
  have hE : AEStronglyMeasurable (ν[w | F k]) ν :=
    (stronglyMeasurable_condExp.mono (F.le k)).aestronglyMeasurable
  -- Replace `G n` by `G k = E_k (G n)`, then `E_k w` by `w`.
  have h₁ := MeasureTheory.integral_bilin_sub_condExp
    (ContinuousLinearMap.id ℝ (StrongDual ℝ X)).flip (F.le k)
    stronglyMeasurable_condExp.aestronglyMeasurable (hG.integrable n) (g := G n) (f := ν[w | F k])
  have h₂ := MeasureTheory.integral_bilin_sub_condExp (ContinuousLinearMap.id ℝ (StrongDual ℝ X))
    (F.le k) (hG.stronglyMeasurable k).aestronglyMeasurable ⟨hw, .of_finite⟩
  have h₁' : ∫ ω, (G n ω (ν[w | F k] ω) - G k ω (ν[w | F k] ω)) ∂ν = 0 := by
    rw [← h₁]
    refine integral_congr_ae ?_
    filter_upwards [hG.condExp_ae_eq hkn] with ω hω
    simp [hω]
  simp only [ContinuousLinearMap.id_apply, map_sub] at h₂
  rw [integral_sub (integrable_apply_of_finite (hGm n) hE)
    (integrable_apply_of_finite (hGm k) hE), sub_eq_zero] at h₁'
  rw [integral_sub (integrable_apply_of_finite (hGm k) hw)
    (integrable_apply_of_finite (hGm k) hE), sub_eq_zero] at h₂
  rw [h₁', h₂]

/-- Pairing an `X⋆`-valued martingale at time `n` with the synthesis
`E₀ v₀ + ∑_{s < n} (E_{s + 1} - E_s) v_{s + 1}` pairs each difference of the martingale with the
corresponding `v`. -/
private theorem integral_apply_synthesis_of_finite {S : Type*} [Finite S] {a : MeasurableSpace S}
    {ν : Measure S} [IsFiniteMeasure ν] {F : Filtration ℕ a} {G : ℕ → S → StrongDual ℝ X}
    (hG : Martingale G F ν) {v : ℕ → S → X} (hv : ∀ j, AEStronglyMeasurable (v j) ν) (n : ℕ) :
    ∫ ω, G n ω (ν[v 0 | F 0] ω +
        ∑ s ∈ range n, (ν[v (s + 1) | F (s + 1)] ω - ν[v (s + 1) | F s] ω)) ∂ν =
      ∫ ω, G 0 ω (v 0 ω) ∂ν + ∑ s ∈ range n, ∫ ω, (G (s + 1) ω - G s ω) (v (s + 1) ω) ∂ν := by
  have hGm (i : ℕ) : AEStronglyMeasurable (G i) ν :=
    ((hG.stronglyMeasurable i).mono (F.le i)).aestronglyMeasurable
  have hE (j k : ℕ) : AEStronglyMeasurable (ν[v j | F k]) ν :=
    (stronglyMeasurable_condExp.mono (F.le k)).aestronglyMeasurable
  have hI (i j k : ℕ) := integrable_apply_of_finite (hGm i) (hE j k)
  simp only [map_add, map_sum, map_sub]
  have hD (s : ℕ) : Integrable (fun ω ↦
      G n ω (ν[v (s + 1) | F (s + 1)] ω) - G n ω (ν[v (s + 1) | F s] ω)) ν :=
    (hI n (s + 1) (s + 1)).sub (hI n (s + 1) s)
  rw [integral_add (hI n 0 0) (integrable_finsetSum _ fun s _ ↦ hD s),
    integral_finsetSum _ fun s _ ↦ hD s, integral_apply_condExp_of_finite hG (hv 0) n.zero_le]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  have hsn : s + 1 ≤ n := mem_range.1 hs
  rw [integral_sub (hI _ _ _) (hI _ _ _), integral_apply_condExp_of_finite hG (hv _) hsn,
    integral_apply_condExp_of_finite hG (hv _) (by omega), ← integral_sub
      (integrable_apply_of_finite (hGm _) (hv _)) (integrable_apply_of_finite (hGm _) (hv _))]
  simp [sub_apply]

/-- On a finite space, the `p`-th power of the `Lᵖ` norm of the jump norm with exponent `p` is
the sum of the `p`-th moments of the initial value and of the differences. -/
private theorem eLpNorm_jumpNorm_rpow_of_finite {S E : Type*} [Finite S] [MeasurableSpace S]
    {ν : Measure S} [IsFiniteMeasure ν] [NormedAddCommGroup E] {G : ℕ → S → E}
    (hG : ∀ k, AEStronglyMeasurable (G k) ν) {p : ℝ} (hp : 0 < p) (n : ℕ) :
    eLpNorm (jumpNorm G n p) (.ofReal p) ν ^ p = ENNReal.ofReal (∫ ω, ‖G 0 ω‖ ^ p ∂ν +
      ∑ s ∈ range n, ∫ ω, ‖G (s + 1) ω - G s ω‖ ^ p ∂ν) := by
  have hint {g : S → E} (hg : AEStronglyMeasurable g ν) :
      ENNReal.ofReal (∫ ω, ‖g ω‖ ^ p ∂ν) = ∫⁻ ω, ‖g ω‖ₑ ^ p ∂ν := by
    rw [ofReal_integral_eq_lintegral_ofReal ⟨by fun_prop, .of_finite⟩
      (.of_forall fun ω ↦ by positivity)]
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
  have hm {g : S → E} (hg : AEStronglyMeasurable g ν) : AEMeasurable (fun ω ↦ ‖g ω‖ₑ ^ p) ν :=
    by fun_prop
  rw [ENNReal.ofReal_add (integral_nonneg fun ω ↦ by positivity)
      (sum_nonneg fun s _ ↦ integral_nonneg fun ω ↦ by positivity),
    ENNReal.ofReal_sum_of_nonneg fun s _ ↦ integral_nonneg fun ω ↦ by positivity, hint (hG 0),
    sum_congr rfl fun s _ ↦ hint (g := fun ω ↦ G (s + 1) ω - G s ω) ((hG _).sub (hG _))]
  rw [← lintegral_finsetSum' _ fun s _ ↦
      hm (g := fun ω ↦ G (s + 1) ω - G s ω) ((hG _).sub (hG _)),
    ← lintegral_add_left' (hm (hG 0))]
  have hJ := eLpNorm_rpow_eq_lintegral (p := .ofReal p) (by simpa using hp) ENNReal.ofReal_ne_top
    (aemeasurable_jumpNorm (N := n) (fun k _ ↦ hG k) p) (μ := ν)
  rw [ENNReal.toReal_ofReal hp.le] at hJ
  rw [hJ]
  simp_rw [jumpNorm_rpow G n hp.ne']

omit [CompleteSpace X] in
/-- On a finite space, for `c < 1` and `p > 1`, the differences of a sequence `G` of strongly
measurable `X⋆`-valued functions up to time `n` are almost normed by a sequence `v` of `X`-valued
functions with `‖vⱼ‖ ≤ ‖dGⱼ‖ ^ (p - 1)`, which vanishes after time `n`. -/
private theorem exists_test_sequence {S : Type*} [Finite S] [MeasurableSpace S]
    {ν : Measure S} {G : ℕ → S → StrongDual ℝ X} (hG : ∀ k, StronglyMeasurable (G k)) (n : ℕ)
    {c : ℝ} (hc : c < 1) {p : ℝ} (hp : 1 < p) :
    ∃ v : ℕ → S → X, (∀ j, AEStronglyMeasurable (v j) ν) ∧
      (∀ ω, ‖v 0 ω‖ₑ ≤ ‖G 0 ω‖ₑ ^ (p - 1) ∧ c * ‖G 0 ω‖ ^ p ≤ G 0 ω (v 0 ω)) ∧
      (∀ j < n, ∀ ω, ‖v (j + 1) ω‖ₑ ≤ ‖G (j + 1) ω - G j ω‖ₑ ^ (p - 1) ∧
        c * ‖G (j + 1) ω - G j ω‖ ^ p ≤ (G (j + 1) ω - G j ω) (v (j + 1) ω)) ∧
      ∀ j, n ≤ j → ∀ ω, v (j + 1) ω = 0 := by
  obtain ⟨w, hw⟩ := exists_almost_norming (X := X) hc hp
  -- A function of a strongly measurable function with finitely many values is strongly
  -- measurable: it is measurable for the σ-algebra of the preimages of the values.
  have hcomp {g : S → StrongDual ℝ X} (hg : StronglyMeasurable g) :
      AEStronglyMeasurable (fun ω ↦ w (g ω)) ν :=
    (((stronglyMeasurable_comap_top_of_countable_range (Set.finite_range (w ∘ g)).countable).mono
      (by rintro _ ⟨U, -, rfl⟩; exact ⟨w ⁻¹' U, trivial, rfl⟩)).mono
      (hg.comap_top_le_of_countable_range (Set.finite_range g).countable)).aestronglyMeasurable
  let v : ℕ → S → X := fun
    | 0 => fun ω ↦ w (G 0 ω)
    | j + 1 => fun ω ↦ if j < n then w (G (j + 1) ω - G j ω) else 0
  refine ⟨v, fun j ↦ ?_, fun ω ↦ hw _, fun j hj ω ↦ by simp only [v, hj, ↓reduceIte]; exact hw _,
    fun j hj ω ↦ by simp [v, not_lt.2 hj]⟩
  rcases j with _ | j
  · exact hcomp (hG 0)
  · by_cases hj : j < n
    · simpa [v, hj] using hcomp ((hG (j + 1)).sub (hG j))
    · simpa [v, hj] using aestronglyMeasurable_const

/-- If `X` has martingale type `t` with outer exponent `t` and constant `C`, the pairing of an
`X⋆`-valued function `G n` with the synthesis `E₀ v₀ + ∑_{s < n} (E_{s + 1} - E_s) v_{s + 1}` on a
finite probability space is at most `2 C ‖G n‖_{t'} ‖(∑ⱼ ‖vⱼ‖ ^ t) ^ (1 / t)‖_t`. -/
private theorem ofReal_integral_apply_synthesis_le {t t' : ℝ} {C : ℝ≥0}
    (h : MartingaleTypeBound X t t C) (ht : t.HolderConjugate t') {S : Type} [Finite S]
    [a : MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν] {F : Filtration ℕ a}
    {g : S → StrongDual ℝ X} (hg : AEStronglyMeasurable g ν) {v : ℕ → S → X}
    (hv : ∀ j, AEStronglyMeasurable (v j) ν) (n : ℕ) :
    ENNReal.ofReal (∫ ω, g ω (ν[v 0 | F 0] ω +
        ∑ s ∈ range n, (ν[v (s + 1) | F (s + 1)] ω - ν[v (s + 1) | F s] ω)) ∂ν) ≤
      eLpNorm g (.ofReal t') ν *
        (C * 2 * eLpNorm (fun ω ↦ (∑' j, ‖v j ω‖ₑ ^ t) ^ (1 / t)) (.ofReal t) ν) := by
  have := ht.symm.ennrealOfReal
  set H : S → X := fun ω ↦ ν[v 0 | F 0] ω +
    ∑ s ∈ range n, (ν[v (s + 1) | F (s + 1)] ω - ν[v (s + 1) | F s] ω)
  have hH : AEStronglyMeasurable H ν :=
    (((martingale_condExp_add_sum_condExp_sub v).stronglyMeasurable n).mono
      (F.le n)).aestronglyMeasurable
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm (integrable_apply_of_finite hg hH).aestronglyMeasurable]
  refine (eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun (φ : StrongDual ℝ X) (x : X) ↦ φ x) 1
    (f := g) (g := H) (p := .ofReal t') (q := .ofReal t)
    (fun hφ hx ↦ (ContinuousLinearMap.id ℝ (StrongDual ℝ X)).aestronglyMeasurable_comp₂ hφ hx)
    hg hH (.of_forall fun ω ↦ by simpa using (g ω).le_opENorm _)).trans ?_
  rw [one_mul]
  gcongr
  refine (h.eLpNorm_condExp_add_sum_condExp_sub_le ht.lt.le le_rfl hv n).trans_eq ?_
  rw [ENNReal.div_self (by simpa using ht.pos) ENNReal.ofReal_ne_top, ENNReal.one_rpow, mul_one]

/-- **Cotype of the dual gives type.** If the dual `X⋆` has martingale cotype `t'` with outer
exponent `r'` and constant `C`, then `X` has martingale type `t` with outer exponent `r` and the
same constant, where `(t, t')` and `(r, r')` are Hölder conjugate pairs. -/
theorem martingaleTypeBound_of_martingaleCotypeBound_strongDual {t t' r r' : ℝ} {C : ℝ≥0}
    (ht : t.HolderConjugate t') (hr : r.HolderConjugate r')
    (h : MartingaleCotypeBound (StrongDual ℝ X) t' r' C) : MartingaleTypeBound X t r C := by
  rw [martingaleTypeBound_iff]
  intro S _ a ν _ F f hf n
  have : (ENNReal.ofReal r).HolderConjugate (ENNReal.ofReal r') := hr.ennrealOfReal
  have hfm (k : ℕ) : AEStronglyMeasurable (f k) ν :=
    ((hf.stronglyMeasurable k).mono (F.le k)).aestronglyMeasurable
  have hY : ∀ x : X, ∀ ρ < ‖x‖, ∃ y ∈ (⊤ : Submodule ℝ (StrongDual ℝ X)), ‖y‖ ≤ 1 ∧ ρ < ‖y x‖ := by
    intro x ρ hρ
    obtain ⟨y, hy, hyx⟩ := exists_dual_vector'' ℝ x
    exact ⟨y, Submodule.mem_top, hy, by simpa [hyx] using hρ⟩
  refine (memLp_iff.2 (eLpNorm_lt_top_of_finite (hfm n)))
    |>.eLpNorm_le_of_forall_enorm_integral_apply_le_of_ne_top (q' := .ofReal r') hY
      ENNReal.ofReal_ne_top fun g _ hg ↦ ?_
  -- Test against the martingale generated by `g`.
  let G : ℕ → S → StrongDual ℝ X := fun k ↦ ν[⇑g | F k]
  have hG : Martingale G F ν := martingale_condExp _ F ν
  have hGm (k : ℕ) : AEStronglyMeasurable (G k) ν :=
    (stronglyMeasurable_condExp.mono (F.le k)).aestronglyMeasurable
  have hgn : ∫ ω, g ω (f n ω) ∂ν = ∫ ω, G n ω (f n ω) ∂ν := by
    have h₀ := MeasureTheory.integral_bilin_sub_condExp
      (ContinuousLinearMap.id ℝ (StrongDual ℝ X)).flip (F.le n)
      (hf.stronglyMeasurable n).aestronglyMeasurable hg
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, sub_apply] at h₀
    rwa [integral_sub (integrable_apply_of_finite g.aestronglyMeasurable (hfm n))
      (integrable_apply_of_finite (hGm n) (hfm n)), sub_eq_zero] at h₀
  rw [hgn]
  calc ‖∫ ω, G n ω (f n ω) ∂ν‖ₑ
      ≤ eLpNorm (jumpNorm G n t') (.ofReal r') ν * eLpNorm (jumpNorm f n t) (.ofReal r) ν :=
        hG.eNorm_integral_apply_le hf
          (fun i _ j _ ↦ integrable_apply_of_finite (hGm i) (hfm j)) ht hr
    _ ≤ C * eLpNorm (G n) (.ofReal r') ν * eLpNorm (jumpNorm f n t) (.ofReal r) ν := by
        gcongr
        exact h.eLpNorm_jumpNorm_le hG n
    _ ≤ C * eLpNorm g (.ofReal r') ν * eLpNorm (jumpNorm f n t) (.ofReal r) ν := by
        gcongr
        exact eLpNorm_condExp_le_eLpNorm _ (ENNReal.one_le_ofReal.2 hr.symm.lt.le)
    _ = C * eLpNorm (jumpNorm f n t) (.ofReal r) ν * eLpNorm g (.ofReal r') ν := by ring

/-- **Type gives cotype of the dual.** If `X` has martingale type `t` with outer exponent `t` and
constant `C`, then the dual `X⋆` has martingale cotype `t'` with outer exponent `t'` and constant
`2 C`, where `(t, t')` is a Hölder conjugate pair. -/
theorem MartingaleTypeBound.martingaleCotypeBound_strongDual {t t' : ℝ} {C : ℝ≥0}
    (h : MartingaleTypeBound X t t C) (ht : t.HolderConjugate t') :
    MartingaleCotypeBound (StrongDual ℝ X) t' t' (2 * C) := by
  rw [martingaleCotypeBound_iff]
  intro S _ a ν _ F G hG n
  have hGm (k : ℕ) : StronglyMeasurable (G k) := (hG.stronglyMeasurable k).mono (F.le k)
  have ht'₁ : 1 < t' := ht.symm.lt
  set B := eLpNorm (jumpNorm G n t') (.ofReal t') ν with hBdef
  have hBp := eLpNorm_jumpNorm_rpow_of_finite (ν := ν) (fun k ↦ (hGm k).aestronglyMeasurable)
    (zero_lt_one.trans ht'₁) n
  rw [← hBdef] at hBp
  have hB : B ≠ ∞ := fun hB ↦ by
    rw [hB, ENNReal.top_rpow_of_pos (by linarith)] at hBp
    exact ENNReal.ofReal_ne_top hBp.symm
  refine ENNReal.le_of_forall_lt_one_mul_le fun c hc ↦ ?_
  rcases eq_or_ne B 0 with hB₀ | hB₀
  · simp [hB₀]
  obtain ⟨v, hv, h₀, hs, hz⟩ := exists_test_sequence (ν := ν) hGm n
    (by simpa using (ENNReal.toReal_lt_toReal hc.ne_top ENNReal.one_ne_top).2 hc) ht'₁
  set I := ∫ ω, G n ω (ν[v 0 | F 0] ω +
    ∑ s ∈ range n, (ν[v (s + 1) | F (s + 1)] ω - ν[v (s + 1) | F s] ω)) ∂ν with hI
  -- Pairing `G n` with the synthesis of the test sequence recovers `c B ^ t'`.
  have hlow : c * B ^ t' ≤ ENNReal.ofReal I := by
    rw [hBp, hI, ← ENNReal.ofReal_toReal hc.ne_top, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_apply_synthesis_of_finite hG hv n, mul_add, mul_sum, ← integral_const_mul]
    refine add_le_add (integral_mono ⟨by fun_prop, .of_finite⟩
      (integrable_apply_of_finite (hGm 0).aestronglyMeasurable (hv 0)) fun ω ↦ (h₀ ω).2)
      (sum_le_sum fun s hs' ↦ ?_)
    rw [← integral_const_mul]
    exact integral_mono ⟨by fun_prop, .of_finite⟩ (integrable_apply_of_finite
      ((hGm _).sub (hGm _)).aestronglyMeasurable (hv (s + 1)))
      fun ω ↦ (hs s (mem_range.1 hs') ω).2
  -- The type bound controls the pairing by `2 C ‖G n‖_{t'} B ^ (t' - 1)`.
  have hup : ENNReal.ofReal I ≤ eLpNorm (G n) (.ofReal t') ν * (C * 2 * B ^ (t' - 1)) :=
    (ofReal_integral_apply_synthesis_le h ht (hGm n).aestronglyMeasurable hv n).trans (by
      gcongr
      exact eLpNorm_tsum_rpow_le (fun k ↦ (hGm k).aestronglyMeasurable) ht hv
        (fun ω ↦ (h₀ ω).1) (fun j hj ω ↦ (hs j hj ω).1) hz)
  have key := hlow.trans hup
  -- Cancel `B ^ (t' - 1)`.
  have hpow : B ^ t' = B * B ^ (t' - 1) := by
    conv_lhs => rw [show t' = 1 + (t' - 1) by ring]
    rw [ENNReal.rpow_add _ _ hB₀ hB, ENNReal.rpow_one]
  rw [hpow, ← mul_assoc, show eLpNorm (G n) (.ofReal t') ν * (C * 2 * B ^ (t' - 1)) =
    (2 * C * eLpNorm (G n) (.ofReal t') ν) * B ^ (t' - 1) by ring,
    ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.2 hB₀) hB).ne'
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) hB)] at key
  simpa using key

/-- **Duality of martingale type and cotype.** For a Hölder conjugate pair `(t, t')`, a Banach
space `X` has martingale type `t` (with outer exponent `t`) if and only if its dual `X⋆` has
martingale cotype `t'` (with outer exponent `t'`). The best constants `τ` and `c` satisfy
`τ ≤ c ≤ 2 τ` (`TauCeti.martingaleTypeBound_of_martingaleCotypeBound_strongDual`,
`TauCeti.MartingaleTypeBound.martingaleCotypeBound_strongDual`). -/
theorem exists_martingaleTypeBound_iff_exists_martingaleCotypeBound_strongDual {t t' : ℝ}
    (ht : t.HolderConjugate t') :
    (∃ C, MartingaleTypeBound X t t C) ↔ ∃ C, MartingaleCotypeBound (StrongDual ℝ X) t' t' C :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨2 * C, hC.martingaleCotypeBound_strongDual ht⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, martingaleTypeBound_of_martingaleCotypeBound_strongDual ht ht hC⟩⟩

end Duality

end TauCeti
