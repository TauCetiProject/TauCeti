/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.Sobolev.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.ConvolutionDeriv
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.SchurBound
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# The `L²` bound for convolutions at the Gram section

Let `G = U(J)` be the unitary group of the split form `J` of `diag(1_κ, -1)`, let `n = ϱ + 1`, let
`r` be the size of the matrices of `G`, and let `γ_Z = TauCeti.besselGramSection k Z` be the Gram
section. Let `F` have a Schur bound `(P, D)` (`TauCeti.HasSchurBound`) for Haar measure on `G` and
the measure of `U \ G`, and let `φ` be integrable on `G` and vanish where `‖y‖ > P ^ 20`. If
`P ≥ 8 r` and every `Y` within `P⁻⁶` of `Z` is bounded in the open cell by `P` with
`c ≤ gramDisc 1 Y`, then the integral of `‖∫ φ(y) F(γ_Z (u ι(h))⁻¹ y) dy‖²` over the
`(u, h) ∈ U⁰ × U(κ)` with `‖u‖ ≤ P ^ 20`, for Haar measure times
`besselOpenCellConstant * c ^ (|κ| - 1)`, is at most `P ^ (2000 n²) D ∫ |φ|²`.

The derivatives of `F` in the Schur bound give, by differentiating under the integral
(`Matrix.unitaryGroupOf.hasDerivAt_integral_convolutionWeight_smul`), a family of convolutions
indexed by words in `r⁴` letters whose derivatives cost `P ^ 40` each; Schur's inequality bounds
their `L²` norms on `U \ G`, and Sobolev's inequality at the Gram section
(`TauCeti.setLIntegral_enorm_sq_besselGramSection_le`) bounds the value at `γ_Z`.

## Main results

* `TauCeti.setLIntegral_enorm_integral_smul_sq_besselGramSection_le`: the bound.

## References

* Adapted from `New.RealPlace.lintegral_gramSection_integral_le` in
  `src/New/Spanning/Bessel/SobolevBound.lean` of the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC). There `φ` is also assumed measurable and `c > 0`.
-/

public section

open Matrix Matrix.unitaryGroupOf MeasureTheory Set TauCeti.Matrix Filter
open scoped ENNReal Matrix.Norms.L2Operator Topology

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "T₁" => middleGram (κ := κ) (1 : ℂ)
local notation "J" => splitGram ϱ (middleGram (κ := κ) (1 : ℂ))
local notation "M" => Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ
local notation "ℚ₀" => besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)) × unitaryGroup κ ℂ
local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

local notation "Wd" =>
  List ((BesselIndex ϱ κ × BesselIndex ϱ κ) × BesselIndex ϱ κ × BesselIndex ϱ κ)

/-- Along a curve with `γ' = γ X` and `‖X‖ ≤ C`, the derivative of the convolution of `V` for the
word `i` is bounded by `R² C` times the convolutions for the words `l :: i`. -/
private theorem exists_hasDerivAt_integral_smul_le [MeasurableSpace (unitaryGroupOf J)]
    [BorelSpace (unitaryGroupOf J)] {μG : Measure (unitaryGroupOf J)}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
    {V : List (BesselIndex ϱ κ × BesselIndex ϱ κ) → C(unitaryGroupOf J, E)}
    (hV : ∀ w, IsBesselFunction ϱ 1 π (V w))
    (hVd : ∀ w (γ : ℝ → unitaryGroupOf J) (X : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
      (t : ℝ), HasDerivAt (fun s ↦ mat(γ s)) (mat(γ t) * X) t →
        HasDerivAt (V w ∘ γ) (∑ a, ∑ c, X a c • V ((a, c) :: w) (γ t)) t)
    {R : ℝ} (hR : 0 < R) {φ : unitaryGroupOf J → ℂ}
    (hψ : ∀ i : Wd, Integrable (convolutionWeight R φ i) μG) (i : Wd)
    (γ : ℝ → unitaryGroupOf J) (X : ℝ → Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (C t : ℝ)
    (hγ : ∀ᶠ s in 𝓝 t, HasDerivAt (fun s ↦ mat(γ s)) (mat(γ s) * X s) s ∧ ‖X s‖ ≤ C) :
    ∃ f', HasDerivAt ((fun g ↦ ∫ y, convolutionWeight R φ i y • V (i.map Prod.fst) (g * y) ∂μG) ∘
        γ) f' t ∧ ‖f'‖ ≤ ∑ l, R ^ 2 * C *
          ‖∫ y, convolutionWeight R φ (l :: i) y • V ((l :: i).map Prod.fst) (γ t * y) ∂μG‖ := by
  have h := hasDerivAt_integral_convolutionWeight_smul (μ := μG) (R := R) hR.ne'
    (φ := φ) (V := V (i.map Prod.fst)) (V' := fun a b ↦ V ((a, b) :: i.map Prod.fst))
    (hVd _) (hψ i) (fun l ↦ hψ (l :: i))
    (fun g ↦ ((V _).continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (fun a b g ↦
      ((V _).continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    (hV _).exists_norm_le (fun a b ↦ (hV _).exists_norm_le) hγ
  refine ⟨_, h, (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)⟩
  have hX : ‖X t l.2.2 l.2.1‖ ≤ C :=
    (norm_apply_le_l2_opNorm _ _ _).trans hγ.self_of_nhds.2
  rw [norm_smul, norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hR.le]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by positivity))
    (norm_nonneg _)

/-- Schur's inequality for the convolutions of the words of length at most `2 n²`. -/
private theorem lintegral_enorm_sq_integral_smul_le [MeasurableSpace (unitaryGroupOf J)]
    {μG μq : Measure (unitaryGroupOf J)}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : List (BesselIndex ϱ κ × BesselIndex ϱ κ) → C(unitaryGroupOf J, E)} {P : ℝ} {D : ℝ≥0∞}
    (hP : 1 ≤ P) (hV : ∀ w : List (BesselIndex ϱ κ × BesselIndex ϱ κ),
      w.length ≤ 2 * (ϱ + 1) ^ 2 → SchurLe μG μq (V w) (ENNReal.ofReal (P ^ (2 * w.length)) * D))
    {R : ℝ} {φ : unitaryGroupOf J → ℂ} (hψ : ∀ i : Wd, Integrable (convolutionWeight R φ i) μG)
    (hψ_le : ∀ (i : Wd) y, ‖convolutionWeight R φ i y‖ ≤ ‖φ y‖) (i : Wd)
    (hi : i.length ≤ 2 * (ϱ + 1) ^ 2) :
    ∫⁻ g, ‖∫ y, convolutionWeight R φ i y • V (i.map Prod.fst) (g * y) ∂μG‖ₑ ^ 2 ∂μq ≤
      ENNReal.ofReal (P ^ (2 * (2 * (ϱ + 1) ^ 2))) * D * ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂μG := by
  have hi' : (i.map Prod.fst).length ≤ 2 * (ϱ + 1) ^ 2 := by rwa [List.length_map]
  refine (schurLe_def.1 (hV _ hi') _ (hψ i)).trans ?_
  rw [List.length_map]
  gcongr ENNReal.ofReal ?_ * D * ?_
  · exact pow_le_pow_right₀ hP (by omega)
  · refine lintegral_mono fun y ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]
    gcongr
    exact hψ_le i y

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]

/-- **The `L²` bound for convolutions at the Gram section.** Let `P ≥ 8 r`, where `r` is the size
of the matrices of `G = U(J)`, let `F` have the Schur bound `(P, D)` for the Haar measure `μG` of
`G`, normalised by the Cayley measure, and the measure `μG.cosetMeasure` of `U \ G`, let `c ≥ 0`,
and let every `Y` within `P⁻⁶` of `Z` be bounded in the open cell by `P` with `c ≤ gramDisc 1 Y`.
For `φ` integrable on `G` and vanishing where `‖y‖ > P ^ 20`, the integral of
`‖∫ φ(y) F(γ_Z (u ι(h))⁻¹ y) dμG(y)‖²` over the `(u, h) ∈ U⁰ × U(κ)` with `‖u‖ ≤ P ^ 20`, for the
measure `besselU0Volume × μ` times `besselOpenCellConstant * c ^ (|κ| - 1)`, is at most
`P ^ (2000 n²) D ∫ |φ|²`, `n = ϱ + 1`. -/
theorem setLIntegral_enorm_integral_smul_sq_besselGramSection_le {N : ℕ}
    (e : BesselIndex ϱ κ ≃ Fin N) (k : κ)
    (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {μG : Measure (unitaryGroupOf J)}
    [μG.IsHaarMeasure]
    (hμG : μG = (ENNReal.ofReal (unitaryGroupVolume N))⁻¹ • cayleyMeasure J
      ((skewHermitianLebesgue N).map (reindexSkewAdjoint ℝ e.symm)))
    [MeasurableSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]
    [BorelSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {π : unitaryGroup κ ℂ →* (E ≃ₗᵢ[ℂ] E)}
    {F : unitaryGroupOf J → E} {P c : ℝ} {D : ℝ≥0∞}
    (hP : 8 * Fintype.card (BesselIndex ϱ κ) ≤ P)
    (hF : HasSchurBound ϱ 1 μG (μG.cosetMeasure (besselUVolume ϱ κ 1) (besselU ϱ T₁).subtype) π
      F P D)
    (hc : 0 ≤ c) {Z : M} (hdisc : ∀ Y ∈ Metric.ball Z (P ^ 6)⁻¹, c ≤ gramDisc 1 Y)
    (hcell : ∀ Y ∈ Metric.ball Z (P ^ 6)⁻¹, Y.IsBoundedInCell P)
    {φ : unitaryGroupOf J → ℂ} (hφ : Integrable φ μG)
    (hφ_supp : ∀ y, φ y ≠ 0 → ‖mat(y)‖ ≤ P ^ 20) :
    ∫⁻ q : ℚ₀ in {q | ‖mat(q.1.val)‖ ≤ P ^ 20},
        ‖∫ y, φ y • F (besselGramSection k Z * (q.1.val * splitInclusion ϱ 1 q.2)⁻¹ * y) ∂μG‖ₑ ^ 2
        ∂(ENNReal.ofReal (besselOpenCellConstant ϱ (Fintype.card κ) * c ^ (Fintype.card κ - 1)) •
          (besselU0Volume ϱ κ 1).prod μ) ≤
      ENNReal.ofReal (P ^ (2000 * (ϱ + 1) ^ 2)) * D * ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂μG := by
  classical
  borelize E
  obtain ⟨V, rfl, hV⟩ := hasSchurBound_def.1 hF
  have hr : ((ϱ : ℝ) + 1) ≤ Fintype.card (BesselIndex ϱ κ) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    push_cast
    linarith
  have hP1 : 1 ≤ P := by linarith
  have : 0 < P := by linarith
  have hrP : (Fintype.card (BesselIndex ϱ κ) : ℝ) ≤ P := by linarith
  let ψ := convolutionWeight (P ^ 20) φ
  have hψ_le (i : List ((BesselIndex ϱ κ × BesselIndex ϱ κ) × BesselIndex ϱ κ × BesselIndex ϱ κ))
      (y : unitaryGroupOf J) : ‖ψ i y‖ ≤ ‖φ y‖ :=
    norm_convolutionWeight_le splitGram_middleGram_one_mem_unitary hφ_supp i y
  have hψ (i : List ((BesselIndex ϱ κ × BesselIndex ϱ κ) × BesselIndex ϱ κ × BesselIndex ϱ κ)) :
      Integrable (ψ i) μG :=
    hφ.mono (aestronglyMeasurable_convolutionWeight _ hφ.aestronglyMeasurable i)
      (.of_forall (hψ_le i))
  let W (i : List ((BesselIndex ϱ κ × BesselIndex ϱ κ) × BesselIndex ϱ κ × BesselIndex ϱ κ))
      (g : unitaryGroupOf J) : E :=
    ∫ y, ψ i y • V (i.map Prod.fst) (g * y) ∂μG
  have hW (i : List ((BesselIndex ϱ κ × BesselIndex ϱ κ) × BesselIndex ϱ κ × BesselIndex ϱ κ)) :
      IsBesselFunction ϱ 1 π (W i) :=
    (hV _).1.integral_smul_apply_mul (hψ i)
  have hderiv := exists_hasDerivAt_integral_smul_le (μG := μG) (fun w ↦ (hV w).1)
    (fun w ↦ (hV w).2.1) (by positivity : (0 : ℝ) < P ^ 20) hψ
  have hL : (Fintype.card ((BesselIndex ϱ κ × BesselIndex ϱ κ) × BesselIndex ϱ κ ×
      BesselIndex ϱ κ) : ℝ) * (P ^ 20) ^ 2 ≤ P ^ 44 := by
    simp only [Fintype.card_prod, Nat.cast_mul]
    calc _ = (Fintype.card (BesselIndex ϱ κ) : ℝ) ^ 4 * P ^ 40 := by ring
      _ ≤ P ^ 4 * P ^ 40 := by gcongr
      _ = P ^ 44 := by ring
  have hK := lintegral_enorm_sq_integral_smul_le
    (μq := μG.cosetMeasure (besselUVolume ϱ κ 1) (besselU ϱ T₁).subtype) hP1
    (fun w hw ↦ (hV w).2.2 hw) hψ hψ_le
  have hP' : 8 * ((ϱ : ℝ) + 1) ≤ P := by linarith
  have hstep := setLIntegral_enorm_sq_besselGramSection_le e k μ hμG (hP := hP')
    hc hdisc hcell (V := W) hderiv (by positivity) hL
    (fun i ↦ (hW i).stronglyMeasurable.measurable)
    (fun i s hs y ↦ by
      rw [← ofReal_norm, ← ofReal_norm, (hW i).norm_apply_mul one_ne_zero (star_one ℂ) hs])
    hK
  have hW0 (g : unitaryGroupOf J) : W [] g = ∫ y, φ y • V [] (g * y) ∂μG := by
    simp only [W, ψ, List.map_nil, convolutionWeight_nil]
  simp only [hW0] at hstep
  refine hstep.trans ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_add]
  gcongr
  rw [show 450 * (ϱ + 1) ^ 2 + 2 * (2 * (ϱ + 1) ^ 2) = 454 * (ϱ + 1) ^ 2 by ring]
  exact Nat.mul_le_mul_right _ (by norm_num)

end TauCeti
