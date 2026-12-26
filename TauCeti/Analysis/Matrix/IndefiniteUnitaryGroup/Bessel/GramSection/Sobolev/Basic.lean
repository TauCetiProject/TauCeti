/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.Sobolev.MeanSquare
public import TauCeti.MeasureTheory.Measure.Lebesgue.Complex.Matrix
import TauCeti.Analysis.Sobolev.Trace.Ball
import TauCeti.Analysis.Normed.Module.Bases.NormBounds
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.Deriv
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.Isometry

/-!
# Sobolev's inequality at the Gram section

Let `G = U(J)` be the unitary group of the split form `J` of `diag(1_κ, -1)`, let `n = ϱ + 1`, and
let `γ_Y = TauCeti.besselGramSection k Y` be the Gram section over the open cell of complex `n × n`
matrices `Y`. Let `V i` be functions on `G`, indexed by the words `i` in a finite alphabet `L`, such
that along a curve with logarithmic derivative of norm at most `C` the derivative of `V i` has norm
at most `Λ C ∑ l, ‖V (l :: i)‖`. This file bounds the integral of `‖V [] (γ_Z (u ι(h))⁻¹)‖²` over
the pairs `(u, h) ∈ U⁰ × U(κ)` with `‖u‖ ≤ P ^ 20` by `P ^ (450 n²)` times a bound `K` for the
integrals of `‖V i‖²` over `U \ G`, for the words of length at most `2 n²`. The cell condition at
`Z` is that every `Y` within `P⁻⁶` of `Z` is bounded in the open cell by `P` and has
`c ≤ gramDisc 1 Y`.

The proof applies Sobolev's inequality on a ball
(`TauCeti.lintegral_eNorm_sq_le_ofReal_pow_mul_of_ball`) in the `2 n²` real coordinates of the
complex matrices (`(Matrix.stdBasis ℂ _ _).complexToReal`), on the ball of radius `P⁻⁶ / 2` at
`Z`, with cubes of side `P⁻⁸`. The derivatives in `Y` come from the logarithmic derivative of the
Gram section (`TauCeti.exists_hasDerivAt_besselGramSection_mul_and_norm_le`), and the integrals
over the ball are bounded by the mean square bound
`TauCeti.setLIntegral_lintegral_besselGramSection_le`.

## Main results

* `TauCeti.setLIntegral_enorm_sq_besselGramSection_le`: the bound.

## References

* Adapted from `New.RealPlace.lintegral_gramSection_le_of_hasDerivWords` in
  `src/New/Spanning/Bessel/SobolevBound.lean` of the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC). There Sobolev's inequality is applied on a cube, `P ≥ 8 r` for the size `r` of
  the matrices of `G`, and the bound is `P ^ (550 n²)`.
-/

public section

open Matrix Matrix.unitaryGroupOf MeasureTheory Set Fin TauCeti.Matrix Filter
open scoped ENNReal Real Nat Matrix.Norms.L2Operator Topology

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "T₁" => middleGram (κ := κ) (1 : ℂ)
local notation "J" => splitGram ϱ (middleGram (κ := κ) (1 : ℂ))
local notation "M" => Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ
local notation "ℚ₀" => besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)) × unitaryGroup κ ℂ
local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)

/-- The cost of Sobolev's inequality and of the mean square bound for one coordinate. -/
private theorem sobolev_cost_le {P A : ℝ} (hP : 8 ≤ P) (hA0 : 0 ≤ A) (hA : A ≤ P ^ 44) (m : ℕ) :
    (2 / (P ^ 8)⁻¹ * (1 + ((P ^ 8)⁻¹ * (A * P ^ 71)) ^ 2) * (2 * P ^ 2)) ^ (2 * m) ≤
      P ^ (450 * m) := by
  rw [show P ^ (450 * m) = (P ^ 225) ^ (2 * m) by rw [← pow_mul]; ring_nf]
  gcongr ?_ ^ _
  have : 0 < P := by linarith
  have h1 : (P ^ 8)⁻¹ * (A * P ^ 71) ≤ P ^ 107 := by
    calc _ ≤ (P ^ 8)⁻¹ * (P ^ 44 * P ^ 71) := by gcongr
      _ = P ^ 107 := by field_simp
  have h2 : (1 : ℝ) ≤ P ^ 214 := one_le_pow₀ (by linarith)
  calc _ ≤ 2 / (P ^ 8)⁻¹ * (1 + (P ^ 107) ^ 2) * (2 * P ^ 2) := by gcongr
    _ ≤ 2 / (P ^ 8)⁻¹ * (P ^ 214 + P ^ 214) * (2 * P ^ 2) := by rw [← pow_mul]; gcongr
    _ = 8 * P ^ 224 := by field_simp; ring
    _ ≤ P * P ^ 224 := by gcongr
    _ = P ^ 225 := by ring

/-- For `P ≥ 8 (n + 1)`, the cube of side `P⁻⁸` in `2 (n + 1)²` coordinates of norm at most `1`
lies in the ball of radius `P⁻⁶ / 2`. -/
private theorem sobolev_radius_lt {P : ℝ} {n : ℕ} (hP : 8 * (n + 1) ≤ P) :
    (P ^ 8)⁻¹ * (2 * ((n : ℝ) + 1) ^ 2) < (P ^ 6)⁻¹ / 2 := by
  have := n.cast_nonneg (α := ℝ)
  have hP0 : 0 < P := by linarith
  have h4 : 4 * ((n : ℝ) + 1) ^ 2 < P ^ 2 := by nlinarith
  calc (P ^ 8)⁻¹ * (2 * ((n : ℝ) + 1) ^ 2) = (P ^ 6)⁻¹ * (2 * ((n : ℝ) + 1) ^ 2 / P ^ 2) := by
        field_simp
    _ < (P ^ 6)⁻¹ * (1 / 2) := by
        refine mul_lt_mul_of_pos_left ?_ (by positivity)
        rw [div_lt_iff₀ (by positivity)]
        linarith
    _ = (P ^ 6)⁻¹ / 2 := by ring

/-- The derivative of `V i (γ_Y g)` in `Y`, along a line in a direction of norm at most `1`. -/
private theorem exists_hasDerivAt_comp_besselGramSection {E L : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype L] (k : κ) {P Λ : ℝ} (hP : 8 ≤ P) {Z : M}
    (hcell : ∀ Y ∈ Metric.ball Z (P ^ 6)⁻¹, Y.IsBoundedInCell P)
    {V : List L → unitaryGroupOf J → E}
    (hV : ∀ (i : List L) (γ : ℝ → unitaryGroupOf J)
      (X : ℝ → Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (C t : ℝ),
      (∀ᶠ s in 𝓝 t, HasDerivAt (fun s ↦ mat(γ s)) (mat(γ s) * X s) s ∧ ‖X s‖ ≤ C) →
      ∃ f', HasDerivAt (V i ∘ γ) f' t ∧ ‖f'‖ ≤ ∑ l, Λ * C * ‖V (l :: i) (γ t)‖)
    {g : unitaryGroupOf J} (hg : ‖mat(g)‖ ≤ P ^ 20) (i : List L) {Y : M}
    (hY : Y ∈ Metric.ball Z ((P ^ 6)⁻¹ / 2)) {B : M} (hB : ‖B‖ ≤ 1) :
    ∃ f', HasDerivAt (fun s : ℝ ↦ V i (besselGramSection k (Y + s • B) * g)) f' 0 ∧
      ‖f'‖ ≤ ∑ l, Λ * P ^ 71 * ‖V (l :: i) (besselGramSection k Y * g)‖ := by
  have : 0 < P := by linarith
  have hline (s : ℝ) : HasDerivAt (fun s : ℝ ↦ Y + s • B) B s := by
    simpa using ((hasDerivAt_id s).smul_const B).const_add Y
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, Y + s • B ∈ Metric.ball Z ((P ^ 6)⁻¹ / 2) :=
    (hline 0).continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (by simpa using hY))
  have hex (s : ℝ) : ∃ X : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ,
      Y + s • B ∈ Metric.ball Z ((P ^ 6)⁻¹ / 2) →
        HasDerivAt (fun s : ℝ ↦ mat(besselGramSection k (Y + s • B) * g))
          (mat(besselGramSection k (Y + s • B) * g) * X) s ∧ ‖X‖ ≤ P ^ 71 := by
    by_cases hs : Y + s • B ∈ Metric.ball Z ((P ^ 6)⁻¹ / 2)
    · have hW : ∀ W ∈ Metric.ball (Y + s • B) ((P ^ 6)⁻¹ / 2), W.IsBoundedInCell P := by
        intro W hW
        refine hcell W ?_
        rw [Metric.mem_ball] at hs hW ⊢
        linarith [dist_triangle W (Y + s • B) Z]
      obtain ⟨X, hX, hle⟩ := exists_hasDerivAt_besselGramSection_mul_and_norm_le k
        (ρ := (P ^ 6)⁻¹ / 2) (by positivity) hP (hline s) hW g
      refine ⟨X, fun _ ↦ ⟨hX, hle.trans ?_⟩⟩
      calc _ ≤ 2 * P ^ 24 / ((P ^ 6)⁻¹ / 2) * (P ^ 20) ^ 2 * 1 := by gcongr
        _ = 4 * P ^ 70 := by field_simp; ring
        _ ≤ P * P ^ 70 := by gcongr; linarith
        _ = P ^ 71 := by ring
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose X hX using hex
  obtain ⟨f', hf', hle⟩ := hV i (fun s ↦ besselGramSection k (Y + s • B) * g) X (P ^ 71) 0
    (hnear.mono hX)
  exact ⟨f', hf', by simpa using hle⟩

variable [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  [MeasurableSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [BorelSpace (besselU0 ϱ (middleGram (κ := κ) (1 : ℂ)))]
  [MeasurableSpace (unitaryGroup κ ℂ)] [BorelSpace (unitaryGroup κ ℂ)]

/-- The mean square bound on the ball of radius `P⁻⁶ / 2` at `Z`, for one function `V₀`. -/
private theorem setLIntegral_setLIntegral_enorm_sq_le {N : ℕ} (e : BesselIndex ϱ κ ≃ Fin N)
    (k : κ) (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {μG : Measure (unitaryGroupOf J)}
    [μG.IsHaarMeasure]
    (hμG : μG = (ENNReal.ofReal (unitaryGroupVolume N))⁻¹ • cayleyMeasure J
      ((skewHermitianLebesgue N).map (reindexSkewAdjoint ℝ e.symm)))
    [MeasurableSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]
    [BorelSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))] {P c : ℝ} (hc : 0 ≤ c) {Z : M}
    (hdisc : ∀ Y ∈ Metric.ball Z (P ^ 6)⁻¹, c ≤ gramDisc 1 Y)
    (hcell : ∀ Y ∈ Metric.ball Z (P ^ 6)⁻¹, Y.IsBoundedInCell P)
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {V₀ : unitaryGroupOf J → E} (hV₀ : Measurable V₀)
    (hV₀_inv : ∀ s ∈ besselS ϱ T₁, ∀ y, ‖V₀ (s * y)‖ₑ = ‖V₀ y‖ₑ) (B : Set ℚ₀) :
    ∫⁻ x in Metric.ball Z ((P ^ 6)⁻¹ / 2), ∫⁻ q,
        ‖V₀ (besselGramSection k x * (q.1.val * splitInclusion ϱ 1 q.2)⁻¹)‖ₑ ^ 2
        ∂(ENNReal.ofReal (besselOpenCellConstant ϱ (Fintype.card κ) * c ^ (Fintype.card κ - 1)) •
          (besselU0Volume ϱ κ 1).prod μ).restrict B ≤
      ENNReal.ofReal ((2 * P ^ 2) ^ (2 * (ϱ + 1) ^ 2)) *
        ∫⁻ y, ‖V₀ y‖ₑ ^ 2 ∂μG.cosetMeasure (besselUVolume ϱ κ 1) (besselU ϱ T₁).subtype := by
  have hsub : Metric.ball Z ((P ^ 6)⁻¹ / 2) ⊆ Metric.ball Z (P ^ 6)⁻¹ :=
    Metric.ball_subset_ball (half_le_self (by positivity))
  refine (lintegral_mono fun x ↦ (setLIntegral_le_lintegral B _).trans_eq ?_).trans
    (setLIntegral_lintegral_besselGramSection_le e k μ hc Metric.isOpen_ball.measurableSet
      (fun Y hY ↦ hdisc Y (hsub hY)) (fun Y hY ↦ hcell Y (hsub hY))
      (hV₀.eNorm.pow_const 2) (fun s hs y ↦ by rw [hV₀_inv s hs y]) hμG)
  simp only [lintegral_smul_measure, smul_eq_mul]

/-- **Sobolev's inequality at the Gram section.** Let `P ≥ 8 n`, `n = ϱ + 1`, `c ≥ 0`, and let
every `Y` within `P⁻⁶` of `Z` be bounded in the open cell by `P` with `c ≤ gramDisc 1 Y`. Let
`V i`, for the words `i` in a finite alphabet `L`, be measurable functions on `G = U(J)` whose norms
are invariant under left translation by the Bessel subgroup, such that along every curve `γ` with
`γ' = γ X` and `‖X‖ ≤ C` near `t` the function `V i ∘ γ` has a derivative at `t` of norm at most
`∑ l, Λ C ‖V (l :: i) (γ t)‖`, where `0 ≤ Λ` and `|L| Λ ≤ P ^ 44`. If the integrals of `‖V i‖²` over
`U \ G` (`μG.cosetMeasure`) are at most `K` for the words of length at most `2 n²`, then the
integral of `‖V [] (γ_Z (u ι(h))⁻¹)‖²` over the `(u, h) ∈ U⁰ × U(κ)` with `‖u‖ ≤ P ^ 20`, for the
measure `besselU0Volume × μ` times `besselOpenCellConstant * c ^ (|κ| - 1)`, is at most
`P ^ (450 n²) K`. -/
theorem setLIntegral_enorm_sq_besselGramSection_le {N : ℕ} (e : BesselIndex ϱ κ ≃ Fin N) (k : κ)
    (μ : Measure (unitaryGroup κ ℂ)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {μG : Measure (unitaryGroupOf J)}
    [μG.IsHaarMeasure]
    (hμG : μG = (ENNReal.ofReal (unitaryGroupVolume N))⁻¹ • cayleyMeasure J
      ((skewHermitianLebesgue N).map (reindexSkewAdjoint ℝ e.symm)))
    [MeasurableSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]
    [BorelSpace (besselU ϱ (middleGram (κ := κ) (1 : ℂ)))]
    {P c Λ : ℝ} (hP : 8 * (ϱ + 1) ≤ P) (hc : 0 ≤ c) {Z : M}
    (hdisc : ∀ Y ∈ Metric.ball Z (P ^ 6)⁻¹, c ≤ gramDisc 1 Y)
    (hcell : ∀ Y ∈ Metric.ball Z (P ^ 6)⁻¹, Y.IsBoundedInCell P)
    {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype L] {V : List L → unitaryGroupOf J → E}
    (hV : ∀ (i : List L) (γ : ℝ → unitaryGroupOf J)
      (X : ℝ → Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) (C t : ℝ),
      (∀ᶠ s in 𝓝 t, HasDerivAt (fun s ↦ mat(γ s)) (mat(γ s) * X s) s ∧ ‖X s‖ ≤ C) →
      ∃ f', HasDerivAt (V i ∘ γ) f' t ∧ ‖f'‖ ≤ ∑ l, Λ * C * ‖V (l :: i) (γ t)‖)
    (hΛ : 0 ≤ Λ) (hL : Fintype.card L * Λ ≤ P ^ 44) (hVm : ∀ i, Measurable (V i))
    (hV_inv : ∀ i, ∀ s ∈ besselS ϱ T₁, ∀ y, ‖V i (s * y)‖ₑ = ‖V i y‖ₑ) {K : ℝ≥0∞}
    (hK : ∀ i : List L, i.length ≤ 2 * (ϱ + 1) ^ 2 →
      ∫⁻ y, ‖V i y‖ₑ ^ 2 ∂μG.cosetMeasure (besselUVolume ϱ κ 1) (besselU ϱ T₁).subtype ≤ K) :
    ∫⁻ q : ℚ₀ in {q | ‖mat(q.1.val)‖ ≤ P ^ 20},
        ‖V [] (besselGramSection k Z * (q.1.val * splitInclusion ϱ 1 q.2)⁻¹)‖ₑ ^ 2
        ∂(ENNReal.ofReal (besselOpenCellConstant ϱ (Fintype.card κ) * c ^ (Fintype.card κ - 1)) •
          (besselU0Volume ϱ κ 1).prod μ) ≤
      ENNReal.ofReal (P ^ (450 * (ϱ + 1) ^ 2)) * K := by
  classical
  have hP8 : 8 ≤ P := le_trans (by linarith) hP
  let b := (stdBasis ℂ (Fin (ϱ + 1)) (Fin (ϱ + 1))).complexToReal
  have hb_norm (d : (Fin (ϱ + 1) × Fin (ϱ + 1)) × Fin 2) : ‖b d‖ ≤ 1 := by
    obtain ⟨⟨a, a'⟩, i⟩ := d
    rw [Module.Basis.complexToReal_apply, stdBasis_eq_single, smul_single, l2_opNorm_single]
    fin_cases i <;> simp
  have hcard : Fintype.card ((Fin (ϱ + 1) × Fin (ϱ + 1)) × Fin 2) = 2 * (ϱ + 1) ^ 2 := by
    simp [sq, mul_comm]
  let B : Set ℚ₀ := {q | ‖mat(q.1.val)‖ ≤ P ^ 20}
  have hB : MeasurableSet B :=
    measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const
  let C := ENNReal.ofReal (besselOpenCellConstant ϱ (Fintype.card κ) * c ^ (Fintype.card κ - 1))
  let f : List L → M → ℚ₀ → E := fun i x q ↦
    V i (besselGramSection k x * (q.1.val * splitInclusion ϱ 1 q.2)⁻¹)
  have hmeas (i : List L) (_ : i.length ≤ Fintype.card ((Fin (ϱ + 1) × Fin (ϱ + 1)) × Fin 2)) :
      Measurable ↿(f i) :=
    (hVm i).comp (((measurable_besselGramSection k).comp measurable_fst).mul
      (Continuous.measurable (by fun_prop)))
  have hρ : (P ^ 8)⁻¹ * (Fintype.card ((Fin (ϱ + 1) × Fin (ϱ + 1)) × Fin 2) : ℝ) <
      (P ^ 6)⁻¹ / 2 := by
    rw [hcard]
    push_cast
    exact sobolev_radius_lt hP
  have hderiv : ∀ᵐ q ∂(C • (besselU0Volume ϱ κ 1).prod μ).restrict B, ∀ i : List L,
      i.length < Fintype.card ((Fin (ϱ + 1) × Fin (ϱ + 1)) × Fin 2) →
      ∀ x ∈ Metric.ball Z ((P ^ 6)⁻¹ / 2), ∀ d, ∃ f' : E,
        HasDerivAt (fun r : ℝ ↦ f i (x + r • b d) q) f' 0 ∧
        ‖f'‖ ≤ ∑ l : L, Λ * P ^ 71 * ‖f (l :: i) x q‖ := by
    refine ae_restrict_of_forall_mem hB fun q hq i _ x hx d ↦ ?_
    exact exists_hasDerivAt_comp_besselGramSection k hP8 hcell hV
      ((norm_inv_mul_splitInclusion _ _).trans_le hq) i hx (hb_norm d)
  have hball (i : List L) (hi : i.length ≤ Fintype.card ((Fin (ϱ + 1) × Fin (ϱ + 1)) × Fin 2)) :
      ∫⁻ x in Metric.ball Z ((P ^ 6)⁻¹ / 2), ∫⁻ q, ‖f i x q‖ₑ ^ 2
        ∂(C • (besselU0Volume ϱ κ 1).prod μ).restrict B ≤
        ENNReal.ofReal ((2 * P ^ 2) ^ (2 * (ϱ + 1) ^ 2)) * K := by
    refine (setLIntegral_setLIntegral_enorm_sq_le e k μ hμG hc hdisc hcell (hVm i) (hV_inv i)
      B).trans ?_
    gcongr
    exact hK i (hcard ▸ hi)
  refine (lintegral_eNorm_sq_le_ofReal_pow_mul_of_ball b
    volume_preserving_stdBasis_complexToReal_equivFun_symm f hmeas (x₀ := Z)
    (ε := (P ^ 8)⁻¹) (by positivity) (fun _ hz ↦ b.norm_equivFun_symm_lt hb_norm hρ hz)
    hderiv hball).trans ?_
  rw [hcard, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  gcongr
  calc _ = (2 / (P ^ 8)⁻¹ * (1 + ((P ^ 8)⁻¹ * ((Fintype.card L : ℝ) * Λ * P ^ 71)) ^ 2) *
        (2 * P ^ 2)) ^ (2 * (ϱ + 1) ^ 2) := by ring
    _ ≤ _ := sobolev_cost_le hP8 (by positivity) hL _

end TauCeti
