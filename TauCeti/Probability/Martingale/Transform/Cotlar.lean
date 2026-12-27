/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.ConditionalMaximal
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# Cotlar's inequality for martingale transforms

Let `F` be a σ-finite filtration on `(Ω, μ)` indexed by a countable set, with conditional
expectations `Eⱼ`, and let `0 < δ < 1`. A martingale transform `T` of a terminal function `f`
has truncations `Tⱼ f`, measurable at level `j`, whose differences from the terminal transform
`Tf` are transforms of the processes `f - Eⱼ f` started at `j`. If `T` is of weak type `(1, 1)`
with norm `K`, localizing to a set `A` of level `j` bounds the weak `L¹` norm of `1_A (Tf - Tⱼ f)`
by `K ∫_A ‖f - Eⱼ f‖`. **Cotlar's inequality** turns this localized weak bound into the pointwise
bound

`T★f ≤ 2 ^ (1 / δ - 1) M_δ(Tf) + (2 / (1 - δ)) ^ (1 / δ) K M₁ f`

for the maximal truncation `T★f = supⱼ ‖Tⱼ f‖`, where
`M_δ g = supⱼ (Eⱼ ‖g‖ ^ δ) ^ (1 / δ)` is `TauCeti.conditionalMaxPower`.

The statements here are made for an arbitrary terminal function `G` and an arbitrary family `T`
of functions with `Tⱼ` almost everywhere strongly measurable at level `j`; the transform
structure enters only through the localized weak bound. They are applied to operator-valued
martingale transforms in `TauCeti.Probability.Martingale.Transform.Cotlar.Window` and
`TauCeti.Probability.Martingale.Transform.Cotlar.Path`.

* `TauCeti.ae_iSup_eNorm_le_conditionalMaxPower_add_iSup_condLExp`: if
  `μ (A ∩ {‖G - Tⱼ‖ > t}) ≤ t⁻¹ ∫_A hⱼ` for all sets `A` of level `j` with finite measure and all
  `t > 0`, then `supⱼ ‖Tⱼ‖ ≤ 2 ^ (1 / δ - 1) (M_δ G + (1 / (1 - δ)) ^ (1 / δ) supⱼ Eⱼ hⱼ)`
  almost everywhere.
* `TauCeti.ae_iSup_eNorm_le_conditionalMaxPower_add_conditionalMaxPower_one`: **Cotlar's
  inequality**. If the weak `L¹` norm of `1_A (G - Tⱼ)` is at most `K ∫_A ‖f - Eⱼ f‖`, then
  `supⱼ ‖Tⱼ‖ ≤ 2 ^ (1 / δ - 1) M_δ G + (2 / (1 - δ)) ^ (1 / δ) K M₁ f` almost everywhere.
* `TauCeti.eLorentzNorm_le_mul_eLpNorm_of_ae_le_conditionalMaxPower`: a function `S` with
  `S ≤ 2 ^ (1 / δ - 1) M_δ G + (2 / (1 - δ)) ^ (1 / δ) K M₁ f` for all `0 < δ < 1` satisfies
  `‖S‖_{1, ∞} ≤ 48 K ‖f‖₁` when `‖G‖_{1, ∞} ≤ K ‖f‖₁`.
* `TauCeti.eLorentzNorm_iSup_eNorm_le_mul_eLpNorm_of_localized_weak_bound`: if moreover
  `‖G‖_{1, ∞} ≤ K ‖f‖₁`, then `‖supⱼ ‖Tⱼ‖‖_{1, ∞} ≤ 48 K ‖f‖₁`. For a transform of weak type
  `(1, 1)` with norm `K` this bounds the maximal truncation `T★` from `L¹` to weak `L¹` by `48 K`.

## Implementation notes

The pointwise bound combines two conditional estimates at each level `j`. Since
`‖Tⱼ‖ ^ δ ≤ ‖G‖ ^ δ + ‖G - Tⱼ‖ ^ δ` and `Tⱼ` is measurable at level `j`,
`‖Tⱼ‖ ≤ 2 ^ (1 / δ - 1) ((Eⱼ ‖G‖ ^ δ) ^ (1 / δ) + (Eⱼ ‖G - Tⱼ‖ ^ δ) ^ (1 / δ))`
(`TauCeti.MeasureTheory.ae_eNorm_le_mul_rpow_condLExp_add_rpow_condLExp`). The conditional
Kolmogorov inequality `TauCeti.MeasureTheory.condLExp_rpow_le_of_measure_lt_le` bounds
`Eⱼ ‖G - Tⱼ‖ ^ δ` by `(1 - δ)⁻¹ (Eⱼ hⱼ) ^ δ`. For `hⱼ = K ‖f - Eⱼ f‖`,
`TauCeti.MeasureTheory.condLExp_eNorm_sub_condExp_le` gives `Eⱼ hⱼ ≤ 2 K Eⱼ ‖f‖`. The
weak-type bound follows at `δ = 1 / 2` from the Doob inequalities
`TauCeti.eLorentzNorm_conditionalMaxPower_le` and
`TauCeti.eLorentzNorm_conditionalMaxPower_le_eLpNorm` for `M_δ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, §3.5, pp. 235–238.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω ι E Y : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  [NormedAddCommGroup Y] [Countable ι]

section Preorder

variable [Preorder ι] {F : Filtration ι m₀} [SigmaFiniteFiltration μ F] {δ : ℝ}

/-- **Pointwise bound for truncations from localized distribution bounds.** Let `0 < δ < 1`, let
`G` be almost everywhere strongly measurable and let each `T j` be almost everywhere strongly
measurable for the level `F j`. Suppose that at each level `j` the differences `G - T j` satisfy
the localized distribution bound `μ (A ∩ {‖G - T j‖ > t}) ≤ t⁻¹ ∫_A h j` for every set `A` of
level `j` with finite measure and every `t > 0`. Then almost everywhere

`supⱼ ‖T j‖ ≤ 2 ^ (1 / δ - 1) (M_δ G + (1 / (1 - δ)) ^ (1 / δ) supⱼ Eⱼ (h j))`. -/
theorem ae_iSup_eNorm_le_conditionalMaxPower_add_iSup_condLExp (hδ : 0 < δ) (hδ1 : δ < 1)
    {G : Ω → Y} {T : ι → Ω → Y} (hG : AEStronglyMeasurable G μ)
    (hT : ∀ j, AEStronglyMeasurable[F j] (T j) μ) (h : ι → Ω → ℝ≥0∞)
    (hloc : ∀ j A, MeasurableSet[F j] A → μ A < ∞ → ∀ t, 0 < t →
      μ.restrict A {x | ENNReal.ofReal t < ‖G x - T j x‖ₑ} ≤
        ENNReal.ofReal t⁻¹ * ∫⁻ x in A, h j x ∂μ) :
    ∀ᵐ ω ∂μ, ⨆ j, ‖T j ω‖ₑ ≤ (2 : ℝ≥0∞) ^ (1 / δ - 1) *
      (conditionalMaxPower μ F δ G ω +
        ENNReal.ofReal (1 / (1 - δ)) ^ (1 / δ) * ⨆ j, μ⁻[h j | F j] ω) := by
  have hlevel (j : ι) : ∀ᵐ ω ∂μ, ‖T j ω‖ₑ ≤ (2 : ℝ≥0∞) ^ (1 / δ - 1) *
      ((μ⁻[fun x => ‖G x‖ₑ ^ δ | F j] ω) ^ (1 / δ) +
        ENNReal.ofReal (1 / (1 - δ)) ^ (1 / δ) * μ⁻[h j | F j] ω) := by
    have hTj : AEStronglyMeasurable[F j] (fun x => ‖T j x‖ₑ ^ δ) μ := by
      obtain ⟨g, hg, hTg⟩ := hT j
      exact ⟨fun x => ‖g x‖ₑ ^ δ, (hg.eNorm.pow_const δ).stronglyMeasurable,
        hTg.mono fun x hx => by simp only [hx]⟩
    have hsplit := TauCeti.MeasureTheory.ae_eNorm_le_mul_rpow_condLExp_add_rpow_condLExp
      (F.le j) hδ hδ1.le (hG.eNorm.pow_const δ) hTj
    -- The conditional Kolmogorov inequality at the exponents `δ < 1`.
    have hkol := TauCeti.MeasureTheory.condLExp_rpow_le_of_measure_lt_le (m := F j) hδ.le hδ1
      (φ := fun x => ‖G x - T j x‖ₑ) (h := h j) fun A hA hAμ t ht => by
        simpa [Real.rpow_neg_one] using hloc j A hA hAμ t ht
    filter_upwards [hsplit, hkol] with ω hω hk
    refine hω.trans (mul_le_mul_right (add_le_add_right ?_ _) _)
    calc (μ⁻[fun x => ‖G x - T j x‖ₑ ^ δ | F j] ω) ^ (1 / δ)
        ≤ (ENNReal.ofReal (1 / (1 - δ)) * μ⁻[h j | F j] ω ^ (δ / 1)) ^ (1 / δ) := by
          gcongr
      _ = ENNReal.ofReal (1 / (1 - δ)) ^ (1 / δ) * μ⁻[h j | F j] ω := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hδ).le, div_one, ← ENNReal.rpow_mul,
            mul_one_div_cancel hδ.ne', ENNReal.rpow_one]
  filter_upwards [ae_all_iff.2 hlevel] with ω hω
  refine iSup_le fun j => (hω j).trans ?_
  gcongr
  · exact rpow_condLExp_le_conditionalMaxPower F δ G j ω
  · exact le_iSup (fun j => μ⁻[h j | F j] ω) j

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The constant of Cotlar's inequality:
`2 ^ (1 / δ - 1) ((1 - δ)⁻¹) ^ (1 / δ) · 2 = (2 / (1 - δ)) ^ (1 / δ)`. -/
private theorem two_rpow_mul_ofReal_rpow_mul_two (hδ : 0 < δ) (hδ1 : δ < 1) :
    (2 : ℝ≥0∞) ^ (1 / δ - 1) * ENNReal.ofReal (1 / (1 - δ)) ^ (1 / δ) * 2 =
      ENNReal.ofReal ((2 / (1 - δ)) ^ (1 / δ)) := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1
  have hinv : 0 ≤ 1 / δ := (one_div_pos.2 hδ).le
  rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos,
    ENNReal.ofReal_rpow_of_nonneg (one_div_pos.2 h1δ).le hinv, ← ENNReal.ofReal_mul
      (Real.rpow_nonneg zero_le_two _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_one_div 2 (1 - δ), Real.mul_rpow zero_le_two (one_div_pos.2 h1δ).le,
    Real.rpow_sub two_pos, Real.rpow_one]
  field_simp

/-- **Cotlar's inequality.** Let `0 < δ < 1`, let `G` be almost everywhere strongly measurable
and let each `T j` be almost everywhere strongly measurable for the level `F j`. Suppose that
for every level `j` and every set `A` of level `j` with finite measure the weak `L¹` norm of
`1_A (G - T j)` is at most `K ∫_A ‖f - Eⱼ f‖`. Then almost everywhere

`supⱼ ‖T j‖ ≤ 2 ^ (1 / δ - 1) M_δ G + (2 / (1 - δ)) ^ (1 / δ) K M₁ f`.

For the truncations `T j = Tⱼ f` of a martingale transform `T` of weak type `(1, 1)` with norm
`K`, and `G = Tf` its terminal value, the hypothesis is the weak bound for the transform of the
process `1_A (f - Eⱼ f)` started at `j`. -/
theorem ae_iSup_eNorm_le_conditionalMaxPower_add_conditionalMaxPower_one (hδ : 0 < δ)
    (hδ1 : δ < 1) {G : Ω → Y} {T : ι → Ω → Y} (hG : AEStronglyMeasurable G μ)
    (hT : ∀ j, AEStronglyMeasurable[F j] (T j) μ) (f : Ω → E) (K : ℝ≥0)
    (hloc : ∀ j A, MeasurableSet[F j] A → μ A < ∞ →
      eLorentzNorm (A.indicator fun x => G x - T j x) 1 ∞ μ ≤
        K * ∫⁻ x in A, ‖f x - μ[f | F j] x‖ₑ ∂μ) :
    ∀ᵐ ω ∂μ, ⨆ j, ‖T j ω‖ₑ ≤ (2 : ℝ≥0∞) ^ (1 / δ - 1) * conditionalMaxPower μ F δ G ω +
      ENNReal.ofReal ((2 / (1 - δ)) ^ (1 / δ)) * K * conditionalMaxPower μ F 1 f ω := by
  have hdist (j : ι) (A : Set Ω) (hA : MeasurableSet[F j] A) (hAμ : μ A < ∞) (t : ℝ)
      (ht : 0 < t) : μ.restrict A {x | ENNReal.ofReal t < ‖G x - T j x‖ₑ} ≤
        ENNReal.ofReal t⁻¹ * ∫⁻ x in A, K * ‖f x - μ[f | F j] x‖ₑ ∂μ := by
    have hcheb := measure_ofReal_lt_enorm_le_rpow_neg_mul_eLorentzNorm_top (μ := μ)
      (f := A.indicator fun x => G x - T j x) one_pos ht
    rw [ENNReal.ofReal_one, ENNReal.rpow_one, Real.rpow_neg_one] at hcheb
    rw [Measure.restrict_apply' (F.le j A hA), lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine le_trans (le_of_eq ?_) (hcheb.trans (mul_le_mul_right (hloc j A hA hAμ) _))
    congr 1
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hmain := ae_iSup_eNorm_le_conditionalMaxPower_add_iSup_condLExp hδ hδ1 hG hT
    (fun j x => K * ‖f x - μ[f | F j] x‖ₑ) hdist
  have hlevel (j : ι) : ∀ᵐ ω ∂μ,
      μ⁻[fun x => K * ‖f x - μ[f | F j] x‖ₑ | F j] ω ≤
        K * (2 * μ⁻[fun x => ‖f x‖ₑ | F j] ω) := by
    filter_upwards [condLExp_smul' (mΩ := F j) (fun x => ‖f x - μ[f | F j] x‖ₑ)
      (c := (K : ℝ≥0∞)) ENNReal.coe_ne_top,
      TauCeti.MeasureTheory.condLExp_eNorm_sub_condExp_le (m := F j) (P := μ) f]
      with ω hω hle
    simp only [Pi.smul_def, smul_eq_mul] at hω
    rw [hω]
    exact mul_le_mul_right (by simpa using hle) _
  filter_upwards [hmain, ae_all_iff.2 hlevel] with ω hω hj
  refine hω.trans ?_
  have hsup : ⨆ j, μ⁻[fun x => K * ‖f x - μ[f | F j] x‖ₑ | F j] ω ≤
      K * (2 * conditionalMaxPower μ F 1 f ω) := by
    refine iSup_le fun j => (hj j).trans ?_
    gcongr
    simpa using rpow_condLExp_le_conditionalMaxPower (μ := μ) F 1 f j ω
  calc (2 : ℝ≥0∞) ^ (1 / δ - 1) * (conditionalMaxPower μ F δ G ω +
        ENNReal.ofReal (1 / (1 - δ)) ^ (1 / δ) *
          ⨆ j, μ⁻[fun x => K * ‖f x - μ[f | F j] x‖ₑ | F j] ω)
      ≤ (2 : ℝ≥0∞) ^ (1 / δ - 1) * (conditionalMaxPower μ F δ G ω +
        ENNReal.ofReal (1 / (1 - δ)) ^ (1 / δ) * (K * (2 * conditionalMaxPower μ F 1 f ω))) := by
        gcongr
    _ = _ := by
        rw [mul_add, ← two_rpow_mul_ofReal_rpow_mul_two hδ hδ1]
        ring

end Preorder

section LinearOrder

variable [LinearOrder ι] {F : Filtration ι m₀} [SigmaFiniteFiltration μ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- **From Cotlar's inequality to weak type `(1, 1)`.** Let `‖G‖_{1, ∞} ≤ K ‖f‖₁`, and suppose that
the nonnegative function `S` satisfies, for every `0 < δ < 1`, almost everywhere

`S ≤ 2 ^ (1 / δ - 1) M_δ G + (2 / (1 - δ)) ^ (1 / δ) K M₁ f`.

Then `‖S‖_{1, ∞} ≤ 48 K ‖f‖₁`. -/
theorem eLorentzNorm_le_mul_eLpNorm_of_ae_le_conditionalMaxPower {G : Ω → Y} {S : Ω → ℝ≥0∞}
    (hS : AEMeasurable S μ) {f : Ω → E} {K : ℝ≥0}
    (hGK : eLorentzNorm G 1 ∞ μ ≤ K * eLpNorm f 1 μ)
    (h : ∀ ⦃δ : ℝ⦄, 0 < δ → δ < 1 → ∀ᵐ ω ∂μ,
      S ω ≤ (2 : ℝ≥0∞) ^ (1 / δ - 1) * conditionalMaxPower μ F δ G ω +
        ENNReal.ofReal ((2 / (1 - δ)) ^ (1 / δ)) * K * conditionalMaxPower μ F 1 f ω) :
    eLorentzNorm S 1 ∞ μ ≤ 48 * K * eLpNorm f 1 μ := by
  have hpt := h (δ := 1 / 2) (by norm_num) (by norm_num)
  have hc₁ : (2 : ℝ≥0∞) ^ (1 / (1 / 2 : ℝ) - 1) = 2 := by norm_num
  have hc₂ : ENNReal.ofReal ((2 / (1 - 1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ))) = 16 := by
    rw [show (2 / (1 - 1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ)) = 16 by norm_num]
    exact ENNReal.ofReal_ofNat 16
  rw [hc₁, hc₂] at hpt
  -- Doob's weak-type inequalities for `M_{1/2}` on weak `L¹` and for `M₁` on `L¹`.
  have hM : eLorentzNorm (conditionalMaxPower μ F (1 / 2) G) 1 ∞ μ ≤ 4 * (K * eLpNorm f 1 μ) := by
    have h := eLorentzNorm_conditionalMaxPower_le (μ := μ) (F := F) (p := 1) (δ := 1 / 2)
      (by norm_num) (by norm_num) G
    have h4 : ENNReal.ofReal (1 / (1 - 1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ)) = 4 := by
      rw [show (1 / (1 - 1 / 2 : ℝ)) = 2 by norm_num, show (1 / (1 / 2 : ℝ)) = 2 by norm_num,
        ENNReal.ofReal_ofNat, ENNReal.rpow_two]
      norm_num
    rw [ENNReal.ofReal_one, h4] at h
    exact h.trans (mul_le_mul_right hGK _)
  have hM₁ : eLorentzNorm (conditionalMaxPower μ F 1 f) 1 ∞ μ ≤ eLpNorm f 1 μ := by
    simpa using eLorentzNorm_conditionalMaxPower_le_eLpNorm (μ := μ) (F := F) (p := 1) (δ := 1)
      one_pos le_rfl f
  have hMG := (measurable_conditionalMaxPower (μ := μ) F (1 / 2) G).aestronglyMeasurable (μ := μ)
  have hMf := (measurable_conditionalMaxPower (μ := μ) F 1 f).aestronglyMeasurable (μ := μ)
  calc eLorentzNorm S 1 ∞ μ
      ≤ eLorentzNorm ((fun ω => 2 * conditionalMaxPower μ F (1 / 2) G ω) +
          fun ω => 16 * (K : ℝ≥0∞) * conditionalMaxPower μ F 1 f ω) 1 ∞ μ :=
        eLorentzNorm_mono_eNorm_ae hS.aestronglyMeasurable (hpt.mono fun ω hω => by simpa using hω)
    _ ≤ ENNReal.ofReal (2 ^ ((1 : ℝ≥0∞)⁻¹).toReal) *
          (eLorentzNorm (fun ω => 2 * conditionalMaxPower μ F (1 / 2) G ω) 1 ∞ μ +
            eLorentzNorm (fun ω => 16 * (K : ℝ≥0∞) * conditionalMaxPower μ F 1 f ω) 1 ∞ μ) :=
        eLorentzNorm_add_le le_top
    _ ≤ 2 * (2 * (4 * (K * eLpNorm f 1 μ)) + 16 * K * eLpNorm f 1 μ) := by
        rw [eLorentzNorm_const_mul_ennreal _ hMG, eLorentzNorm_const_mul_ennreal _ hMf]
        simp only [inv_one, ENNReal.toReal_one, Real.rpow_one, ENNReal.ofReal_ofNat]
        gcongr
    _ = 48 * K * eLpNorm f 1 μ := by ring

/-- **Weak type `(1, 1)` of the maximal truncation.** Let `G` be almost everywhere strongly
measurable with `‖G‖_{1, ∞} ≤ K ‖f‖₁`, and let each `T j` be almost everywhere strongly
measurable for the level `F j`. Suppose that for every level `j` and every set `A` of level `j`
with finite measure the weak `L¹` norm of `1_A (G - T j)` is at most `K ∫_A ‖f - Eⱼ f‖`. Then

`‖supⱼ ‖T j‖‖_{1, ∞} ≤ 48 K ‖f‖₁`.

For a martingale transform `T` of weak type `(1, 1)` with norm `K`, applied to `f` with
truncations `T j = Tⱼ f` and terminal value `G = Tf`, this bounds the maximal truncation
`T★ f = supⱼ ‖Tⱼ f‖` from `L¹` to weak `L¹` by `48 K`. -/
theorem eLorentzNorm_iSup_eNorm_le_mul_eLpNorm_of_localized_weak_bound {G : Ω → Y}
    {T : ι → Ω → Y} (hG : AEStronglyMeasurable G μ)
    (hT : ∀ j, AEStronglyMeasurable[F j] (T j) μ) (f : Ω → E) (K : ℝ≥0)
    (hGK : eLorentzNorm G 1 ∞ μ ≤ K * eLpNorm f 1 μ)
    (hloc : ∀ j A, MeasurableSet[F j] A → μ A < ∞ →
      eLorentzNorm (A.indicator fun x => G x - T j x) 1 ∞ μ ≤
        K * ∫⁻ x in A, ‖f x - μ[f | F j] x‖ₑ ∂μ) :
    eLorentzNorm (fun ω => ⨆ j, ‖T j ω‖ₑ) 1 ∞ μ ≤ 48 * K * eLpNorm f 1 μ :=
  eLorentzNorm_le_mul_eLpNorm_of_ae_le_conditionalMaxPower
    (.iSup fun j => ((hT j).mono (F.le j)).eNorm) hGK fun _ hδ hδ1 =>
      ae_iSup_eNorm_le_conditionalMaxPower_add_conditionalMaxPower_one hδ hδ1 hG hT f K hloc

end LinearOrder

end TauCeti
