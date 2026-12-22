/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.Group.Convolution.Basic
import TauCeti.Algebra.Group.Pointwise.Set.Pow
import TauCeti.MeasureTheory.Function.Lp.AverageProduct
import TauCeti.MeasureTheory.Function.LpSeminorm.Translation
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.Opposite
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.Probability.ConditionalProbability

/-!
# Normalised indicator convolutions, iterated almost periods, and averaging

Let `G` be a group carrying a measure `μ`, and let `μ_A = (μ.real A)⁻¹ • A.indicator 1` be the
normalised indicator of a measurable set `A` with `0 < μ A < ∞`. Convolving `μ_A` with `f` averages
the left translates `x ↦ f (a⁻¹ * x)` over `a ∈ A` with respect to Mathlib's conditional measure
`μ[|A] = (μ A)⁻¹ • μ.restrict A`.

This file provides:

* **Normalised indicator convolution as conditional expectation.**
  `MeasureTheory.normalizedIndicator_mconvolution_apply`, its pointwise a.e.-representative form
  `MeasureTheory.normalizedIndicator_mconvolution_eq_cond`, its a.e.-equality form
  `MeasureTheory.normalizedIndicator_mconvolution_ae_eq_cond` (needing only left invariance), the
  opposite-group transport `MeasureTheory.mconvolution_op_normalizedIndicator_apply`, pointwise
  associativity `MeasureTheory.mconvolution_indicator_assoc_apply`, and the left-translation
  difference identity `MeasureTheory.leftTranslate_sub_mconvolution_normalized`.
* **Iterated almost periods.** The general principle for any left-translation-invariant
  subadditive functional (`MeasureTheory.comp_inv_mul_sub_le_of_mem_pow`), extending `δ`-almost
  periods from a set `A` to `j • δ`-almost periods on `A ^ j`, specialized both pointwise
  (`MeasureTheory.norm_comp_inv_mul_sub_le_of_mem_pow`) and in `Lᵖ`
  (`MeasureTheory.eLpNorm_comp_inv_mul_sub_le_of_mem_pow`).
* **Averaging identity and bounds.** For a measurable set `X` with `0 < μ X < ∞`, if the translated
  slice `x ↦ h (x⁻¹ * y)` is integrable on `X`, then `(μ_X ⋆ₘ[μ] h) y - h y` equals the average of
  `h (x⁻¹ * y) - h y` over `x ∈ X`
  (`MeasureTheory.normalizedIndicator_mconvolution_sub_eq_integral`), controlling
  `μ_X ⋆ₘ[μ] h - h` in pointwise norm
  (`MeasureTheory.norm_normalizedIndicator_mconvolution_sub_le`). For `h ∈ Lᵖ(μ)` with `1 ≤ p`, it
  controls `μ_X ⋆ₘ[μ] h - h` in `Lᵖ` norm
  (`MeasureTheory.eLpNorm_normalizedIndicator_mconvolution_sub_le`).

## References

* T. Sanders, *The structure theory of set addition revisited*, Bull. Amer. Math. Soc. 50 (2013),
  93–127, §§7–8.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise ProbabilityTheory

namespace MeasureTheory

open Measure

variable {G E 𝕜 : Type*} {mG : MeasurableSpace G} [RCLike 𝕜]

/-- Pointwise bound on a normalised indicator: `‖(μ.real W)⁻¹ • W.indicator 1 x‖ ≤ (μ.real W)⁻¹`. -/
private theorem norm_normalizedIndicator_le {μ : Measure G} (W : Set G) (x : G) :
    ‖(μ.real W)⁻¹ • W.indicator (1 : G → 𝕜) x‖ ≤ (μ.real W)⁻¹ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
  simpa only [Pi.one_apply, norm_one, mul_one] using
    mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self (s := W) (1 : G → 𝕜) x)
      (inv_nonneg.2 measureReal_nonneg)

/-- Convolving a normalised indicator `μ_A = (μ.real A)⁻¹ • A.indicator 1` with `f` computes the
expectation of `y ↦ f (y⁻¹ * x)` under the conditional measure `μ[|A]`. -/
theorem normalizedIndicator_mconvolution_apply {μ : Measure G} [Mul G] [Inv G] {A : Set G}
    (hA : MeasurableSet A) (f : G → 𝕜) (x : G) :
    ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x = ∫ y, f (y⁻¹ * x) ∂μ[|A] := by
  rw [mconvolution_def, ProbabilityTheory.integral_cond_eq_setAverage, setAverage_eq,
    ← integral_indicator hA, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ A <;> simp [hy, Algebra.smul_def]

/-- Pointwise conditional-expectation formula for `μ_A ⋆ₘ[μ] f` using any `μ`-a.e. equal
representative `f₀` of `f`. -/
theorem normalizedIndicator_mconvolution_eq_cond [Group G] [MeasurableMul G]
    [MeasurableInv G] {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    {A : Set G} (hA : MeasurableSet A) {f f₀ : G → 𝕜} (hff₀ : f =ᵐ[μ] f₀) (x : G) :
    ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) x = ∫ y, f₀ (y⁻¹ * x) ∂μ[|A] := by
  rw [normalizedIndicator_mconvolution_apply hA]
  exact integral_congr_ae
    (ae_smul_measure (ae_restrict_of_ae
      ((Measure.measurePreserving_inv_mul_right μ x).quasiMeasurePreserving.ae hff₀)) _)

/-- Almost-everywhere conditional-expectation formula for `μ_A ⋆ₘ[μ] f` using any `μ`-a.e. equal
representative `f₀` of `f`. Unlike `normalizedIndicator_mconvolution_eq_cond`, this needs only left
invariance of `μ`. -/
theorem normalizedIndicator_mconvolution_ae_eq_cond [Group G] [MeasurableMul₂ G]
    [MeasurableInv G] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    {A : Set G} (hA : MeasurableSet A) {f f₀ : G → 𝕜} (hff₀ : f =ᵐ[μ] f₀) :
    ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] f) =ᵐ[μ]
      fun x ↦ ∫ y, f₀ (y⁻¹ * x) ∂μ[|A] := by
  have hprod : ∀ᵐ p : G × G ∂(μ.prod μ[|A]), f (p.2⁻¹ * p.1) = f₀ (p.2⁻¹ * p.1) :=
    (quasiMeasurePreserving_inv_mul_swap μ μ[|A]).ae hff₀
  filter_upwards [ae_ae_of_ae_prod hprod] with x hx
  rw [normalizedIndicator_mconvolution_apply hA]
  exact integral_congr_ae hx

/-- Convolution with a normalised indicator on the right, read as a left convolution on the
opposite group `Gᵐᵒᵖ`. -/
theorem mconvolution_op_normalizedIndicator_apply [Group G] [MeasurableMul G] [MeasurableInv G]
    {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {A : Set G} (f : G → 𝕜) (y : G) :
    let μop : Measure Gᵐᵒᵖ := μ.map MulOpposite.op
    let Aop : Set Gᵐᵒᵖ := MulOpposite.op '' A
    ((μop.real Aop)⁻¹ • Aop.indicator (1 : Gᵐᵒᵖ → 𝕜) ⋆ₘ[μop] (f ∘ MulOpposite.unop))
        (MulOpposite.op y) =
      (f ⋆ₘ[μ] (μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) y := by
  intro μop Aop
  have he : MeasurableEmbedding (MulOpposite.op : G → Gᵐᵒᵖ) := measurableEmbedding_op
  have hμop_real : μop.real Aop = μ.real A := by
    simp [measureReal_def, μop, Aop, he.map_apply, Set.preimage_image_eq _ MulOpposite.op_injective]
  rw [mconvolution_def, mconvolution_def, he.integral_map]
  simp only [Function.comp_apply]
  let e_inv := (MeasurableEquiv.inv G).trans (MeasurableEquiv.mulRight y)
  rw [← (Measure.measurePreserving_inv_mul_right μ y).integral_comp e_inv.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  have harg : MulOpposite.unop ((MulOpposite.op (u⁻¹ * y))⁻¹ * MulOpposite.op y) = u := by
    rw [← MulOpposite.op_inv, ← MulOpposite.op_mul, MulOpposite.unop_op]; group
  have hind : Aop.indicator (1 : Gᵐᵒᵖ → 𝕜) (MulOpposite.op (u⁻¹ * y)) =
      A.indicator (1 : G → 𝕜) (u⁻¹ * y) := by
    simpa only [Pi.one_comp] using
      Set.indicator_image MulOpposite.op_injective (s := A) (f := (1 : Gᵐᵒᵖ → 𝕜)) (x := u⁻¹ * y)
  rw [harg, hμop_real, Pi.smul_apply, Pi.smul_apply, hind, mul_comm]

/-- Pointwise associativity of the triple convolution `(μ_A ⋆ₘ[μ] 1_B) ⋆ₘ[μ] μ_W` for measurable
sets `A, B, W` with `μ A < ∞` and `μ B < ∞`. -/
theorem mconvolution_indicator_assoc_apply [Group G] [MeasurableMul₂ G] [MeasurableInv G]
    {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant] {A B W : Set G} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hW : MeasurableSet W) (hA₁ : μ A ≠ ∞) (hB₁ : μ B ≠ ∞)
    (x : G) :
    (((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ] B.indicator 1) ⋆ₘ[μ]
        ((μ.real W)⁻¹ • W.indicator 1)) x =
      ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜) ⋆ₘ[μ]
        (B.indicator 1 ⋆ₘ[μ] ((μ.real W)⁻¹ • W.indicator 1))) x := by
  refine mconvolution_assoc_apply ?_
  have hμA_int : Integrable ((μ.real A)⁻¹ • A.indicator (1 : G → 𝕜)) μ :=
    ((integrable_indicator_iff hA).2 (integrableOn_const hA₁)).smul _
  have hB_int : Integrable (B.indicator (1 : G → 𝕜)) μ :=
    (integrable_indicator_iff hB).2 (integrableOn_const hB₁)
  have hW_meas : AEStronglyMeasurable
      (fun p : G × G ↦ ((μ.real W)⁻¹ • W.indicator (1 : G → 𝕜)) ((p.1 * p.2)⁻¹ * x))
      (μ.prod μ) :=
    (((measurable_const.indicator hW).const_smul (μ.real W)⁻¹).comp
      (measurable_mul.inv.mul_const x)).aestronglyMeasurable
  exact (hμA_int.mul_prod hB_int).mul_bdd hW_meas
    (.of_forall fun p ↦ norm_normalizedIndicator_le W ((p.1 * p.2)⁻¹ * x))

/-- Left translation commutes with taking the difference against a right convolution with a
normalised indicator `μ_W`. -/
theorem leftTranslate_sub_mconvolution_normalized [Group G] [MeasurableMul G] [MeasurableInv G]
    {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {W : Set G} (hW : MeasurableSet W)
    {h : G → 𝕜} (hh : Integrable h μ) (x y : G) :
    (h ⋆ₘ[μ] (μ.real W)⁻¹ • W.indicator (1 : G → 𝕜)) (x⁻¹ * y) -
        (h ⋆ₘ[μ] (μ.real W)⁻¹ • W.indicator (1 : G → 𝕜)) y =
      ((fun z ↦ h (x⁻¹ * z) - h z) ⋆ₘ[μ] (μ.real W)⁻¹ • W.indicator (1 : G → 𝕜)) y := by
  set μW : G → 𝕜 := (μ.real W)⁻¹ • W.indicator 1
  have hμW_meas : AEStronglyMeasurable μW μ :=
    ((measurable_const.indicator hW).const_smul (μ.real W)⁻¹).aestronglyMeasurable
  have hint_bdd (u : G → 𝕜) (hu : Integrable u μ) : Integrable (fun z ↦ u z * μW (z⁻¹ * y)) μ :=
    hu.mul_bdd (hμW_meas.comp_measurePreserving (Measure.measurePreserving_inv_mul_right μ y))
      (.of_forall fun z ↦ norm_normalizedIndicator_le W (z⁻¹ * y))
  rw [congrFun (mconvolution_comp_mul_left (f := h) (g := μW) (μ := μ) x⁻¹) y]
  exact (sub_mconvolution_apply
    (hint_bdd _ ((measurePreserving_mul_left μ x⁻¹).integrable_comp_of_integrable hh))
    (hint_bdd _ hh)).symm

/-- **Averaging identity.** For a measurable set `X` with `0 < μ X < ∞` and `h` such that the
translated slice `x ↦ h (x⁻¹ * y)` is integrable on `X`, the difference `(μ_X ⋆ₘ[μ] h) y - h y`
is the average over `x ∈ X` of `h (x⁻¹ * y) - h y`. -/
theorem normalizedIndicator_mconvolution_sub_eq_integral [Mul G] [Inv G] {μ : Measure G}
    {X : Set G} (hX : MeasurableSet X) (hX₀ : μ X ≠ 0) (hX₁ : μ X ≠ ∞) {h : G → 𝕜} {y : G}
    (hh : IntegrableOn (fun x ↦ h (x⁻¹ * y)) X μ) :
    ((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y =
      (μ.real X)⁻¹ • ∫ x in X, (h (x⁻¹ * y) - h y) ∂μ := by
  rw [normalizedIndicator_mconvolution_apply hX, ProbabilityTheory.integral_cond_eq_setAverage,
    ← setAverage_eq, setAverage_fun_sub hh (integrableOn_const hX₁), setAverage_const hX₀ hX₁]

/-- Pointwise bound from averaging over almost periods: if `x ↦ h (x⁻¹ * y)` is integrable on `X`
and `‖h (x⁻¹ * y) - h y‖ ≤ δ` for every `x ∈ X`, then `‖(μ_X ⋆ₘ[μ] h) y - h y‖ ≤ δ`. -/
theorem norm_normalizedIndicator_mconvolution_sub_le [Mul G] [Inv G] {μ : Measure G} {X : Set G}
    (hX : MeasurableSet X) (hX₀ : μ X ≠ 0) (hX₁ : μ X ≠ ∞) {h : G → 𝕜} {y : G}
    (hh : IntegrableOn (fun x ↦ h (x⁻¹ * y)) X μ) {δ : ℝ}
    (hδ : ∀ x ∈ X, ‖h (x⁻¹ * y) - h y‖ ≤ δ) :
    ‖((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y‖ ≤ δ := by
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hX₀
  rw [normalizedIndicator_mconvolution_sub_eq_integral hX hX₀ hX₁ hh, ← setAverage_eq]
  exact TauCeti.norm_setAverage_le_of_norm_le_const ((norm_nonneg _).trans (hδ x₀ hx₀)) hδ

section Iteration

variable [Group G]

/-- **General iterated almost periods.** Let `ν` be a left-translation-invariant, subadditive
functional on functions `G → E` with `ν 0 = 0` (for example any left-translation-invariant norm or
`Lᵖ` seminorm). If every `x ∈ A` satisfies `ν (L_x h - h) ≤ δ`, then every `x ∈ A ^ j` satisfies
`ν (L_x h - h) ≤ j • δ`. -/
theorem comp_inv_mul_sub_le_of_mem_pow {α : Type*} [AddCommGroup E] [AddCommMonoid α]
    [PartialOrder α] [IsOrderedAddMonoid α] {ν : (G → E) → α} (hν0 : ν 0 = 0)
    (hνadd : ∀ f g, ν (f + g) ≤ ν f + ν g)
    (hνtrans : ∀ (f : G → E) (g : G), ν (fun y ↦ f (g * y)) = ν f)
    {h : G → E} {A : Set G} {δ : α}
    (hA : ∀ x ∈ A, ν (fun y ↦ h (x⁻¹ * y) - h y) ≤ δ) (j : ℕ) {x : G} (hx : x ∈ A ^ j) :
    ν (fun y ↦ h (x⁻¹ * y) - h y) ≤ j • δ := by
  refine Set.le_nsmul_of_mem_pow (d := fun x ↦ ν (fun y ↦ h (x⁻¹ * y) - h y))
    (by simpa only [inv_one, one_mul, sub_self, Pi.zero_def] using hν0) ?_ hA j hx
  intro u v
  have heq : (fun y ↦ h ((u * v)⁻¹ * y) - h y) =
      (fun y ↦ h (v⁻¹ * (u⁻¹ * y)) - h (u⁻¹ * y)) + (fun y ↦ h (u⁻¹ * y) - h y) := by
    ext y; simp [mul_assoc]
  rw [heq]
  exact (hνadd _ _).trans_eq (by rw [hνtrans (fun y ↦ h (v⁻¹ * y) - h y) u⁻¹, add_comm])

/-- Iterated pointwise almost periods: if every `x ∈ A` translates `h : G → E` by at most `δ` at
every point, then every `x ∈ A ^ j` translates `h` by at most `j * δ` at every point. -/
theorem norm_comp_inv_mul_sub_le_of_mem_pow [SeminormedAddCommGroup E] {h : G → E} {A : Set G}
    {δ : ℝ} (hA : ∀ x ∈ A, ∀ y, ‖h (x⁻¹ * y) - h y‖ ≤ δ) (j : ℕ) {x : G} (hx : x ∈ A ^ j)
    (y : G) :
    ‖h (x⁻¹ * y) - h y‖ ≤ j * δ := by
  cases j with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    simp [hx]
  | succ j =>
    have h0 : 0 ≤ δ := by
      rw [pow_succ, Set.mem_mul] at hx
      obtain ⟨_, _, v, hv, _⟩ := hx
      exact (norm_nonneg _).trans (hA v hv y)
    have hle : (⨆ z, ‖h (x⁻¹ * z) - h z‖ₑ) ≤ (j + 1) • ENNReal.ofReal δ :=
      comp_inv_mul_sub_le_of_mem_pow (ν := fun f : G → E ↦ ⨆ z, ‖f z‖ₑ)
        (by simp)
        (fun f g ↦ iSup_le fun z ↦ (eNorm_add_le (f z) (g z)).trans
          (add_le_add (le_iSup (fun z ↦ ‖f z‖ₑ) z) (le_iSup (fun z ↦ ‖g z‖ₑ) z)))
        (fun f g ↦ (Equiv.mulLeft g).iSup_comp (g := fun z ↦ ‖f z‖ₑ))
        (fun a ha ↦ iSup_le fun z ↦ by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hA a ha z))
        (j + 1) hx
    have hy : ‖h (x⁻¹ * y) - h y‖ₑ ≤ ENNReal.ofReal ((j + 1 : ℕ) * δ) :=
      ((le_iSup (fun z ↦ ‖h (x⁻¹ * z) - h z‖ₑ) y).trans hle).trans_eq
        (by rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)])
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) h0)).1
      (by rwa [ofReal_norm])

/-- Iterated `Lᵖ` almost periods: if `1 ≤ p` and every `x ∈ A` satisfies
`‖L_x h - h‖_p ≤ δ`, then every `x ∈ A ^ j` satisfies `‖L_x h - h‖_p ≤ j • δ`. -/
theorem eLpNorm_comp_inv_mul_sub_le_of_mem_pow [MeasurableMul G] [NormedAddCommGroup E]
    {μ : Measure G} [μ.IsMulLeftInvariant] {p : ℝ≥0∞} (hp : 1 ≤ p) {h : G → E}
    {A : Set G} {δ : ℝ≥0∞} (hA : ∀ x ∈ A, eLpNorm (fun y ↦ h (x⁻¹ * y) - h y) p μ ≤ δ)
    (j : ℕ) {x : G} (hx : x ∈ A ^ j) :
    eLpNorm (fun y ↦ h (x⁻¹ * y) - h y) p μ ≤ j • δ :=
  comp_inv_mul_sub_le_of_mem_pow (ν := fun f : G → E ↦ eLpNorm f p μ)
    (by simp) (fun _ _ ↦ eLpNorm_add_le hp) (fun f g ↦ eLpNorm_comp_mul_left_eq f p g) hA j hx

/-- `Lᵖ` bound from averaging over almost periods: for `1 ≤ p`, `h ∈ Lᵖ(μ)`, and a measurable set
`X` with `0 < μ X < ∞`, if `‖L_x h - h‖_p ≤ δ` for every `x ∈ X`, then `‖μ_X ⋆ₘ[μ] h - h‖_p ≤ δ`.
Only left invariance and `s`-finiteness of `μ` are required. -/
theorem eLpNorm_normalizedIndicator_mconvolution_sub_le [MeasurableMul₂ G] [MeasurableInv G]
    {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    {X : Set G} (hX : MeasurableSet X) (hX₀ : μ X ≠ 0) (hX₁ : μ X ≠ ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {h : G → 𝕜} (hh : MemLp h p μ) {δ : ℝ≥0∞}
    (hδ : ∀ x ∈ X, eLpNorm (fun y ↦ h (x⁻¹ * y) - h y) p μ ≤ δ) :
    eLpNorm (fun y ↦ ((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y) p μ ≤ δ := by
  have : IsProbabilityMeasure μ[|X] := cond_isProbabilityMeasure_of_finite hX₀ hX₁
  set h₀ := hh.aestronglyMeasurable.mk h
  have hhh₀ : h =ᵐ[μ] h₀ := hh.aestronglyMeasurable.ae_eq_mk
  have hh₀m : Measurable h₀ := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hslice (x : G) (hx : x ∈ X) : eLpNorm (fun y ↦ h₀ (x⁻¹ * y) - h₀ y) p μ ≤ δ := by
    refine (eLpNorm_congr_ae ?_).trans_le (hδ x hx)
    filter_upwards [hhh₀, (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving.ae hhh₀]
      with y hy hy'
    simp [hy, hy']
  have hmem_shift : MemLp (fun q : G × G ↦ h₀ (q.2⁻¹ * q.1)) p (μ.prod μ[|X]) :=
    ((hh.ae_eq hhh₀).comp_snd μ[|X]).comp_measurePreserving
      (measurePreserving_prod_inv_mul_swap μ μ[|X])
  have hdiff_ae : (fun y ↦ ((μ.real X)⁻¹ • X.indicator (1 : G → 𝕜) ⋆ₘ[μ] h) y - h y) =ᵐ[μ]
      fun y ↦ ∫ x, (h₀ (x⁻¹ * y) - h₀ y) ∂μ[|X] := by
    filter_upwards [normalizedIndicator_mconvolution_ae_eq_cond hX hhh₀, hhh₀,
      hmem_shift.ae_memLp_prod_right] with y hym hy hys
    rw [hym, hy, integral_sub (hys.integrable hp) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have hmeas_q : Measurable (fun q : G × G ↦ h₀ (q.2⁻¹ * q.1) - h₀ q.1) :=
    (hh₀m.comp (measurable_snd.inv.mul measurable_fst)).sub (hh₀m.comp measurable_fst)
  rw [eLpNorm_congr_ae hdiff_ae]
  refine (eLpNorm_integral_prod_left_le hp (fun q : G × G ↦ h₀ (q.2⁻¹ * q.1) - h₀ q.1)).trans ?_
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hmeas_q.aestronglyMeasurable]
  simpa only [measure_univ, ENNReal.one_rpow, smul_eq_mul, mul_one] using
    eLpNorm_le_of_ae_eNorm_bound (μ := μ[|X]) (p := p)
      hmeas_q.aestronglyMeasurable.eLpNorm_prod_left (ae_cond_of_forall_mem hX hslice)

end Iteration

end MeasureTheory
