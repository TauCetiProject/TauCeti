/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.Projection
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Commutators of periodic Fourier multipliers with Lipschitz functions

Let `κ` be an integrable function on `ℝᵈ = EuclideanSpace ℝ d`, and let `π : ℝᵈ → 𝕋ᵈ` be the
projection `TauCeti.UnitAddTorus.proj` onto the torus `𝕋ᵈ = UnitAddTorus d`. The periodic Fourier
multiplier `T` with symbol `n ↦ 𝓕 κ(n)` averages the translates of a function against `κ`:

`T f x = ∫ κ(y) f(x - π y) dy` for almost every `x`,

for every integrable `f` on the torus with values in a complex Banach space
(`TauCeti.UnitAddTorus.ae_eq_integral_smul_sub_proj`). Here the kernel lives on `ℝᵈ`, not on the
torus. This matters for the commutator of `T` with multiplication by a function `a` on the torus
whose lift `a ∘ π` to `ℝᵈ` is `K`-Lipschitz: in

`T (a g) x - a(x) T g x = ∫ (a(x - π y) - a(x)) κ(y) g(x - π y) dy`

the first factor is at most `K ‖y‖`, so Minkowski's integral inequality and the translation
invariance of the volume of the torus give, for `1 ≤ p ≤ ∞`,

`‖T (a g) - a T g‖_p ≤ K (∫ ‖y‖ ‖κ y‖ dy) ‖g‖_p`

(`TauCeti.UnitAddTorus.eLpNorm_sub_smul_le_of_mFourierCoeff_eq`). The first moment of the kernel on
`ℝᵈ` scales like `ε` when `κ` is dilated to the scale `ε`, which is the gain of one derivative for
a frequency localization at frequencies of size `ε⁻¹`. The constant is that of the estimate on
`ℝᵈ`, `TemperedDistribution.eLpNorm_sub_smul_le_of_fourierMultiplierCLM_eq`.

## Main declarations

* `TauCeti.UnitAddTorus.mFourierCoeff_integral_smul_sub_proj`: the Fourier coefficients of
  `x ↦ ∫ κ(y) f(x - π y) dy` are `𝓕 κ(n) f̂(n)`.
* `TauCeti.UnitAddTorus.ae_eq_integral_smul_sub_proj`: an integrable function with the Fourier
  coefficients `𝓕 κ(n) f̂(n)` is that average of translates of `f`.
* `TauCeti.UnitAddTorus.eLpNorm_integral_sub_smul_smul_sub_proj_le`: the `Lᵖ` bound for the
  commutator integral.
* `TauCeti.UnitAddTorus.eLpNorm_sub_smul_le_of_mFourierCoeff_eq`: the commutator estimate for
  periodic Fourier multipliers.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Lemma 2.97 (the
  estimate on `ℝᵈ`).
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  University Press, 1971, Chapter VII, Section 3 (periodic multipliers with symbols on `ℝᵈ`).
-/

public section

noncomputable section

open MeasureTheory Measure Filter Function
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {κ : EuclideanSpace ℝ d → ℂ}

/-! ### Averages of translates over `ℝᵈ` -/

/-- The map `(x, y) ↦ x - π y` from `𝕋ᵈ × ℝᵈ` to the torus is quasi-measure-preserving. -/
private theorem quasiMeasurePreserving_sub_proj :
    QuasiMeasurePreserving (fun z : UnitAddTorus d × EuclideanSpace ℝ d ↦ z.1 - proj z.2)
      (volume.prod volume) volume :=
  .prod_of_left
    (measurable_fst.sub (proj.continuous_toFun.measurable.comp measurable_snd)).aemeasurable
    (.of_forall fun y ↦ (measurePreserving_sub_right volume (proj y)).quasiMeasurePreserving)

/-- For integrable `κ` on `ℝᵈ` and `f` on the torus, `(x, y) ↦ κ(y) f(x - π y)` is integrable on
`𝕋ᵈ × ℝᵈ`. -/
theorem integrable_prod_smul_sub_proj (hκ : Integrable κ) {f : UnitAddTorus d → F}
    (hf : Integrable f) :
    Integrable (fun z : UnitAddTorus d × EuclideanSpace ℝ d ↦ κ z.2 • f (z.1 - proj z.2))
      (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun z : UnitAddTorus d × EuclideanSpace ℝ d ↦
      κ z.2 • f (z.1 - proj z.2)) (volume.prod volume) :=
    hκ.aestronglyMeasurable.comp_snd.smul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_sub_proj)
  refine (integrable_prod_iff' hm).2
    ⟨.of_forall fun y ↦ (hf.comp_sub_right (proj y)).smul (κ y), ?_⟩
  simp only [norm_smul, integral_const_mul, integral_sub_right_eq_self (fun x ↦ ‖f x‖)]
  exact hκ.norm.mul_const _

/-- **Averaging translates over `ℝᵈ` is a periodic Fourier multiplier.** For integrable `κ` on
`ℝᵈ` and `f` on the torus, the Fourier coefficients of `x ↦ ∫ κ(y) f(x - π y) dy` are
`𝓕 κ(n) f̂(n)`. -/
theorem mFourierCoeff_integral_smul_sub_proj [CompleteSpace F] (hκ : Integrable κ)
    {f : UnitAddTorus d → F} (hf : Integrable f) (n : d → ℤ) :
    mFourierCoeff (fun x ↦ ∫ y, κ y • f (x - proj y)) n =
      𝓕 κ (latticePoint n) • mFourierCoeff f n := by
  have hint : Integrable (uncurry fun (x : UnitAddTorus d) (y : EuclideanSpace ℝ d) ↦
      mFourier (-n) x • κ y • f (x - proj y)) (volume.prod volume) :=
    (integrable_prod_smul_sub_proj hκ hf).bdd_smul 1
      ((mFourier (-n)).continuous.comp continuous_fst).aestronglyMeasurable
      (.of_forall fun z ↦ (norm_mFourier_apply _ _).le)
  rw [mFourierCoeff_eq_integral_volume]
  simp_rw [← integral_smul]
  rw [integral_integral_swap hint, Real.fourier_eq, ← integral_smul_const]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  -- The inner integral is a Fourier coefficient of the translate of `f` by `-π y`.
  have h := mFourierCoeff_comp_add f (proj (-y)) n
  simp only [mFourierCoeff_eq_integral_volume, map_neg, ← sub_eq_add_neg] at h
  simp only [smul_comm _ (κ y), integral_smul, h]
  rw [← map_neg, mFourier_proj, inner_neg_left, ← mFourierCoeff_eq_integral_volume, smul_smul,
    Circle.smul_def, smul_eq_mul, mul_comm]

/-- **Periodic multipliers as averages of translates over `ℝᵈ`.** Let `κ` be integrable on `ℝᵈ` and
`f` on the torus. An integrable function `u` with the Fourier coefficients `𝓕 κ(n) f̂(n)` is almost
everywhere `x ↦ ∫ κ(y) f(x - π y) dy`. -/
theorem ae_eq_integral_smul_sub_proj [CompleteSpace F] (hκ : Integrable κ)
    {f u : UnitAddTorus d → F} (hf : Integrable f) (hu : Integrable u)
    (h : ∀ n, mFourierCoeff u n = 𝓕 κ (latticePoint n) • mFourierCoeff f n) :
    u =ᵐ[volume] fun x ↦ ∫ y, κ y • f (x - proj y) :=
  hu.ae_eq_of_forall_mFourierCoeff_eq (integrable_prod_smul_sub_proj hκ hf).integral_prod_left
    fun n ↦ (h n).trans (mFourierCoeff_integral_smul_sub_proj hκ hf n).symm

/-! ### The commutator estimate -/

variable {a : UnitAddTorus d → ℂ} {K : ℝ≥0}

omit [Fintype d] in
/-- A function on the torus with a continuous lift to `EuclideanSpace ℝ d` is continuous. -/
private theorem continuous_of_comp_proj (ha : Continuous fun x ↦ a (proj x)) : Continuous a :=
  continuous_comp_coe_iff.1 <| by
    simpa only [Function.comp_def, proj_eq_coe] using ha.comp (PiLp.continuous_toLp 2 _)

/-- If the lift of `a` to `ℝᵈ` is `K`-Lipschitz, translating `a` by `π y` changes it by at most
`K ‖y‖`. -/
private theorem eNorm_apply_sub_proj_sub_le (ha : LipschitzWith K fun x ↦ a (proj x))
    (x : UnitAddTorus d) (y : EuclideanSpace ℝ d) : ‖a (x - proj y) - a x‖ₑ ≤ K * ‖y‖ₑ := by
  obtain ⟨x, rfl⟩ := proj_surjective x
  simpa [eDist_eq_eNorm_sub] using ha.edist_le_mul (x - y) x

/-- **The commutator integral on `Lᵖ` of the torus.** If the lift of `a : 𝕋ᵈ → ℂ` to `ℝᵈ` is
`K`-Lipschitz, then for `1 ≤ p ≤ ∞`,
`‖∫ (a(· - π y) - a(·)) κ(y) g(· - π y) dy‖_p ≤ K (∫ ‖y‖ ‖κ y‖ dy) ‖g‖_p`. This is the bound of
`MeasureTheory.eLpNorm_integral_sub_smul_smul_le` for a kernel on `ℝᵈ` acting on functions on the
torus. -/
theorem eLpNorm_integral_sub_smul_smul_sub_proj_le (ha : LipschitzWith K fun x ↦ a (proj x))
    (hκ : AEStronglyMeasurable κ) {g : UnitAddTorus d → F} (hg : AEStronglyMeasurable g)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y, (a (x - proj y) - a x) • κ y • g (x - proj y)) p volume ≤
      K * (∫⁻ y, ‖y‖ₑ * ‖κ y‖ₑ) * eLpNorm g p volume := by
  have hac : Continuous a := continuous_of_comp_proj ha.continuous
  have hsub : Continuous fun z : UnitAddTorus d × EuclideanSpace ℝ d ↦ z.1 - proj z.2 :=
    continuous_fst.sub (proj.continuous_toFun.comp continuous_snd)
  have hg' : AEStronglyMeasurable (fun z : UnitAddTorus d × EuclideanSpace ℝ d ↦
      g (z.1 - proj z.2)) (volume.prod volume) :=
    hg.comp_quasiMeasurePreserving quasiMeasurePreserving_sub_proj
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ∫ y, (a (x - proj y) - a x) • κ y • g (x - proj y)) volume :=
    AEStronglyMeasurable.integral_prod_right'
      (((hac.comp hsub).sub (hac.comp continuous_fst)).aestronglyMeasurable.smul
        (hκ.comp_snd.smul hg'))
  calc eLpNorm (fun x ↦ ∫ y, (a (x - proj y) - a x) • κ y • g (x - proj y)) p volume
      ≤ eLpNorm (fun x ↦ ∫⁻ y, K * (‖y‖ₑ * ‖κ y‖ₑ) * ‖g (x - proj y)‖ₑ) p volume := by
        refine eLpNorm_mono_eNorm hmeas fun x ↦ ?_
        rw [eNorm_eq_self]
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
        rw [eNorm_smul, eNorm_smul, ← mul_assoc, ← mul_assoc]
        gcongr
        exact eNorm_apply_sub_proj_sub_le ha x y
    _ ≤ (∫⁻ y, K * (‖y‖ₑ * ‖κ y‖ₑ)) * eLpNorm g p volume := by
        refine eLpNorm_lintegral_mul_le_of_eLpNorm_le
          ((measurable_eNorm.aemeasurable.mul hκ.eNorm).const_mul _) hg'.eNorm hp
          (.of_forall fun y ↦ ?_)
        -- Translations of the torus preserve the `Lᵖ` norm.
        have hy := measurePreserving_sub_right (volume : Measure (UnitAddTorus d)) (proj y)
        exact ((eLpNorm_eNorm _ (hg.comp_measurePreserving hy)).trans
          (eLpNorm_comp_measurePreserving hg hy)).le
    _ = K * (∫⁻ y, ‖y‖ₑ * ‖κ y‖ₑ) * eLpNorm g p volume := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]

/-- **The commutator of a periodic Fourier multiplier with a Lipschitz function.** Let `κ` be
integrable on `ℝᵈ`, let `a : 𝕋ᵈ → ℂ` have a `K`-Lipschitz lift to `ℝᵈ`, and let `g` be integrable
on the torus. If the integrable functions `u` and `w` represent `T g` and `T (a g)`, where `T` is
the periodic Fourier multiplier with symbol `n ↦ 𝓕 κ(n)`, then for `1 ≤ p ≤ ∞`,
`‖T (a g) - a T g‖_p ≤ K (∫ ‖y‖ ‖κ y‖ dy) ‖g‖_p`. -/
theorem eLpNorm_sub_smul_le_of_mFourierCoeff_eq [CompleteSpace F]
    (ha : LipschitzWith K fun x ↦ a (proj x)) (hκ : Integrable κ) {g u w : UnitAddTorus d → F}
    (hg : Integrable g) (hu : Integrable u) (hw : Integrable w)
    (hug : ∀ n, mFourierCoeff u n = 𝓕 κ (latticePoint n) • mFourierCoeff g n)
    (hwg : ∀ n, mFourierCoeff w n =
      𝓕 κ (latticePoint n) • mFourierCoeff (fun x ↦ a x • g x) n)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ w x - a x • u x) p volume ≤
      K * (∫⁻ y, ‖y‖ₑ * ‖κ y‖ₑ) * eLpNorm g p volume := by
  -- The torus is compact, so the Lipschitz function `a` is bounded and `a g` is integrable.
  have hac : Continuous a := continuous_of_comp_proj ha.continuous
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hac.continuousOn
  have hag : Integrable fun x ↦ a x • g x :=
    hg.bdd_smul M hac.aestronglyMeasurable (.of_forall fun x ↦ hM x (Set.mem_univ x))
  refine (eLpNorm_congr_ae ?_).trans_le
    (eLpNorm_integral_sub_smul_smul_sub_proj_le ha hκ.aestronglyMeasurable
      hg.aestronglyMeasurable hp)
  filter_upwards [ae_eq_integral_smul_sub_proj hκ hg hu hug,
    ae_eq_integral_smul_sub_proj hκ hag hw hwg,
    (integrable_prod_smul_sub_proj hκ hg).prod_right_ae,
    (integrable_prod_smul_sub_proj hκ hag).prod_right_ae] with x hux hwx hgx hagx
  rw [hux, hwx, ← integral_smul]
  refine (integral_sub hagx (hgx.smul (a x))).symm.trans
    (integral_congr_ae (.of_forall fun y ↦ ?_))
  simp only [Pi.smul_apply, sub_smul, smul_comm (κ y) (a _)]

end TauCeti.UnitAddTorus
