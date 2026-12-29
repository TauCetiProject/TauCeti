/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Duality
public import TauCeti.Probability.Martingale.Transform.OperatorField.Adjoint
import TauCeti.MeasureTheory.Function.ConditionalExpectation.LpOperator
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField
import TauCeti.MeasureTheory.Function.Lp.BochnerDual.OperatorNorm
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.Probability.Martingale.Convergence.Generated
import TauCeti.Probability.Martingale.Transform.OperatorField.FiniteTestDuality
import TauCeti.Probability.Martingale.Transform.OperatorField.Lp.Extension

/-!
# The adjoint of a martingale transform on `Lᵖ`

Let `ℱ` be a filtration indexed by `ℤ` on whose levels the measure is σ-finite, and let
`1 < p, q < ∞` be conjugate exponents. The martingale transform with coefficients
`z : Ω → E →L[ℝ] Y` and `v : ℤ → Ω → E →L[ℝ] Y` acts on *finite tests*, the martingales on a cover
(`TauCeti.MartingaleOnCover`) that are constant up to a time `a` and from a time `b` on, by

`T f = z (f a) + ∑_{a < j ≤ b} v j (f j - f (j - 1))`

(`TauCeti.martingaleTransform`). The pointwise adjoint transform `T*` has the coefficients
`ℓ ↦ ℓ ∘ z` and `ℓ ↦ ℓ ∘ v j` and acts on finite tests with values in the dual of `Y`. A bound on
finite tests extends either transform to a bounded operator on the whole Bochner space, `Lᵖ(Ω; E)`
for `T` and `L^q(Ω; Y⋆)` for `T*`, that factors through the relative conditional expectation on
`ℱ₊ = ⨆ j, ℱ j` (`TauCeti.exists_Lp_extension_martingaleTransform`). This file identifies the
second extension with the restriction of the Banach adjoint of the first.

* `TauCeti.bochnerDualMap_apply_eq_of_ae_eq_martingaleTransform_adjoint`: the extensions satisfy
  `∫ ⟪T* g, f⟫ = ∫ ⟪g, T f⟫` for all `g ∈ L^q(Ω; Y⋆)` and `f ∈ Lᵖ(Ω; E)`.
* `TauCeti.norm_eq_of_ae_eq_martingaleTransform_adjoint`: the extensions have the same operator
  norm. If the filtration generates the σ-algebra of `Ω`, agreement with the two transforms on
  finite tests is enough (`TauCeti.norm_eq_of_ae_eq_martingaleTransform_adjoint_of_iSup_eq`).
* `TauCeti.exists_Lp_extension_martingaleTransform_adjoint`: a bound for `T` on finite tests in
  `Lᵖ` gives both extensions, with this pairing and equal norms, when the adjoint coefficients have
  strongly measurable orbits. The bound for `T*` comes from
  `TauCeti.forall_finiteTest_eLpNorm_martingaleTransform_adjoint_le_iff`.

Neither fibre is assumed reflexive, and the dual of `Y` need not have the Radon–Nikodým property,
so `L^q(Ω; Y⋆)` may be a proper subspace of the dual of `Lᵖ(Ω; Y)`.

## Implementation notes

The pairing holds on finite tests by
`TauCeti.integral_martingaleTransform_adjoint_pairing_of_memLp`, after extending both tests to a
common window. Continuous maps that agree on finite tests agree at all `ℱ₊`-measurable functions
(`TauCeti.eq_of_forall_finiteTest`), so the pairing holds for `ℱ₊`-measurable `f` and `g`. General
`f` and `g` are replaced by their relative conditional expectations on `ℱ₊`. To see that this
changes neither `∫ ⟪T* g, f⟫` nor `∫ ⟪g, T f⟫`, it is again enough to let the operator act on a
finite test. The transform `T f` of a finite test is `ℱ₊`-measurable. The adjoint coefficients are
not assumed measurable for the dual norm, so for `T* g` only the scalar functions
`ω ↦ (T* g) ω x` are `ℱ₊`-measurable, which is enough by
`TauCeti.bochnerDualMap_apply_eq_of_isRelativeCondExp`. The norms agree because `L^q(Ω; Y⋆)` norms
`Lᵖ(Ω; Y)` and `Lᵖ(Ω; E)` norms `L^q(Ω; E⋆)` (`TauCeti.norm_eq_of_bochnerDualMap_apply_eq`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.5.a, especially Proposition 3.5.5.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {p q : ℝ≥0∞}

omit [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
/-- The orbits of the adjoint transform of a dual-valued martingale are measurable for
`⨆ j, ℱ j`, although the adjoint coefficients need not be measurable for the dual norm. -/
private theorem stronglyMeasurable_martingaleTransform_adjoint_apply
    (hz : ∀ x, StronglyMeasurable[⨆ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[⨆ j, ℱ j] fun ω ↦ v j ω x)
    {g : ℤ → Ω → StrongDual ℝ Y} (hg : MartingaleOnCover g ℱ μ) (a b : ℤ) (x : E) :
    StronglyMeasurable[⨆ j, ℱ j] fun ω ↦
      martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b ω x := by
  have hgm (j : ℤ) : StronglyMeasurable[⨆ j, ℱ j] (g j) :=
    (hg.stronglyAdapted j).mono (le_iSup ℱ j)
  simp only [martingaleTransform_apply, _root_.add_apply, _root_.sum_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
  exact ((hgm a).clm_apply (hz x)).add (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
    ((hgm j).sub (hgm (j - 1))).clm_apply (hv j x))

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
  {T : Lp E p μ →L[ℝ] Lp Y p μ} {T' : Lp (StrongDual ℝ Y) q μ →L[ℝ] Lp (StrongDual ℝ E) q μ}

/-- The adjoint pairing of the extended transforms on the terminal values of two finite tests, whose
windows may differ. -/
private theorem bochnerDualMap_apply_of_finiteTest
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hT : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → ∀ u : Lp E p μ,
      u =ᵐ[μ] f b → T u =ᵐ[μ] martingaleTransform z v a f b)
    (hT' : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → StrongDual ℝ Y⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → ∀ w : Lp (StrongDual ℝ Y) q μ,
      w =ᵐ[μ] g b → T' w =ᵐ[μ] martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b)
    {a b : ℤ} (hab : a ≤ b) {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ)
    (hfa : ∀ j ≤ a, f j = f a) (hfb : ∀ j, b ≤ j → f j = f b) {u : Lp E p μ} (hu : u =ᵐ[μ] f b)
    {c d : ℤ} {g : ℤ → Ω → StrongDual ℝ Y} (hg : MartingaleOnCover g ℱ μ)
    (hgc : ∀ j ≤ c, g j = g c) (hgd : ∀ j, d ≤ j → g j = g d) {w : Lp (StrongDual ℝ Y) q μ}
    (hw : w =ᵐ[μ] g d) :
    bochnerDualMap ℝ E μ p q (T' w) u = bochnerDualMap ℝ Y μ p q w (T u) := by
  have : p.HolderConjugate q := .symm
  -- Both tests are finite tests on the common window `[min a c, max b d]`.
  have hst : min a c ≤ max b d := (min_le_left a c).trans (hab.trans (le_max_left b d))
  have hut : u =ᵐ[μ] f (max b d) := hu.trans (.of_eq (hfb _ (le_max_left b d)).symm)
  have hwt : w =ᵐ[μ] g (max b d) := hw.trans (.of_eq (hgd _ (le_max_right b d)).symm)
  have hTu := hT hst hf
    (fun j hj ↦ (hfa j (hj.trans (min_le_left a c))).trans (hfa _ (min_le_left a c)).symm)
    (fun j hj ↦ (hfb j ((le_max_left b d).trans hj)).trans (hfb _ (le_max_left b d)).symm) u hut
  have hTw := hT' hst hg
    (fun j hj ↦ (hgc j (hj.trans (min_le_right a c))).trans (hgc _ (min_le_right a c)).symm)
    (fun j hj ↦ (hgd j ((le_max_right b d).trans hj)).trans (hgd _ (le_max_right b d)).symm) w hwt
  rw [bochnerDualMap_apply_of_ae_eq hTw hut, bochnerDualMap_apply_of_ae_eq hwt hTu]
  exact (integral_martingaleTransform_adjoint_pairing_of_memLp hf hg hst
    ((memLp_congr_ae hut).1 (Lp.memLp u)) ((memLp_congr_ae hwt).1 (Lp.memLp w))
    (fun x ↦ (hz x).mono (iInf_le _ _)) hzC (fun j _ ↦ hv j) fun j _ ↦ hvC j).symm

/-- **The adjoint of a martingale transform on `Lᵖ`.** Let `1 < p, q < ∞` be conjugate exponents and
let the orbits of `z` be strongly measurable for the tail σ-algebra and those of each `v j` at time
`j - 1`, with essential bounds `‖z ω x‖ ≤ C ‖x‖` and `‖v j ω x‖ ≤ C_j ‖x‖`. Let `T` and `T'` be
continuous linear operators on `Lᵖ(Ω; E)` and `L^q(Ω; Y⋆)` that agree on finite tests with the
martingale transform and with the transform with the pointwise adjoint coefficients, and that
factor through the relative conditional expectation on `⨆ j, ℱ j`. Then
`∫ ⟪T' g, f⟫ = ∫ ⟪g, T f⟫` for all `f ∈ Lᵖ(Ω; E)` and `g ∈ L^q(Ω; Y⋆)`: the operator `T'` is the
restriction of the Banach adjoint of `T`. No measurability of the adjoint coefficients is needed. -/
theorem bochnerDualMap_apply_eq_of_ae_eq_martingaleTransform_adjoint (hp : 1 < p)
    (hp_top : p ≠ ∞) (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hT : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → ∀ u : Lp E p μ,
      u =ᵐ[μ] f b → T u =ᵐ[μ] martingaleTransform z v a f b)
    (hT₀ : ∀ u w : Lp E p μ, IsRelativeCondExp (iSup_le ℱ.le) μ u w → T u = T w)
    (hT' : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → StrongDual ℝ Y⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → ∀ w : Lp (StrongDual ℝ Y) q μ,
      w =ᵐ[μ] g b → T' w =ᵐ[μ] martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b)
    (hT'₀ : ∀ u w : Lp (StrongDual ℝ Y) q μ, IsRelativeCondExp (iSup_le ℱ.le) μ u w →
      T' u = T' w)
    (g : Lp (StrongDual ℝ Y) q μ) (f : Lp E p μ) :
    bochnerDualMap ℝ E μ p q (T' g) f = bochnerDualMap ℝ Y μ p q g (T f) := by
  have : SigmaFinite (μ.trim (iSup_le ℱ.le)) := sigmaFiniteTrim_mono _ (le_iSup ℱ 0)
  have hq : 1 < q := (Fact.out : 1 ≤ q).lt_of_ne'
    ((ENNReal.HolderConjugate.ne_top_iff_ne_one p q).1 hp_top)
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  have hz₁ (x : E) : StronglyMeasurable[⨆ j, ℱ j] fun ω ↦ z ω x :=
    (hz x).mono ((iInf_le _ 0).trans (le_iSup ℱ 0))
  have hv₁ (j : ℤ) (x : E) : StronglyMeasurable[⨆ j, ℱ j] fun ω ↦ v j ω x :=
    (hv j x).mono (le_iSup ℱ (j - 1))
  -- Replace `f` and `g` by their relative conditional expectations `u` and `w` on `⨆ j, ℱ j`,
  -- which are limits of terminal values of finite tests.
  set u := relativeCondExpLpCLM ℝ p (iSup_le ℱ.le) f
  set w := relativeCondExpLpCLM ℝ q (iSup_le ℱ.le) g
  have hu : IsRelativeCondExp (iSup_le ℱ.le) μ f u := isRelativeCondExp_relativeCondExpLpCLM _ f
  have hw : IsRelativeCondExp (iSup_le ℱ.le) μ g w := isRelativeCondExp_relativeCondExpLpCLM _ g
  -- The pairing of `T' w` with `f`, by density of finite tests in both variables.
  have hpair : bochnerDualMap ℝ E μ p q (T' w) f = bochnerDualMap ℝ Y μ p q w (T u) := by
    refine eq_of_forall_finiteTest hq hq_top (S := fun w ↦ bochnerDualMap ℝ E μ p q (T' w) f)
      (T := fun w ↦ bochnerDualMap ℝ Y μ p q w (T u)) (by fun_prop) (by fun_prop)
      (fun c d hcd g hg hgc hgd w hwg ↦ ?_) hw.aestronglyMeasurable
    rw [← bochnerDualMap_apply_eq_of_isRelativeCondExp
      (stronglyMeasurable_martingaleTransform_adjoint_apply hz₁ hv₁ hg c d)
      (hT' hcd hg hgc hgd w hwg) hu]
    exact eq_of_forall_finiteTest hp hp_top (S := fun u ↦ bochnerDualMap ℝ E μ p q (T' w) u)
      (T := fun u ↦ bochnerDualMap ℝ Y μ p q w (T u)) (by fun_prop) (by fun_prop)
      (fun a b hab f hf hfa hfb u huf ↦ bochnerDualMap_apply_of_finiteTest hz hzC hv hvC hT hT'
        hab hf hfa hfb huf hg hgc hgd hwg) hu.aestronglyMeasurable
  -- On finite tests `T u` is measurable for `⨆ j, ℱ j`, so it pairs equally with `g` and `w`.
  have hcond : bochnerDualMap ℝ Y μ p q w (T u) = bochnerDualMap ℝ Y μ p q g (T u) := by
    refine eq_of_forall_finiteTest hp hp_top (S := fun u ↦ bochnerDualMap ℝ Y μ p q w (T u))
      (T := fun u ↦ bochnerDualMap ℝ Y μ p q g (T u)) (by fun_prop) (by fun_prop)
      (fun a b hab f hf hfa hfb u huf ↦ ?_) hu.aestronglyMeasurable
    have hTu : AEStronglyMeasurable[⨆ j, ℱ j] (T u) μ :=
      ((stronglyMeasurable_martingaleTransform (fun j _ ↦ hf.stronglyAdapted j) hab
        (fun x ↦ (hz x).mono (iInf_le _ a)) fun j _ x ↦ (hv j x).mono (ℱ.mono (by omega))).mono
          (le_iSup ℱ b)).aestronglyMeasurable.congr (hT hab hf hfa hfb u huf).symm
    have h := hw.bilin_of_aestronglyMeasurable_right (.id ℝ (StrongDual ℝ Y)) hTu
      ((Lp.memLp g).sigmaIntegrable (iSup_le ℱ.le) Fact.out)
    simpa [bochnerDualMap_apply] using h.setIntegral_eq_of_integrableOn .univ
      ((Lp.memLp g).integrable_apply (Lp.memLp (T u))).integrableOn
  rw [hT'₀ g w hw, hpair, hcond, hT₀ f u hu]

/-- **The transform and its adjoint have equal operator norms.** Under the hypotheses of
`TauCeti.bochnerDualMap_apply_eq_of_ae_eq_martingaleTransform_adjoint`, the extension `T` of the
martingale transform to `Lᵖ(Ω; E)` and the extension `T'` of the transform with the pointwise
adjoint coefficients to `L^q(Ω; Y⋆)` satisfy `‖T'‖ = ‖T‖`. -/
theorem norm_eq_of_ae_eq_martingaleTransform_adjoint (hp : 1 < p) (hp_top : p ≠ ∞)
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hT : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → ∀ u : Lp E p μ,
      u =ᵐ[μ] f b → T u =ᵐ[μ] martingaleTransform z v a f b)
    (hT₀ : ∀ u w : Lp E p μ, IsRelativeCondExp (iSup_le ℱ.le) μ u w → T u = T w)
    (hT' : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → StrongDual ℝ Y⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → ∀ w : Lp (StrongDual ℝ Y) q μ,
      w =ᵐ[μ] g b → T' w =ᵐ[μ] martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b)
    (hT'₀ : ∀ u w : Lp (StrongDual ℝ Y) q μ, IsRelativeCondExp (iSup_le ℱ.le) μ u w →
      T' u = T' w) :
    ‖T'‖ = ‖T‖ :=
  norm_eq_of_bochnerDualMap_apply_eq (.inl hp.ne') (.inl hp_top)
    (bochnerDualMap_apply_eq_of_ae_eq_martingaleTransform_adjoint hp hp_top hz hzC hv hvC hT hT₀
      hT' hT'₀)

/-- **Equal operator norms for a generating filtration.** Let `1 < p, q < ∞` be conjugate exponents
and let the filtration generate the σ-algebra of `Ω`. Let the orbits of `z` be strongly measurable
for the tail σ-algebra and those of each `v j` at time `j - 1`, with essential bounds. If continuous
linear operators `T` on `Lᵖ(Ω; E)` and `T'` on `L^q(Ω; Y⋆)` agree on finite tests with the
martingale transform and with the transform with the pointwise adjoint coefficients, then
`‖T'‖ = ‖T‖`. -/
theorem norm_eq_of_ae_eq_martingaleTransform_adjoint_of_iSup_eq (hgen : ⨆ j, ℱ j = m)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hT : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → ∀ u : Lp E p μ,
      u =ᵐ[μ] f b → T u =ᵐ[μ] martingaleTransform z v a f b)
    (hT' : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → StrongDual ℝ Y⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → ∀ w : Lp (StrongDual ℝ Y) q μ,
      w =ᵐ[μ] g b → T' w =ᵐ[μ] martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b) :
    ‖T'‖ = ‖T‖ := by
  have : SigmaFinite (μ.trim (iSup_le ℱ.le)) := sigmaFiniteTrim_mono _ (le_iSup ℱ 0)
  -- Every class is measurable for `⨆ j, ℱ j = m`, so it is its own relative conditional
  -- expectation there.
  refine norm_eq_of_ae_eq_martingaleTransform_adjoint hp hp_top hz hzC hv hvC hT
    (fun u w hw ↦ congrArg T (hw.eq_of_aestronglyMeasurable ?_).symm) hT'
    fun u w hw ↦ congrArg T' (hw.eq_of_aestronglyMeasurable ?_).symm
  all_goals
    rw [hgen]
    exact Lp.aestronglyMeasurable u

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- **Extending a martingale transform together with its adjoint.** Let `1 < p, q < ∞` be conjugate
exponents and let the orbits of `z` be strongly measurable for the tail σ-algebra and those of each
`v j` at time `j - 1`, with essential bounds `‖z ω x‖ ≤ C ‖x‖` and `‖v j ω x‖ ≤ C_j ‖x‖`. Let the
orbits `ω ↦ ℓ ∘ z ω` and `ω ↦ ℓ ∘ v j ω` of the adjoint coefficients be strongly measurable for the
tail σ-algebra and at time `j`. Suppose that `‖T f‖_p ≤ K ‖f b‖_p` for every finite test `f`. Then
there are continuous linear operators `T` on `Lᵖ(Ω; E)` and `T'` on `L^q(Ω; Y⋆)` such that

* `T` and `T'` agree on finite tests with the martingale transform and with the transform with the
  pointwise adjoint coefficients, and factor through the relative conditional expectation on
  `⨆ j, ℱ j`; these two properties determine each operator
  (`TauCeti.exists_Lp_extension_martingaleTransform`);
* `∫ ⟪T' g, f⟫ = ∫ ⟪g, T f⟫` for all `f ∈ Lᵖ(Ω; E)` and `g ∈ L^q(Ω; Y⋆)`;
* `‖T'‖ = ‖T‖ ≤ K`. -/
theorem exists_Lp_extension_martingaleTransform_adjoint [CompleteSpace Y] [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hz' : ∀ l : StrongDual ℝ Y, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ l.comp (z ω))
    (hv' : ∀ j (l : StrongDual ℝ Y), StronglyMeasurable[ℱ j] fun ω ↦ l.comp (v j ω)) {K : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → MemLp (f b) p μ →
      eLpNorm (martingaleTransform z v a f b) p μ ≤ K * eLpNorm (f b) p μ) :
    ∃ (T : Lp E p μ →L[ℝ] Lp Y p μ)
      (T' : Lp (StrongDual ℝ Y) q μ →L[ℝ] Lp (StrongDual ℝ E) q μ),
      ((∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
          (∀ j ≤ a, f j =ᵐ[μ] f a) → (∀ j, b ≤ j → f j =ᵐ[μ] f b) → ∀ u : Lp E p μ,
          u =ᵐ[μ] f b → T u =ᵐ[μ] martingaleTransform z v a f b) ∧
        ∀ u w : Lp E p μ, IsRelativeCondExp (iSup_le ℱ.le) μ u w → T u = T w) ∧
      ((∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → StrongDual ℝ Y⦄, MartingaleOnCover g ℱ μ →
          (∀ j ≤ a, g j =ᵐ[μ] g a) → (∀ j, b ≤ j → g j =ᵐ[μ] g b) →
          ∀ w : Lp (StrongDual ℝ Y) q μ, w =ᵐ[μ] g b →
          T' w =ᵐ[μ] martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
            (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b) ∧
        ∀ u w : Lp (StrongDual ℝ Y) q μ, IsRelativeCondExp (iSup_le ℱ.le) μ u w →
          T' u = T' w) ∧
      (∀ (g : Lp (StrongDual ℝ Y) q μ) (f : Lp E p μ),
        bochnerDualMap ℝ E μ p q (T' g) f = bochnerDualMap ℝ Y μ p q g (T f)) ∧
      ‖T'‖ = ‖T‖ ∧ ‖T‖ ≤ K := by
  have hq : 1 < q := (Fact.out : 1 ≤ q).lt_of_ne'
    ((ENNReal.HolderConjugate.ne_top_iff_ne_one p q).1 hp_top)
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).2 hp.ne'
  have : p.HolderConjugate q := .symm
  obtain ⟨T, hT, hT₀, -, hTK, -⟩ := exists_Lp_extension_martingaleTransform hp hp_top hK
  obtain ⟨T', hT', hT'₀, -⟩ := exists_Lp_extension_martingaleTransform hq hq_top
    ((forall_finiteTest_eLpNorm_martingaleTransform_adjoint_le_iff hp hp_top hz hzC hv hvC hz'
      hv').2 hK)
  have hpair := bochnerDualMap_apply_eq_of_ae_eq_martingaleTransform_adjoint hp hp_top hz hzC hv hvC
    (fun _ _ hab _ hf hfa hfb ↦ hT hab hf (fun j hj ↦ .of_eq (hfa j hj))
      fun j hj ↦ .of_eq (hfb j hj)) hT₀
    (fun _ _ hab _ hg hga hgb ↦ hT' hab hg (fun j hj ↦ .of_eq (hga j hj))
      fun j hj ↦ .of_eq (hgb j hj)) hT'₀
  exact ⟨T, T', ⟨hT, hT₀⟩, ⟨hT', hT'₀⟩, hpair,
    norm_eq_of_bochnerDualMap_apply_eq (.inl hp.ne') (.inl hp_top) hpair, hTK⟩

end TauCeti
