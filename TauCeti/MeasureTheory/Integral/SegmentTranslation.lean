/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integration along translated unit segments

Let `E` be a finite-dimensional real vector space with an additive Haar measure `μ`, and fix a
direction `h : E`. This file studies the map `(x, r) ↦ x + r • h` from `E × (0, 1]`, which moves
a point along the unit segment `x + [0, 1] h`, with the product of `μ` and Lebesgue measure on
`(0, 1]`.

These are the measure-theoretic ingredients of the fundamental theorem of calculus along lines
for weak derivatives: the map does not charge null sets, it preserves integrability of
translates, and Fubini's theorem with translation invariance moves a segment average from a
scalar function `φ` onto `g`.

## Main declarations

* `TauCeti.quasiMeasurePreserving_add_smul_prod`: the map lands in `t` without charging null sets
  when the segments starting in `s` lie in `t`.
* `MeasureTheory.Integrable.comp_add_smul_prod`: integrability along the unit segment.
* `MeasureTheory.AEStronglyMeasurable.integrable_smul_comp_add_smul_prod`,
  `Continuous.integrable_comp_sub_smul_smul_prod`: joint integrability of
  `ψ x • g (x + r • h)` and `φ (y - r • h) • g y` for `g` locally integrable on a set containing
  the swept-out segments.
* `IsLocallyClosed.locallyIntegrableOn_setIntegral_comp_add_smul`: the integral of `g` along the
  segments is locally integrable.
* `Continuous.integral_intervalIntegral_comp_sub_smul_smul`: the Fubini identity
  `∫ (∫ r in 0..1, φ (y - r • h)) • g y dy = ∫ φ x • (∫ r in (0, 1], g (x + r • h)) dx`.
-/

public section

noncomputable section

open MeasureTheory Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {h : E}

/-- Pairing an increment with a scalar function transfers the translation to the scalar
function with the opposite step. Only the two endpoint pairings need to be integrable. -/
theorem MeasureTheory.Integrable.integral_smul_comp_add_sub_eq {G : Type*}
    [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd G] {ν : Measure G} [ν.IsAddRightInvariant] {f : G → F} {φ : G → ℝ} {v : G}
    (h₀ : Integrable (fun y => φ y • f y) ν)
    (h₁ : Integrable (fun y => φ (y - v) • f y) ν) :
    ∫ x, φ x • (f (x + v) - f x) ∂ν = ∫ y, (φ (y - v) - φ y) • f y ∂ν := by
  have h₂ : Integrable (fun x => φ x • f (x + v)) ν := by
    simpa using h₁.comp_add_right v
  simp only [smul_sub, sub_smul]
  rw [integral_sub h₂ h₀, integral_sub h₁ h₀]
  congr 1
  simpa using integral_add_right_eq_self (μ := ν) (fun y => φ (y - v) • f y) v

namespace TauCeti

/-- Moving the points of `s` along the segment `[0, 1] h` lands in `t` without charging null
sets, as a map from the product of `μ` on `s` and Lebesgue measure on `(0, 1]`. -/
theorem quasiMeasurePreserving_add_smul_prod {s t : Set E}
    (hst : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (· + r • h) s t) :
    QuasiMeasurePreserving (fun z : E × ℝ => z.1 + z.2 • h)
      ((μ.restrict s).prod (volume.restrict (Ioc (0 : ℝ) 1))) (μ.restrict t) := by
  refine .prod_of_left (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact ((measurePreserving_add_right μ (r • h)).restrict_preimage_emb
    (measurableEmbedding_addRight _) t).quasiMeasurePreserving.mono_left
    (Measure.restrict_mono_set μ
      (hst r (Ioc_subset_Icc_self hr)).subset_preimage).absolutelyContinuous

end TauCeti

omit [NormedSpace ℝ F] in
/-- An integrable function stays integrable along the segment `[0, 1] h`, jointly in the point and
the parameter. -/
theorem MeasureTheory.Integrable.comp_add_smul_prod {k : E → F} (hk : Integrable k μ) (h : E) :
    Integrable (fun z : E × ℝ => k (z.1 + z.2 • h))
      (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  have hm : AEStronglyMeasurable (fun z : E × ℝ => k (z.1 + z.2 • h))
      (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    hk.aestronglyMeasurable.comp_quasiMeasurePreserving (.prod_of_left (by fun_prop)
      (.of_forall fun r => (measurePreserving_add_right μ (r • h)).quasiMeasurePreserving))
  have hnorm : (fun r : ℝ => ∫ x, ‖k (x + r • h)‖ ∂μ) = fun _ => ∫ x, ‖k x‖ ∂μ :=
    funext fun r => integral_add_right_eq_self (fun x => ‖k x‖) (r • h)
  refine (integrable_prod_iff' hm).2 ⟨.of_forall fun r => hk.comp_add_right (r • h), ?_⟩
  simp only [hnorm]
  exact integrable_const _

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [NormedSpace ℝ F] in
/-- The restriction of `g` to the compact set swept out by `K` along the segment `[0, 1] h` is
integrable when that set lies in a set `t` on which `g` is locally integrable. -/
theorem IsCompact.integrable_indicator_image_add_smul {t K : Set E} (hK : IsCompact K)
    (hKt : ∀ x ∈ K, ∀ r ∈ Icc (0 : ℝ) 1, x + r • h ∈ t) (hg : LocallyIntegrableOn g t μ) :
    Integrable (((fun z : E × ℝ => z.1 + z.2 • h) '' (K ×ˢ Icc 0 1)).indicator g) μ :=
  have hK' : IsCompact ((fun z : E × ℝ => z.1 + z.2 • h) '' (K ×ˢ Icc 0 1)) :=
    (hK.prod isCompact_Icc).image (by fun_prop)
  (integrable_indicator_iff hK'.measurableSet).2 (hg.integrableOn_compact_subset
    (by rintro _ ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩; exact hKt x hx r hr) hK')

/-- Let `ψ` be bounded and vanish outside a compact set `K` whose segments `K + [0, 1] h` lie in
`t`. Then `(x, r) ↦ ψ x • g (x + r • h)` is integrable for every `g` locally integrable on `t`. -/
theorem MeasureTheory.AEStronglyMeasurable.integrable_smul_comp_add_smul_prod {ψ : E → ℝ}
    (hψ : AEStronglyMeasurable ψ μ) {C : ℝ} (hψC : ∀ x, ‖ψ x‖ ≤ C) {t K : Set E} (hK : IsCompact K)
    (hψK : ∀ x ∉ K, ψ x = 0)
    (hKt : ∀ x ∈ K, ∀ r ∈ Icc (0 : ℝ) 1, x + r • h ∈ t) (hg : LocallyIntegrableOn g t μ) :
    Integrable (fun z : E × ℝ => ψ z.1 • g (z.1 + z.2 • h))
      (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  set K' := (fun z : E × ℝ => z.1 + z.2 • h) '' (K ×ˢ Icc 0 1)
  have hk : Integrable (K'.indicator g) μ := hK.integrable_indicator_image_add_smul hKt hg
  refine ((hk.comp_add_smul_prod h).bdd_smul C
    (hψ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    (.of_forall fun z => hψC z.1)).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
    with z hz
  simp only [Pi.smul_apply', Function.comp_apply]
  by_cases hz1 : z.1 ∈ K
  · rw [indicator_of_mem (⟨z, ⟨hz1, Ioc_subset_Icc_self hz⟩, rfl⟩ : z.1 + z.2 • h ∈ K')]
  · simp [hψK _ hz1]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Let `φ` be continuous with compact support whose segments `tsupport φ + [0, 1] h` lie in `t`.
Then `(y, r) ↦ φ (y - r • h) • g y` is integrable for every `g` locally integrable on `t`. -/
theorem Continuous.integrable_comp_sub_smul_smul_prod {φ : E → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {t : Set E}
    (hKt : ∀ x ∈ tsupport φ, ∀ r ∈ Icc (0 : ℝ) 1, x + r • h ∈ t)
    (hg : LocallyIntegrableOn g t μ) :
    Integrable (fun z : E × ℝ => φ (z.1 - z.2 • h) • g z.1)
      (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  set K' := (fun z : E × ℝ => z.1 + z.2 • h) '' (tsupport φ ×ˢ Icc 0 1)
  have hk : Integrable (K'.indicator g) μ :=
    hφc.isCompact.integrable_indicator_image_add_smul hKt hg
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  refine ((hk.comp_fst _).bdd_smul C
    (hφ.comp (by fun_prop : Continuous fun z : E × ℝ => z.1 - z.2 • h)).aestronglyMeasurable
    (.of_forall fun z => hC _)).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
    with z hz
  simp only [Pi.smul_apply', Function.comp_apply]
  by_cases hz1 : z.1 - z.2 • h ∈ tsupport φ
  · rw [indicator_of_mem (⟨(z.1 - z.2 • h, z.2), ⟨hz1, Ioc_subset_Icc_self hz⟩,
      sub_add_cancel _ _⟩ : z.1 ∈ K')]
  · simp [image_eq_zero_of_notMem_tsupport hz1]

/-- The integral of `g` along the segments `x + [0, 1] h` is locally integrable on a locally
closed set `s` whose segments lie in a set `t` on which `g` is locally integrable. -/
theorem IsLocallyClosed.locallyIntegrableOn_setIntegral_comp_add_smul {s t : Set E}
    (hs : IsLocallyClosed s)
    (hst : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (· + r • h) s t) (hg : LocallyIntegrableOn g t μ) :
    LocallyIntegrableOn (fun x => ∫ r in Ioc (0 : ℝ) 1, g (x + r • h)) s μ := by
  refine (locallyIntegrableOn_iff hs).2 fun K hKs hK => ?_
  have hint := ((stronglyMeasurable_const.indicator hK.measurableSet).aestronglyMeasurable
    |>.integrable_smul_comp_add_smul_prod (ψ := K.indicator 1) (C := 1)
    (fun x => (norm_indicator_le_norm_self _ x).trans_eq (by simp)) hK
    (fun x hx => indicator_of_notMem hx _) (fun x hx r hr => hst r hr (hKs hx))
    hg).integral_prod_left
  refine (integrable_indicator_iff hK.measurableSet).1 (hint.congr (.of_forall fun x => ?_))
  by_cases hx : x ∈ K <;> simp [hx]

/-- Fubini's theorem and translation invariance move the segment average of `φ` onto `g`:
`∫ (∫ r in 0..1, φ (y - r • h)) • g y dy = ∫ φ x • (∫ r in (0, 1], g (x + r • h)) dx`. -/
theorem Continuous.integral_intervalIntegral_comp_sub_smul_smul [CompleteSpace F] {φ : E → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) {t : Set E}
    (hKt : ∀ x ∈ tsupport φ, ∀ r ∈ Icc (0 : ℝ) 1, x + r • h ∈ t)
    (hg : LocallyIntegrableOn g t μ) :
    ∫ y, (∫ r in (0 : ℝ)..1, φ (y - r • h)) • g y ∂μ =
      ∫ x, φ x • (∫ r in Ioc (0 : ℝ) 1, g (x + r • h)) ∂μ := by
  have hF := hφ.integrable_comp_sub_smul_smul_prod hφc hKt hg
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have hG := hφ.aestronglyMeasurable.integrable_smul_comp_add_smul_prod hC hφc.isCompact
    (fun x hx => image_eq_zero_of_notMem_tsupport hx) hKt hg
  calc ∫ y, (∫ r in (0 : ℝ)..1, φ (y - r • h)) • g y ∂μ
      = ∫ y, (∫ r in Ioc (0 : ℝ) 1, φ (y - r • h) • g y) ∂μ := by
        congr 1 with y
        rw [intervalIntegral.integral_of_le zero_le_one, integral_smul_const]
    _ = ∫ r in Ioc (0 : ℝ) 1, ∫ y, φ (y - r • h) • g y ∂μ :=
        integral_integral_swap (f := fun y r => φ (y - r • h) • g y) hF
    _ = ∫ r in Ioc (0 : ℝ) 1, ∫ x, φ x • g (x + r • h) ∂μ := by
        congr 1 with r
        simpa using (integral_add_right_eq_self (μ := μ) (fun y => φ (y - r • h) • g y)
          (r • h)).symm
    _ = ∫ x, (∫ r in Ioc (0 : ℝ) 1, φ x • g (x + r • h)) ∂μ :=
        (integral_integral_swap (f := fun x r => φ x • g (x + r • h)) hG).symm
    _ = ∫ x, φ x • (∫ r in Ioc (0 : ℝ) 1, g (x + r • h)) ∂μ := by
        congr 1 with x
        rw [integral_smul]
