/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Increments and difference quotients of weakly differentiable functions

Let `E` be a finite-dimensional real vector space with an additive Haar measure `μ`, let `F` be a
real Banach space, and let `g : E → F` be the weak derivative of `f : E → F` in the direction
`h` on an open set `Ω`. If every segment `x + [0, 1] h` starting at a point `x` of an open set `V`
lies in `Ω`, then for almost every `x ∈ V` the increment of `f` along the segment is the integral
of `g` over it:

`f (x + h) - f x = ∫ r in 0..1, g (x + r • h)`.

This is the fundamental theorem of calculus along lines for weak derivatives, with no assumption on
the Banach space `F`. Minkowski's integral inequality turns it into the translation estimate

`‖f (· + h) - f‖_{Lᵖ(V)} ≤ ‖g‖_{Lᵖ(Ω)}`,  `1 ≤ p ≤ ∞`.

On the whole space, applied to the direction `t • v` with weak derivative `t • g`, it bounds every
difference quotient by the weak derivative:

`‖t⁻¹ • (f (· + t • v) - f)‖_p ≤ ‖g‖_p`.

This is the direction of the difference-quotient characterisation of Sobolev spaces that holds
for every Banach space `F`, including the endpoints `p = 1` and `p = ∞`; the converse direction
needs a geometric assumption on `F` and is not treated here.

## Proof

Fix a scalar test function `φ` on `V`. The function `Φ y = ∫ r in 0..1, φ (y - r • h)` is a test
function on `Ω` with `∂_h Φ = φ - φ (· - h)`
(`TauCeti.exists_testFunction_eq_intervalIntegral`). Testing the weak derivative with `Φ` and
using translation invariance of `μ` gives
`∫ φ x • (f (x + h) - f x) dx = ∫ Φ y • g y dy`, and Fubini's theorem with another translation
rewrites the right side as `∫ φ x • ∫ r in 0..1, g (x + r • h) dx`. The fundamental lemma of the
calculus of variations on `V` then gives the pointwise identity.

## Main declarations

* `TauCeti.HasWeakLineDerivOn.ae_restrict_comp_add_sub_eq_intervalIntegral`: the increment
  identity on an open set `V` whose segments `V + [0, 1] h` lie in `Ω`.
* `TauCeti.HasWeakLineDerivOn.ae_comp_add_sub_eq_intervalIntegral`,
  `TauCeti.HasWeakLineDerivOn.ae_comp_add_smul_sub_eq_intervalIntegral`: on the whole space,
  `f (x + h) - f x = ∫ r in 0..1, g (x + r • h)` and
  `f (x + t • v) - f x = ∫ s in 0..t, g (x + s • v)` for almost every `x`.
* `TauCeti.HasWeakLineDerivOn.eLpNorm_restrict_comp_add_sub_le`: the local translation estimate.
* `TauCeti.HasWeakLineDerivOn.eLpNorm_comp_add_sub_le`,
  `TauCeti.HasWeakLineDerivOn.eLpNorm_comp_add_smul_sub_le`: the whole-space translation
  estimates `‖f (· + h) - f‖_p ≤ ‖g‖_p` and `‖f (· + t • v) - f‖_p ≤ |t| ‖g‖_p`.
* `TauCeti.HasWeakLineDerivOn.eLpNorm_inv_smul_comp_add_smul_sub_le`: difference quotients are
  bounded by the weak derivative.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.5.
* L. C. Evans, *Partial Differential Equations*, §5.8.2, Theorem 3.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Distributions ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {h : E} {Ω V : Opens E}

/-! ### Integrability along the unit segment -/

/-- Moving the points of `V` along the segment `[0, 1] h` lands in `Ω` without charging null
sets, as a map from the product of `μ` on `V` and Lebesgue measure on `(0, 1]`. -/
private theorem quasiMeasurePreserving_add_smul
    (hVΩ : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (· + t • h) V Ω) :
    QuasiMeasurePreserving (fun z : E × ℝ => z.1 + z.2 • h)
      ((μ.restrict V).prod (volume.restrict (Ioc (0 : ℝ) 1))) (μ.restrict Ω) := by
  refine .prod_of_left (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact ((measurePreserving_add_right μ (r • h)).restrict_preimage_emb
    (measurableEmbedding_addRight _) Ω).quasiMeasurePreserving.mono_left
    (Measure.restrict_mono_set μ
      (hVΩ r (Ioc_subset_Icc_self hr)).subset_preimage).absolutelyContinuous

omit [NormedSpace ℝ F] in
/-- An integrable function stays integrable along the segment `[0, 1] h`, jointly in the point and
the parameter. -/
private theorem integrable_comp_add_smul {k : E → F} (hk : Integrable k μ) (h : E) :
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
integrable when that set lies in `Ω`. -/
private theorem integrable_indicator_image_add_smul {K : Set E} (hK : IsCompact K)
    (hKΩ : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) (hg : LocallyIntegrableOn g Ω μ) :
    Integrable (((fun z : E × ℝ => z.1 + z.2 • h) '' (K ×ˢ Icc 0 1)).indicator g) μ :=
  have hK' : IsCompact ((fun z : E × ℝ => z.1 + z.2 • h) '' (K ×ˢ Icc 0 1)) :=
    (hK.prod isCompact_Icc).image (by fun_prop)
  (integrable_indicator_iff hK'.measurableSet).2 (hg.integrableOn_compact_subset
    (by rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; exact hKΩ x hx t ht) hK')

/-- Let `ψ` be bounded and vanish outside a compact set `K` whose segments `K + [0, 1] h` lie in
`Ω`. Then `(x, r) ↦ ψ x • g (x + r • h)` is integrable for every `g` locally integrable on `Ω`. -/
private theorem integrable_smul_comp_add_smul {ψ : E → ℝ} (hψ : AEStronglyMeasurable ψ μ) {C : ℝ}
    (hψC : ∀ x, ‖ψ x‖ ≤ C) {K : Set E} (hK : IsCompact K) (hψK : ∀ x ∉ K, ψ x = 0)
    (hKΩ : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω) (hg : LocallyIntegrableOn g Ω μ) :
    Integrable (fun z : E × ℝ => ψ z.1 • g (z.1 + z.2 • h))
      (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  set K' := (fun z : E × ℝ => z.1 + z.2 • h) '' (K ×ˢ Icc 0 1)
  have hk : Integrable (K'.indicator g) μ := integrable_indicator_image_add_smul hK hKΩ hg
  have hkT := integrable_comp_add_smul hk h
  refine (((integrable_comp_add_smul hk.norm h).const_mul C).mono'
    (f := fun z : E × ℝ => ψ z.1 • K'.indicator g (z.1 + z.2 • h))
    ((hψ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).smul
      hkT.aestronglyMeasurable) (.of_forall fun z => ?_)).congr ?_
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hψC _) (norm_nonneg _)
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with z hz
    by_cases hz1 : z.1 ∈ K
    · rw [indicator_of_mem (⟨z, ⟨hz1, Ioc_subset_Icc_self hz⟩, rfl⟩ : z.1 + z.2 • h ∈ K')]
    · simp [hψK _ hz1]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Let `φ` be continuous with compact support whose segments `tsupport φ + [0, 1] h` lie in `Ω`.
Then `(y, r) ↦ φ (y - r • h) • g y` is integrable for every `g` locally integrable on `Ω`. -/
private theorem integrable_comp_sub_smul_smul {φ : E → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hKΩ : ∀ x ∈ tsupport φ, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω)
    (hg : LocallyIntegrableOn g Ω μ) :
    Integrable (fun z : E × ℝ => φ (z.1 - z.2 • h) • g z.1)
      (μ.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  set K' := (fun z : E × ℝ => z.1 + z.2 • h) '' (tsupport φ ×ˢ Icc 0 1)
  have hk : Integrable (K'.indicator g) μ :=
    integrable_indicator_image_add_smul hφc.isCompact hKΩ hg
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  refine (((hk.norm.const_mul C).comp_fst _).mono'
    (f := fun z : E × ℝ => φ (z.1 - z.2 • h) • K'.indicator g z.1)
    ((hφ.comp (continuous_fst.sub (continuous_snd.smul continuous_const))).aestronglyMeasurable.smul
      (hk.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
    (.of_forall fun z => ?_)).congr ?_
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with z hz
    by_cases hz1 : z.1 - z.2 • h ∈ tsupport φ
    · rw [indicator_of_mem (⟨(z.1 - z.2 • h, z.2), ⟨hz1, Ioc_subset_Icc_self hz⟩,
        sub_add_cancel _ _⟩ : z.1 ∈ K')]
    · simp [image_eq_zero_of_notMem_tsupport hz1]

/-- The integral of `g` along the segments `x + [0, 1] h` is locally integrable on `V`. -/
private theorem locallyIntegrableOn_integral_comp_add_smul
    (hVΩ : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (· + t • h) V Ω) (hg : LocallyIntegrableOn g Ω μ) :
    LocallyIntegrableOn (fun x => ∫ r in Ioc (0 : ℝ) 1, g (x + r • h)) V μ := by
  refine (locallyIntegrableOn_iff V.isOpen.isLocallyClosed).2 fun K hKV hK => ?_
  have hint := (integrable_smul_comp_add_smul (ψ := K.indicator 1) (C := 1)
    ((stronglyMeasurable_const.indicator hK.measurableSet).aestronglyMeasurable)
    (fun x => (norm_indicator_le_norm_self _ x).trans_eq (by simp)) hK
    (fun x hx => indicator_of_notMem hx _) (fun x hx t ht => hVΩ t ht (hKV hx))
    hg).integral_prod_left
  refine (integrable_indicator_iff hK.measurableSet).1 (hint.congr (.of_forall fun x => ?_))
  by_cases hx : x ∈ K <;> simp [hx]

/-- Fubini's theorem and translation invariance move the segment average of `φ` onto `g`:
`∫ (∫ r in 0..1, φ (y - r • h)) • g y dy = ∫ φ x • (∫ r in (0, 1], g (x + r • h)) dx`. -/
private theorem integral_intervalIntegral_comp_sub_smul_smul [CompleteSpace F] {φ : E → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hKΩ : ∀ x ∈ tsupport φ, ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω)
    (hg : LocallyIntegrableOn g Ω μ) :
    ∫ y, (∫ r in (0 : ℝ)..1, φ (y - r • h)) • g y ∂μ =
      ∫ x, φ x • (∫ r in Ioc (0 : ℝ) 1, g (x + r • h)) ∂μ := by
  have hF := integrable_comp_sub_smul_smul hφ hφc hKΩ hg
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  have hG := integrable_smul_comp_add_smul hφ.aestronglyMeasurable hC hφc.isCompact
    (fun x hx => image_eq_zero_of_notMem_tsupport hx) hKΩ hg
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

/-! ### The increment identity -/

/-- Testing the increment `f (· + h) - f` against a test function `φ` on `V` gives the same value
as testing the integral of the weak derivative along the segment `[0, 1] h`. -/
private theorem integral_smul_comp_add_sub_eq (hfg : HasWeakLineDerivOn μ Ω f g h)
    (hVΩ : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (· + t • h) V Ω) (φ : 𝓓(V, ℝ)) :
    ∫ x, φ x • (f (x + h) - f x) ∂μ = ∫ x, φ x • (∫ r in Ioc (0 : ℝ) 1, g (x + r • h)) ∂μ := by
  have : CompleteSpace F := hfg.completeSpace
  have hV0 : (V : Set E) ⊆ Ω := fun x hx => by simpa using hVΩ 0 (by simp) hx
  have hV1 : MapsTo (· + h) V Ω := by simpa using hVΩ 1 (by simp)
  have hf := hfg.locallyIntegrableOn
  have hg := hfg.locallyIntegrableOn_deriv
  have hKΩ : ∀ x ∈ tsupport (φ : E → ℝ), ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ Ω :=
    fun x hx t ht => hVΩ t ht (φ.tsupport_subset hx)
  -- The segment average `Φ` of `φ` is a test function on `Ω` with `∂_h Φ = φ - φ (· - h)`.
  obtain ⟨Φ, hΦ⟩ := exists_testFunction_eq_intervalIntegral hVΩ φ
  have hline (y : E) : lineDeriv ℝ (Φ : E → ℝ) y h = φ y - φ (y - h) := by
    rw [show (Φ : E → ℝ) = fun y => ∫ t in (0 : ℝ)..1, φ (y - t • h) from funext hΦ]
    simpa using (φ.continuous.hasLineDerivAt_intervalIntegral_comp_sub 0 1 y).lineDeriv
  have hweak := hfg.integral_lineDeriv_smul_eq_neg_integral_smul Φ
  simp only [hline] at hweak
  -- Translation invariance moves the increment of `f` onto the test function.
  have hφf : Integrable (fun x => φ x • f x) μ := φ.integrable_smul (hf.mono_set hV0)
  have hφhf : Integrable (fun y => φ (y - h) • f y) μ := by
    simpa using TestFunction.integrable_smul (translateTestFunction hV1 φ) hf
  have hφfh : Integrable (fun x => φ x • f (x + h)) μ := by
    simpa using hφhf.comp_add_right h
  have htrans : ∫ x, φ x • f (x + h) ∂μ = ∫ y, φ (y - h) • f y ∂μ := by
    simpa using integral_add_right_eq_self (μ := μ) (fun y => φ (y - h) • f y) h
  have hleft : ∫ x, φ x • (f (x + h) - f x) ∂μ = ∫ y, Φ y • g y ∂μ := by
    calc ∫ x, φ x • (f (x + h) - f x) ∂μ = ∫ x, φ x • f (x + h) ∂μ - ∫ x, φ x • f x ∂μ := by
          rw [← integral_sub hφfh hφf]
          simp only [smul_sub]
      _ = -∫ y, (φ y - φ (y - h)) • f y ∂μ := by
          rw [htrans, ← integral_sub hφhf hφf, ← integral_neg]
          congr 1 with y
          rw [sub_smul, neg_sub]
      _ = ∫ y, Φ y • g y ∂μ := by rw [hweak, neg_neg]
  rw [hleft]
  simp only [hΦ]
  exact integral_intervalIntegral_comp_sub_smul_smul φ.continuous φ.hasCompactSupport hKΩ hg

/-- **The fundamental theorem of calculus along lines for weak derivatives.** Let `g` be the weak
derivative of `f` in the direction `h` on `Ω`. If the segments `x + [0, 1] h` starting at the
points `x` of the open set `V` lie in `Ω`, then for almost every `x ∈ V`,
`f (x + h) - f x = ∫ r in 0..1, g (x + r • h)`. -/
theorem HasWeakLineDerivOn.ae_restrict_comp_add_sub_eq_intervalIntegral
    (hfg : HasWeakLineDerivOn μ Ω f g h)
    (hVΩ : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (· + t • h) V Ω) :
    ∀ᵐ x ∂μ.restrict V, f (x + h) - f x = ∫ r in (0 : ℝ)..1, g (x + r • h) := by
  have : CompleteSpace F := hfg.completeSpace
  have hV0 : (V : Set E) ⊆ Ω := fun x hx => by simpa using hVΩ 0 (by simp) hx
  have hV1 : MapsTo (· + h) V Ω := by simpa using hVΩ 1 (by simp)
  have hf := hfg.locallyIntegrableOn
  have hinc : LocallyIntegrableOn (fun x => f (x + h) - f x) V μ :=
    (hf.comp_add_right_of_mapsTo hV1).sub (hf.mono_set hV0)
  have hH := locallyIntegrableOn_integral_comp_add_smul hVΩ hfg.locallyIntegrableOn_deriv
  have hzero := V.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hinc.sub hH)
    fun ψ hψ hψc hψV => by
      let φ : 𝓓(V, ℝ) := ⟨ψ, hψ, hψc, hψV⟩
      have hφinc : Integrable (fun x => ψ x • (f (x + h) - f x)) μ := φ.integrable_smul hinc
      have hφH : Integrable (fun x => ψ x • (∫ r in Ioc (0 : ℝ) 1, g (x + r • h))) μ :=
        φ.integrable_smul hH
      refine (integral_congr_ae (.of_forall fun x => ?_)).trans ((integral_sub hφinc hφH).trans
        (sub_eq_zero.2 (integral_smul_comp_add_sub_eq hfg hVΩ φ)))
      simp only [Pi.sub_apply, smul_sub]
  rw [ae_restrict_iff' V.isOpen.measurableSet]
  filter_upwards [hzero] with x hx hxV
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact sub_eq_zero.1 (hx hxV)

/-- **The fundamental theorem of calculus along lines on the whole space.** If `g` is the weak
derivative of `f` in the direction `h` on the whole space, then for almost every `x`,
`f (x + h) - f x = ∫ r in 0..1, g (x + r • h)`. -/
theorem HasWeakLineDerivOn.ae_comp_add_sub_eq_intervalIntegral
    (hfg : HasWeakLineDerivOn μ ⊤ f g h) :
    ∀ᵐ x ∂μ, f (x + h) - f x = ∫ r in (0 : ℝ)..1, g (x + r • h) := by
  simpa using hfg.ae_restrict_comp_add_sub_eq_intervalIntegral (V := ⊤)
    fun _ _ _ _ => Opens.mem_top _

/-- **Increments along a direction.** If `g` is the weak derivative of `f` in the direction `v` on
the whole space, then for every real `t` and almost every `x`,
`f (x + t • v) - f x = ∫ s in 0..t, g (x + s • v)`. -/
theorem HasWeakLineDerivOn.ae_comp_add_smul_sub_eq_intervalIntegral {v : E}
    (hfg : HasWeakLineDerivOn μ ⊤ f g v) (t : ℝ) :
    ∀ᵐ x ∂μ, f (x + t • v) - f x = ∫ s in (0 : ℝ)..t, g (x + s • v) := by
  filter_upwards [(hfg.smul_direction t).ae_comp_add_sub_eq_intervalIntegral] with x hx
  rw [hx]
  simpa [smul_smul, mul_comm] using
    intervalIntegral.smul_integral_comp_mul_right (fun s => g (x + s • v)) t (a := 0) (b := 1)

/-! ### Translation estimates and difference quotients -/

/-- **The local translation estimate.** Let `g` be the weak derivative of `f` in the direction `h`
on `Ω`, and let the segments `x + [0, 1] h` starting at the points `x` of the open set `V` lie in
`Ω`. Then `‖f (· + h) - f‖_{Lᵖ(V)} ≤ ‖g‖_{Lᵖ(Ω)}` for every `1 ≤ p ≤ ∞`. -/
theorem HasWeakLineDerivOn.eLpNorm_restrict_comp_add_sub_le (hfg : HasWeakLineDerivOn μ Ω f g h)
    (hVΩ : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (· + t • h) V Ω) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => f (x + h) - f x) p (μ.restrict V) ≤ eLpNorm g p (μ.restrict Ω) := by
  have hgm : AEStronglyMeasurable g (μ.restrict Ω) :=
    hfg.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hT : AEStronglyMeasurable (fun z : E × ℝ => g (z.1 + z.2 • h))
      ((μ.restrict V).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    hgm.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_smul hVΩ)
  rw [eLpNorm_congr_ae (hfg.ae_restrict_comp_add_sub_eq_intervalIntegral hVΩ)]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · -- At `p = ∞`, `g` is bounded by its essential supremum along almost every segment.
    rw [eLpNorm_exponent_top hT.integral_prod_right', eLpNorm_exponent_top hgm]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [Measure.ae_ae_of_ae_prod ((quasiMeasurePreserving_add_smul hVΩ).ae
      (ae_le_eLpNormEssSup (f := g) (μ := μ.restrict Ω)))] with x hx
    calc ‖∫ r in Ioc (0 : ℝ) 1, g (x + r • h)‖ₑ ≤ ∫⁻ r in Ioc (0 : ℝ) 1, ‖g (x + r • h)‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, eLpNormEssSup g (μ.restrict Ω) := lintegral_mono_ae hx
      _ = eLpNormEssSup g (μ.restrict Ω) := by simp
  · -- For finite `p`, Minkowski's integral inequality bounds the norm of the segment integral.
    calc eLpNorm (fun x => ∫ r in Ioc (0 : ℝ) 1, g (x + r • h)) p (μ.restrict V)
        ≤ ∫⁻ r in Ioc (0 : ℝ) 1, eLpNorm (fun x => g (x + r • h)) p (μ.restrict V) :=
          eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top (F := fun x r => g (x + r • h)) hT hp
            hp_top
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, eLpNorm g p (μ.restrict Ω) := by
          refine setLIntegral_mono_ae aemeasurable_const (.of_forall fun r hr => ?_)
          exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set μ
            (hVΩ r (Ioc_subset_Icc_self hr)).subset_preimage)).trans
            (eLpNorm_comp_measurePreserving hgm
              ((measurePreserving_add_right μ (r • h)).restrict_preimage_emb
                (measurableEmbedding_addRight _) Ω)).le
      _ = eLpNorm g p (μ.restrict Ω) := by simp

/-- **The translation estimate on the whole space.** If `g` is the weak derivative of `f` in the
direction `h` on the whole space, then `‖f (· + h) - f‖_p ≤ ‖g‖_p` for every `1 ≤ p ≤ ∞`. -/
theorem HasWeakLineDerivOn.eLpNorm_comp_add_sub_le (hfg : HasWeakLineDerivOn μ ⊤ f g h)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => f (x + h) - f x) p μ ≤ eLpNorm g p μ := by
  simpa using hfg.eLpNorm_restrict_comp_add_sub_le (V := ⊤) (fun _ _ _ _ => Opens.mem_top _) hp

/-- **The translation estimate along a direction.** If `g` is the weak derivative of `f` in the
direction `v` on the whole space, then `‖f (· + t • v) - f‖_p ≤ |t| ‖g‖_p` for every real `t` and
every `1 ≤ p ≤ ∞`. -/
theorem HasWeakLineDerivOn.eLpNorm_comp_add_smul_sub_le {v : E}
    (hfg : HasWeakLineDerivOn μ ⊤ f g v) (t : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => f (x + t • v) - f x) p μ ≤ ‖t‖ₑ * eLpNorm g p μ := by
  simpa [eLpNorm_const_smul] using (hfg.smul_direction t).eLpNorm_comp_add_sub_le hp

/-- **Difference quotients are bounded by the weak derivative.** If `g` is the weak derivative of
`f` in the direction `v` on the whole space, then
`‖t⁻¹ • (f (· + t • v) - f)‖_p ≤ ‖g‖_p` for every real `t` and every `1 ≤ p ≤ ∞`. -/
theorem HasWeakLineDerivOn.eLpNorm_inv_smul_comp_add_smul_sub_le {v : E}
    (hfg : HasWeakLineDerivOn μ ⊤ f g v) (t : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => t⁻¹ • (f (x + t • v) - f x)) p μ ≤ eLpNorm g p μ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  calc eLpNorm (fun x => t⁻¹ • (f (x + t • v) - f x)) p μ
      = ‖t⁻¹‖ₑ * eLpNorm (fun x => f (x + t • v) - f x) p μ :=
        eLpNorm_const_smul t⁻¹ (fun x => f (x + t • v) - f x) p μ
    _ ≤ ‖t⁻¹‖ₑ * (‖t‖ₑ * eLpNorm g p μ) := by
        gcongr
        exact hfg.eLpNorm_comp_add_smul_sub_le t hp
    _ = eLpNorm g p μ := by
        rw [← mul_assoc, ← eNorm_mul, inv_mul_cancel₀ ht, eNorm_one, one_mul]

end TauCeti
