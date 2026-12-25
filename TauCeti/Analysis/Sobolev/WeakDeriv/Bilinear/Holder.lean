/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.Calculus.LineDeriv.Bilinear
import TauCeti.Data.ENNReal.Holder
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Weak bilinear product rules at Hölder exponents

The product of two weakly differentiable Banach-valued functions satisfies the Leibniz rule
under Hölder integrability hypotheses on every compact subset of the domain. Both factors may be
rough, and their weak derivatives supply completeness of their coefficient spaces. The proof
mollifies
both factors, applies the classical rule, and passes to the limit on relatively compact open
subdomains. This follows the local mollification proof of the symmetric energy identity in
`TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Basic`, using the existing general approximation
and weak-limit APIs. No boundary regularity or boundedness of the original domain is required.

`TauCeti.HasWeakFDerivOn.bilin_of_memLp` takes finite exponents. When one factor is locally bounded,
`TauCeti.HasWeakFDerivOn.bilin_of_holderTriple` allows infinite ones, with the derivative of the
product in `Lʳ_loc`, `r > 1`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.2.3 (weak product rules)
  and §5.3.1 (local approximation by mollification).
-/

public section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped Convolution ContDiff ENNReal Topology

namespace TauCeti

variable {E F G H : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {Ω : Opens E} {v : E}

private theorem hasWeakLineDerivOn_bilin_convolution (B : F →L[ℝ] G →L[ℝ] H)
    {U U' : E → F} {V V' : E → G}
    (hf : HasWeakLineDerivOn μ Ω U U' v) (hg : HasWeakLineDerivOn μ Ω V V' v)
    (hU : LocallyIntegrable U μ) (hU' : LocallyIntegrable U' μ)
    (hV : LocallyIntegrable V μ) (hV' : LocallyIntegrable V' μ)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {W : Opens E}
    (hsupp : ∀ x ∈ (W : Set E), ∀ y ∈ tsupport ρ, x - y ∈ Ω) :
    HasWeakLineDerivOn μ W
      (fun x => B ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x)
        ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] V) x))
      (fun x => B ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U') x)
        ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] V) x) +
        B ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x)
          ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] V') x)) v := by
  let u := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U
  let u' := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U'
  let w := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] V
  let w' := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] V'
  have huc : Continuous u := hρc.continuous_convolution_left
    _ hρ.continuous hU
  have hu'c : Continuous u' := hρc.continuous_convolution_left
    _ hρ.continuous hU'
  have hwc : Continuous w := hρc.continuous_convolution_left
    _ hρ.continuous hV
  have hw'c : Continuous w' := hρc.continuous_convolution_left
    _ hρ.continuous hV'
  refine hasWeakLineDerivOn_of_hasLineDerivAt
    ((B.continuous₂.comp (huc.prodMk hwc)).locallyIntegrable.locallyIntegrableOn _)
    (((B.continuous₂.comp (hu'c.prodMk hwc)).add
      (B.continuous₂.comp (huc.prodMk hw'c))).locallyIntegrable.locallyIntegrableOn _) ?_
  intro x hx
  have hud := hf.hasLineDerivAt_convolution_right hU
    _ hρ hρc x (hsupp x hx)
  have hwd := hg.hasLineDerivAt_convolution_right hV
    _ hρ hρc x (hsupp x hx)
  rw [convolution_flip, convolution_flip] at hud hwd
  exact hud.clm_bilin B hwd

/-- The bilinear weak Leibniz rule at finite Hölder exponents. Neither factor is assumed
classically differentiable. Each factor and its derivative may carry their own exponents; only
the three products in the identity need Hölder triples. The targets include `1`. -/
private theorem hasWeakLineDerivOn_bilin_of_memLp (B : F →L[ℝ] G →L[ℝ] H)
    {p p' q q' r r₁ r₂ : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [Fact (1 ≤ r)] [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)]
    [ENNReal.HolderTriple p q r] [ENNReal.HolderTriple p' q r₁] [ENNReal.HolderTriple p q' r₂]
    (hp : p ≠ ⊤) (hp' : p' ≠ ⊤) (hq : q ≠ ⊤) (hq' : q' ≠ ⊤)
    {f f' : E → F} {g g' : E → G}
    (hf : HasWeakLineDerivOn μ Ω f f' v) (hg : HasWeakLineDerivOn μ Ω g g' v)
    (hfp : MemLp f p (μ.restrict Ω)) (hf'p : MemLp f' p' (μ.restrict Ω))
    (hgq : MemLp g q (μ.restrict Ω)) (hg'q : MemLp g' q' (μ.restrict Ω)) :
    HasWeakLineDerivOn μ Ω (fun x => B (f x) (g x))
      (fun x => B (f' x) (g x) + B (f x) (g' x)) v := by
  let _ : CompleteSpace F := hf.completeSpace
  let _ : CompleteSpace G := hg.completeSpace
  -- Zero extensions provide global Lp inputs for the native approximate identity.
  have hΩm := Ω.isOpen.measurableSet.nullMeasurableSet (μ := μ)
  have hU := (memLp_indicator_iff_restrict hΩm).2 hfp
  have hU' := (memLp_indicator_iff_restrict hΩm).2 hf'p
  have hV := (memLp_indicator_iff_restrict hΩm).2 hgq
  have hV' := (memLp_indicator_iff_restrict hΩm).2 hg'q
  -- Work locally, where the kernels stay inside the domain and the measure is finite.
  rw [hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro W hWc hWΩ
  have hWΩ' : (W : Set E) ⊆ Ω := subset_closure.trans hWΩ
  have hWμ : μ (W : Set E) < ⊤ := (measure_mono subset_closure).trans_lt hWc.measure_lt_top
  let _ : IsFiniteMeasure (μ.restrict (W : Set E)) := isFiniteMeasure_restrict.2 hWμ.ne
  have hle : μ.restrict (W : Set E) ≤ μ.restrict (Ω : Set E) := Measure.restrict_mono hWΩ' le_rfl
  have hlim := ((B.memLp_of_bilin r hfp hgq).mono_measure hle).integrable (Fact.out : 1 ≤ r)
  have hlim₁ := ((B.memLp_of_bilin r₁ hf'p hgq).mono_measure hle).integrable (Fact.out : 1 ≤ r₁)
  have hlim₂ := ((B.memLp_of_bilin r₂ hfp hg'q).mono_measure hle).integrable (Fact.out : 1 ≤ r₂)
  obtain ⟨φ, hφ, hsupp⟩ :=
    ContDiffBump.exists_seq_sub_tsupport_subset (μ := μ) hWc (Ω.isOpen.mem_nhdsSet.2 hWΩ)
  let u := fun n => (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((Ω : Set E).indicator f)
  let u' := fun n => (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((Ω : Set E).indicator f')
  let w := fun n => (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((Ω : Set E).indicator g)
  let w' := fun n => (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((Ω : Set E).indicator g')
  have hweak (n : ℕ) : HasWeakLineDerivOn μ W (fun x => B (u n x) (w n x))
      (fun x => B (u' n x) (w n x) + B (u n x) (w' n x)) v :=
    hasWeakLineDerivOn_bilin_convolution B hf.indicator hg.indicator
      (hU.locallyIntegrable Fact.out) (hU'.locallyIntegrable Fact.out)
      (hV.locallyIntegrable Fact.out) (hV'.locallyIntegrable Fact.out)
      (φ n).contDiff_normed (φ n).hasCompactSupport_normed
      (fun x hx ↦ hsupp n x (subset_closure hx))
  have hUae := hU.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hWΩ'
  have hU'ae := hU'.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hWΩ'
  have hVae := hV.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hWΩ'
  have hV'ae := hV'.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hWΩ'
  have h₁ := B.tendsto_setLIntegral_enorm_bilin_normedBump_sub (r := r₁) hp' hq hU' hV hφ hWμ
    hU'ae hVae
  have h₂ := B.tendsto_setLIntegral_enorm_bilin_normedBump_sub (r := r₂) hp hq' hU hV' hφ hWμ
    hUae hV'ae
  -- The derivative error is bounded by the sum of the two product errors.
  have hm₁ (n : ℕ) : AEStronglyMeasurable (fun x => B (u' n x) (w n x) - B (f' x) (g x))
      (μ.restrict (W : Set E)) :=
    (B.continuous₂.comp_aestronglyMeasurable₂
      ((Lp.aestronglyMeasurable _).congr (normedBumpLp_ae_eq_convolution hp' (φ n) hU')).restrict
      ((Lp.aestronglyMeasurable _).congr (normedBumpLp_ae_eq_convolution hq (φ n) hV)).restrict).sub
        hlim₁.aestronglyMeasurable
  exact hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub (IntegrableOn.locallyIntegrableOn hlim)
    (IntegrableOn.locallyIntegrableOn (hlim₁.add hlim₂)) hweak
    (B.tendsto_setLIntegral_enorm_bilin_normedBump_sub (r := r) hp hq hU hV hφ hWμ hUae hVae)
    (tendsto_setLIntegral_enorm_add_sub hm₁ h₁ h₂)

/-- The local bilinear weak Leibniz rule with separate finite exponents for each factor and its
derivative. Only the three products in the identity must be locally integrable by Hölder; this
covers a rough factor whose derivative is integrable against the other factor but not against its
derivative. -/
theorem HasWeakLineDerivOn.bilin_of_memLp (B : F →L[ℝ] G →L[ℝ] H)
    {p p' q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    (hp : p ≠ ⊤) (hp' : p' ≠ ⊤) (hq : q ≠ ⊤) (hq' : q' ≠ ⊤)
    (hpq : p⁻¹ + q⁻¹ ≤ 1) (hp'q : p'⁻¹ + q⁻¹ ≤ 1) (hpq' : p⁻¹ + q'⁻¹ ≤ 1)
    {f f' : E → F} {g g' : E → G}
    (hf : HasWeakLineDerivOn μ Ω f f' v) (hg : HasWeakLineDerivOn μ Ω g g' v)
    (hfp : ∀ K, IsCompact K → K ⊆ Ω → MemLp f p (μ.restrict K))
    (hf'p : ∀ K, IsCompact K → K ⊆ Ω → MemLp f' p' (μ.restrict K))
    (hgq : ∀ K, IsCompact K → K ⊆ Ω → MemLp g q (μ.restrict K))
    (hg'q : ∀ K, IsCompact K → K ⊆ Ω → MemLp g' q' (μ.restrict K)) :
    HasWeakLineDerivOn μ Ω (fun x => B (f x) (g x))
      (fun x => B (f' x) (g x) + B (f x) (g' x)) v := by
  let _ := ENNReal.HolderTriple.of p q
  let _ := ENNReal.HolderTriple.of p' q
  let _ := ENNReal.HolderTriple.of p q'
  let _ : Fact (1 ≤ (p⁻¹ + q⁻¹)⁻¹) := ⟨ENNReal.one_le_inv.2 hpq⟩
  let _ : Fact (1 ≤ (p'⁻¹ + q⁻¹)⁻¹) := ⟨ENNReal.one_le_inv.2 hp'q⟩
  let _ : Fact (1 ≤ (p⁻¹ + q'⁻¹)⁻¹) := ⟨ENNReal.one_le_inv.2 hpq'⟩
  rw [hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro W hWc hWΩ
  have hWΩ' : (W : Set E) ⊆ Ω := subset_closure.trans hWΩ
  have hμ : μ.restrict (W : Set E) ≤ μ.restrict (closure (W : Set E)) :=
    Measure.restrict_mono_set μ subset_closure
  exact hasWeakLineDerivOn_bilin_of_memLp (r := (p⁻¹ + q⁻¹)⁻¹) (r₁ := (p'⁻¹ + q⁻¹)⁻¹)
    (r₂ := (p⁻¹ + q'⁻¹)⁻¹) B hp hp' hq hq' (hf.mono hWΩ') (hg.mono hWΩ')
    ((hfp _ hWc hWΩ).mono_measure hμ) ((hf'p _ hWc hWΩ).mono_measure hμ)
    ((hgq _ hWc hWΩ).mono_measure hμ) ((hg'q _ hWc hWΩ).mono_measure hμ)

/-- The Fréchet form of the bilinear weak Leibniz rule with separate finite exponents for each
factor and its derivative, as in `TauCeti.HasWeakLineDerivOn.bilin_of_memLp`. -/
theorem HasWeakFDerivOn.bilin_of_memLp (B : F →L[ℝ] G →L[ℝ] H)
    {p p' q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    (hp : p ≠ ⊤) (hp' : p' ≠ ⊤) (hq : q ≠ ⊤) (hq' : q' ≠ ⊤)
    (hpq : p⁻¹ + q⁻¹ ≤ 1) (hp'q : p'⁻¹ + q⁻¹ ≤ 1) (hpq' : p⁻¹ + q'⁻¹ ≤ 1)
    {f : E → F} {Df : E → E →L[ℝ] F} {g : E → G} {Dg : E → E →L[ℝ] G}
    (hf : HasWeakFDerivOn μ Ω f Df) (hg : HasWeakFDerivOn μ Ω g Dg)
    (hfp : ∀ K, IsCompact K → K ⊆ Ω → MemLp f p (μ.restrict K))
    (hDfp : ∀ K, IsCompact K → K ⊆ Ω → MemLp Df p' (μ.restrict K))
    (hgq : ∀ K, IsCompact K → K ⊆ Ω → MemLp g q (μ.restrict K))
    (hDgq : ∀ K, IsCompact K → K ⊆ Ω → MemLp Dg q' (μ.restrict K)) :
    HasWeakFDerivOn μ Ω (fun x => B (f x) (g x))
      (fun x => B.precompL E (Df x) (g x) + B.precompR E (f x) (Dg x)) := by
  rw [hasWeakFDerivOn_iff]
  intro v
  simpa only [add_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply] using
    (hf.hasWeakLineDerivOn v).bilin_of_memLp B hp hp' hq hq' hpq hp'q hpq'
      (hg.hasWeakLineDerivOn v)
      hfp (fun K hK hKΩ => (hDfp K hK hKΩ).continuousLinearMap_comp
        (ContinuousLinearMap.apply ℝ F v))
      hgq (fun K hK hKΩ => (hDgq K hK hKΩ).continuousLinearMap_comp
        (ContinuousLinearMap.apply ℝ G v))

/-- **The weak Leibniz rule with a locally bounded factor.** Let `f` be locally bounded with weak
derivative `Df ∈ Lˢ_loc(Ω)`, and let `g ∈ Lᵗ_loc(Ω)` have weak derivative `Dg ∈ Lʳ_loc(Ω)`, where
`1/s + 1/t = 1/r` and `1 < r`. Then `B(f, g)` has weak derivative `B(Df, g) + B(f, Dg)` on `Ω`.
For `s = r` and `t = ∞` both factors are locally bounded and both derivatives are in `Lʳ_loc`. -/
theorem HasWeakFDerivOn.bilin_of_holderTriple (B : F →L[ℝ] G →L[ℝ] H) {r s t : ℝ≥0∞}
    [ENNReal.HolderTriple s t r] (hr : 1 < r) {f : E → F} {Df : E → E →L[ℝ] F} {g : E → G}
    {Dg : E → E →L[ℝ] G} (hf : HasWeakFDerivOn μ Ω f Df) (hg : HasWeakFDerivOn μ Ω g Dg)
    (hfi : ∀ K, IsCompact K → K ⊆ Ω → MemLp f ∞ (μ.restrict K))
    (hDf : ∀ K, IsCompact K → K ⊆ Ω → MemLp Df s (μ.restrict K))
    (hgt : ∀ K, IsCompact K → K ⊆ Ω → MemLp g t (μ.restrict K))
    (hDg : ∀ K, IsCompact K → K ⊆ Ω → MemLp Dg r (μ.restrict K)) :
    HasWeakFDerivOn μ Ω (fun x => B (f x) (g x))
      (fun x => B.precompL E (Df x) (g x) + B.precompR E (f x) (Dg x)) := by
  -- Adapted from the proof of `TauCeti.HasWeakFDerivOn.bilin_of_memLp_top` (Tau Ceti #15242), the
  -- case `s = r`, `t = ∞`, which this theorem subsumes; here `s` and `t` are lowered as well.
  -- The exponents are lowered to finite ones: `Dg` to `r₀ = min r 2`, `f` to the conjugate
  -- exponent `a ≥ 2` of `r₀`, and `Df`, `g` to `min s a`, `min t a`.
  set r₀ := min r 2
  set a := r₀.conjExponent
  have hr₀1 : 1 < r₀ := lt_min hr ENNReal.one_lt_two
  have hr₀ : r₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top (min_le_right r 2)
  have : Fact (1 ≤ r₀) := ⟨hr₀1.le⟩
  have ha : a ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one a r₀).2 hr₀1.ne'
  have ha1 : 1 ≤ a := ENNReal.HolderConjugate.one_le a r₀
  have : Fact (1 ≤ a) := ⟨ha1⟩
  have : Fact (1 ≤ min s a) := ⟨le_min (hr.le.trans (ENNReal.HolderTriple.le s t r)) ha1⟩
  have : Fact (1 ≤ min t a) := ⟨le_min (hr.le.trans (ENNReal.HolderTriple.le t s r)) ha1⟩
  have har₀ : a⁻¹ + r₀⁻¹ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one a r₀
  have ha2 : a⁻¹ ≤ 2⁻¹ :=
    ENNReal.inv_le_inv.2 (ENNReal.two_le_conjExponent (min_le_right r 2))
  have hrr₀ : r⁻¹ ≤ r₀⁻¹ := ENNReal.inv_le_inv.2 (min_le_left r 2)
  have haa : a⁻¹ + a⁻¹ ≤ 1 := (add_le_add ha2 ha2).trans ENNReal.inv_two_add_inv_two.le
  have hat : a⁻¹ + t⁻¹ ≤ 1 :=
    (add_le_add le_rfl ((ENNReal.HolderTriple.inv_le_inv t s r).trans hrr₀)).trans har₀.le
  have hsa : s⁻¹ + a⁻¹ ≤ 1 := (add_comm _ _).trans_le <|
    (add_le_add le_rfl ((ENNReal.HolderTriple.inv_le_inv s t r).trans hrr₀)).trans har₀.le
  have hst : s⁻¹ + t⁻¹ ≤ 1 :=
    (ENNReal.HolderTriple.inv_add_inv_eq_inv s t r).trans_le (ENNReal.inv_le_one.2 hr.le)
  have hfin (K : Set E) (hK : IsCompact K) : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  refine hf.bilin_of_memLp B (p := a) (p' := min s a) (q := min t a) (q' := r₀) ha
    (ne_top_of_le_ne_top ha (min_le_right _ _)) (ne_top_of_le_ne_top ha (min_le_right _ _)) hr₀
    ?_ ?_ har₀.le hg
    (fun K hK hKΩ => have := hfin K hK; (hfi K hK hKΩ).mono_exponent le_top)
    (fun K hK hKΩ => have := hfin K hK; (hDf K hK hKΩ).mono_exponent (min_le_left _ _))
    (fun K hK hKΩ => have := hfin K hK; (hgt K hK hKΩ).mono_exponent (min_le_left _ _))
    (fun K hK hKΩ => have := hfin K hK; (hDg K hK hKΩ).mono_exponent (min_le_left _ _))
  · rcases min_choice t a with h | h <;> rw [h] <;> assumption
  · rcases min_choice s a with h | h <;> rcases min_choice t a with h' | h' <;> rw [h, h'] <;>
      assumption

end TauCeti
