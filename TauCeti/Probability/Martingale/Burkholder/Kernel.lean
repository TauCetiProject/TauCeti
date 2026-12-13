/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Burkholder.Kernel
public import TauCeti.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation.OperatorField

/-!
# Osękowski kernels along simple martingales

For two Hilbert-valued simple martingales, if each jump of the second has norm at most
that of the first, evaluating either Osękowski kernel on their norms gives a
supermartingale. In particular its terminal integral is nonpositive when the initial
norms are ordered. The spaces may differ, and the atom masses need not be dyadic.

The local one-step inequality integrates the supporting affine bound. The two linear
terms vanish by conditional centering. Simplicity ensures that the kernel and supporting
vectors are measurable and integrable, including at the interfaces and zero radii.
These inequalities can be integrated over dilations of the kernels to obtain estimates
for the radial Burkholder function.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, Propositions 4.5.19–4.5.22.
* A. Osękowski, *Sharp Martingale and Semimartingale Inequalities*, Birkhäuser, 2012.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped RealInnerProductSpace

variable {Ω H K : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [IsFiniteMeasure μ]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem setIntegral_osekKernel_add_le_support (p : ℝ)
    (x d : SimpleFunc Ω H) (y e : SimpleFunc Ω K)
    (hed : ∀ᵐ ω ∂μ, ‖e ω‖ ≤ ‖d ω‖) (s : Set Ω) :
    ∫ ω in s, osekKernel p ‖x ω + d ω‖ ‖y ω + e ω‖ ∂μ ≤
      (∫ ω in s, osekKernel p ‖x ω‖ ‖y ω‖ ∂μ) +
        (∫ ω in s, ⟪(osekSlope p (x ω) (y ω)).1, d ω⟫ ∂μ) +
        ∫ ω in s, ⟪(osekSlope p (x ω) (y ω)).2, e ω⟫ ∂μ := by
  -- All four integrands factor through the same finite collection of states.
  let q := (x.pair y).pair (d.pair e)
  have hint (U : (H × K) × (H × K) → ℝ) :
      Integrable (fun ω ↦ U ((x ω, y ω), (d ω, e ω))) μ := by
    simpa only [SimpleFunc.coe_map, Function.comp_def, q, SimpleFunc.pair_apply] using
      (q.map U).integrable_of_isFiniteMeasure (μ := μ)
  have hbase := hint (fun z ↦ osekKernel p ‖z.1.1‖ ‖z.1.2‖)
  have ha := hint (fun z ↦ ⟪(osekSlope p z.1.1 z.1.2).1, z.2.1⟫)
  have hb := hint (fun z ↦ ⟪(osekSlope p z.1.1 z.1.2).2, z.2.2⟫)
  have hab := hint (fun z ↦ osekKernel p ‖z.1.1‖ ‖z.1.2‖ +
    ⟪(osekSlope p z.1.1 z.1.2).1, z.2.1⟫)
  have hnext := hint (fun z ↦ osekKernel p ‖z.1.1 + z.2.1‖ ‖z.1.2 + z.2.2‖)
  calc
    _ ≤ ∫ ω in s, (osekKernel p ‖x ω‖ ‖y ω‖ +
        ⟪(osekSlope p (x ω) (y ω)).1, d ω⟫ +
        ⟪(osekSlope p (x ω) (y ω)).2, e ω⟫) ∂μ := by
      apply integral_mono_ae hnext.integrableOn ((hbase.add ha).add hb).integrableOn
      filter_upwards [ae_restrict_of_ae hed] with ω hω
      exact osekKernel_add_le p (x ω) (d ω) (y ω) (e ω) hω
    _ = _ := by
      rw [integral_add hab.integrableOn hb.integrableOn,
        integral_add hbase.integrableOn ha.integrableOn]

/-- The integral of an Osękowski kernel decreases after conditionally centered simple
increments with ordered norms, on every event measurable before the increments. -/
theorem setIntegral_osekKernel_add_le (hm : m ≤ m₀) (p : ℝ)
    (x : @SimpleFunc Ω m H) (y : @SimpleFunc Ω m K)
    (d : SimpleFunc Ω H) (e : SimpleFunc Ω K)
    (hd : μ[(d : Ω → H) | m] =ᵐ[μ] 0) (he : μ[(e : Ω → K) | m] =ᵐ[μ] 0)
    (hed : ∀ᵐ ω ∂μ, ‖e ω‖ ≤ ‖d ω‖) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫ ω in s, osekKernel p ‖x ω + d ω‖ ‖y ω + e ω‖ ∂μ ≤
      ∫ ω in s, osekKernel p ‖x ω‖ ‖y ω‖ ∂μ := by
  let X := @SimpleFunc.comp Ω Ω H m₀ m x id (measurable_id'' hm)
  let Y := @SimpleFunc.comp Ω Ω K m₀ m y id (measurable_id'' hm)
  let a := @SimpleFunc.map Ω (H × K) H m (fun z ↦ (osekSlope p z.1 z.2).1)
    (@SimpleFunc.pair Ω H K m x y)
  let b := @SimpleFunc.map Ω (H × K) K m (fun z ↦ (osekSlope p z.1 z.2).2)
    (@SimpleFunc.pair Ω H K m x y)
  have hd₀ := (d.integrable_of_isFiniteMeasure.isRelativeCondExp_condExp (hm := hm)).congr_right hd
  have he₀ := (e.integrable_of_isFiniteMeasure.isRelativeCondExp_condExp (hm := hm)).congr_right he
  have ha₀ : ∫ ω in s, ⟪a ω, d ω⟫ ∂μ = 0 := by
    simpa only [Pi.zero_apply, sub_zero] using
      (hd₀.restrict hs).integral_inner_sub_eq_zero
        d.integrable_of_isFiniteMeasure.integrableOn.sigmaIntegrable
        a.stronglyMeasurable.aestronglyMeasurable.restrict
  have hb₀ : ∫ ω in s, ⟪b ω, e ω⟫ ∂μ = 0 := by
    simpa only [Pi.zero_apply, sub_zero] using
      (he₀.restrict hs).integral_inner_sub_eq_zero
        e.integrable_of_isFiniteMeasure.integrableOn.sigmaIntegrable
        b.stronglyMeasurable.aestronglyMeasurable.restrict
  dsimp only [a, b, SimpleFunc.map_apply, SimpleFunc.pair_apply] at ha₀ hb₀
  have hsupport := setIntegral_osekKernel_add_le_support p X d Y e hed s
  simpa only [X, Y, SimpleFunc.coe_comp, Function.comp_apply, id_eq,
    ha₀, hb₀, add_zero] using hsupport

/-- Two simple martingales with subordinate jumps yield an Osękowski-kernel
supermartingale. Each level is simple for its own filtration σ-algebra. -/
theorem _root_.MeasureTheory.Martingale.supermartingale_osekKernel {F : Filtration ℕ m₀}
    {f : (n : ℕ) → @SimpleFunc Ω (F n) H} {g : (n : ℕ) → @SimpleFunc Ω (F n) K}
    (hf : Martingale (fun n ↦ (f n : Ω → H)) F μ)
    (hg : Martingale (fun n ↦ (g n : Ω → K)) F μ) (p : ℝ)
    (hgf : ∀ n, ∀ᵐ ω ∂μ, ‖g (n + 1) ω - g n ω‖ ≤ ‖f (n + 1) ω - f n ω‖) :
    Supermartingale (fun n ω ↦ osekKernel p ‖f n ω‖ ‖g n ω‖) F μ := by
  let hsimple (n : ℕ) := @SimpleFunc.map Ω (H × K) ℝ (F n)
    (fun z ↦ osekKernel p ‖z.1‖ ‖z.2‖) (@SimpleFunc.pair Ω H K (F n) (f n) (g n))
  refine supermartingale_of_setIntegral_succ_le (fun n ↦ (hsimple n).stronglyMeasurable)
    (fun n ↦ (@SimpleFunc.comp Ω Ω ℝ m₀ (F n) (hsimple n) id
      (measurable_id'' (F.le n))).integrable_of_isFiniteMeasure (μ := μ)) ?_
  intro n s hs
  let d := (@SimpleFunc.comp Ω Ω H m₀ (F (n + 1)) (f (n + 1)) id
    (measurable_id'' (F.le (n + 1)))) -
    (@SimpleFunc.comp Ω Ω H m₀ (F n) (f n) id (measurable_id'' (F.le n)))
  let e := (@SimpleFunc.comp Ω Ω K m₀ (F (n + 1)) (g (n + 1)) id
    (measurable_id'' (F.le (n + 1)))) -
    (@SimpleFunc.comp Ω Ω K m₀ (F n) (g n) id (measurable_id'' (F.le n)))
  have hd : μ[(d : Ω → H) | F n] =ᵐ[μ] 0 := by
    simpa only [d, FunLike.coe_sub, SimpleFunc.coe_comp, Function.comp_id, sub_self] using
      hf.condExp_sub_ae_eq (le_refl n) n.le_succ
  have he : μ[(e : Ω → K) | F n] =ᵐ[μ] 0 := by
    simpa only [e, FunLike.coe_sub, SimpleFunc.coe_comp, Function.comp_id, sub_self] using
      hg.condExp_sub_ae_eq (le_refl n) n.le_succ
  simpa only [d, e, _root_.sub_apply, SimpleFunc.coe_comp,
    Function.comp_apply, id_eq, add_sub_cancel] using
    setIntegral_osekKernel_add_le (F.le n) p (f n) (g n) d e hd he (hgf n) hs

/-- For simple martingales with ordered initial norms and subordinate jumps, every
terminal Osękowski-kernel integral is nonpositive. -/
theorem _root_.MeasureTheory.Martingale.integral_osekKernel_le_zero {F : Filtration ℕ m₀}
    {f : (n : ℕ) → @SimpleFunc Ω (F n) H} {g : (n : ℕ) → @SimpleFunc Ω (F n) K}
    (hf : Martingale (fun n ↦ (f n : Ω → H)) F μ)
    (hg : Martingale (fun n ↦ (g n : Ω → K)) F μ) (p : ℝ)
    (hgf₀ : ∀ᵐ ω ∂μ, ‖g 0 ω‖ ≤ ‖f 0 ω‖)
    (hgf : ∀ n, ∀ᵐ ω ∂μ, ‖g (n + 1) ω - g n ω‖ ≤ ‖f (n + 1) ω - f n ω‖) (n : ℕ) :
    ∫ ω, osekKernel p ‖f n ω‖ ‖g n ω‖ ∂μ ≤ 0 := by
  have h := hf.supermartingale_osekKernel hg p hgf
  have hle := h.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hle
  exact hle.trans (integral_nonpos_of_ae (hgf₀.mono fun ω hω ↦
    osekKernel_nonpos p (norm_nonneg _) hω))

end TauCeti
