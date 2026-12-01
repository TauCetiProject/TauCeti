/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple
import TauCeti.Analysis.ODE.Gronwall.Quadratic
import TauCeti.Analysis.PDE.Parabolic.EnergyEstimate.Basic
import TauCeti.Analysis.PDE.Parabolic.Existence
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Linear parabolic equations with a forcing in `L²(a, b; V*) + L¹(a, b; H)`

Let `V ↪ H ↪ V*` be a Gelfand triple, given by a continuous linear map `ι : V →L[ℝ] H` with dense
range (`ContinuousLinearMap.gelfandDual`). Consider on a time interval `(a, b)` the abstract linear
parabolic problem

`u' + A(t) u = f + g`, `u(a) = u₀`,

in which part of the forcing, `f ∈ L²(a, b; V*)`, is square integrable with values in `V*`, and the
other part, `g ∈ L¹(a, b; H)`, is only integrable in time but takes values in `H`. Since `g` need
not lie in `L²(a, b; V*)`, the theory for a time derivative in `L²(a, b; V*)` does not apply to
it directly. This is the natural class of forces in the energy estimate: `f` is paired with `u` in
`L²(a, b; V)` and `g` with `u` in `L^∞(a, b; H)`.

Let `u ∈ L²(a, b; V)` have weak time derivative `d + g` in `V*`, with `d ∈ L²(a, b; V*)`. This file
proves the following.

* `ι ∘ u` has a representative `w` continuous on `[a, b]` with values in `H`
  (`TauCeti.HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual_add`).
* It satisfies the **energy identity** `‖w t‖² - ‖w s‖² = 2 ∫ₛᵗ (d(u) + ⟪g, w⟫)`
  (`TauCeti.HasWeakLineDerivOn.norm_sq_sub_norm_sq_eq_of_gelfandDual_add`).

For operators `A(t)` with Gårding's inequality `α ‖v‖² - β ‖ι v‖² ≤ A(t) v v`, it then proves:

* the **energy estimate**
  `‖w t‖² + α ∫ₐᵗ ‖u‖² ≤ 2 E (‖w a‖² + α⁻¹ ∫ₐᵗ ‖f‖²) + 4 (E ∫ₐᵗ ‖g‖)²`, `E = e^{2 β (t - a)}`
  (`TauCeti.HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_gelfandDual_add`);
* **uniqueness** of the solution with a given initial value
  (`TauCeti.HasWeakLineDerivOn.eqOn_and_ae_eq_of_gelfandDual_add`);
* **existence** of a solution for every `u₀ ∈ H`
  (`TauCeti.exists_hasWeakLineDerivOn_gelfandDual_add`).

The space `V` is a separable Banach space. The first two results assume that it carries a coercive
bounded bilinear form `B`. If `V` is a Hilbert space, this can be its inner product
(`TauCeti.isCoercive_innerSL`). In the estimate and in the existence theorem, Gårding's inequality
provides such a form.

## The argument

For `g ∈ L²(a, b; H)` the functional of `g` lies in `L²(a, b; V*)`, so everything is known. Let `gₙ`
be square integrable with `gₙ → g` in `L¹(a, b; H)`, and let `zₙ` solve `zₙ' + B zₙ = gₙ`,
`zₙ(a) = 0`. The energy identity for `zₙ - zₘ` and a quadratic Grönwall inequality
(`TauCeti.sq_add_le_of_sq_add_le_add_integral`) bound the difference in `L²(a, b; V)` and in
`C([a, b]; H)` by `∫ ‖gₙ - gₘ‖`, so `zₙ` converges in both spaces to some `z`.

Given `u` as above, `y = u - z` has the weak derivative `d + B z ∈ L²(a, b; V*)`, so it is covered
by the known theory. The functions `y + zₙ` then satisfy the energy identity and converge to `u`.
The identity says that `‖w‖²` has weak derivative `2 (d(u) + ⟪g, w⟫)`. Both this statement and the
equation itself pass to the limit, because all the terms converge in `L¹(a, b)`. For existence, add
to `z` the solution `y` of `y' + A(t) y = f + B z - A(t) z`, `y(a) = u₀`.

## References

* T. Tao, *254A, Notes 1: Local well-posedness of the Navier–Stokes equations*, Exercise 27, which
  has the energy estimate for the heat equation with a force in `L¹L²` plus the divergence of a
  field in `L²L²`.
* J.-L. Lions, E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*, Vol. I,
  Springer, 1972, Chapter 3.
-/

public section

open MeasureTheory Filter Set Real
open scoped Interval Topology InnerProductSpace ENNReal

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {a b : ℝ}

/-- `u` has weak time derivative `d + g` in `V*`, `w` is a representative of `ι ∘ u` continuous on
`[a, b]`, and the energy identity holds, stated as the weak derivative of `‖w‖²`. -/
private structure IsEvolution (ι : V →L[ℝ] H) (a b : ℝ) (u : ℝ → V) (d : ℝ → StrongDual ℝ V)
    (g w : ℝ → H) : Prop where
  deriv : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t)))
    (fun t ↦ d t + ι.gelfandDual (g t)) 1
  deriv_norm_sq : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ‖w t‖ ^ 2)
    (fun t ↦ 2 * (d t (u t) + ⟪g t, w t⟫_ℝ)) 1
  continuousOn : ContinuousOn w (Icc a b)
  ae_eq : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w

/-- If `g` is square integrable, the energy identity follows from the theory for a time derivative
in `L²(a, b; V*)`. -/
private theorem IsEvolution.of_memLp_two [CompleteSpace V] {u : ℝ → V}
    {d : ℝ → StrongDual ℝ V} {g w : ℝ → H}
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hd : MemLp d 2 (volume.restrict (Ioo a b)))
    (hg : MemLp g 2 (volume.restrict (Ioo a b)))
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t)))
      (fun t ↦ d t + ι.gelfandDual (g t)) 1)
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    IsEvolution ι a b u d g w where
  deriv := h
  deriv_norm_sq := by
    refine ((h.norm_sq_of_gelfandDual hu (hd.add (ι.gelfandDual.comp_memLp' hg))).congr_ae
      (hae.fun_comp fun x ↦ ‖x‖ ^ 2)).congr_ae_deriv ?_
    filter_upwards [hae] with t ht
    simp [← ht]
  continuousOn := hw
  ae_eq := hae

section Limit

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A continuous linear map preserves convergence in `L¹(a, b)`. -/
private theorem tendsto_lintegral_enorm_clm_sub (L : E →L[ℝ] F) {x : ℕ → ℝ → E} {x₀ : ℝ → E}
    (h : Tendsto (fun n ↦ ∫⁻ t in Ioo a b, ‖x n t - x₀ t‖ₑ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ t in Ioo a b, ‖L (x n t) - L (x₀ t)‖ₑ) atTop (𝓝 0) := by
  have h' := ENNReal.Tendsto.const_mul (a := ‖L‖ₑ) h (.inr eNorm_ne_top)
  rw [mul_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ ↦ zero_le)
    fun n ↦ ?_
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  gcongr with t
  rw [← map_sub]
  exact L.le_opENorm _

omit [NormedSpace ℝ E] in
/-- The sum of two sequences converging in `L¹(a, b)` converges in `L¹(a, b)`. -/
private theorem tendsto_lintegral_enorm_add_sub {x y : ℕ → ℝ → E} {x₀ y₀ : ℝ → E}
    (hx : ∀ n, AEStronglyMeasurable (x n) (volume.restrict (Ioo a b)))
    (hx₀ : AEStronglyMeasurable x₀ (volume.restrict (Ioo a b)))
    (h : Tendsto (fun n ↦ ∫⁻ t in Ioo a b, ‖x n t - x₀ t‖ₑ) atTop (𝓝 0))
    (h' : Tendsto (fun n ↦ ∫⁻ t in Ioo a b, ‖y n t - y₀ t‖ₑ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ t in Ioo a b, ‖x n t + y n t - (x₀ t + y₀ t)‖ₑ) atTop (𝓝 0) := by
  have h'' := h.add h'
  rw [add_zero] at h''
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'' (fun _ ↦ zero_le)
    fun n ↦ ?_
  rw [← lintegral_add_left' (f := fun t ↦ ‖x n t - x₀ t‖ₑ) ((hx n).sub hx₀).eNorm]
  gcongr with t
  rw [add_sub_add_comm]
  exact eNorm_add_le _ _

omit [NormedSpace ℝ E] in
/-- Convergence in `Lᵖ(a, b)` implies convergence in `L¹(a, b)`. -/
private theorem tendsto_lintegral_enorm_sub_of_tendsto_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : ℕ → ℝ → E} {x₀ : ℝ → E} {hx : ∀ n, MemLp (x n) p (volume.restrict (Ioo a b))}
    {hx₀ : MemLp x₀ p (volume.restrict (Ioo a b))}
    (h : Tendsto (fun n ↦ (hx n).toLp (x n)) atTop (𝓝 (hx₀.toLp x₀))) :
    Tendsto (fun n ↦ ∫⁻ t in Ioo a b, ‖x n t - x₀ t‖ₑ) atTop (𝓝 0) := by
  have hμ := Measure.restrict_restrict_of_subset (μ := (volume : Measure ℝ))
    (subset_refl (Ioo a b))
  simpa only [hμ] using tendsto_setLIntegral_enorm_sub_of_tendsto_Lp (W := Ioo a b) (by simp) h
    (fun n ↦ (hx n).coeFn_toLp) (by simpa only [hμ] using hx₀.coeFn_toLp)

/-- The product of two sequences converging in `Lᵖ(a, b)` and `L^q(a, b)`, where
`1/p + 1/q = 1/r` and `r ≥ 1`, converges in `L¹(a, b)`. -/
private theorem tendsto_lintegral_enorm_bilin_sub {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (1 ≤ r)] [ENNReal.HolderTriple p q r] (B : E →L[ℝ] F →L[ℝ] G) {x : ℕ → ℝ → E}
    {x₀ : ℝ → E} {y : ℕ → ℝ → F} {y₀ : ℝ → F}
    {hx : ∀ n, MemLp (x n) p (volume.restrict (Ioo a b))}
    {hx₀ : MemLp x₀ p (volume.restrict (Ioo a b))}
    {hy : ∀ n, MemLp (y n) q (volume.restrict (Ioo a b))}
    {hy₀ : MemLp y₀ q (volume.restrict (Ioo a b))}
    (h : Tendsto (fun n ↦ (hx n).toLp (x n)) atTop (𝓝 (hx₀.toLp x₀)))
    (h' : Tendsto (fun n ↦ (hy n).toLp (y n)) atTop (𝓝 (hy₀.toLp y₀))) :
    Tendsto (fun n ↦ ∫⁻ t in Ioo a b, ‖B (x n t) (y n t) - B (x₀ t) (y₀ t)‖ₑ) atTop (𝓝 0) := by
  have hμ := Measure.restrict_restrict_of_subset (μ := (volume : Measure ℝ))
    (subset_refl (Ioo a b))
  simpa only [hμ] using tendsto_setLIntegral_enorm_bilin_sub (r := r) B (W := Ioo a b) (by simp)
    h h' (fun n ↦ (hx n).coeFn_toLp) (by simpa only [hμ] using hx₀.coeFn_toLp)
    (fun n ↦ (hy n).coeFn_toLp) (by simpa only [hμ] using hy₀.coeFn_toLp)

omit [NormedSpace ℝ E] in
/-- A function continuous on `[a, b]` is bounded on `(a, b)`. -/
private theorem memLp_top_of_continuousOn {w : ℝ → E} (hw : ContinuousOn w (Icc a b)) :
    MemLp w ∞ (volume.restrict (Ioo a b)) :=
  hw.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self

omit [NormedSpace ℝ E] in
/-- Uniform convergence on `[a, b]` of continuous functions implies convergence in `L^∞(a, b)`. -/
private theorem tendsto_toLp_top_of_tendstoUniformlyOn {w : ℕ → ℝ → E} {w₀ : ℝ → E}
    (hw : ∀ n, ContinuousOn (w n) (Icc a b)) (hw₀ : ContinuousOn w₀ (Icc a b))
    (h : TendstoUniformlyOn w w₀ atTop (Icc a b)) :
    Tendsto (fun n ↦ (memLp_top_of_continuousOn (hw n)).toLp (w n)) atTop
      (𝓝 ((memLp_top_of_continuousOn hw₀).toLp w₀)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'', ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [EMetric.tendstoUniformlyOn_iff.1 h ε hε] with n hn
  rw [eLpNorm_exponent_top ((memLp_top_of_continuousOn (hw n)).sub
    (memLp_top_of_continuousOn hw₀)).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
  simpa [eDist_eq_eNorm_sub, eNorm_sub_rev] using (hn t (Ioo_subset_Icc_self ht)).le

omit [NormedSpace ℝ E] in
/-- Limits in `L¹(a, b)` are unique almost everywhere. -/
private theorem ae_eq_of_tendsto_lintegral_enorm_sub {x y : ℕ → ℝ → E} {x₀ y₀ : ℝ → E}
    (hx : ∀ n, AEStronglyMeasurable (x n) (volume.restrict (Ioo a b)))
    (hx₀ : AEStronglyMeasurable x₀ (volume.restrict (Ioo a b)))
    (hy₀ : AEStronglyMeasurable y₀ (volume.restrict (Ioo a b)))
    (hxy : ∀ n, x n =ᵐ[volume.restrict (Ioo a b)] y n)
    (h : Tendsto (fun n ↦ ∫⁻ t in Ioo a b, ‖x n t - x₀ t‖ₑ) atTop (𝓝 0))
    (h' : Tendsto (fun n ↦ ∫⁻ t in Ioo a b, ‖y n t - y₀ t‖ₑ) atTop (𝓝 0)) :
    x₀ =ᵐ[volume.restrict (Ioo a b)] y₀ := by
  have h₀ : ∫⁻ t in Ioo a b, ‖x₀ t - y₀ t‖ₑ ≤ 0 := by
    refine ge_of_tendsto (by simpa using h.add h') (.of_forall fun n ↦ ?_)
    rw [← lintegral_add_left' (f := fun t ↦ ‖x n t - x₀ t‖ₑ) ((hx n).sub hx₀).eNorm]
    refine lintegral_mono_ae ?_
    filter_upwards [hxy n] with t ht
    rw [← ht, eNorm_sub_rev (x n t) (x₀ t)]
    simpa using eNorm_add_le (x₀ t - x n t) (x n t - y₀ t)
  filter_upwards [(lintegral_eq_zero_iff' (hx₀.sub hy₀).eNorm).1 (nonpos_iff_eq_zero.1 h₀)]
    with t ht
  simpa [sub_eq_zero] using ht

end Limit

/-- **Closedness.** The equation and the energy identity pass to limits with `u → u₀` in
`L²(a, b; V)`, `d → d₀` in `L²(a, b; V*)`, `g → g₀` in `L¹(a, b; H)` and `w → w₀` uniformly on
`[a, b]`. -/
private theorem IsEvolution.of_tendsto {u : ℕ → ℝ → V} {u₀ : ℝ → V}
    {d : ℕ → ℝ → StrongDual ℝ V} {d₀ : ℝ → StrongDual ℝ V} {g : ℕ → ℝ → H} {g₀ : ℝ → H}
    {w : ℕ → ℝ → H} {w₀ : ℝ → H}
    {hu : ∀ n, MemLp (u n) 2 (volume.restrict (Ioo a b))}
    {hu₀ : MemLp u₀ 2 (volume.restrict (Ioo a b))}
    {hd : ∀ n, MemLp (d n) 2 (volume.restrict (Ioo a b))}
    {hd₀ : MemLp d₀ 2 (volume.restrict (Ioo a b))}
    {hg : ∀ n, MemLp (g n) 1 (volume.restrict (Ioo a b))}
    {hg₀ : MemLp g₀ 1 (volume.restrict (Ioo a b))}
    (hut : Tendsto (fun n ↦ (hu n).toLp (u n)) atTop (𝓝 (hu₀.toLp u₀)))
    (hdt : Tendsto (fun n ↦ (hd n).toLp (d n)) atTop (𝓝 (hd₀.toLp d₀)))
    (hgt : Tendsto (fun n ↦ (hg n).toLp (g n)) atTop (𝓝 (hg₀.toLp g₀)))
    (hwt : TendstoUniformlyOn w w₀ atTop (Icc a b))
    (h : ∀ n, IsEvolution ι a b (u n) (d n) (g n) (w n)) :
    IsEvolution ι a b u₀ d₀ g₀ w₀ := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hw₀ : ContinuousOn w₀ (Icc a b) :=
    hwt.continuousOn (.of_forall fun n ↦ (h n).continuousOn)
  have hwt' := tendsto_toLp_top_of_tendstoUniformlyOn (fun n ↦ (h n).continuousOn) hw₀ hwt
  have hιt := tendsto_lintegral_enorm_clm_sub ι (tendsto_lintegral_enorm_sub_of_tendsto_toLp hut)
  have hwL := tendsto_lintegral_enorm_sub_of_tendsto_toLp hwt'
  have hae : (fun t ↦ ι (u₀ t)) =ᵐ[volume.restrict (Ioo a b)] w₀ :=
    ae_eq_of_tendsto_lintegral_enorm_sub (fun n ↦ (ι.comp_memLp' (hu n)).aestronglyMeasurable)
      (ι.comp_memLp' hu₀).aestronglyMeasurable
      (memLp_top_of_continuousOn hw₀).aestronglyMeasurable (fun n ↦ (h n).ae_eq) hιt hwL
  refine ⟨?_, ?_, hw₀, hae⟩
  · refine hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub ?_ ?_ (fun n ↦ (h n).deriv)
      (tendsto_lintegral_enorm_clm_sub ι.gelfandDual hιt)
      (tendsto_lintegral_enorm_add_sub (fun n ↦ (hd n).aestronglyMeasurable)
        hd₀.aestronglyMeasurable (tendsto_lintegral_enorm_sub_of_tendsto_toLp hdt)
        (tendsto_lintegral_enorm_clm_sub ι.gelfandDual
          (tendsto_lintegral_enorm_sub_of_tendsto_toLp hgt)))
    · exact IntegrableOn.locallyIntegrableOn
        (((ι.gelfandDual.comp ι).comp_memLp' hu₀).integrable one_le_two)
    · exact IntegrableOn.locallyIntegrableOn ((hd₀.integrable one_le_two).add
        (ι.gelfandDual.integrable_comp (memLp_one_iff_integrable.1 hg₀)))
  · have hp := tendsto_lintegral_enorm_bilin_sub (r := 1)
      (ContinuousLinearMap.id ℝ (StrongDual ℝ V)) hdt hut
    have hq := tendsto_lintegral_enorm_bilin_sub (r := 1) (innerSL ℝ (E := H)) hgt hwt'
    have hsq := tendsto_lintegral_enorm_bilin_sub (r := ∞) (innerSL ℝ (E := H)) hwt' hwt'
    have hi : IntegrableOn (fun t ↦ ⟪g₀ t, w₀ t⟫_ℝ) (Ioo a b) :=
      memLp_one_iff_integrable.1 ((innerSL ℝ (E := H)).memLp_of_bilin 1 hg₀
        (memLp_top_of_continuousOn hw₀))
    have hin (x y : H) : innerSL ℝ x y = ⟪x, y⟫_ℝ := innerSL_apply_apply ℝ x y
    simp only [hin, real_inner_self_eq_norm_sq] at hq hsq
    refine hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
      (IntegrableOn.locallyIntegrableOn
        ((hw₀.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self))
      (IntegrableOn.locallyIntegrableOn (((hd₀.integrable_apply hu₀).add hi).const_mul 2))
      (fun n ↦ (h n).deriv_norm_sq) hsq ?_
    simpa using tendsto_lintegral_enorm_clm_sub ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (tendsto_lintegral_enorm_add_sub (fun n ↦ ((hd n).integrable_apply (hu n)).1)
        (hd₀.integrable_apply hu₀).1 hp hq)

/-- The energy identity, for an arbitrary representative. -/
private theorem IsEvolution.norm_sq_sub_norm_sq_eq {u : ℝ → V}
    {d : ℝ → StrongDual ℝ V} {g w w' : ℝ → H} (h : IsEvolution ι a b u d g w)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hd : MemLp d 2 (volume.restrict (Ioo a b)))
    (hg : MemLp g 1 (volume.restrict (Ioo a b))) (hw' : ContinuousOn w' (Icc a b))
    (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w') {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    ‖w' t‖ ^ 2 - ‖w' s‖ ^ 2 = ∫ r in s..t, 2 * (d r (u r) + ⟪g r, w' r⟫_ℝ) := by
  have hww : w =ᵐ[volume.restrict (Ioo a b)] w' := h.ae_eq.symm.trans hae
  have hi : IntegrableOn (fun t ↦ ⟪g t, w' t⟫_ℝ) (Ioo a b) :=
    memLp_one_iff_integrable.1 ((innerSL ℝ (E := H)).memLp_of_bilin 1 hg
      (memLp_top_of_continuousOn hw'))
  refine (HasWeakLineDerivOn.integral_eq_sub (h.deriv_norm_sq.congr_ae_deriv ?_)
    (((hd.integrable_apply hu).add hi).const_mul 2) (hw'.norm.pow 2)
    (hww.fun_comp fun x ↦ ‖x‖ ^ 2) hs ht).symm
  filter_upwards [hww] with r hr
  simp [hr]

/-- The energy estimate in which the forcing in `H` enters only through its `L¹` norm. -/
private theorem IsEvolution.norm_sq_add_le {u : ℝ → V} {d : ℝ → StrongDual ℝ V} {g w : ℝ → H}
    (h : IsEvolution ι a b u d g w)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hd : MemLp d 2 (volume.restrict (Ioo a b)))
    (hg : MemLp g 1 (volume.restrict (Ioo a b))) {F : ℝ → ℝ} (hF : IntegrableOn F (Ioo a b))
    (hF₀ : ∀ t, 0 ≤ F t) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hle : ∀ᵐ t ∂volume.restrict (Ioo a b),
      2 * d t (u t) ≤ F t - α * ‖u t‖ ^ 2 + 2 * β * ‖w t‖ ^ 2)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + α * ∫ r in a..t, ‖u r‖ ^ 2 ≤
      2 * exp (2 * β * (t - a)) * (‖w a‖ ^ 2 + ∫ r in a..t, F r) +
        4 * (exp (2 * β * (t - a)) * ∫ r in a..t, ‖g r‖) ^ 2 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have htb : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hu2 : IntegrableOn (fun r ↦ ‖u r‖ ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hgn : IntegrableOn (fun r ↦ ‖g r‖) (Ioo a b) := (memLp_one_iff_integrable.1 hg).norm
  have hw2 : IntegrableOn (fun r ↦ ‖w r‖ ^ 2) (Ioo a b) :=
    (h.continuousOn.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hgw : IntegrableOn (fun r ↦ ‖g r‖ * ‖w r‖) (Ioo a b) :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hg.norm
      (memLp_top_of_continuousOn h.continuousOn).norm)
  have hi : IntegrableOn (fun t ↦ ⟪g t, w t⟫_ℝ) (Ioo a b) :=
    memLp_one_iff_integrable.1 ((innerSL ℝ (E := H)).memLp_of_bilin 1 hg
      (memLp_top_of_continuousOn h.continuousOn))
  refine sq_add_le_of_sq_add_le_add_integral (φ := fun s ↦ ‖w s‖)
    (ψ := fun s ↦ α * ∫ r in a..s, ‖u r‖ ^ 2) ht.1 (h.continuousOn.norm.mono htb)
    (((TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hu2
      ha).const_smul α).mono htb) (fun _ _ ↦ norm_nonneg _) (fun s hs ↦ mul_nonneg hα
      (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ by positivity))
    (hgn.intervalIntegrable_of_mem_Icc ha ht) (fun _ _ ↦ norm_nonneg _) (by positivity)
    fun s hs ↦ ?_
  have hs' := htb hs
  have hid := h.norm_sq_sub_norm_sq_eq hu hd hg h.continuousOn h.ae_eq ha hs'
  have hsub : Ioo a s ⊆ Ioo a b := Ioo_subset_Ioo_right hs'.2
  have hR : IntegrableOn (fun r ↦ 2 * β * ‖w r‖ ^ 2 + 2 * (‖g r‖ * ‖w r‖)) (Ioo a b) :=
    (hw2.const_mul _).add (hgw.const_mul 2)
  have hu2' : IntegrableOn (fun r ↦ α * ‖u r‖ ^ 2) (Ioo a b) := hu2.const_mul α
  have hFu : IntegrableOn (fun r ↦ F r - α * ‖u r‖ ^ 2) (Ioo a b) := hF.sub hu2'
  have hle' : ∫ r in a..s, 2 * (d r (u r) + ⟪g r, w r⟫_ℝ) ≤
      ∫ r in a..s, (F r - α * ‖u r‖ ^ 2 + (2 * β * ‖w r‖ ^ 2 + 2 * (‖g r‖ * ‖w r‖))) := by
    rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_ae_restrict
      (IntegrableOn.mono_set (((hd.integrable_apply hu).add hi).const_mul 2) hsub)
      (IntegrableOn.mono_set (hFu.add hR) hsub) (ae_restrict_of_ae_restrict_of_subset hsub ?_)
    filter_upwards [hle] with r hr
    linarith [real_inner_le_norm (g r) (w r)]
  rw [intervalIntegral.integral_add (hFu.intervalIntegrable_of_mem_Icc ha hs')
    (hR.intervalIntegrable_of_mem_Icc ha hs'), intervalIntegral.integral_sub
    (hF.intervalIntegrable_of_mem_Icc ha hs') (hu2'.intervalIntegrable_of_mem_Icc ha hs'),
    intervalIntegral.integral_const_mul α] at hle'
  have hFt : ∫ r in a..s, F r ≤ ∫ r in a..t, F r :=
    intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 (.of_forall hF₀)
      (hF.intervalIntegrable_of_mem_Icc ha ht)
  linarith

omit [InnerProductSpace ℝ H] in
/-- Integrable functions are limits in `L¹` of square-integrable ones. -/
private theorem exists_memLp_two_tendsto_toLp_one {g : ℝ → H}
    (hg : MemLp g 1 (volume.restrict (Ioo a b))) :
    ∃ (x : ℕ → ℝ → H) (hx : ∀ n, MemLp (x n) 1 (volume.restrict (Ioo a b))),
      (∀ n, MemLp (x n) 2 (volume.restrict (Ioo a b))) ∧
        Tendsto (fun n ↦ (hx n).toLp (x n)) atTop (𝓝 (hg.toLp g)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  choose x hxg hx using fun n : ℕ ↦ hg.exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top
    (ε := ((n : ℝ≥0∞) + 1)⁻¹) (by simp)
  refine ⟨fun n ↦ x n, hx, fun n ↦ (x n).memLp_of_isFiniteMeasure 2 _, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) (fun _ ↦ zero_le)
    fun n ↦ ?_
  simpa [eLpNorm_sub_comm] using (hxg n).le

section Coercive

variable [CompleteSpace V] {B : V →L[ℝ] StrongDual ℝ V}

/-- Two solutions of `z' + B z = ι* g` that start at `0` differ in `L²(a, b; V)` and in
`C([a, b]; H)` by at most a multiple of the `L¹` distance of their forcings. -/
private theorem norm_sq_sub_add_le {C : ℝ} (hC : 0 ≤ C) (hB : ∀ v, C * ‖v‖ * ‖v‖ ≤ B v v)
    {z₁ z₂ : ℝ → V} {g₁ g₂ w₁ w₂ : ℝ → H}
    (hz₁ : MemLp z₁ 2 (volume.restrict (Ioo a b))) (hz₂ : MemLp z₂ 2 (volume.restrict (Ioo a b)))
    (hg₁ : MemLp g₁ 2 (volume.restrict (Ioo a b))) (hg₂ : MemLp g₂ 2 (volume.restrict (Ioo a b)))
    (hg₁' : MemLp g₁ 1 (volume.restrict (Ioo a b)))
    (hg₂' : MemLp g₂ 1 (volume.restrict (Ioo a b)))
    (h₁ : IsEvolution ι a b z₁ (fun t ↦ -B (z₁ t)) g₁ w₁)
    (h₂ : IsEvolution ι a b z₂ (fun t ↦ -B (z₂ t)) g₂ w₂) (h₀ : w₁ a = w₂ a)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w₁ t - w₂ t‖ ^ 2 + 2 * C * ∫ r in a..t, ‖z₁ r - z₂ r‖ ^ 2 ≤
      (2 * dist (hg₁'.toLp g₁) (hg₂'.toLp g₂)) ^ 2 := by
  have hz := hz₁.sub hz₂
  have hd : MemLp (fun t ↦ -B ((z₁ - z₂) t)) 2 (volume.restrict (Ioo a b)) :=
    (B.comp_memLp' hz).neg
  have h : IsEvolution ι a b (z₁ - z₂) (fun t ↦ -B ((z₁ - z₂) t)) (g₁ - g₂) (w₁ - w₂) := by
    refine .of_memLp_two hz hd (hg₁.sub hg₂) ?_ (h₁.continuousOn.sub h₂.continuousOn) ?_
    · refine ((h₁.deriv.sub h₂.deriv).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv
        (.of_forall fun t ↦ ?_)
      · simp
      · simp only [Pi.sub_apply, map_sub]
        abel
    · filter_upwards [h₁.ae_eq, h₂.ae_eq] with t ht₁ ht₂
      simp [← ht₁, ← ht₂]
  have hle := h.norm_sq_add_le hz hd (hg₁'.sub hg₂') (F := fun _ ↦ 0) integrableOn_zero
    (fun _ ↦ le_rfl) (α := 2 * C) (β := 0) (by positivity) le_rfl
    (.of_forall fun t ↦ by
      have := hB ((z₁ - z₂) t)
      simp only [neg_apply]
      linarith) ht
  refine hle.trans ?_
  have hint : IntegrableOn (fun r ↦ ‖(g₁ - g₂) r‖) (Ioo a b) :=
    (memLp_one_iff_integrable.1 (hg₁'.sub hg₂')).norm
  have hdist : ∫ r in a..t, ‖(g₁ - g₂) r‖ ≤ dist (hg₁'.toLp g₁) (hg₂'.toLp g₂) := by
    rw [dist_eq_norm, ← MemLp.toLp_sub]
    refine le_of_le_of_eq ?_
      (L1.norm_of_fun_eq_integral_norm (memLp_one_iff_integrable.1 (hg₁'.sub hg₂'))).symm
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hint (.of_forall fun _ ↦ norm_nonneg _)
      (.of_forall (Ioo_subset_Ioo_right ht.2))
  have h0 : 0 ≤ ∫ r in a..t, ‖(g₁ - g₂) r‖ :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
  simp only [Pi.sub_apply, h₀, sub_self, norm_zero, mul_zero, zero_mul, exp_zero, one_mul,
    intervalIntegral.integral_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, zero_add] at hdist h0 ⊢
  nlinarith

variable [TopologicalSpace.SeparableSpace V] [CompleteSpace H]

/-- For a coercive `B`, the solution of `z' + B z = ι* g`, `z(a) = 0`, with `g` only integrable is
obtained as the limit in `L²(a, b; V)` and in `C([a, b]; H)` of solutions with
square-integrable forcing. -/
private theorem exists_tendsto_isEvolution {C : ℝ} (hC : 0 < C)
    (hB : ∀ v, C * ‖v‖ * ‖v‖ ≤ B v v) (hι : DenseRange ι) (hab : a ≤ b) {g : ℝ → H}
    (hg : MemLp g 1 (volume.restrict (Ioo a b))) :
    ∃ (x : ℕ → ℝ → H) (hx : ∀ n, MemLp (x n) 1 (volume.restrict (Ioo a b)))
      (z : ℕ → ℝ → V) (hz : ∀ n, MemLp (z n) 2 (volume.restrict (Ioo a b)))
      (z₀ : ℝ → V) (hz₀ : MemLp z₀ 2 (volume.restrict (Ioo a b)))
      (w : ℕ → ℝ → H) (w₀ : ℝ → H),
      Tendsto (fun n ↦ (hx n).toLp (x n)) atTop (𝓝 (hg.toLp g)) ∧
      Tendsto (fun n ↦ (hz n).toLp (z n)) atTop (𝓝 (hz₀.toLp z₀)) ∧
      TendstoUniformlyOn w w₀ atTop (Icc a b) ∧
      (∀ n, MemLp (x n) 2 (volume.restrict (Ioo a b))) ∧
      (∀ n, IsEvolution ι a b (z n) (fun t ↦ -B (z n t)) (x n) (w n)) ∧ ∀ n, w n a = 0 := by
  obtain ⟨x, hx, hx₂, hxt⟩ := exists_memLp_two_tendsto_toLp_one hg
  choose z w hz _ hd hw hae hw₀ using fun n ↦
    exists_hasWeakLineDerivOn_gelfandDual (A := fun _ ↦ B) (Λ := ‖B‖) (α := C) (β := 0) hι hab
      (fun _ _ ↦ aestronglyMeasurable_const) (.of_forall fun _ ↦ le_rfl) hC
      (.of_forall fun _ v ↦ by linarith [hB v]) (ι.gelfandDual.comp_memLp' (hx₂ n)) 0
  have hev (n : ℕ) : IsEvolution ι a b (z n) (fun t ↦ -B (z n t)) (x n) (w n) :=
    .of_memLp_two (hz n) (B.comp_memLp' (hz n)).neg (hx₂ n)
      ((hd n).congr_ae_deriv (.of_forall fun t ↦ by simp [sub_eq_neg_add])) (hw n) (hae n)
  -- Both sequences are Cauchy because `x` is.
  have hxc := hxt.cauchySeq
  have hest (n m : ℕ) {t : ℝ} (ht : t ∈ Icc a b) := norm_sq_sub_add_le hC.le hB (hz n) (hz m)
    (hx₂ n) (hx₂ m) (hx n) (hx m) (hev n) (hev m) ((hw₀ n).trans (hw₀ m).symm) ht
  have hzc : CauchySeq fun n ↦ (hz n).toLp (z n) := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ ↦ dist_nonneg)
      (g := fun n ↦ √(2 / C) * dist ((hx n.1).toLp (x n.1)) ((hx n.2).toLp (x n.2))) (fun n ↦ ?_)
      (by simpa using (cauchySeq_iff_tendsto_dist_atTop_0.1 hxc).const_mul √(2 / C)))
    have h := hest n.1 n.2 (right_mem_Icc.2 hab)
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at h
    rw [← pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero, dist_eq_norm,
      ← MemLp.toLp_sub, MemLp.norm_toLp_sq, mul_pow, sq_sqrt (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ hC]
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg ‖w n.1 b - w n.2 b‖]
  have hwc : UniformCauchySeqOn w atTop (Icc a b) := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hxc (ε / 2) (by positivity)
    refine ⟨N, fun n hn m hm t ht ↦ ?_⟩
    have h : ‖w n t - w m t‖ ^ 2 ≤ (2 * dist ((hx n).toLp (x n)) ((hx m).toLp (x m))) ^ 2 :=
      (le_add_of_nonneg_right (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity))).trans (hest n m ht)
    rw [dist_eq_norm]
    linarith [pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 h, hN n hn m hm]
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete hzc
  choose! w' hw' using fun t (ht : t ∈ Icc a b) ↦ cauchySeq_tendsto_of_complete (hwc.cauchySeq ht)
  exact ⟨x, hx, z, hz, Z, Lp.memLp Z, w, w', hxt, by simpa using hZ,
    hwc.tendstoUniformlyOn_of_tendsto hw', hx₂, hev, hw₀⟩

/-- For a coercive `B` there is a solution `z` of `z' + B z = ι* g`, `z(a) = 0`, such that the
energy identity holds for `y + z` whenever `y` has a weak time derivative in `L²(a, b; V*)`. -/
private theorem exists_forall_isEvolution_add {C : ℝ} (hC : 0 < C)
    (hB : ∀ v, C * ‖v‖ * ‖v‖ ≤ B v v) (hι : DenseRange ι) (hab : a ≤ b) {g : ℝ → H}
    (hg : IntegrableOn g (Ioo a b)) :
    ∃ (z : ℝ → V) (w : ℝ → H), MemLp z 2 (volume.restrict (Ioo a b)) ∧ w a = 0 ∧
      ∀ (y : ℝ → V) (e : ℝ → StrongDual ℝ V) (q : ℝ → H),
        MemLp y 2 (volume.restrict (Ioo a b)) → MemLp e 2 (volume.restrict (Ioo a b)) →
        HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (y t))) e 1 →
        ContinuousOn q (Icc a b) → (fun t ↦ ι (y t)) =ᵐ[volume.restrict (Ioo a b)] q →
        IsEvolution ι a b (y + z) (fun t ↦ e t - B (z t)) g (q + w) := by
  obtain ⟨x, hx, z, hz, z₀, hz₀, w, w₀, hxt, hzt, hwt, hx₂, hev, hwa⟩ :=
    exists_tendsto_isEvolution hC hB hι hab (memLp_one_iff_integrable.2 hg)
  refine ⟨z₀, w₀, hz₀, tendsto_nhds_unique (hwt.tendsto_at (left_mem_Icc.2 hab))
    (by simp [hwa]), fun y e q hy he hd hq hae ↦ ?_⟩
  have hBz {v : ℝ → V} (hv : MemLp v 2 (volume.restrict (Ioo a b))) :
      MemLp (fun t ↦ e t - B (v t)) 2 (volume.restrict (Ioo a b)) := he.sub (B.comp_memLp' hv)
  have hBL {v : ℝ → V} (hv : MemLp v 2 (volume.restrict (Ioo a b))) :
      (hBz hv).toLp _ = he.toLp e - B.compLpL 2 (volume.restrict (Ioo a b)) (hv.toLp v) := by
    refine Lp.ext ?_
    filter_upwards [(hBz hv).coeFn_toLp, he.coeFn_toLp, hv.coeFn_toLp,
      Lp.coeFn_sub (he.toLp e) (B.compLpL 2 (volume.restrict (Ioo a b)) (hv.toLp v)),
      B.coeFn_compLpL (p := 2) (hv.toLp v)] with t h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.sub_apply, h₅, h₂, h₃]
  refine IsEvolution.of_tendsto (u := fun n ↦ y + z n) (d := fun n t ↦ e t - B (z n t)) (g := x)
    (w := fun n ↦ q + w n) (hu := fun n ↦ hy.add (hz n)) (hu₀ := hy.add hz₀)
    (hd := fun n ↦ hBz (hz n)) (hd₀ := hBz hz₀) (hg := hx) ?_ ?_ hxt ?_ fun n ↦ ?_
  · rw [MemLp.toLp_add hy hz₀]
    exact (hzt.const_add (hy.toLp y)).congr fun n ↦ (MemLp.toLp_add hy (hz n)).symm
  · rw [hBL hz₀]
    exact ((((B.compLpL 2 (volume.restrict (Ioo a b))).continuous.tendsto _).comp hzt).const_sub
      (he.toLp e)).congr fun n ↦ (hBL (hz n)).symm
  · simpa [Metric.tendstoUniformlyOn_iff] using hwt
  · refine .of_memLp_two (hy.add (hz n)) (hBz (hz n)) (hx₂ n) ?_ (hq.add (hev n).continuousOn) ?_
    · refine ((hd.add (hev n).deriv).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv
        (.of_forall fun t ↦ ?_)
      · simp
      · simp only [Pi.add_apply]
        abel
    · filter_upwards [hae, (hev n).ae_eq] with t h₁ h₂
      simp [← h₁, ← h₂]

/-- A function in `L²(a, b; V)` with weak time derivative in `L²(a, b; V*) + L¹(a, b; H)` has a
continuous representative for which the energy identity holds. -/
private theorem HasWeakLineDerivOn.exists_isEvolution (hB : IsCoercive B) (hι : DenseRange ι)
    (hab : a ≤ b) {u : ℝ → V} {d : ℝ → StrongDual ℝ V} {g : ℝ → H}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t)))
      (fun t ↦ d t + ι.gelfandDual (g t)) 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hd : MemLp d 2 (volume.restrict (Ioo a b)))
    (hg : IntegrableOn g (Ioo a b)) : ∃ w, IsEvolution ι a b u d g w := by
  obtain ⟨C, hC, hB⟩ := hB
  obtain ⟨z, w, hz, -, hz'⟩ := exists_forall_isEvolution_add hC hB hι hab hg
  -- `z` itself solves `z' + B z = ι* g`, so `y = u - z` has a derivative in `L²(a, b; V*)`.
  have h₀ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (z t)))
      (fun t ↦ -B (z t) + ι.gelfandDual (g t)) 1 := by
    have h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun _ : ℝ ↦ ι.gelfandDual (ι 0)) (fun _ ↦ B 0) 1 :=
      (hasWeakLineDerivOn_zero.congr_ae (.of_forall fun _ ↦ by simp)).congr_ae_deriv
        (.of_forall fun _ ↦ by simp)
    have h₂ : MemLp (fun _ : ℝ ↦ (0 : V)) 2 (volume.restrict (Ioo a b)) := by simp
    simpa using (hz' (fun _ ↦ 0) (fun _ ↦ B 0) (fun _ ↦ 0) h₂ (B.comp_memLp' h₂) h₁
      continuousOn_const (.of_forall fun _ ↦ map_zero ι)).deriv
  have he : MemLp (fun t ↦ d t + B (z t)) 2 (volume.restrict (Ioo a b)) :=
    hd.add (B.comp_memLp' hz)
  have hy : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι ((u - z) t))) (fun t ↦ d t + B (z t)) 1 := by
    refine ((h.sub h₀).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv (.of_forall fun t ↦ ?_)
    · simp
    · simp
  obtain ⟨q, hq, hae⟩ := hy.exists_continuousOn_ae_eq_of_gelfandDual (hu.sub hz) he
  exact ⟨q + w, by simpa using hz' _ _ q (hu.sub hz) he hy hq hae⟩

/-- **Continuity in time with a derivative in `L²(a, b; V*) + L¹(a, b; H)`.** Let `V` be a separable
Banach space that carries a coercive bounded bilinear form, and let `ι : V →L[ℝ] H` have dense
range. Let `u ∈ L²(a, b; V)`, and suppose that `t ↦ ι.gelfandDual (ι (u t))` has weak derivative
`d + ι.gelfandDual ∘ g` on `(a, b)` with `d ∈ L²(a, b; V*)` and `g ∈ L¹(a, b; H)`. Then `ι ∘ u`
agrees almost everywhere on `(a, b)` with a function continuous on `[a, b]`. For `g = 0` see
`TauCeti.HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual`. -/
theorem HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual_add (hB : IsCoercive B)
    (hι : DenseRange ι) {u : ℝ → V} {d : ℝ → StrongDual ℝ V} {g : ℝ → H}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t)))
      (fun t ↦ d t + ι.gelfandDual (g t)) 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hd : MemLp d 2 (volume.restrict (Ioo a b)))
    (hg : IntegrableOn g (Ioo a b)) :
    ∃ w : ℝ → H, ContinuousOn w (Icc a b) ∧
      (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w := by
  rcases le_or_gt a b with hab | hba
  · obtain ⟨w, hw⟩ := h.exists_isEvolution hB hι hab hu hd hg
    exact ⟨w, hw.continuousOn, hw.ae_eq⟩
  · exact ⟨0, continuousOn_const, by simp [Ioo_eq_empty_of_le hba.le, EventuallyEq]⟩

/-- **The energy identity with a derivative in `L²(a, b; V*) + L¹(a, b; H)`.** In the setting of
`TauCeti.HasWeakLineDerivOn.exists_continuousOn_ae_eq_of_gelfandDual_add`, let `w` be continuous on
`[a, b]` and equal to `ι ∘ u` almost everywhere on `(a, b)`. Then for all `s, t ∈ [a, b]`,
`‖w t‖² - ‖w s‖² = 2 ∫ₛᵗ (d(u) + ⟪g, w⟫)`. -/
theorem HasWeakLineDerivOn.norm_sq_sub_norm_sq_eq_of_gelfandDual_add (hB : IsCoercive B)
    (hι : DenseRange ι) {u : ℝ → V} {d : ℝ → StrongDual ℝ V} {g w : ℝ → H}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t)))
      (fun t ↦ d t + ι.gelfandDual (g t)) 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hd : MemLp d 2 (volume.restrict (Ioo a b)))
    (hg : IntegrableOn g (Ioo a b)) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 - ‖w s‖ ^ 2 = 2 * ∫ r in s..t, (d r (u r) + ⟪g r, w r⟫_ℝ) := by
  obtain ⟨w', hw'⟩ := h.exists_isEvolution hB hι (hs.1.trans hs.2) hu hd hg
  rw [hw'.norm_sq_sub_norm_sq_eq hu hd (memLp_one_iff_integrable.2 hg) hw hae hs ht,
    intervalIntegral.integral_const_mul]

end Coercive

section Parabolic

variable {A : ℝ → V →L[ℝ] StrongDual ℝ V} {α β Λ : ℝ} {f : ℝ → StrongDual ℝ V} {g : ℝ → H}

/-- At some time in `(a, b)`, Gårding's inequality holds. Its shift is a coercive form on `V`. -/
private theorem exists_isCoercive_of_ae_garding (hab : a < b) (hα : 0 < α)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v) :
    ∃ B : V →L[ℝ] StrongDual ℝ V, IsCoercive B := by
  have : (ae (volume.restrict (Ioo a b))).NeBot := ae_restrict_neBot.2 (by simpa using hab)
  obtain ⟨t, ht⟩ := hA.exists
  exact ⟨_, ι.isCoercive_add_smul_gelfandDual_comp hα ht⟩

variable [CompleteSpace V]

/-- **The energy estimate with a forcing in `L²(a, b; V*) + L¹(a, b; H)`.** Let `V` be a separable
Banach space, let `ι : V →L[ℝ] H` have dense range, and let `A(t)` satisfy Gårding's inequality
`α ‖v‖² - β ‖ι v‖² ≤ A(t) v v` with `α > 0` and `β ≥ 0` for almost every `t ∈ (a, b)`. Let
`u ∈ L²(a, b; V)` be a weak solution of `u' + A(t) u = f + ι* g`, where `f ∈ L²(a, b; V*)` and
`g ∈ L¹(a, b; H)`: its weak derivative is `d + ι* g`, where `d ∈ L²(a, b; V*)` and `d + A(t) u = f`
almost everywhere. Let `w` be its continuous representative. Then for every `t ∈ [a, b]`, with
`E = exp (2 β (t - a))`,
`‖w t‖² + α ∫ₐᵗ ‖u‖² ≤ 2 E (‖w a‖² + α⁻¹ ∫ₐᵗ ‖f‖²) + 4 (E ∫ₐᵗ ‖g‖)²`.
Only the `L¹` norm of `g` enters. -/
theorem HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_gelfandDual_add
    [TopologicalSpace.SeparableSpace V] [CompleteSpace H] (hι : DenseRange ι) {u : ℝ → V}
    {d : ℝ → StrongDual ℝ V} {w : ℝ → H}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t)))
      (fun t ↦ d t + ι.gelfandDual (g t)) 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b))) (hd : MemLp d 2 (volume.restrict (Ioo a b)))
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hg : IntegrableOn g (Ioo a b)) (hα : 0 < α)
    (hβ : 0 ≤ β)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (heq : ∀ᵐ t ∂volume.restrict (Ioo a b), d t + A t (u t) = f t)
    (hw : ContinuousOn w (Icc a b)) (hae : (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + α * ∫ s in a..t, ‖u s‖ ^ 2 ≤
      2 * exp (2 * β * (t - a)) * (‖w a‖ ^ 2 + α⁻¹ * ∫ s in a..t, ‖f s‖ ^ 2) +
        4 * (exp (2 * β * (t - a)) * ∫ s in a..t, ‖g s‖) ^ 2 := by
  rcases (ht.1.trans ht.2).eq_or_lt with rfl | hab
  · obtain rfl : t = a := le_antisymm ht.2 ht.1
    simpa using le_mul_of_one_le_left (sq_nonneg ‖w t‖) one_le_two
  obtain ⟨B, hB⟩ := exists_isCoercive_of_ae_garding hab hα hA
  obtain ⟨w', hw'⟩ := h.exists_isEvolution hB hι hab.le hu hd hg
  have hev : IsEvolution ι a b u d g w :=
    { hw' with
      deriv_norm_sq := by
        have hww : w' =ᵐ[volume.restrict (Ioo a b)] w := hw'.ae_eq.symm.trans hae
        refine (hw'.deriv_norm_sq.congr_ae (hww.fun_comp fun x ↦ ‖x‖ ^ 2)).congr_ae_deriv ?_
        filter_upwards [hww] with r hr
        rw [hr]
      continuousOn := hw
      ae_eq := hae }
  have := hev.norm_sq_add_le hu hd (memLp_one_iff_integrable.2 hg)
    (F := fun s ↦ α⁻¹ * ‖f s‖ ^ 2)
    (((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).const_mul _)
    (fun _ ↦ by positivity) hα.le hβ (by
      filter_upwards [hA, heq, hae] with r hAr heqr haer
      simpa only [haer] using two_mul_apply_le_of_garding hα hAr heqr) ht
  simpa only [intervalIntegral.integral_const_mul] using this

/-- **Uniqueness for a forcing in `L²(a, b; V*) + L¹(a, b; H)`.** Let `A(t)` satisfy Gårding's
inequality. Let `u₁` and `u₂` be weak solutions of `u' + A(t) u = f + ι* g` in `L²(a, b; V)`, with
weak derivatives `dᵢ + ι* g` such that `dᵢ ∈ L²(a, b; V*)` and `dᵢ + A(t) uᵢ = f`. If their
continuous representatives agree at `a`, then these agree on `[a, b]`, and `u₁ = u₂` almost
everywhere on `(a, b)`. -/
theorem HasWeakLineDerivOn.eqOn_and_ae_eq_of_gelfandDual_add {u₁ u₂ : ℝ → V}
    {d₁ d₂ : ℝ → StrongDual ℝ V} {w₁ w₂ : ℝ → H}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₁ t)))
      (fun t ↦ d₁ t + ι.gelfandDual (g t)) 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u₂ t)))
      (fun t ↦ d₂ t + ι.gelfandDual (g t)) 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo a b))) (hd₁ : MemLp d₁ 2 (volume.restrict (Ioo a b)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo a b))) (hd₂ : MemLp d₂ 2 (volume.restrict (Ioo a b)))
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hA : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (heq₁ : ∀ᵐ t ∂volume.restrict (Ioo a b), d₁ t + A t (u₁ t) = f t)
    (heq₂ : ∀ᵐ t ∂volume.restrict (Ioo a b), d₂ t + A t (u₂ t) = f t)
    (hw₁ : ContinuousOn w₁ (Icc a b)) (hae₁ : (fun t ↦ ι (u₁ t)) =ᵐ[volume.restrict (Ioo a b)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc a b)) (hae₂ : (fun t ↦ ι (u₂ t)) =ᵐ[volume.restrict (Ioo a b)] w₂)
    (h₀ : w₁ a = w₂ a) :
    EqOn w₁ w₂ (Icc a b) ∧ u₁ =ᵐ[volume.restrict (Ioo a b)] u₂ := by
  -- The difference `u₁ - u₂` and `0 = u₁ - u₁` both solve `y' + A y = 0`, `y(a) = 0`.
  have hsub {v : ℝ → V} {d : ℝ → StrongDual ℝ V}
      (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (v t)))
        (fun t ↦ d t + ι.gelfandDual (g t)) 1) :
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ ι.gelfandDual (ι ((u₁ - v) t))) (d₁ - d) 1 := by
    refine ((h₁.sub h).congr_ae (.of_forall fun t ↦ ?_)).congr_ae_deriv (.of_forall fun t ↦ ?_)
    · simp
    · simp
  have heq {v : ℝ → V} {d : ℝ → StrongDual ℝ V}
      (h : ∀ᵐ t ∂volume.restrict (Ioo a b), d t + A t (v t) = f t) :
      ∀ᵐ t ∂volume.restrict (Ioo a b), (d₁ - d) t + A t ((u₁ - v) t) = 0 := by
    filter_upwards [heq₁, h] with t ht₁ ht
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, sub_add_sub_comm, ht₁, ht, sub_self]
  have hae {v : ℝ → V} {q : ℝ → H} (h : (fun t ↦ ι (v t)) =ᵐ[volume.restrict (Ioo a b)] q) :
      (fun t ↦ ι ((u₁ - v) t)) =ᵐ[volume.restrict (Ioo a b)] w₁ - q := by
    filter_upwards [hae₁, h] with t ht₁ ht
    simp [← ht₁, ← ht]
  constructor
  · intro t ht
    have := (hsub h₂).eqOn_of_gelfandDual (hsub h₁) (hu₁.sub hu₂) (hd₁.sub hd₂) (hu₁.sub hu₁)
      (hd₁.sub hd₁) hα hβ hA (heq heq₂) (heq heq₁) (hw₁.sub hw₂) (hae hae₂) (hw₁.sub hw₁)
      (hae hae₁) (by simp [h₀]) ht
    simpa [sub_eq_zero] using this
  · filter_upwards [(hsub h₂).ae_eq_of_gelfandDual (hsub h₁) (hu₁.sub hu₂) (hd₁.sub hd₂)
      (hu₁.sub hu₁) (hd₁.sub hd₁) hα hβ hA (heq heq₂) (heq heq₁) (hw₁.sub hw₂) (hae hae₂)
      (hw₁.sub hw₁) (hae hae₁) (by simp [h₀])] with t ht
    simpa [sub_eq_zero] using ht

variable [TopologicalSpace.SeparableSpace V] [CompleteSpace H]

/-- **Existence for a forcing in `L²(a, b; V*) + L¹(a, b; H)`.** Let `V` be a separable Banach
space, `H` a Hilbert space and `ι : V →L[ℝ] H` with dense range. Let `A(t) : V →L[ℝ] V*` be weakly
measurable and essentially bounded by `Λ`, and let it satisfy Gårding's inequality
`α ‖v‖² - β ‖ι v‖² ≤ A(t) v v` with `α > 0`. Then for all `f ∈ L²(a, b; V*)`, `g ∈ L¹(a, b; H)` and
`u₀ ∈ H` there is a weak solution `u ∈ L²(a, b; V)` of `u' + A(t) u = f + ι* g`, `u(a) = u₀`. Its
weak derivative is `(f - A u) + ι* g` with `f - A u ∈ L²(a, b; V*)`, and the initial value is taken
by a representative `w` of `ι ∘ u` continuous on `[a, b]`. For `β ≥ 0` it is unique, by
`TauCeti.HasWeakLineDerivOn.eqOn_and_ae_eq_of_gelfandDual_add`. For `g = 0` see
`TauCeti.exists_hasWeakLineDerivOn_gelfandDual`. -/
theorem exists_hasWeakLineDerivOn_gelfandDual_add (hι : DenseRange ι) (hab : a ≤ b)
    (hA : ∀ u v, AEStronglyMeasurable (fun t ↦ A t u v) (volume.restrict (Ioo a b)))
    (hA_bound : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖A t‖ ≤ Λ) (hα : 0 < α)
    (hA_garding : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v, α * ‖v‖ ^ 2 - β * ‖ι v‖ ^ 2 ≤ A t v v)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hg : IntegrableOn g (Ioo a b)) (u₀ : H) :
    ∃ u : ℝ → V, ∃ w : ℝ → H, MemLp u 2 (volume.restrict (Ioo a b)) ∧
      MemLp (fun t ↦ f t - A t (u t)) 2 (volume.restrict (Ioo a b)) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ι.gelfandDual (ι (u t)))
        (fun t ↦ f t - A t (u t) + ι.gelfandDual (g t)) 1 ∧
      ContinuousOn w (Icc a b) ∧ (fun t ↦ ι (u t)) =ᵐ[volume.restrict (Ioo a b)] w ∧
      w a = u₀ := by
  rcases hab.eq_or_lt with rfl | hab'
  · obtain ⟨u, w, hu, hd, h, hw, hae, hw₀⟩ :=
      exists_hasWeakLineDerivOn_gelfandDual hι hab hA hA_bound hα hA_garding hf u₀
    exact ⟨u, w, hu, hd, h.congr_ae_deriv (by simp [EventuallyEq]), hw, hae, hw₀⟩
  obtain ⟨B, C, hC, hB⟩ := exists_isCoercive_of_ae_garding hab' hα hA_garding
  -- `z` solves `z' + B z = ι* g`, `z(a) = 0`. The rest `y` of the solution has square-integrable
  -- forcing.
  obtain ⟨z, q, hz, hq₀, hz'⟩ := exists_forall_isEvolution_add hC hB hι hab hg
  have hAz := hz.clm_apply_of_forall_aestronglyMeasurable_of_isCoercive ⟨C, hC, hB⟩ hA hA_bound
  obtain ⟨y, w, hy, hd, h, hw, hae, hw₀⟩ :=
    exists_hasWeakLineDerivOn_gelfandDual hι hab hA hA_bound hα hA_garding
      ((hf.add (B.comp_memLp' hz)).sub hAz) u₀
  have hev := hz' y _ w hy hd h hw hae
  have heq (t : ℝ) : (f + ⇑B ∘ z - fun t ↦ A t (z t)) t - A t (y t) - B (z t) =
      f t - A t ((y + z) t) := by
    simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, map_add]
    abel
  refine ⟨y + z, w + q, hy.add hz, ?_, ?_, hev.continuousOn, hev.ae_eq, by simp [hw₀, hq₀]⟩
  · exact (hd.sub (B.comp_memLp' hz)).ae_eq (.of_forall heq)
  · simpa only [heq] using hev.deriv

end Parabolic

end TauCeti
