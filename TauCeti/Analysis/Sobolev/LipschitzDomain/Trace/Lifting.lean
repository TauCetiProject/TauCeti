/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Intrinsic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Average.InverseDistance
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The bounded linear lifting of the trace

Let `Ω` be a bounded Lipschitz domain of a `d`-dimensional real inner product space, let `σ` be its
surface measure (`TauCeti.boundaryMeasure Ω`), and let `1 < p < ∞`. The trace operator of
`W^{1,p}(Ω)` has a linear right inverse on the fractional Sobolev space `W^{1-1/p,p}(∂Ω)`
(`TauCeti.boundarySobolevSet Ω (1 - 1 / p) p`): there are a linear map `T` and a constant `C` such
that for every `g ∈ Lᵖ(σ)` of finite boundary energy `[g]ᵖ` of order `1 - 1 / p`, the function
`T g ∈ W^{1,p}(Ω)` has trace `g`, and

`‖T g‖ ≤ C (‖g‖ₚ + [g])`.

This is the surjectivity half of Gagliardo's characterization of the traces of `W^{1,p}(Ω)`. The
exponent `p = 1` is excluded: there the space of traces is all of `L¹(∂Ω)`, which is not described
by a boundary energy, and by a theorem of Peetre the trace has no bounded linear right inverse.

## The argument

The lifting is an average of `g`, defined without boundary charts. For `x ∈ F` and `t ∈ ℝ`, with
`(x, t) ∉ ∂Ω × {0}`, let `U(x, t)` be the average of `g` over the boundary points `y` with weights
the inverse powers `(|x - y| ^ 2 + t ^ 2) ^ (-β / 2)` of the distance from `(x, t)` to `(y, 0)`
(`TauCeti.invDistAverage`), where `β = 2 (d - 1) + p`. Then:

* `T g = U(·, 0)` on `Ω`, and the functions `U(·, t)` with `t > 0` are continuous on the whole
  space, so that their traces are their restrictions to `∂Ω`;
* balls centred on `∂Ω` have surface measure at least `c r ^ (d - 1)`
  (`Set.IsLipschitzDomain.exists_forall_ofReal_mul_rpow_le_boundaryMeasure_closedBall`), so that the
  `p`-th powers of `U(·, t)` and of its derivative are at most

  `C ∫ |x - y| ^ (-(d - 1)) |g y| ^ p dσ(y)` and
  `C ∫∫ (|x - y| + |y - y'|) ^ (-(2 (d - 1) + p)) |g y - g y'| ^ p dσ(y') dσ(y)`,

  uniformly in `0 ≤ t ≤ 1`. By Tonelli's theorem the integral of the first over `Ω` is at most
  `C ‖g‖ₚᵖ`, and that of the second is a multiple of `[g]ᵖ`; this is where `p > 1` is used;
* by dominated convergence `U(·, t) → U(·, 0)` in `W^{1,p}(Ω)` as `t → 0`, while on the boundary
  `‖U(·, t) - g‖ₚᵖ ≤ C t ^ (p - 1) [g]ᵖ`. By continuity of the trace operator, the trace of `T g` is
  `g`.

The formula for `U(·, 0)` is linear in `g ∈ Lᵖ(σ)`, but its values lie in `W^{1,p}(Ω)` only when the
boundary energy is finite. To obtain a linear map on all of `Lᵖ(σ)` it is composed with a linear
left inverse of the inclusion of `W^{1,p}(Ω)` in the space of classes of measurable functions; the
values of `T` at functions of infinite energy carry no information.

## Main statements

* `TauCeti.W1p.exists_traceLifting_of_isLipschitzDomain`: the lifting for the trace operator
  `TauCeti.W1p.frontierTraceOfIsLipschitzDomain` of a bounded Lipschitz domain of a Euclidean space,
  for an arbitrary Haar measure.
* `TauCeti.W1p.exists_traceLifting`: the lifting for the trace operator `TauCeti.W1p.frontierTrace`
  of a bounded Lipschitz domain of the model space `ℝ × E`.

## References

* E. Gagliardo, *Caratterizzazioni delle tracce sulla frontiera relative ad alcune classi di
  funzioni in n variabili*, Rend. Sem. Mat. Univ. Padova **27** (1957), 284–305.
* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Theorem 1.5.1.3.
* J. Nečas, *Direct Methods in the Theory of Elliptic Equations*, Chapter 2.
* J. Peetre, *A counterexample connected with Gagliardo's trace theorem*, Comment. Math. Special
  Issue **2** (1979), 277–282, for `p = 1`.
* A. Jonsson and H. Wallin, *Function Spaces on Subsets of `ℝⁿ`*, Math. Reports 2, Harwood, 1984,
  for extensions from regular sets by averages.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace WithLp
open scoped ENNReal NNReal Topology

namespace TauCeti

/-! ### The integral of the kernel over the space -/

section Integration

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The integral over a `d`-dimensional space of `(‖x - y‖ + r) ^ (-β)`, for `d < β` and `r > 0`, is
a multiple of `r ^ (d - β)`. -/
private theorem lintegral_add_norm_sub_rpow_neg (mu : Measure F) [mu.IsAddHaarMeasure] {β r : ℝ}
    (hβ : (finrank ℝ F : ℝ) < β) (hr : 0 < r) (y : F) :
    ∫⁻ x, ENNReal.ofReal ((‖x - y‖ + r) ^ (-β)) ∂mu =
      ENNReal.ofReal (∫ x : F, (1 + ‖x‖) ^ (-β) ∂mu) *
        ENNReal.ofReal (r ^ ((finrank ℝ F : ℝ) - β)) := by
  rw [lintegral_sub_right_eq_self (fun x ↦ ENNReal.ofReal ((‖x‖ + r) ^ (-β))) y,
    ← ENNReal.ofReal_mul (integral_nonneg fun x ↦ by positivity), mul_comm,
    ← integral_add_norm_rpow_neg mu β hr, ofReal_integral_eq_lintegral_ofReal
      (integrable_add_norm_rpow_neg mu hβ hr) (.of_forall fun x ↦ by positivity)]
  simp_rw [add_comm r]

/-- Tonelli's theorem for the kernel `(‖x - ι y‖ + ‖ι y - ι y'‖) ^ (-β)`: integrating in `x` over a
space of dimension `d < β` leaves the kernel `‖ι y - ι y'‖ ^ (d - β)`. The weight `h` has to vanish
on the diagonal, where the integral in `x` diverges. -/
private theorem lintegral_gradientKernel_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SFinite ν] (mu : Measure F) [mu.IsAddHaarMeasure] {ι : α → F} (hι : Measurable ι)
    (hι' : Function.Injective ι) {h : α → α → ℝ≥0∞} (hh : Measurable (Function.uncurry h))
    (h0 : ∀ y, h y y = 0) {β : ℝ} (hβ : (finrank ℝ F : ℝ) < β) :
    ∫⁻ x, ∫⁻ y, ∫⁻ y', ENNReal.ofReal ((‖x - ι y‖ + ‖ι y - ι y'‖) ^ (-β)) * h y y' ∂ν ∂ν ∂mu =
      ENNReal.ofReal (∫ x : F, (1 + ‖x‖) ^ (-β) ∂mu) *
        ∫⁻ y, ∫⁻ y', ENNReal.ofReal (‖ι y - ι y'‖ ^ ((finrank ℝ F : ℝ) - β)) * h y y' ∂ν ∂ν := by
  have hk : Measurable fun w : (F × α) × α ↦
      ENNReal.ofReal ((‖w.1.1 - ι w.1.2‖ + ‖ι w.1.2 - ι w.2‖) ^ (-β)) * h w.1.2 w.2 := by
    have : Measurable fun w : (F × α) × α ↦ h w.1.2 w.2 :=
      hh.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    fun_prop
  rw [lintegral_lintegral_swap hk.lintegral_prod_right'.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  rw [lintegral_lintegral_swap (f := fun x y' ↦
      ENNReal.ofReal ((‖x - ι y‖ + ‖ι y - ι y'‖) ^ (-β)) * h y y')
      (hk.comp (f := fun w : F × α ↦ ((w.1, y), w.2)) (by fun_prop)).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y' ↦ ?_
  rcases eq_or_ne y y' with rfl | hne
  · simp [h0]
  · rw [lintegral_mul_const _ (by fun_prop), lintegral_add_norm_sub_rpow_neg mu hβ
      (norm_pos_iff.2 (sub_ne_zero.2 (hι'.ne hne))), mul_assoc]

end Integration

/-! ### Points at height `t` above the space -/

section Slices

variable {F : Type*} [NormedAddCommGroup F]

/-- A point `y ∈ K` as the point `(y, 0)` of `F × ℝ`. -/
private def floorPoint (K : Set F) (y : K) : WithLp 2 (F × ℝ) := WithLp.toLp 2 ((y : F), (0 : ℝ))

/-- The inclusion of `K × {0}` is continuous. -/
private theorem continuous_floorPoint (K : Set F) : Continuous (floorPoint K) :=
  (WithLp.prod_continuous_toLp 2 F ℝ).comp (continuous_subtypeVal.prodMk continuous_const)

/-- The inclusion of `K × {0}` is isometric. -/
private theorem norm_floorPoint_sub (K : Set F) (y y' : K) :
    ‖floorPoint K y - floorPoint K y'‖ = ‖(y : F) - y'‖ := by
  simpa only [dist_eq_norm, floorPoint] using
    (isometry_toLp_prodMk_right 2 (0 : ℝ)).dist_eq (y : F) y'

/-- The distance from `(x, t)` to `(y, 0)` is at least `‖x - y‖`. -/
private theorem norm_sub_le_norm_toLp_sub_floorPoint (K : Set F) (x : F) (t : ℝ) (y : K) :
    ‖x - y‖ ≤ ‖WithLp.toLp 2 (x, t) - floorPoint K y‖ :=
  WithLp.norm_fst_le _ (WithLp.toLp 2 (x, t) - floorPoint K y)

/-- The distance from `(x, t)` to `(y, 0)` is at most `‖x - y‖ + |t|`. -/
private theorem norm_toLp_sub_floorPoint_le (K : Set F) (x : F) (t : ℝ) (y : K) :
    ‖WithLp.toLp 2 (x, t) - floorPoint K y‖ ≤ ‖x - y‖ + |t| := by
  refine (WithLp.prod_norm_le_norm_fst_add_norm_snd _).trans_eq ?_
  simp [floorPoint]

omit [NormedAddCommGroup F] in
/-- The point `(x, t)` lies off `K × {0}` when `x ∉ K` or `t ≠ 0`. -/
private theorem toLp_notMem_range_floorPoint {K : Set F} {x : F} {t : ℝ} (h : x ∉ K ∨ t ≠ 0) :
    WithLp.toLp 2 (x, t) ∉ range (floorPoint K) := by
  rintro ⟨y, hy⟩
  have h1 : (y : F) = x := congrArg WithLp.fst hy
  have h2 : (0 : ℝ) = t := congrArg WithLp.snd hy
  exact h.elim (fun hx ↦ hx (h1 ▸ y.property)) fun ht ↦ ht h2.symm

/-- For `y ∈ K` the distance from `(y, t)` to `K × {0}` is at most `|t|`. -/
private theorem infDist_toLp_floorPoint_le {K : Set F} {y : F} (hy : y ∈ K) (t : ℝ) :
    infDist (WithLp.toLp 2 (y, t)) (range (floorPoint K)) ≤ |t| := by
  refine (infDist_le_dist_of_mem (mem_range_self ⟨y, hy⟩)).trans ?_
  rw [dist_eq_norm]
  simpa using norm_toLp_sub_floorPoint_le K y t ⟨y, hy⟩

variable [NormedSpace ℝ F]

/-- The inclusion of the space at height `t` is `C¹`. -/
private theorem contDiff_toLp_prodMk (t : ℝ) :
    ContDiff ℝ 1 fun x : F ↦ (WithLp.toLp 2 (x, t) : WithLp 2 (F × ℝ)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F ℝ).symm.contDiff.comp (contDiff_id.prodMk contDiff_const)

omit [NormedSpace ℝ F] in
/-- The inclusion of the space at height `t` is isometric, hence `1`-Lipschitz. -/
private theorem lipschitzWith_toLp_prodMk (t : ℝ) :
    LipschitzWith 1 fun x : F ↦ (WithLp.toLp 2 (x, t) : WithLp 2 (F × ℝ)) :=
  (isometry_toLp_prodMk_right 2 t).lipschitzWith

end Slices

/-! ### Dominated families of `C¹` functions in `W^{1,p}` -/

section Dominated

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Ω : Opens F}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A pointwise bound on `‖f‖ ^ p` gives a bound on the `Lᵖ` seminorm of `f`. -/
private theorem eLpNorm_le_lintegral_rpow {α G : Type*} [MeasurableSpace α] {m : Measure α}
    [NormedAddCommGroup G] {f : α → G} {V : α → ℝ≥0∞} (hp : p ≠ ∞) (hf : AEStronglyMeasurable f m)
    (hV : ∀ᵐ x ∂m, ‖f x‖ₑ ^ p.toReal ≤ V x) :
    eLpNorm f p m ≤ (∫⁻ x, V x ∂m) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le Fact.out).ne' hp hf]
  gcongr ?_ ^ _
  exact lintegral_mono_ae hV

/-- Dominated convergence in `Lᵖ` as `t → 0⁺`, for a family whose `p`-th powers have an integrable
majorant. -/
private theorem tendsto_eLpNorm_sub_of_rpow_le {α G : Type*} [MeasurableSpace α] {m : Measure α}
    [NormedAddCommGroup G] {f : ℝ → α → G} {V : α → ℝ≥0∞} (hp : p ≠ ∞) (hVm : Measurable V)
    (hV : ∫⁻ x, V x ∂m ≠ ∞) (hf : ∀ t ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (f t) m)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂m, ‖f t x‖ₑ ^ p.toReal ≤ V x)
    (hlim : ∀ᵐ x ∂m, Tendsto (fun t ↦ f t x) (𝓝[>] 0) (𝓝 (f 0 x))) :
    Tendsto (fun t ↦ eLpNorm (f t - f 0) p m) (𝓝[>] 0) (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc (0 : ℝ) 1 :=
    mem_of_superset (Ioc_mem_nhdsGT one_pos) Ioc_subset_Icc_self
  refine tendsto_eLpNorm_sub_of_ae_tendsto_of_eNorm_le hp (hev.mono hf)
    (M := fun x ↦ V x ^ (1 / p.toReal)) ?_ (hev.mono fun t ht ↦ (hle t ht).mono fun x hx ↦ ?_) hlim
  · have hm : AEStronglyMeasurable (fun x ↦ V x ^ (1 / p.toReal)) m :=
      (hVm.pow_const _).aestronglyMeasurable
    rw [memLp_iff_eLpNorm_of_ne_zero hp0, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    simpa [← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne'] using hV
  · rwa [one_div, ENNReal.le_rpow_inv_iff hq]

open scoped Gradient in
/-- Dominated convergence in `W^{1,p}(Ω)` as `t → 0⁺`: a family of `C¹` functions on `Ω` which
converges pointwise together with its derivatives, with integrable majorants of the `p`-th powers,
converges in `W^{1,p}(Ω)`. -/
private theorem W1p.exists_tendsto_of_rpow_le (hp : p ≠ ∞) {u : ℝ → F → ℝ} {V G : F → ℝ≥0∞}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ 1 (u t) Ω)
    (hVm : Measurable V) (hV : ∫⁻ x in Ω, V x ∂mu ≠ ∞)
    (hGm : Measurable G) (hG : ∫⁻ x in Ω, G x ∂mu ≠ ∞)
    (huV : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ω, ‖u t x‖ₑ ^ p.toReal ≤ V x)
    (huG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ω, ‖fderiv ℝ (u t) x‖ₑ ^ p.toReal ≤ G x)
    (hlim : ∀ x ∈ Ω, Tendsto (fun t ↦ u t x) (𝓝[>] 0) (𝓝 (u 0 x)))
    (hlim' : ∀ x ∈ Ω, Tendsto (fun t ↦ fderiv ℝ (u t) x) (𝓝[>] 0) (𝓝 (fderiv ℝ (u 0) x))) :
    ∃ v : ℝ → W1p mu Ω p,
      (∀ t ∈ Icc (0 : ℝ) 1, W1p.value (v t) =ᵐ[mu.restrict Ω] u t) ∧
      ‖v 0‖ₑ ≤ (∫⁻ x in Ω, V x ∂mu) ^ (1 / p.toReal) + (∫⁻ x in Ω, G x ∂mu) ^ (1 / p.toReal) ∧
      Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hmem := ae_restrict_mem (μ := mu) Ω.isOpen.measurableSet
  have hum : ∀ t ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (u t) (mu.restrict Ω) := fun t ht ↦
    (hu t ht).continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet
  have hgm : ∀ t ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (∇ (u t)) (mu.restrict Ω) := fun t ht ↦
    ((InnerProductSpace.toDual ℝ F).symm.continuous.comp_continuousOn
      ((hu t ht).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)).aestronglyMeasurable
        Ω.isOpen.measurableSet
  have huV' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂mu.restrict Ω, ‖u t x‖ₑ ^ p.toReal ≤ V x := fun t ht ↦
    hmem.mono fun x hx ↦ huV t ht x hx
  have huG' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂mu.restrict Ω, ‖∇ (u t) x‖ₑ ^ p.toReal ≤ G x :=
    fun t ht ↦ hmem.mono fun x hx ↦ by
      rw [_root_.gradient, LinearIsometryEquiv.eNorm_map]
      exact huG t ht x hx
  have hfin {W : F → ℝ≥0∞} (hW : ∫⁻ x in Ω, W x ∂mu ≠ ∞) :
      (∫⁻ x in Ω, W x ∂mu) ^ (1 / p.toReal) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hW
  have key : ∀ t : ℝ, ∃ v : W1p mu Ω p, t ∈ Icc (0 : ℝ) 1 →
      W1p.value v =ᵐ[mu.restrict Ω] u t ∧ W1p.gradient v =ᵐ[mu.restrict Ω] ∇ (u t) := fun t ↦ by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨v, hv⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn (mu := mu) (p := p) (hu t ht)
        ((memLp_iff_eLpNorm_of_ne_zero hp0).2 <|
          (eLpNorm_le_lintegral_rpow hp (hum t ht) (huV' t ht)).trans_lt (hfin hV))
        ((memLp_iff_eLpNorm_of_ne_zero hp0).2 <|
          (eLpNorm_le_lintegral_rpow hp (hgm t ht) (huG' t ht)).trans_lt (hfin hG))
      exact ⟨v, fun _ ↦ hv⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose v hv using key
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Icc (0 : ℝ) 1 :=
    mem_of_superset (Ioc_mem_nhdsGT one_pos) Ioc_subset_Icc_self
  refine ⟨v, fun t ht ↦ (hv t ht).1, ?_, W1p.tendsto_iff_value_gradient.2 ⟨?_, ?_⟩⟩
  · refine (W1p.enorm_le_enorm_value_add_enorm_gradient (v 0)).trans (add_le_add ?_ ?_)
    · rw [Lp.eNorm_def, eLpNorm_congr_ae (hv 0 h0).1]
      exact eLpNorm_le_lintegral_rpow hp (hum 0 h0) (huV' 0 h0)
    · rw [Lp.eNorm_def, eLpNorm_congr_ae (hv 0 h0).2]
      exact eLpNorm_le_lintegral_rpow hp (hgm 0 h0) (huG' 0 h0)
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (tendsto_eLpNorm_sub_of_rpow_le hp hVm hV hum huV'
      (hmem.mono fun x hx ↦ hlim x hx)).congr' (hev.mono fun t ht ↦ ?_)
    exact (eLpNorm_congr_ae ((hv t ht).1.sub (hv 0 h0).1)).symm
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine (tendsto_eLpNorm_sub_of_rpow_le (f := fun t ↦ ∇ (u t)) hp hGm hG hgm huG'
      (hmem.mono fun x hx ↦ ((InnerProductSpace.toDual ℝ F).symm.continuous.tendsto _).comp
        (hlim' x hx))).congr' (hev.mono fun t ht ↦ ?_)
    exact (eLpNorm_congr_ae ((hv t ht).2.sub (hv 0 h0).2)).symm

end Dominated

/-! ### The average of a boundary datum -/

section BoundaryAverage

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- The value at `(x, t)` of the average of the boundary datum `g`, with weights the powers of
exponent `-(2 (d - 1) + q)` of the distance from `(x, t)` to the points `(y, 0)`, `y ∈ ∂Ω`. The
slice at height `t = 0` is the lifting of `g`. -/
private def boundaryAverage (Ω : Set F) (q : ℝ) (g : F → ℝ) (t : ℝ) (x : F) : ℝ :=
  invDistAverage (surfaceMeasure Ω) (floorPoint (frontier Ω)) (2 * ((finrank ℝ F : ℝ) - 1) + q)
    (fun y ↦ g y) (toLp 2 (x, t))

/-- The majorant of the `q`-th power of the average: the integral of `‖x - y‖ ^ (1 - d) |g y| ^ q`
over the boundary points `y`. -/
private def valueMajorant (Ω : Set F) (q : ℝ) (g : F → ℝ) (x : F) : ℝ≥0∞ :=
  ∫⁻ y : frontier Ω, ‖(y : F) - x‖ₑ ^ (1 - (finrank ℝ F : ℝ)) * ‖g y‖ₑ ^ q ∂surfaceMeasure Ω

/-- The majorant of the `q`-th power of the derivative of the average: the double integral of
`(‖x - y‖ + ‖y - y'‖) ^ (-(2 (d - 1) + q)) |g y - g y'| ^ q` over the boundary points `y`, `y'`. -/
private def derivMajorant (Ω : Set F) (q : ℝ) (g : F → ℝ) (x : F) : ℝ≥0∞ :=
  ∫⁻ y : frontier Ω, ∫⁻ y' : frontier Ω, ENNReal.ofReal
    ((‖x - y‖ + ‖(y : F) - y'‖) ^ (-(2 * ((finrank ℝ F : ℝ) - 1) + q))) * ‖g y - g y'‖ₑ ^ q
      ∂surfaceMeasure Ω ∂surfaceMeasure Ω

variable {Ω : Set F} {q c R : ℝ} {g : F → ℝ} {x : F} {t : ℝ}

/-- The lower growth bound for the surface measure, for the balls of radius `r ≤ R` centred on
`∂Ω × {0}`. -/
private def HasLowerGrowth (Ω : Set F) (c R : ℝ) : Prop :=
  0 < c ∧ ∀ (y : frontier Ω) (r : ℝ), 0 < r → r ≤ R → ENNReal.ofReal
    (c * r ^ ((finrank ℝ F : ℝ) - 1)) ≤
      surfaceMeasure Ω (floorPoint (frontier Ω) ⁻¹' closedBall (floorPoint (frontier Ω) y) r)

omit [FiniteDimensional ℝ F] in
/-- The surface measure of a Lipschitz domain with compact frontier satisfies the lower growth bound
up to every given radius. -/
private theorem exists_hasLowerGrowth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hΩ : Ω.IsLipschitzDomain E) (hc : IsCompact (frontier Ω)) (R : ℝ) :
    ∃ c, HasLowerGrowth Ω c R := by
  obtain ⟨c, hc0, h⟩ :=
    hΩ.exists_forall_ofReal_mul_rpow_le_boundaryMeasure_closedBall hc R
  refine ⟨c, hc0, fun y r hr hrR ↦ (h y y.property r hr.le hrR).trans ?_⟩
  rw [surfaceMeasure_apply, ← Measure.restrict_eq_self_of_ae_mem
    (ae_iff.2 (boundaryMeasure_compl_frontier Ω)), Measure.restrict_apply measurableSet_closedBall]
  refine (measure_mono ?_).trans (Measure.le_restrict_apply _ _)
  rintro x ⟨hx, hxK⟩
  refine ⟨⟨⟨x, hxK⟩, ?_, rfl⟩, hxK⟩
  rwa [mem_preimage, mem_closedBall, dist_eq_norm, norm_floorPoint_sub, ← dist_eq_norm]

omit [FiniteDimensional ℝ F] in
/-- The surface measure of a nonempty frontier does not vanish, by the lower growth bound. -/
private theorem neZero_surfaceMeasure [Nonempty (frontier Ω)] (h : HasLowerGrowth Ω c R)
    (hR : 0 < R) : NeZero (surfaceMeasure Ω) := by
  refine ⟨fun h0 ↦ ?_⟩
  have := h.2 (Classical.arbitrary _) R hR le_rfl
  rw [h0, FunLike.coe_zero, Pi.zero_apply, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  exact absurd this (not_le.2 (mul_pos h.1 (by positivity)))

omit [FiniteDimensional ℝ F] in
/-- The slice at height `t` of the average is `C¹` off the frontier, and on the whole space when
`t ≠ 0`. -/
private theorem contDiffOn_boundaryAverage [CompactSpace (frontier Ω)] {U : Set F}
    (hU : ∀ x ∈ U, x ∉ frontier Ω ∨ t ≠ 0) :
    ContDiffOn ℝ 1 (boundaryAverage Ω q g t) U :=
  (contDiffOn_invDistAverage (continuous_floorPoint _)).comp (contDiff_toLp_prodMk t).contDiffOn
    fun x hx ↦ toLp_notMem_range_floorPoint (hU x hx)

variable [IsFiniteMeasure (surfaceMeasure Ω)] [CompactSpace (frontier Ω)] [Nonempty (frontier Ω)]

omit [FiniteDimensional ℝ F] in
/-- The `q`-th power of the average is bounded by its majorant, uniformly in the height. -/
private theorem eNorm_boundaryAverage_rpow_le (hR : HasLowerGrowth Ω c R) (hF : 1 ≤ finrank ℝ F)
    (hg : Integrable (fun y : frontier Ω ↦ g y) (surfaceMeasure Ω)) (hq : 1 ≤ q)
    (hx : x ∉ frontier Ω)
    (hxR : infDist (toLp 2 (x, t)) (range (floorPoint (frontier Ω))) ≤ R) :
    ‖boundaryAverage Ω q g t x‖ₑ ^ q ≤
      ENNReal.ofReal (2 ^ (2 * ((finrank ℝ F : ℝ) - 1) + q) / c) *
        valueMajorant Ω q g x := by
  have hs : (0 : ℝ) ≤ (finrank ℝ F : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hF)
  have h := eNorm_invDistAverage_sub_rpow_le (continuous_floorPoint (frontier Ω))
    (toLp_notMem_range_floorPoint (t := t) (.inl hx)) hg.aestronglyMeasurable hq
    (γ := (finrank ℝ F : ℝ) - 1)
    (β := 2 * ((finrank ℝ F : ℝ) - 1) + q) (by positivity) (by linarith) hR.1 hR.2 hxR 0
  simp only [sub_zero, sub_self, Real.rpow_zero, mul_one] at h
  refine h.trans ?_
  gcongr _ * ?_
  refine lintegral_mono fun y ↦ ?_
  have hy : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hx (h ▸ y.property))
  rw [eNorm_sub_rev, ← ofReal_norm (x - (y : F)), ENNReal.ofReal_rpow_of_pos hy,
    ← neg_sub _ (1 : ℝ)]
  gcongr ENNReal.ofReal ?_ * _
  exact Real.rpow_le_rpow_of_nonpos hy (norm_sub_le_norm_toLp_sub_floorPoint _ x t y)
    (neg_nonpos.2 hs)

omit [FiniteDimensional ℝ F] [IsFiniteMeasure (surfaceMeasure Ω)] [Nonempty (frontier Ω)] in
/-- The `q`-th power of the derivative of the slice at height `t` is bounded by its majorant,
uniformly in the height. -/
private theorem eNorm_fderiv_boundaryAverage_rpow_le (hR : HasLowerGrowth Ω c R)
    (hF : 1 ≤ finrank ℝ F) (hq : 1 ≤ q) (hx : x ∉ frontier Ω)
    (hxR : infDist (toLp 2 (x, t)) (range (floorPoint (frontier Ω))) ≤ R) :
    ‖fderiv ℝ (boundaryAverage Ω q g t) x‖ₑ ^ q ≤
      ENNReal.ofReal ((2 * ((finrank ℝ F : ℝ) - 1) + q) ^ q *
        (2 ^ (2 * ((finrank ℝ F : ℝ) - 1) + q) / c) ^ 2 * 3 ^ (2 * ((finrank ℝ F : ℝ) - 1) + q)) *
        derivMajorant Ω q g x := by
  have hs : (0 : ℝ) ≤ (finrank ℝ F : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hF)
  have hz := toLp_notMem_range_floorPoint (K := frontier Ω) (t := t) (.inl hx)
  have hj := continuous_floorPoint (frontier Ω)
  -- The slice at height `t` is an isometric embedding, so its derivative has norm at most `1`.
  have hd : ‖fderiv ℝ (boundaryAverage Ω q g t) x‖ₑ ≤ ‖fderiv ℝ (invDistAverage (surfaceMeasure Ω)
      (floorPoint (frontier Ω)) (2 * ((finrank ℝ F : ℝ) - 1) + q) (fun y ↦ g y))
        (toLp 2 (x, t))‖ₑ := by
    have hU := ((contDiffOn_invDistAverage (ν := surfaceMeasure Ω) (g := fun y ↦ g y)
      (β := 2 * ((finrank ℝ F : ℝ) - 1) + q) hj).contDiffAt
      ((isCompact_range hj).isClosed.isOpen_compl.mem_nhds hz)).differentiableAt one_ne_zero
    have hl := (contDiff_toLp_prodMk (F := F) t).differentiable one_ne_zero x
    rw [show boundaryAverage Ω q g t = invDistAverage (surfaceMeasure Ω) (floorPoint (frontier Ω))
      (2 * ((finrank ℝ F : ℝ) - 1) + q) (fun y ↦ g y) ∘ fun x ↦ toLp 2 (x, t) from rfl,
      fderiv_comp x hU hl, eNorm_le_iff_norm_le]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ?_)
    simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_toLp_prodMk (F := F) t) (x₀ := x)
  refine (ENNReal.rpow_le_rpow hd (by linarith)).trans
    ((eNorm_fderiv_invDistAverage_rpow_le hj hz hq hR.1 hR.2 hxR).trans ?_)
  gcongr _ * ?_
  refine lintegral_mono fun y ↦ lintegral_mono fun y' ↦ ?_
  gcongr ENNReal.ofReal ?_ * _
  rw [norm_floorPoint_sub]
  have hy : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hx (h ▸ y.property))
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by gcongr; exact norm_sub_le_norm_toLp_sub_floorPoint _ x t y) (by linarith)

omit [FiniteDimensional ℝ F] in
/-- At a boundary point `x` the average at height `t` differs from `g x` by a power of `t` times the
integrand of the boundary energy of order `1 - 1 / q`. -/
private theorem eNorm_boundaryAverage_sub_rpow_le (hR : HasLowerGrowth Ω c R)
    (hF : 1 ≤ finrank ℝ F)
    (hg : Integrable (fun y : frontier Ω ↦ g y) (surfaceMeasure Ω)) (hq : 1 ≤ q)
    (hx : x ∈ frontier Ω) (ht : 0 < t) (htR : t ≤ R) :
    ‖boundaryAverage Ω q g t x - g x‖ₑ ^ q ≤
      ENNReal.ofReal (2 ^ (2 * ((finrank ℝ F : ℝ) - 1) + q) / c * t ^ (q - 1)) *
        ∫⁻ y : frontier Ω, ‖g x - g y‖ₑ ^ q /
          ‖x - y‖ₑ ^ ((finrank ℝ F : ℝ) - 1 + (1 - 1 / q) * q) ∂surfaceMeasure Ω := by
  have hs : (0 : ℝ) ≤ (finrank ℝ F : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hF)
  have hq0 : 0 < q := by linarith
  have hexp : (finrank ℝ F : ℝ) - 1 + (1 - 1 / q) * q = (finrank ℝ F : ℝ) - 1 + (q - 1) := by
    field_simp
  have hd := (infDist_toLp_floorPoint_le hx t).trans_eq (abs_of_pos ht)
  have h := eNorm_invDistAverage_sub_rpow_le (continuous_floorPoint (frontier Ω))
    (toLp_notMem_range_floorPoint (x := x) (.inr ht.ne')) hg.aestronglyMeasurable hq
    (γ := (finrank ℝ F : ℝ) - 1 + (q - 1))
    (β := 2 * ((finrank ℝ F : ℝ) - 1) + q) (by positivity) (by linarith) hR.1 hR.2
    (hd.trans htR) (g x)
  refine h.trans ?_
  rw [add_sub_cancel_left, hexp]
  have hc := hR.1
  gcongr
  · exact infDist_nonneg
  rename_i y
  rcases eq_or_ne x y with hxy | hxy
  · simp [← hxy, hq0]
  have hxy' : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  rw [eNorm_sub_rev (g x), div_eq_mul_inv, mul_comm, ← ofReal_norm (x - (y : F)),
    ENNReal.ofReal_rpow_of_pos hxy', ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← Real.rpow_neg hxy'.le]
  gcongr _ * ENNReal.ofReal ?_
  exact Real.rpow_le_rpow_of_nonpos hxy' (norm_sub_le_norm_toLp_sub_floorPoint _ x t y)
    (by linarith)

omit [FiniteDimensional ℝ F] [IsFiniteMeasure (surfaceMeasure Ω)] [CompactSpace (frontier Ω)]
  [Nonempty (frontier Ω)] in
/-- The double integral left by Tonelli's theorem is the boundary energy of order `1 - 1 / p`. -/
private theorem lintegral_lintegral_surfaceMeasure_eq_boundaryEnergy {p : ℝ≥0∞}
    (hp : 0 < p.toReal) :
    ∫⁻ y : frontier Ω, ∫⁻ y' : frontier Ω, ENNReal.ofReal (‖(y : F) - y'‖ ^
        ((finrank ℝ F : ℝ) - (2 * ((finrank ℝ F : ℝ) - 1) + p.toReal))) *
          ‖g y - g y'‖ₑ ^ p.toReal ∂surfaceMeasure Ω ∂surfaceMeasure Ω =
      boundaryEnergy Ω (1 - 1 / p.toReal) p g := by
  rw [boundaryEnergy_def, ← lintegral_surfaceMeasure]
  refine lintegral_congr fun y ↦ ?_
  rw [← lintegral_surfaceMeasure]
  refine lintegral_congr fun y' ↦ ?_
  rcases eq_or_ne (y : F) y' with h | h
  · simp [h, hp]
  have h0 : 0 < ‖(y : F) - y'‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  rw [div_eq_mul_inv, mul_comm, ← ofReal_norm ((y : F) - y'), ENNReal.ofReal_rpow_of_pos h0,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← Real.rpow_neg h0.le]
  congr 4
  field_simp
  ring

omit [IsFiniteMeasure (surfaceMeasure Ω)] [CompactSpace (frontier Ω)] [Nonempty (frontier Ω)] in
/-- The integral over a bounded set `Ω` of the majorant of the average is at most a multiple of
`∫ |g| ^ q dσ`. -/
private theorem exists_setLIntegral_valueMajorant_le [SFinite (surfaceMeasure Ω)] (mu : Measure F)
    [mu.IsAddHaarMeasure] (hb : IsBounded Ω) (hm : MeasurableSet Ω) :
    ∃ C : ℝ≥0, ∀ g : F → ℝ, Measurable g → ∫⁻ x in Ω, valueMajorant Ω q g x ∂mu ≤
      C * ∫⁻ y, ‖g y‖ₑ ^ q ∂boundaryMeasure Ω := by
  have hΩ : mu Ω ≠ ∞ := hb.measure_lt_top.ne
  refine ⟨(ENNReal.ofReal (finrank ℝ F * mu.real (ball 0 1) ^ (1 - (finrank ℝ F : ℝ)⁻¹)) *
    mu Ω ^ (finrank ℝ F : ℝ)⁻¹).toNNReal, fun g hg ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (by finiteness), ← lintegral_surfaceMeasure,
    ← lintegral_const_mul' _ _ (by finiteness)]
  simp only [valueMajorant]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
  refine lintegral_mono fun y ↦ ?_
  rw [lintegral_mul_const _ (by fun_prop)]
  gcongr
  exact setLIntegral_enorm_sub_rpow_le_finrank hm (y : F)

omit [IsFiniteMeasure (surfaceMeasure Ω)] [CompactSpace (frontier Ω)] [Nonempty (frontier Ω)] in
/-- The integral over the space of the majorant of the derivative is a multiple of the boundary
energy of order `1 - 1 / p`. -/
private theorem lintegral_derivMajorant_eq [SFinite (surfaceMeasure Ω)] (mu : Measure F)
    [mu.IsAddHaarMeasure] {p : ℝ≥0∞} (hp1 : 1 < p.toReal) (hF : 1 ≤ finrank ℝ F)
    (hg : Measurable g) :
    ∫⁻ x, derivMajorant Ω p.toReal g x ∂mu =
      ENNReal.ofReal
        (∫ x : F, (1 + ‖x‖) ^ (-(2 * ((finrank ℝ F : ℝ) - 1) + p.toReal)) ∂mu) *
          boundaryEnergy Ω (1 - 1 / p.toReal) p g := by
  have hq0 : 0 < p.toReal := zero_lt_one.trans hp1
  have hF' : (1 : ℝ) ≤ finrank ℝ F := by exact_mod_cast hF
  simp only [derivMajorant]
  rw [lintegral_gradientKernel_eq (h := fun y y' : frontier Ω ↦ ‖g y - g y'‖ₑ ^ p.toReal) mu
    measurable_subtypeVal Subtype.val_injective (by fun_prop) (by simp [hq0]) (by linarith),
    lintegral_lintegral_surfaceMeasure_eq_boundaryEnergy hq0]

omit [CompactSpace (frontier Ω)] [Nonempty (frontier Ω)] in
/-- The majorant of the average is measurable. -/
private theorem measurable_valueMajorant (hg : Measurable g) :
    Measurable (valueMajorant Ω q g) :=
  Measurable.lintegral_prod_right' (f := fun w : F × frontier Ω ↦
    ‖(w.2 : F) - w.1‖ₑ ^ (1 - (finrank ℝ F : ℝ)) * ‖g w.2‖ₑ ^ q) (by fun_prop)

omit [CompactSpace (frontier Ω)] [Nonempty (frontier Ω)] in
/-- The majorant of the derivative of the average is measurable. -/
private theorem measurable_derivMajorant (hg : Measurable g) :
    Measurable (derivMajorant Ω q g) := by
  refine Measurable.lintegral_prod_right' (f := fun w : F × frontier Ω ↦ ∫⁻ y' : frontier Ω,
    ENNReal.ofReal ((‖w.1 - w.2‖ + ‖(w.2 : F) - y'‖) ^ (-(2 * ((finrank ℝ F : ℝ) - 1) + q))) *
      ‖g w.2 - g y'‖ₑ ^ q ∂surfaceMeasure Ω) ?_
  exact Measurable.lintegral_prod_right' (f := fun w : (F × frontier Ω) × frontier Ω ↦
    ENNReal.ofReal ((‖w.1.1 - w.1.2‖ + ‖(w.1.2 : F) - w.2‖) ^
      (-(2 * ((finrank ℝ F : ℝ) - 1) + q))) * ‖g w.1.2 - g w.2‖ₑ ^ q) (by fun_prop)

omit [FiniteDimensional ℝ F] in
/-- At the boundary the slices of the average converge to `g` in `Lᵖ`, when the boundary energy of
order `1 - 1 / p` of `g` is finite. -/
private theorem tendsto_eLpNorm_boundaryAverage_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) (hR : HasLowerGrowth Ω c R) (hR0 : 0 < R) (hF : 1 ≤ finrank ℝ F)
    (hgm : Measurable g) (hg : Integrable (fun y : frontier Ω ↦ g y) (surfaceMeasure Ω))
    (he : boundaryEnergy Ω (1 - 1 / p.toReal) p g ≠ ∞) :
    Tendsto (fun t ↦ eLpNorm (boundaryAverage Ω p.toReal g t - g) p (boundaryMeasure Ω)) (𝓝[>] 0)
      (𝓝 0) := by
  have : 0 < p.toReal := zero_lt_one.trans hp1
  have := neZero_surfaceMeasure hR hR0
  set M : ℝ := 2 ^ (2 * ((finrank ℝ F : ℝ) - 1) + p.toReal) / c
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      eLpNorm (boundaryAverage Ω p.toReal g t - g) p (boundaryMeasure Ω) ≤
        (ENNReal.ofReal (M * t ^ (p.toReal - 1)) *
          boundaryEnergy Ω (1 - 1 / p.toReal) p g) ^ (1 / p.toReal) := by
    filter_upwards [Ioc_mem_nhdsGT hR0] with t ht
    have hcont : Continuous (boundaryAverage Ω p.toReal g t) := (contDiffOn_univ.1
      (contDiffOn_boundaryAverage fun _ _ ↦ .inr ht.1.ne')).continuous
    refine (eLpNorm_le_lintegral_rpow (V := fun x ↦ ENNReal.ofReal (M * t ^ (p.toReal - 1)) *
      ∫⁻ y : frontier Ω, ‖g x - g y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ ((finrank ℝ F : ℝ) - 1 +
        (1 - 1 / p.toReal) * p.toReal) ∂surfaceMeasure Ω) hp
      (hcont.aestronglyMeasurable.sub hgm.aestronglyMeasurable) ?_).trans_eq ?_
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (boundaryMeasure_compl_frontier Ω)] with x hx
      exact eNorm_boundaryAverage_sub_rpow_le hR hF hg hp1.le (not_not.1 hx) ht.1 ht.2
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, boundaryEnergy_def]
      congr 2
      exact lintegral_congr fun x ↦ lintegral_surfaceMeasure Ω fun y ↦ ‖g x - g y‖ₑ ^ p.toReal /
        ‖x - y‖ₑ ^ ((finrank ℝ F : ℝ) - 1 + (1 - 1 / p.toReal) * p.toReal)
  have hpow : Tendsto (fun t : ℝ ↦ M * t ^ (p.toReal - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (p.toReal - 1)
      (.inr (sub_nonneg.2 hp1.le))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul M
    rwa [Real.zero_rpow (sub_pos.2 hp1).ne', mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (.of_forall fun _ ↦ zero_le) hbound
  have h := (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hpow) (.inr he)).ennrpow_const
    (1 / p.toReal)
  rwa [ENNReal.ofReal_zero, zero_mul, ENNReal.zero_rpow_of_pos (by positivity)] at h

end BoundaryAverage

/-! ### The lifting -/

section Lifting

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Ω : Opens F}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {c R : ℝ}

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
/-- The points of `Ω × [0, 1]` are at distance at most `diam Ω + 1` from `∂Ω × {0}`. -/
private theorem infDist_toLp_floorPoint_le_diam (hb : IsBounded (Ω : Set F))
    (hne : (frontier (Ω : Set F)).Nonempty) : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1,
      infDist (toLp 2 (x, t)) (range (floorPoint (frontier (Ω : Set F)))) ≤
        diam (closure (Ω : Set F)) + 1 := by
  intro x hx t ht
  obtain ⟨y, hy⟩ := hne
  refine (infDist_le_dist_of_mem (mem_range_self ⟨y, hy⟩)).trans ?_
  rw [dist_eq_norm]
  refine (norm_toLp_sub_floorPoint_le _ x t ⟨y, hy⟩).trans (add_le_add ?_ ?_)
  · rw [← dist_eq_norm]
    exact dist_le_diam_of_mem hb.closure (subset_closure hx) (frontier_subset_closure hy)
  · rw [abs_of_nonneg ht.1]
    exact ht.2

omit [FiniteDimensional ℝ F] in
/-- The slices of the average and their derivatives converge pointwise in `Ω`. -/
private theorem tendsto_boundaryAverage [CompactSpace (frontier (Ω : Set F))] {q : ℝ} {g : F → ℝ}
    {x : F} (hx : x ∉ frontier (Ω : Set F)) :
    Tendsto (fun t ↦ boundaryAverage Ω q g t x) (𝓝[>] 0) (𝓝 (boundaryAverage Ω q g 0 x)) ∧
      Tendsto (fun t ↦ fderiv ℝ (boundaryAverage Ω q g t) x) (𝓝[>] 0)
        (𝓝 (fderiv ℝ (boundaryAverage Ω q g 0) x)) := by
  let W : Set (F × ℝ) := (frontier (Ω : Set F))ᶜ ×ˢ univ
  have hW : IsOpen W := isClosed_frontier.isOpen_compl.prod isOpen_univ
  have hU : ContDiffOn ℝ 1 (fun w : F × ℝ ↦ boundaryAverage Ω q g w.2 w.1) W :=
    (contDiffOn_invDistAverage (continuous_floorPoint _)).comp
      (prodContinuousLinearEquiv 2 ℝ F ℝ).symm.contDiff.contDiffOn
      fun w hw ↦ toLp_notMem_range_floorPoint (.inl hw.1)
  have hmem : (x, (0 : ℝ)) ∈ W := ⟨hx, mem_univ _⟩
  have hline : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] 0) (𝓝 (x, 0)) :=
    ((Continuous.prodMk_right x).tendsto 0).mono_left nhdsWithin_le_nhds
  have hU' := (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hU) hW).continuousOn
  exact ⟨(hU.continuousOn.continuousAt (hW.mem_nhds hmem)).tendsto.comp hline,
    (hU'.continuousAt (hW.mem_nhds hmem)).tendsto.comp hline⟩

/-- For boundary data `g ∈ Lᵖ` of finite boundary energy of order `1 - 1 / p`, the slices of the
average at the heights `0 ≤ t ≤ 1` are functions in `W^{1,p}(Ω)`, those at the heights `t > 0`
converge to the slice at height `0`, and the norm of the latter is bounded by the norm of `g`. -/
private theorem exists_tendsto_boundaryAverage (hp : p ≠ ∞) (hp1 : 1 < p.toReal)
    (hb : IsBounded (Ω : Set F)) [IsFiniteMeasure (surfaceMeasure (Ω : Set F))]
    [CompactSpace (frontier (Ω : Set F))] [Nonempty (frontier (Ω : Set F))]
    (hR : HasLowerGrowth (Ω : Set F) c R) (hR0 : 0 < R) (hF : 1 ≤ finrank ℝ F)
    (hxR : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1,
      infDist (toLp 2 (x, t)) (range (floorPoint (frontier (Ω : Set F)))) ≤ R) :
    ∃ C : ℝ≥0, ∀ g : F → ℝ, Measurable g → MemLp g p (boundaryMeasure (Ω : Set F)) →
      Integrable (fun y : frontier (Ω : Set F) ↦ g y) (surfaceMeasure (Ω : Set F)) →
      boundaryEnergy (Ω : Set F) (1 - 1 / p.toReal) p g ≠ ∞ →
      ∃ v : ℝ → W1p mu Ω p,
        (∀ t ∈ Icc (0 : ℝ) 1, W1p.value (v t) =ᵐ[mu.restrict Ω]
          boundaryAverage Ω p.toReal g t) ∧
        ‖v 0‖ₑ ≤ C * (eLpNorm g p (boundaryMeasure (Ω : Set F)) +
          boundaryEnergy (Ω : Set F) (1 - 1 / p.toReal) p g ^ (1 / p.toReal)) ∧
        Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := by
  have hq0 : 0 < p.toReal := zero_lt_one.trans hp1
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have := neZero_surfaceMeasure hR hR0
  have hΩ : ∀ x ∈ Ω, x ∉ frontier (Ω : Set F) := fun x hx h ↦
    disjoint_left.1 (disjoint_frontier_iff_isOpen.2 Ω.isOpen) h hx
  obtain ⟨A, hA⟩ := exists_setLIntegral_valueMajorant_le (q := p.toReal) mu hb
    Ω.isOpen.measurableSet
  set β : ℝ := 2 * ((finrank ℝ F : ℝ) - 1) + p.toReal
  set M : ℝ := 2 ^ β / c
  set N : ℝ := β ^ p.toReal * M ^ 2 * 3 ^ β
  set I : ℝ := ∫ x : F, (1 + ‖x‖) ^ (-β) ∂mu
  refine ⟨((ENNReal.ofReal M * A) ^ (1 / p.toReal) +
    (ENNReal.ofReal N * ENNReal.ofReal I) ^ (1 / p.toReal)).toNNReal, fun g hg hgp hgi he ↦ ?_⟩
  have hVi : ∫⁻ x in Ω, ENNReal.ofReal M * valueMajorant Ω p.toReal g x ∂mu ≤
      ENNReal.ofReal M * A * eLpNorm g p (boundaryMeasure (Ω : Set F)) ^ p.toReal := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc,
      ← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp hg.aestronglyMeasurable]
    gcongr
    exact hA g hg
  have hGi : ∫⁻ x in Ω, ENNReal.ofReal N * derivMajorant Ω p.toReal g x ∂mu ≤
      ENNReal.ofReal N * ENNReal.ofReal I *
        boundaryEnergy (Ω : Set F) (1 - 1 / p.toReal) p g := by
    refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc,
      lintegral_derivMajorant_eq mu hp1 hF hg]
  have hgfin : eLpNorm g p (boundaryMeasure (Ω : Set F)) ^ p.toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hq0.le hgp.eLpNorm_ne_top
  obtain ⟨v, hv, hv0, hlim⟩ := W1p.exists_tendsto_of_rpow_le (mu := mu) (Ω := Ω) (p := p) hp
    (fun t _ ↦ contDiffOn_boundaryAverage fun x hx ↦ .inl (hΩ x hx))
    ((measurable_valueMajorant hg).const_mul _) (hVi.trans_lt (by finiteness)).ne
    ((measurable_derivMajorant hg).const_mul _) (hGi.trans_lt (by finiteness)).ne
    (fun t ht x hx ↦ eNorm_boundaryAverage_rpow_le hR hF hgi hp1.le (hΩ x hx) (hxR x hx t ht))
    (fun t ht x hx ↦ eNorm_fderiv_boundaryAverage_rpow_le hR hF hp1.le (hΩ x hx)
      (hxR x hx t ht))
    (fun x hx ↦ (tendsto_boundaryAverage (hΩ x hx)).1)
    (fun x hx ↦ (tendsto_boundaryAverage (hΩ x hx)).2)
  refine ⟨v, hv, hv0.trans ?_, hlim⟩
  have hroot {a b : ℝ≥0∞} (h : a ≤ b) : a ^ (1 / p.toReal) ≤ b ^ (1 / p.toReal) :=
    ENNReal.rpow_le_rpow h (by positivity)
  refine (add_le_add (hroot hVi) (hroot hGi)).trans ?_
  rw [ENNReal.coe_toNNReal (by finiteness), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ (boundaryEnergy _ _ _ _) (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one, mul_add]
  gcongr
  exacts [le_self_add, le_add_self]

omit [FiniteDimensional ℝ F] [Fact (1 ≤ p)] in
/-- The slice at height `0` of the average, as a linear map of the boundary datum `g ∈ Lᵖ` with
values in the classes of functions on `Ω`. -/
private theorem exists_linearMap_boundaryAverage [CompactSpace (frontier (Ω : Set F))]
    (mu : Measure F)
    (hgi : ∀ g : Lp ℝ p (boundaryMeasure (Ω : Set F)),
      Integrable (fun y : frontier (Ω : Set F) ↦ g y) (surfaceMeasure (Ω : Set F))) (q : ℝ) :
    ∃ A : Lp ℝ p (boundaryMeasure (Ω : Set F)) →ₗ[ℝ] (F →ₘ[mu.restrict Ω] ℝ),
      ∀ g, A g =ᵐ[mu.restrict Ω] boundaryAverage Ω q g 0 := by
  have hΩ : ∀ x ∈ Ω, x ∉ frontier (Ω : Set F) := fun x hx h ↦
    disjoint_left.1 (disjoint_frontier_iff_isOpen.2 Ω.isOpen) h hx
  have hm (g : Lp ℝ p (boundaryMeasure (Ω : Set F))) :
      AEStronglyMeasurable (boundaryAverage Ω q g 0) (mu.restrict Ω) :=
    (contDiffOn_boundaryAverage fun x hx ↦ .inl (hΩ x hx)).continuousOn.aestronglyMeasurable
      Ω.isOpen.measurableSet
  -- An identity valid almost everywhere on the frontier holds for the surface measure.
  have hae {P : F → Prop} (h : ∀ᵐ x ∂boundaryMeasure (Ω : Set F), P x) :
      ∀ᵐ y : frontier (Ω : Set F) ∂surfaceMeasure (Ω : Set F), P y := by
    rw [← map_surfaceMeasure] at h
    exact ae_of_ae_map measurable_subtypeVal.aemeasurable h
  have hadd (g g' : Lp ℝ p (boundaryMeasure (Ω : Set F))) : AEEqFun.mk _ (hm (g + g')) =
      AEEqFun.mk _ (hm g) + AEEqFun.mk _ (hm g') := by
    rw [AEEqFun.mk_add_mk, AEEqFun.mk_eq_mk]
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (invDistAverage_congr_ae (hae (Lp.coeFn_add g g'))).trans <| invDistAverage_add
      (continuous_floorPoint _) (toLp_notMem_range_floorPoint (.inl (hΩ x hx))) (hgi g) (hgi g')
  have hsmul (a : ℝ) (g : Lp ℝ p (boundaryMeasure (Ω : Set F))) :
      AEEqFun.mk _ (hm (a • g)) = a • AEEqFun.mk _ (hm g) := by
    refine Eq.trans (AEEqFun.mk_eq_mk.2 ?_) (AEEqFun.smul_mk a _ (hm g)).symm
    exact .of_forall fun x ↦
      (invDistAverage_congr_ae (hae (Lp.coeFn_smul a g))).trans (invDistAverage_smul a)
  exact ⟨⟨⟨fun g ↦ AEEqFun.mk _ (hm g), hadd⟩, hsmul⟩, fun g ↦ AEEqFun.coeFn_mk _ (hm g)⟩

/-- **The lifting, without reference to a trace operator.** There is a linear map `T` from
`Lᵖ(∂Ω)` to `W^{1,p}(Ω)`, bounded on `W^{1-1/p,p}(∂Ω)`, such that for `g` in this space `T g` is a
limit in `W^{1,p}(Ω)` of continuous functions whose restrictions to the boundary converge to `g` in
`Lᵖ(∂Ω)`. -/
private theorem exists_linearMap_tendsto [Nontrivial F] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hp1 : 1 < p) (hp : p ≠ ∞) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) :
    ∃ (T : Lp ℝ p (boundaryMeasure (Ω : Set F)) →ₗ[ℝ] W1p mu Ω p) (C : ℝ≥0),
      ∀ g ∈ boundarySobolevSet (Ω : Set F) (1 - 1 / p.toReal) p,
        ‖T g‖ₑ ≤ C * (‖g‖ₑ + boundaryEnergy (Ω : Set F) (1 - 1 / p.toReal) p g ^
          (1 / p.toReal)) ∧
        ∃ (v : ℝ → W1p mu Ω p) (f : ℝ → F → ℝ),
          (∀ᶠ t in 𝓝[>] 0, Continuous (f t) ∧ W1p.value (v t) =ᵐ[mu.restrict Ω] f t) ∧
          Tendsto v (𝓝[>] 0) (𝓝 (T g)) ∧
          Tendsto (fun t ↦ eLpNorm (f t - ⇑g) p (boundaryMeasure (Ω : Set F))) (𝓝[>] 0) (𝓝 0) := by
  rcases (frontier (Ω : Set F)).eq_empty_or_nonempty with hfr | hne
  · have h0 : boundaryMeasure (Ω : Set F) = 0 := by simp [boundaryMeasure_def, hfr]
    refine ⟨0, 0, fun g _ ↦ ⟨?_, 0, 0, .of_forall fun t ↦ ⟨continuous_zero, ?_⟩,
      tendsto_const_nhds, by simp [h0]⟩⟩
    · simp [← ofReal_norm]
    · exact W1p.value_zero_ae
  have hK : IsCompact (frontier (Ω : Set F)) := hb.isCompact_frontier
  have hF : 1 ≤ finrank ℝ F := finrank_pos
  have hq1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).2 hp1
  have := isCompact_iff_compactSpace.1 hK
  have := hne.to_subtype
  have hσ : IsFiniteMeasure (boundaryMeasure (Ω : Set F)) := by
    rw [boundaryMeasure_def]
    exact ⟨by simpa using hΩ.euclideanHausdorffMeasure_frontier_lt_top hK.isBounded⟩
  have : IsFiniteMeasure (surfaceMeasure (Ω : Set F)) :=
    ⟨by rw [surfaceMeasure_apply]; exact measure_lt_top _ _⟩
  set R : ℝ := diam (closure (Ω : Set F)) + 1
  have hR0 : 0 < R := by positivity
  have hxR := infDist_toLp_floorPoint_le_diam hb hne
  obtain ⟨c, hc⟩ := exists_hasLowerGrowth hΩ hK R
  have := neZero_surfaceMeasure hc hR0
  have hgi (g : Lp ℝ p (boundaryMeasure (Ω : Set F))) :
      Integrable (fun y : frontier (Ω : Set F) ↦ g y) (surfaceMeasure (Ω : Set F)) :=
    (MeasurePreserving.mk measurable_subtypeVal
      (map_surfaceMeasure _)).integrable_comp_of_integrable ((Lp.memLp g).integrable Fact.out)
  obtain ⟨A, hA⟩ := exists_linearMap_boundaryAverage mu hgi p.toReal
  obtain ⟨C, hC⟩ := exists_tendsto_boundaryAverage (mu := mu) hp hq1 hb hc hR0 hF hxR
  -- A linear left inverse of the inclusion of `W^{1,p}(Ω)` in the classes of functions.
  let ι : W1p mu Ω p →ₗ[ℝ] (F →ₘ[mu.restrict Ω] ℝ) :=
    (Lp.LpSubmodule ℝ ℝ p (mu.restrict Ω)).subtype.comp W1p.value.toLinearMap
  have hι : LinearMap.ker ι = ⊥ :=
    LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp W1p.value_injective)
  obtain ⟨S, hS⟩ := ι.exists_leftInverse_of_injective hι
  refine ⟨S.comp A, C, fun g hg ↦ ?_⟩
  obtain ⟨v, hv, hv0, hlim⟩ := hC g (Lp.stronglyMeasurable g).measurable (Lp.memLp g) (hgi g)
    (mem_boundarySobolevSet_iff.1 hg)
  have hTg : S.comp A g = v 0 := by
    have h : A g = ι (v 0) := AEEqFun.ext ((hA g).trans (hv 0 ⟨le_rfl, zero_le_one⟩).symm)
    rw [LinearMap.comp_apply, h]
    exact LinearMap.congr_fun hS (v 0)
  rw [hTg, Lp.eNorm_def]
  refine ⟨hv0, v, boundaryAverage Ω p.toReal g, ?_, hlim, tendsto_eLpNorm_boundaryAverage_sub hp hq1
    hc hR0 hF (Lp.stronglyMeasurable g).measurable (hgi g)
    (mem_boundarySobolevSet_iff.1 hg)⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
  exact ⟨(contDiffOn_univ.1 (contDiffOn_boundaryAverage fun _ _ ↦
    .inr ht.1.ne')).continuous, hv t (Ioc_subset_Icc_self ht)⟩

/-- The lifting for a given trace operator, that is, a bounded operator on `W^{1,p}(Ω)` which sends
the functions continuous up to the boundary to their boundary values. -/
private theorem exists_traceLifting_of_continuousOn [Nontrivial F] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hp1 : 1 < p) (hp : p ≠ ∞)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) {σ : Measure F}
    (hσ : σ = boundaryMeasure (Ω : Set F)) (tr : W1p mu Ω p →L[ℝ] Lp ℝ p σ)
    (htr : ∀ (u : W1p mu Ω p) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value u =ᵐ[mu.restrict Ω] f → tr u =ᵐ[σ] f) :
    ∃ (T : Lp ℝ p (boundaryMeasure (Ω : Set F)) →ₗ[ℝ] W1p mu Ω p) (C : ℝ≥0),
      ∀ g ∈ boundarySobolevSet (Ω : Set F) (1 - 1 / p.toReal) p,
        tr (T g) =ᵐ[boundaryMeasure (Ω : Set F)] g ∧
          ‖T g‖ₑ ≤ C * (‖g‖ₑ + boundaryEnergy (Ω : Set F) (1 - 1 / p.toReal) p g ^
            (1 / p.toReal)) := by
  subst hσ
  obtain ⟨T, C, h⟩ := exists_linearMap_tendsto (mu := mu) hp1 hp hΩ hb
  refine ⟨T, C, fun g hg ↦ ⟨?_, (h g hg).1⟩⟩
  obtain ⟨v, f, hvf, hv, hf⟩ := (h g hg).2
  have hlim : Tendsto (fun t ↦ tr (v t)) (𝓝[>] 0) (𝓝 g) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hf.congr' (hvf.mono fun t ht ↦ (eLpNorm_congr_ae ?_).symm)
    exact (htr (v t) (f t) ht.1.continuousOn ht.2).sub .rfl
  rw [tendsto_nhds_unique ((tr.continuous.tendsto _).comp hv) hlim]

/-- **The bounded linear lifting of the trace.** Let `Ω` be a bounded Lipschitz domain of a
nontrivial finite-dimensional real inner product space, and let `1 < p < ∞`. There are a linear map
`T : Lᵖ(∂Ω) → W^{1,p}(Ω)` and a constant `C` such that every `g ∈ W^{1-1/p,p}(∂Ω)` is the trace of
`T g`, with `‖T g‖ ≤ C (‖g‖ₚ + [g])`, where `[g]` is the `p`-th root of the boundary energy of order
`1 - 1 / p`. -/
theorem W1p.exists_traceLifting_of_isLipschitzDomain [Nontrivial F] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hp1 : 1 < p) (hp : p ≠ ∞)
    (hΩ : (Ω : Set F).IsLipschitzDomain E) (hb : IsBounded (Ω : Set F)) :
    ∃ (T : Lp ℝ p (boundaryMeasure (Ω : Set F)) →ₗ[ℝ] W1p mu Ω p) (C : ℝ≥0),
      ∀ g ∈ boundarySobolevSet (Ω : Set F) (1 - 1 / p.toReal) p,
        W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb (T g) =ᵐ[boundaryMeasure (Ω : Set F)] g ∧
          ‖T g‖ₑ ≤ C * (‖g‖ₑ + boundaryEnergy (Ω : Set F) (1 - 1 / p.toReal) p g ^
            (1 / p.toReal)) :=
  exists_traceLifting_of_continuousOn hp1 hp hΩ hb (boundaryMeasure_def _).symm
    (W1p.frontierTraceOfIsLipschitzDomain hp hΩ hb) fun _ _ hf hu ↦
      W1p.frontierTraceOfIsLipschitzDomain_ae_eq_of_continuousOn hp hΩ hb hf hu

/-- **The bounded linear lifting of the trace in the model space.** The statement of
`TauCeti.W1p.exists_traceLifting_of_isLipschitzDomain` for a bounded Lipschitz domain of `ℝ × E` and
its trace operator `TauCeti.W1p.frontierTrace`. -/
theorem W1p.exists_traceLifting {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Opens (WithLp 2 (ℝ × E))}
    {L : ℝ≥0} (hp1 : 1 < p) (hp : p ≠ ∞)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ (T : Lp ℝ p (boundaryMeasure (Ω : Set (WithLp 2 (ℝ × E)))) →ₗ[ℝ] W1p volume Ω p) (C : ℝ≥0),
      ∀ g ∈ boundarySobolevSet (Ω : Set (WithLp 2 (ℝ × E))) (1 - 1 / p.toReal) p,
        W1p.frontierTrace hp hΩ hb (T g) =ᵐ[boundaryMeasure (Ω : Set (WithLp 2 (ℝ × E)))] g ∧
          ‖T g‖ₑ ≤ C * (‖g‖ₑ + boundaryEnergy (Ω : Set (WithLp 2 (ℝ × E))) (1 - 1 / p.toReal) p g ^
            (1 / p.toReal)) := by
  have hσ : (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))) = boundaryMeasure (Ω : Set (WithLp 2 (ℝ × E))) := by
    have hdim : finrank ℝ (WithLp 2 (ℝ × E)) - 1 = finrank ℝ E := by simp [Nat.add_comm]
    rw [boundaryMeasure_def, hdim]
  exact exists_traceLifting_of_continuousOn hp1 hp hΩ.isLipschitzDomain hb hσ
    (W1p.frontierTrace hp hΩ hb) fun _ _ hf hu ↦
      W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb hf hu

end Lifting

end TauCeti
