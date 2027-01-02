/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Continuity, differentiability and integrals of the `Lᵖ` classes of the slices of a family

Let `Φ : X → Y → E` be jointly continuous, with every slice `Φ w` vanishing outside one compact
set `K ⊆ Y`. For a measure `ν` on `Y` that is finite on compact sets and `1 ≤ p ≤ ∞`, the `Lᵖ`
classes of the slices then depend continuously on the parameter: `w ↦ [Φ w] ∈ Lᵖ(Y, ν; E)` is
continuous (`MeasureTheory.Lp.continuous_of_ae_eq_of_continuous_uncurry`). Indeed `Φ w` tends to
`Φ w₀` uniformly on `K` as `w → w₀`, and `‖[Φ w] - [Φ w₀]‖ ≤ ν(K) ^ (1 / p) sup_K ‖Φ w - Φ w₀‖`.
For continuity at `w₀` alone, the slices need to vanish off `K` only for `w` near `w₀`, and `Φ` to
be continuous only at the points `(w₀, z)`, `z ∈ K`
(`MeasureTheory.Lp.continuousAt_of_ae_eq_of_continuousAt_uncurry`).

Such slices arise for a compactly supported family `Φ` on a product: each slice `Φ (w, ·)`
vanishes outside the projection of the support of `Φ` to `Y`, and the slices vanish altogether
for `w` outside its projection to `X`, so the family of their classes has compact support
(`MeasureTheory.Lp.hasCompactSupport_of_ae_eq_of_hasCompactSupport_uncurry`). Composing with a
continuous operator on `Lᵖ` and a norm, as for the distance of a slice to a closed subspace of
`L²`, then gives continuous compactly supported, hence integrable, functions of the parameter.

When the parameter space `X` is a real normed space and `Φ` is differentiable in the parameter
near `w`, with derivative `Φ' w' z : X →L[ℝ] E` jointly continuous in `(w', z)` at the points
`(w, z)`, `z ∈ K`, the classes are moreover differentiable at `w`, and their derivative is the
class of the derivative of the slices: `D_w [Φ w] v = [z ↦ Φ' w z v]`
(`MeasureTheory.Lp.hasFDerivAt_of_ae_eq_of_hasFDerivAt`). By the mean value inequality,
`‖Φ w' z - Φ w z - Φ' w z (w' - w)‖` is at most `sup_{t ∈ [w, w']} ‖Φ' t z - Φ' w z‖ ‖w' - w‖`,
the supremum tends to zero uniformly in `z ∈ K` by compactness of `K`, and the slices vanish off
`K`, which has finite measure. The `Lᵖ` derivative need not be supplied: `z ↦ Φ' w z v` is a limit
of difference quotients of the slices, hence almost everywhere strongly measurable, and the classes
of these functions assemble into it
(`MeasureTheory.Lp.exists_hasFDerivAt_of_ae_eq_of_hasFDerivAt`), in particular for the slices
`Ξ (w, ·)` of a compactly supported `C¹` function on a product
(`MeasureTheory.Lp.exists_hasFDerivAt_of_ae_eq_of_contDiff`): this is how the base derivatives of
the normal slices of a compactly supported `C¹` family are read in `L²`. These derivatives are
again classes of slices of a continuous compactly supported function, so the classes are `C¹`
(`MeasureTheory.Lp.contDiff_of_ae_eq_of_contDiff`).

For `p = 2` and s-finite measures, Fubini's theorem turns the squared `L²` norms of the slices of a
function `F` on `X × Y` with `‖F‖²` integrable into an integrable function of the parameter whose
integral is `∫ ‖F‖² d(μ × ν)` (`MeasureTheory.Lp.integrable_norm_sq_of_ae_eq`,
`MeasureTheory.Lp.integral_norm_sq_eq_integral_prod_of_ae_eq`).
-/

public section

namespace MeasureTheory

open Filter Topology
open scoped ENNReal

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup E] {ν : Measure Y}

/-- **Slices of a family depend continuously on the parameter in `Lᵖ`, at a point.** Let
`Φ : X → Y → E` be continuous at every point `(w₀, z)` with `z` in a compact set `K`, and for `w`
near `w₀` let the slice `Φ w` vanish outside `K` and have class `u w ∈ Lᵖ(Y, ν; E)`, `1 ≤ p ≤ ∞`.
Then `u` is continuous at `w₀`. -/
theorem Lp.continuousAt_of_ae_eq_of_continuousAt_uncurry [IsFiniteMeasureOnCompacts ν] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {Φ : X → Y → E} {K : Set Y} {w₀ : X} (hK : IsCompact K)
    (hΦ : ∀ z ∈ K, ContinuousAt (Function.uncurry Φ) (w₀, z))
    (hΦK : ∀ᶠ w in 𝓝 w₀, ∀ z ∉ K, Φ w z = 0) {u : X → Lp E p ν}
    (hu : ∀ᶠ w in 𝓝 w₀, u w =ᵐ[ν] Φ w) : ContinuousAt u w₀ := by
  set C := ν.real K ^ p.toReal⁻¹
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hε' : 0 < ε / (C + 1) := by positivity
  filter_upwards [hu, hΦK, Metric.tendstoUniformlyOn_iff.1
    (hK.tendstoUniformlyOn_of_continuousAt hΦ) _ hε'] with w hw hwK hwε
  -- The difference of the slices vanishes off `K` and is at most `ε / (C + 1)` on `K`.
  have hle : ‖u w - u w₀‖ ≤ C * (ε / (C + 1)) := by
    refine Lp.norm_le_of_ae_eq_of_forall_norm_le hK.measure_lt_top.ne
      ((Lp.coeFn_sub (u w) (u w₀)).trans (hw.sub hu.self_of_nhds)) hε'.le (fun z ↦ ?_)
      fun z hz ↦ by simp [hwK z hz, hΦK.self_of_nhds z hz]
    by_cases hz : z ∈ K
    · rw [Pi.sub_apply, ← _root_.dist_eq_norm, dist_comm]
      exact (hwε z hz).le
    · simpa [hwK z hz, hΦK.self_of_nhds z hz] using hε'.le
  rw [_root_.dist_eq_norm]
  refine hle.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  linarith

/-- **Slices of a continuous family depend continuously on the parameter in `Lᵖ`.** Let
`Φ : X → Y → E` be jointly continuous, with every slice `Φ w` vanishing outside a fixed compact set
`K`, and let `u w ∈ Lᵖ(Y, ν; E)`, `1 ≤ p ≤ ∞`, be the class of `Φ w`. Then `u` is continuous. -/
theorem Lp.continuous_of_ae_eq_of_continuous_uncurry [IsFiniteMeasureOnCompacts ν] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {Φ : X → Y → E} (hΦ : Continuous (Function.uncurry Φ)) {K : Set Y}
    (hK : IsCompact K) (hΦK : ∀ w, ∀ z ∉ K, Φ w z = 0) {u : X → Lp E p ν}
    (hu : ∀ w, u w =ᵐ[ν] Φ w) : Continuous u :=
  continuous_iff_continuousAt.2 fun _ ↦ Lp.continuousAt_of_ae_eq_of_continuousAt_uncurry hK
    (fun _ _ ↦ hΦ.continuousAt) (.of_forall hΦK) (.of_forall hu)

/-- **Slices of a compactly supported family form a compactly supported family in `Lᵖ`.** Let
`Φ : X → Y → E` have compact support as a function on `X × Y`, and let `u w ∈ Lᵖ(Y, ν; E)` be the
class of `Φ w`. Then `u` has compact support: `u w = 0` off the projection of the support of `Φ`
to `X`. -/
theorem Lp.hasCompactSupport_of_ae_eq_of_hasCompactSupport_uncurry [R1Space X] {p : ℝ≥0∞}
    {Φ : X → Y → E} (hΦ : HasCompactSupport (Function.uncurry Φ)) {u : X → Lp E p ν}
    (hu : ∀ w, u w =ᵐ[ν] Φ w) : HasCompactSupport u := by
  refine HasCompactSupport.intro (hΦ.image continuous_fst) fun w hw ↦ ?_
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact (hu w).trans (.of_forall fun z ↦
    image_eq_zero_of_notMem_tsupport (f := Function.uncurry Φ) (x := (w, z))
      fun h ↦ hw ⟨(w, z), h, rfl⟩)

section Differentiable

variable {X Y E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Y]
  [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure Y}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : X → Y → E} {Φ' : X → Y → X →L[ℝ] E} {K : Set Y}

omit [TopologicalSpace Y] [MeasurableSpace Y] in
/-- A family vanishing off `K` for every parameter has zero derivative there. -/
private theorem eq_zero_of_hasFDerivAt_of_forall_eq_zero (hΦK : ∀ w, ∀ z ∉ K, Φ w z = 0) {w : X}
    {z : Y} (hz : z ∉ K) (hd : HasFDerivAt (fun w' ↦ Φ w' z) (Φ' w z) w) : Φ' w z = 0 :=
  hd.unique (by simpa only [hΦK _ z hz] using hasFDerivAt_const (0 : E) w)

/-- **Slices of a `C¹` family are differentiable in the parameter in `Lᵖ`.** Let `Φ : X → Y → E`
have every slice `Φ w` vanishing outside a fixed compact set `K`, and near `w` be differentiable
in the parameter, with derivative `Φ' w' z` jointly continuous in `(w', z)` at every point `(w, z)`
with `z ∈ K`. If `u w' ∈ Lᵖ(Y, ν; E)` is the class of `Φ w'` and `L v` is the class of
`z ↦ Φ' w z v` for every `v`, then `u` has derivative `L` at `w`. -/
theorem Lp.hasFDerivAt_of_ae_eq_of_hasFDerivAt [IsFiniteMeasureOnCompacts ν] {w : X}
    (hΦ : ∀ᶠ w' in 𝓝 w, ∀ z, HasFDerivAt (fun w'' ↦ Φ w'' z) (Φ' w' z) w')
    (hΦ' : ∀ z ∈ K, ContinuousAt (Function.uncurry Φ') (w, z)) (hK : IsCompact K)
    (hΦK : ∀ w, ∀ z ∉ K, Φ w z = 0) {u : X → Lp E p ν} (hu : ∀ w, u w =ᵐ[ν] Φ w)
    {L : X →L[ℝ] Lp E p ν} (hL : ∀ v, L v =ᵐ[ν] fun z ↦ Φ' w z v) :
    HasFDerivAt u L w := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set C := ν.real K ^ p.toReal⁻¹
  set ε' := ε / (C + 1)
  have hε' : 0 < ε' := by positivity
  -- By compactness of `K`, `Φ' w' z` is uniformly close to `Φ' w z` for `w'` near `w`, `z ∈ K`.
  have hnear : ∀ᶠ w' in 𝓝 w, ∀ z ∈ K, ‖Φ' w' z - Φ' w z‖ < ε' := by
    simpa only [_root_.dist_eq_norm, norm_sub_rev] using
      Metric.tendstoUniformlyOn_iff.1 (hK.tendstoUniformlyOn_of_continuousAt hΦ') ε' hε'
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hnear.and hΦ)
  filter_upwards [Metric.ball_mem_nhds (0 : X) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  -- The remainder vanishes off `K` and, by the mean value inequality, is at most `ε' ‖h‖` on `K`.
  have hgK : ∀ z ∉ K, Φ (w + h) z - Φ w z - Φ' w z h = 0 := fun z hz ↦ by
    rw [hΦK _ z hz, hΦK _ z hz, eq_zero_of_hasFDerivAt_of_forall_eq_zero hΦK hz (hΦ.self_of_nhds z)]
    simp
  have hpt (z : Y) : ‖Φ (w + h) z - Φ w z - Φ' w z h‖ ≤ ε' * ‖h‖ := by
    by_cases hz : z ∈ K
    · have hmem : w + h ∈ Metric.ball w δ := by simpa [dist_eq_norm] using hh
      simpa using (convex_ball w δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun w' hw' ↦ ((hball w' hw').2 z).hasFDerivWithinAt)
        (fun w' hw' ↦ ((hball w' hw').1 z hz).le)
        (Metric.mem_ball_self hδ) hmem
    · simpa [hgK z hz] using mul_nonneg hε'.le (norm_nonneg h)
  have hfg : u (w + h) - u w - L h =ᵐ[ν] fun z ↦ Φ (w + h) z - Φ w z - Φ' w z h := by
    filter_upwards [Lp.coeFn_sub (u (w + h) - u w) (L h), Lp.coeFn_sub (u (w + h)) (u w),
      hu (w + h), hu w, hL h] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, h₃, h₄, h₅]
  calc ‖u (w + h) - u w - L h‖
      ≤ C * (ε' * ‖h‖) :=
        Lp.norm_le_of_ae_eq_of_forall_norm_le (hK.measure_lt_top (μ := ν)).ne hfg (by positivity)
          hpt hgK
    _ ≤ ε * ‖h‖ := by
        have : C * ε' ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        nlinarith [norm_nonneg h]

omit [TopologicalSpace Y] [Fact (1 ≤ p)] in
/-- Let `Φ : X → Y → E` have every slice `Φ w` almost everywhere strongly measurable and vanishing
outside a set `K` of finite measure, and be differentiable in the parameter at `w`, with derivative
`Φ' w z` bounded in `z`. Then `z ↦ Φ' w z v` belongs to `Lᵖ(Y, ν; E)`. -/
private theorem memLp_apply_of_hasFDerivAt {w : X}
    (hΦ : ∀ z, HasFDerivAt (fun w' ↦ Φ w' z) (Φ' w z) w) (hK : ν K ≠ ∞)
    (hΦK : ∀ w, ∀ z ∉ K, Φ w z = 0) (hm : ∀ w, AEStronglyMeasurable (Φ w) ν) {C : ℝ}
    (hC : ∀ z, ‖Φ' w z‖ ≤ C) (v : X) : MemLp (fun z ↦ Φ' w z v) p ν := by
  -- The derivative in the direction `v` is a pointwise limit of difference quotients.
  have hmeas : AEStronglyMeasurable (fun z ↦ Φ' w z v) ν :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n : ℕ ↦ ((hm (w + (n : ℝ)⁻¹ • v)).sub (hm w)).const_smul (n : ℝ))
      (.of_forall fun z ↦ (hΦ z).lim v (c := fun n : ℕ ↦ (n : ℝ))
        (by simpa using tendsto_natCast_atTop_atTop (R := ℝ)))
  refine (memLp_top_of_bound hmeas (C * ‖v‖) (.of_forall fun z ↦
    (Φ' w z).le_of_opNorm_le (hC z) v)).mono_exponent_of_measure_support_ne_top (s := K)
      (fun z hz ↦ ?_) hK le_top
  simp [eq_zero_of_hasFDerivAt_of_forall_eq_zero hΦK hz (hΦ z)]

/-- **Slices of a `C¹` family are differentiable in the parameter in `Lᵖ`: existence of the
derivative.** Let `Φ : X → Y → E` have every slice `Φ w` vanishing outside a fixed compact set `K`,
and near `w` be differentiable in the parameter, with derivative `Φ' w' z` jointly continuous in
`(w', z)` at every point `(w, z)` with `z ∈ K`. If `u w' ∈ Lᵖ(Y, ν; E)` is the class of `Φ w'`, then
`u` is differentiable at `w`, with derivative sending `v` to the class of `z ↦ Φ' w z v`. -/
theorem Lp.exists_hasFDerivAt_of_ae_eq_of_hasFDerivAt [IsFiniteMeasureOnCompacts ν] {w : X}
    (hΦ : ∀ᶠ w' in 𝓝 w, ∀ z, HasFDerivAt (fun w'' ↦ Φ w'' z) (Φ' w' z) w')
    (hΦ' : ∀ z ∈ K, ContinuousAt (Function.uncurry Φ') (w, z)) (hK : IsCompact K)
    (hΦK : ∀ w, ∀ z ∉ K, Φ w z = 0) {u : X → Lp E p ν} (hu : ∀ w, u w =ᵐ[ν] Φ w) :
    ∃ L : X →L[ℝ] Lp E p ν, HasFDerivAt u L w ∧ ∀ v, L v =ᵐ[ν] fun z ↦ Φ' w z v := by
  have hd := hΦ.self_of_nhds
  have h0 {z : Y} (hz : z ∉ K) : Φ' w z = 0 :=
    eq_zero_of_hasFDerivAt_of_forall_eq_zero hΦK hz (hd z)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := Φ' w) fun z hz ↦
    ((hΦ' z hz).comp (f := fun z ↦ (w, z)) (by fun_prop)).continuousWithinAt
  have hC' (z : Y) : ‖Φ' w z‖ ≤ max C 0 := by
    by_cases hz : z ∈ K
    · exact (hC z hz).trans (le_max_left _ _)
    · simp [h0 hz]
  have hmem (v : X) : MemLp (fun z ↦ Φ' w z v) p ν :=
    memLp_apply_of_hasFDerivAt hd hK.measure_lt_top.ne hΦK
      (fun w ↦ (Lp.aestronglyMeasurable (u w)).congr (hu w)) hC' v
  let L₀ : X →ₗ[ℝ] Lp E p ν :=
    { toFun v := (hmem v).toLp _
      map_add' v v' := by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ map_add _ _ _)
      map_smul' a v := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ map_smul _ _ _) }
  have hL (v : X) : L₀ v =ᵐ[ν] fun z ↦ Φ' w z v := (hmem v).coeFn_toLp
  have hbound (v : X) : ‖L₀ v‖ ≤ ν.real K ^ p.toReal⁻¹ * max C 0 * ‖v‖ := by
    rw [mul_assoc]
    exact Lp.norm_le_of_ae_eq_of_forall_norm_le hK.measure_lt_top.ne (hL v) (by positivity)
      (fun z ↦ (Φ' w z).le_of_opNorm_le (hC' z) v) fun z hz ↦ by simp [h0 hz]
  exact ⟨L₀.mkContinuous _ hbound,
    Lp.hasFDerivAt_of_ae_eq_of_hasFDerivAt hΦ hΦ' hK hΦK hu hL, hL⟩

/-- **Slices of a compactly supported `C¹` function on a product are differentiable in `Lᵖ`.**
Let `Ξ : X × Y → E` be `C¹` with compact support, and let `u w ∈ Lᵖ(Y, ν; E)` be the class of the
slice `Ξ (w, ·)`. Then `u` is differentiable at every `w`, with derivative sending `v` to the class
of `z ↦ ∂_w Ξ (w, z) v`. -/
theorem Lp.exists_hasFDerivAt_of_ae_eq_of_contDiff {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    {Ξ : X × Y → E} (hΞ : ContDiff ℝ 1 Ξ) (hΞc : HasCompactSupport Ξ) {u : X → Lp E p ν}
    (hu : ∀ w, u w =ᵐ[ν] fun z ↦ Ξ (w, z)) (w : X) :
    ∃ L : X →L[ℝ] Lp E p ν, HasFDerivAt u L w ∧
      ∀ v, L v =ᵐ[ν] fun z ↦ fderiv ℝ (fun w' ↦ Ξ (w', z)) w v := by
  have hd (w z) : HasFDerivAt (fun w' ↦ Ξ (w', z))
      ((fderiv ℝ Ξ (w, z)).comp (ContinuousLinearMap.inl ℝ X Y)) w :=
    ((hΞ.differentiable one_ne_zero) (w, z)).hasFDerivAt.comp w (hasFDerivAt_prodMk_left w z)
  obtain ⟨L, hL, hLv⟩ := Lp.exists_hasFDerivAt_of_ae_eq_of_hasFDerivAt (Φ := fun w z ↦ Ξ (w, z))
    (.of_forall hd)
    (fun _ _ ↦ ((hΞ.continuous_fderiv one_ne_zero).clm_comp continuous_const).continuousAt)
    (hΞc.image continuous_snd)
    (fun w z hz ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hz ⟨(w, z), h, rfl⟩) hu
  exact ⟨L, hL, fun v ↦ (hLv v).trans (.of_forall fun z ↦ by simp only [(hd w z).fderiv])⟩

/-- **Slices of a compactly supported `C¹` function on a product are `C¹` in `Lᵖ`.** Let
`Ξ : X × Y → E` be `C¹` with compact support, and let `u w ∈ Lᵖ(Y, ν; E)` be the class of the
slice `Ξ (w, ·)`. Then `u` is `C¹`: its derivative in a direction `v` is the class of
`z ↦ ∂_w Ξ (w, z) v` (`MeasureTheory.Lp.exists_hasFDerivAt_of_ae_eq_of_contDiff`), the class of a
slice of the continuous compactly supported function `(w, z) ↦ dΞ (w, z) (v, 0)`, so it is
continuous in `w`. The parameter space `X` need not be assumed finite-dimensional: it is when
`Ξ ≠ 0`, because `Ξ` has compact support. -/
theorem Lp.contDiff_of_ae_eq_of_contDiff {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    {Ξ : X × Y → E} (hΞ : ContDiff ℝ 1 Ξ) (hΞc : HasCompactSupport Ξ) {u : X → Lp E p ν}
    (hu : ∀ w, u w =ᵐ[ν] fun z ↦ Ξ (w, z)) :
    ContDiff ℝ 1 u := by
  -- If `Ξ` is not zero, its compact support forces `X` to be finite-dimensional.
  rcases hΞc.eq_zero_or_finiteDimensional ℝ hΞ.continuous with rfl | _
  · have hu₀ : u = 0 := funext fun w ↦
      Lp.eq_zero_iff_ae_eq_zero.2 ((hu w).trans (.of_forall fun _ ↦ Pi.zero_apply _))
    rw [hu₀]
    exact contDiff_const
  have : FiniteDimensional ℝ X := .of_injective (LinearMap.inl ℝ X Y) LinearMap.inl_injective
  choose L hL hLv using Lp.exists_hasFDerivAt_of_ae_eq_of_contDiff hΞ hΞc hu
  refine contDiff_one_iff_fderiv.2 ⟨fun w ↦ (hL w).differentiableAt, ?_⟩
  rw [funext fun w ↦ (hL w).fderiv]
  refine continuous_clm_apply.2 fun v ↦ Lp.continuous_of_ae_eq_of_continuous_uncurry
    (Φ := fun w z ↦ fderiv ℝ Ξ (w, z) (v, 0))
    ((hΞ.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hΞc.image continuous_snd)
    (fun w z hz ↦ ?_) fun w ↦ (hLv w v).trans (.of_forall fun z ↦ ?_)
  · -- Off the support of `Ξ` its derivative vanishes.
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz ⟨(w, z), tsupport_fderiv_subset ℝ h, rfl⟩),
      zero_apply]
  · simp [TauCeti.fderiv_slice_left ((hΞ.differentiable one_ne_zero) (w, z))]

end Differentiable

section Integral

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

omit [SFinite μ] in
/-- **The `L²` norms of the slices are square integrable.** If `u w ∈ L²(Y, ν; E)` is the class of
the slice `F (w, ·)` of a function `F` on `X × Y` with `‖F‖²` integrable, then `w ↦ ‖u w‖²` is
integrable. -/
theorem Lp.integrable_norm_sq_of_ae_eq {F : X × Y → E}
    (hF : Integrable (fun q ↦ ‖F q‖ ^ 2) (μ.prod ν)) {u : X → Lp E 2 ν}
    (hu : ∀ w, u w =ᵐ[ν] fun z ↦ F (w, z)) :
    Integrable (fun w ↦ ‖u w‖ ^ 2) μ :=
  hF.integral_prod_left.congr (.of_forall fun w ↦ (Lp.norm_sq_eq_integral_of_ae_eq (hu w)).symm)

/-- **The `L²` norms of the slices integrate to the `L²` norm of the family.** If
`u w ∈ L²(Y, ν; E)` is the class of the slice `F (w, ·)` of a function `F` on `X × Y` with `‖F‖²`
integrable, then `∫ ‖u w‖² dμ = ∫ ‖F‖² d(μ × ν)`. -/
theorem Lp.integral_norm_sq_eq_integral_prod_of_ae_eq {F : X × Y → E}
    (hF : Integrable (fun q ↦ ‖F q‖ ^ 2) (μ.prod ν)) {u : X → Lp E 2 ν}
    (hu : ∀ w, u w =ᵐ[ν] fun z ↦ F (w, z)) :
    ∫ w, ‖u w‖ ^ 2 ∂μ = ∫ q, ‖F q‖ ^ 2 ∂μ.prod ν := by
  rw [integral_prod _ hF]
  exact integral_congr_ae (.of_forall fun w ↦ Lp.norm_sq_eq_integral_of_ae_eq (hu w))

end Integral

end MeasureTheory
