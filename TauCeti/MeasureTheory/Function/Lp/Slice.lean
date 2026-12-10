/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Continuity, differentiability and integrals of the `Lᵖ` classes of the slices of a family

Let `Φ : X → Y → E` be jointly continuous, with every slice `Φ w` vanishing outside one compact
set `K ⊆ Y`. For a locally finite measure `ν` on `Y` and `1 ≤ p < ∞`, the `Lᵖ` classes of the
slices then depend continuously on the parameter: `w ↦ [Φ w] ∈ Lᵖ(Y, ν; E)` is continuous
(`MeasureTheory.Lp.continuous_of_ae_eq_of_continuous_uncurry`). Indeed
`‖[Φ w] - [Φ w₀]‖ ^ p = ∫_K ‖Φ w z - Φ w₀ z‖ ^ p dν(z)` is a parametric integral over a compact set
of a continuous function, hence continuous in `w`, and it vanishes at `w₀`.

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
`K`, which has finite measure. For a finite-dimensional parameter space, with `Φ` differentiable
in the parameter everywhere and `Φ'` jointly continuous, the `Lᵖ` derivative need not be
supplied: the classes of `z ↦ Φ' w z v` assemble into it
(`MeasureTheory.Lp.exists_hasFDerivAt_of_ae_eq_of_hasFDerivAt`), in particular for the slices
`Ξ (w, ·)` of a compactly supported `C¹` function on a product
(`MeasureTheory.Lp.exists_hasFDerivAt_of_ae_eq_of_contDiff`): this is how the base derivatives of
the normal slices of a compactly supported `C¹` family are read in `L²`. For `p < ∞` these
derivatives are again classes of slices of a continuous compactly supported function, so the
classes are `C¹` (`MeasureTheory.Lp.contDiff_of_ae_eq_of_contDiff`).

For `p = 2` and s-finite measures, Fubini's theorem turns the squared `L²` norms of the slices of a
function `F` on `X × Y` with `‖F‖²` integrable into an integrable function of the parameter whose
integral is `∫ ‖F‖² d(μ × ν)` (`MeasureTheory.Lp.integrable_norm_sq_of_ae_eq`,
`MeasureTheory.Lp.integral_norm_sq_eq_integral_prod_of_ae_eq`).
-/

public section

namespace MeasureTheory

open Filter Topology
open scoped ENNReal

variable {X Y E : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [NormedAddCommGroup E]
  {ν : Measure Y} [IsLocallyFiniteMeasure ν]

/-- **Slices of a continuous family depend continuously on the parameter in `Lᵖ`.** Let
`Φ : X → Y → E` be jointly continuous, with every slice `Φ w` vanishing outside a fixed compact set
`K`, and let `u w ∈ Lᵖ(Y, ν; E)`, `1 ≤ p < ∞`, be the class of `Φ w`. Then `u` is continuous. -/
theorem Lp.continuous_of_ae_eq_of_continuous_uncurry {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Φ : X → Y → E} (hΦ : Continuous (Function.uncurry Φ)) {K : Set Y} (hK : IsCompact K)
    (hΦK : ∀ w, ∀ z ∉ K, Φ w z = 0) {u : X → Lp E p ν} (hu : ∀ w, u w =ᵐ[ν] Φ w) :
    Continuous u := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  refine continuous_iff_continuousAt.2 fun w₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  -- The `p`-th power of the distance to the slice at `w₀` is a parametric integral over `K`.
  set G : X → ℝ := fun w ↦ ∫ z in K, ‖Φ w z - Φ w₀ z‖ ^ p.toReal ∂ν
  have hd : Continuous fun q : X × Y ↦ ‖Φ q.1 q.2 - Φ w₀ q.2‖ ^ p.toReal :=
    (hΦ.sub (hΦ.comp ((continuous_const (y := w₀)).prodMk continuous_snd))).norm.rpow_const
      fun _ ↦ .inr hr.le
  have hG : Continuous G :=
    continuous_parametric_integral_of_continuous (f := fun w z ↦ ‖Φ w z - Φ w₀ z‖ ^ p.toReal) hd hK
  have hnorm (w : X) : ‖u w - u w₀‖ = G w ^ p.toReal⁻¹ := by
    rw [← Real.rpow_rpow_inv (norm_nonneg (u w - u w₀)) hr.ne',
      ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
    congr 1
    refine (integral_congr_ae ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_).symm
    · filter_upwards [Lp.coeFn_sub (u w) (u w₀), hu w, hu w₀] with z hz hw hw₀
      rw [hz, Pi.sub_apply, hw, hw₀]
    · simp [hΦK w z hz, hΦK w₀ z hz, hr.ne']
  have hG₀ : G w₀ = 0 := by simp [G, hr.ne']
  simp_rw [hnorm]
  simpa [hG₀, hr.ne'] using (hG.tendsto w₀).rpow_const (.inr (inv_nonneg.2 hr.le))

omit [FirstCountableTopology X] [LocallyCompactSpace X] [OpensMeasurableSpace Y]
  [IsLocallyFiniteMeasure ν] in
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
    refine hK.eventually_forall_of_forall_eventually fun z hz ↦ ?_
    have h₁ : ∀ᶠ q : X × Y in 𝓝 (w, z), ‖Φ' q.1 q.2 - Φ' w z‖ < ε' / 2 :=
      (hΦ' z hz).eventually (Metric.ball_mem_nhds _ (half_pos hε'))
        |>.mono fun q hq ↦ by rw [← _root_.dist_eq_norm]; exact hq
    have h₂ : ∀ᶠ q : X × Y in 𝓝 (w, z), ‖Φ' w q.2 - Φ' w z‖ < ε' / 2 :=
      ((hΦ' z hz).comp (f := fun q : X × Y ↦ (w, q.2)) (x := (w, z))
        (continuousAt_const.prodMk continuousAt_snd)).eventually
        (Metric.ball_mem_nhds _ (half_pos hε')) |>.mono fun q hq ↦ by
          rw [← _root_.dist_eq_norm]; exact hq
    filter_upwards [h₁, h₂] with q hq₁ hq₂
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Φ' w z) _).trans_lt ?_
    rw [norm_sub_rev (Φ' w z)]
    linarith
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

/-- **Slices of a `C¹` family over a finite-dimensional parameter space are differentiable in
`Lᵖ`.** Let `Φ : X → Y → E` be differentiable in the parameter, with derivative `Φ' w z` jointly
continuous in `(w, z)`, and with every slice `Φ w` vanishing outside a fixed compact set `K`. If
`u w ∈ Lᵖ(Y, ν; E)` is the class of `Φ w`, then `u` is differentiable at every `w`,
with derivative sending `v` to the class of `z ↦ Φ' w z v`. -/
theorem Lp.exists_hasFDerivAt_of_ae_eq_of_hasFDerivAt [FiniteDimensional ℝ X]
    [OpensMeasurableSpace Y] [T2Space Y] [IsFiniteMeasureOnCompacts ν]
    (hΦ : ∀ w z, HasFDerivAt (fun w' ↦ Φ w' z) (Φ' w z) w)
    (hΦ' : Continuous (Function.uncurry Φ')) (hK : IsCompact K)
    (hΦK : ∀ w, ∀ z ∉ K, Φ w z = 0) {u : X → Lp E p ν} (hu : ∀ w, u w =ᵐ[ν] Φ w) (w : X) :
    ∃ L : X →L[ℝ] Lp E p ν, HasFDerivAt u L w ∧ ∀ v, L v =ᵐ[ν] fun z ↦ Φ' w z v := by
  have hmem (v : X) : MemLp (fun z ↦ Φ' w z v) p ν :=
    ((hΦ'.comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hK fun z hz ↦ by
        simp [eq_zero_of_hasFDerivAt_of_forall_eq_zero hΦK hz (hΦ w z)])
  let L₀ : X →ₗ[ℝ] Lp E p ν :=
    { toFun v := (hmem v).toLp _
      map_add' v v' := by
        refine Lp.ext ?_
        filter_upwards [(hmem (v + v')).coeFn_toLp, Lp.coeFn_add ((hmem v).toLp _)
          ((hmem v').toLp _), (hmem v).coeFn_toLp, (hmem v').coeFn_toLp] with z h₁ h₂ h₃ h₄
        rw [h₁, h₂, Pi.add_apply, h₃, h₄, map_add]
      map_smul' a v := by
        refine Lp.ext ?_
        filter_upwards [(hmem (a • v)).coeFn_toLp, Lp.coeFn_smul a ((hmem v).toLp _),
          (hmem v).coeFn_toLp] with z h₁ h₂ h₃
        rw [RingHom.id_apply, h₂, h₁, Pi.smul_apply, h₃, map_smul] }
  have hL (v : X) : LinearMap.toContinuousLinearMap L₀ v =ᵐ[ν] fun z ↦ Φ' w z v :=
    (hmem v).coeFn_toLp
  exact ⟨_, Lp.hasFDerivAt_of_ae_eq_of_hasFDerivAt (.of_forall fun w' z ↦ hΦ w' z)
    (fun z _ ↦ hΦ'.continuousAt) hK hΦK hu hL, hL⟩

/-- **Slices of a compactly supported `C¹` function on a product are differentiable in `Lᵖ`.**
Let `Ξ : X × Y → E` be `C¹` with compact support, `X` finite-dimensional, and let
`u w ∈ Lᵖ(Y, ν; E)` be the class of the slice `Ξ (w, ·)`. Then `u` is differentiable at every `w`,
with derivative sending `v` to the class of `z ↦ ∂_w Ξ (w, z) v`. -/
theorem Lp.exists_hasFDerivAt_of_ae_eq_of_contDiff [FiniteDimensional ℝ X] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] {Ξ : X × Y → E} (hΞ : ContDiff ℝ 1 Ξ)
    (hΞc : HasCompactSupport Ξ) {u : X → Lp E p ν} (hu : ∀ w, u w =ᵐ[ν] fun z ↦ Ξ (w, z))
    (w : X) :
    ∃ L : X →L[ℝ] Lp E p ν, HasFDerivAt u L w ∧
      ∀ v, L v =ᵐ[ν] fun z ↦ fderiv ℝ (fun w' ↦ Ξ (w', z)) w v := by
  have hd (w z) : HasFDerivAt (fun w' ↦ Ξ (w', z))
      ((fderiv ℝ Ξ (w, z)).comp (ContinuousLinearMap.inl ℝ X Y)) w :=
    ((hΞ.differentiable one_ne_zero) (w, z)).hasFDerivAt.comp w (hasFDerivAt_prodMk_left w z)
  obtain ⟨L, hL, hLv⟩ := Lp.exists_hasFDerivAt_of_ae_eq_of_hasFDerivAt (Φ := fun w z ↦ Ξ (w, z))
    hd (((hΞ.continuous_fderiv one_ne_zero).comp continuous_id).clm_comp continuous_const)
    (hΞc.image continuous_snd)
    (fun w z hz ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hz ⟨(w, z), h, rfl⟩) hu w
  exact ⟨L, hL, fun v ↦ (hLv v).trans (.of_forall fun z ↦ by simp only [(hd w z).fderiv])⟩

/-- **Slices of a compactly supported `C¹` function on a product are `C¹` in `Lᵖ`.** Let
`Ξ : X × Y → E` be `C¹` with compact support, `X` finite-dimensional and `p < ∞`, and let
`u w ∈ Lᵖ(Y, ν; E)` be the class of the slice `Ξ (w, ·)`. Then `u` is `C¹`: its derivative in a
direction `v` is the class of `z ↦ ∂_w Ξ (w, z) v`
(`MeasureTheory.Lp.exists_hasFDerivAt_of_ae_eq_of_contDiff`), the class of a slice of the
continuous compactly supported function `(w, z) ↦ dΞ (w, z) (v, 0)`, so it is continuous in `w`. -/
theorem Lp.contDiff_of_ae_eq_of_contDiff [FiniteDimensional ℝ X] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] [IsLocallyFiniteMeasure ν] (hp : p ≠ ∞)
    {Ξ : X × Y → E} (hΞ : ContDiff ℝ 1 Ξ) (hΞc : HasCompactSupport Ξ) {u : X → Lp E p ν}
    (hu : ∀ w, u w =ᵐ[ν] fun z ↦ Ξ (w, z)) :
    ContDiff ℝ 1 u := by
  choose L hL hLv using Lp.exists_hasFDerivAt_of_ae_eq_of_contDiff hΞ hΞc hu
  refine contDiff_one_iff_fderiv.2 ⟨fun w ↦ (hL w).differentiableAt, ?_⟩
  rw [funext fun w ↦ (hL w).fderiv]
  refine continuous_clm_apply.2 fun v ↦ Lp.continuous_of_ae_eq_of_continuous_uncurry hp
    (Φ := fun w z ↦ fderiv ℝ Ξ (w, z) (v, 0))
    ((hΞ.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hΞc.image continuous_snd)
    (fun w z hz ↦ ?_) fun w ↦ (hLv w v).trans (.of_forall fun z ↦ ?_)
  · -- Off the support of `Ξ` its derivative vanishes.
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz ⟨(w, z), tsupport_fderiv_subset ℝ h, rfl⟩),
      zero_apply]
  · have hd : HasFDerivAt (fun w' ↦ Ξ (w', z))
        ((fderiv ℝ Ξ (w, z)).comp (ContinuousLinearMap.inl ℝ X Y)) w :=
      ((hΞ.differentiable one_ne_zero) (w, z)).hasFDerivAt.comp w (hasFDerivAt_prodMk_left w z)
    simp [hd.fderiv]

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
