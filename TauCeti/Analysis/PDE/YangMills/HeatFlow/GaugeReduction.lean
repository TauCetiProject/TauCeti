/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Analysis.PDE.YangMills.HeatFlow.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.ODE.DysonSeries.ContDiff
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley
import TauCeti.Topology.Order.Interval.Basic

/-!
# Reduction of the Yang–Mills heat flow to the local caloric gauge

Let `A` be a connection on `J × Ω`, smooth up to the boundary, where `Ω` is an open subset of a
normed space `E` and `J` is an interval of heat times containing `0`, for instance `[0, S)`. The
solution `O` of
```
∂_sO = O A_s,   O(0, x) = 1
```
is smooth on `J × Ω` with invertible values, and the `s`-component of the gauge transform `O·A`
is `O A_s O⁻¹ - (∂_sO) O⁻¹ = 0`. So every covariant or dynamic Yang–Mills heat flow is gauge
equivalent to one in the local caloric gauge `A_s = 0` with the same components `A_v` at `s = 0`,
by a gauge transformation which is the identity at `s = 0` and is unique up to gauge transformations
independent of `s`. For the covariant flow `Ω` is the whole space, and for the dynamic flow it is
`I × E` for an open set `I` of dynamic times.

The solution `O` is the Dyson series of `s ↦ A_s(s, x)`. Smoothness up to the boundary follows from
the smooth dependence of the Dyson series on parameters, after a localisation in `Ω` by a smooth
bump function and a smooth extension of `A_s` across the ends of a compact slab.

## Main definitions

* `TauCeti.localCaloricTransformation`: the gauge transformation `O`.

## Main results

* `TauCeti.contDiffOn_localCaloricTransformation`, `TauCeti.isUnit_localCaloricTransformation`,
  `TauCeti.hasDerivWithinAt_localCaloricTransformation`,
  `TauCeti.localCaloricTransformation_mem_unitary`.
* `TauCeti.gaugeAction_localCaloricTransformation_apply_eq_zero`: `(O·A)_s = 0`.
* `TauCeti.eq_mul_localCaloricTransformation`,
  `TauCeti.eq_mul_localCaloricTransformation_of_gaugeAction`: uniqueness of the gauge transformation
  up to gauge transformations independent of `s`.
* `TauCeti.IsYangMillsHeatFlowOn.exists_localCaloric`: the reduction to the local caloric gauge,
  with the cases `TauCeti.IsCovariantYangMillsHeatFlow.exists_localCaloric` and
  `TauCeti.IsDynamicYangMillsHeatFlow.exists_localCaloric`.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 5.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Set
open scoped ContDiff Ring Topology

namespace TauCeti

variable {E 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The gauge transformation `O` with `∂_sO = O A_s` and `O(0, x) = 1`, as the Dyson series of
`s ↦ A_s(s, x)`. -/
def localCaloricTransformation (A : ℝ × E → ℝ × E →L[ℝ] 𝔸) (z : ℝ × E) : 𝔸 :=
  dysonSeries (fun s ↦ A (s, z.2) (1, 0)) z.1

theorem localCaloricTransformation_def (A : ℝ × E → ℝ × E →L[ℝ] 𝔸) (z : ℝ × E) :
    localCaloricTransformation A z = dysonSeries (fun s ↦ A (s, z.2) (1, 0)) z.1 :=
  (rfl)

@[simp]
theorem localCaloricTransformation_zero (A : ℝ × E → ℝ × E →L[ℝ] 𝔸) (x : E) :
    localCaloricTransformation A (0, x) = 1 := by
  simp [localCaloricTransformation_def]

variable {J : Set ℝ} {Ω : Set E} {A : ℝ × E → ℝ × E →L[ℝ] 𝔸}

private theorem continuousOn_slice (hA : ContinuousOn (fun z ↦ A z (1, 0)) (J ×ˢ Ω)) {x : E}
    (hx : x ∈ Ω) : ContinuousOn (fun s ↦ A (s, x) (1, 0)) J :=
  hA.comp (f := fun s ↦ (s, x)) (by fun_prop) fun _ hs ↦ ⟨hs, hx⟩

/-! ### The gauge transformation -/

section Transformation

variable [CompleteSpace 𝔸]

/-- The gauge transformation to the local caloric gauge has invertible values. -/
theorem isUnit_localCaloricTransformation (hJ : J.OrdConnected) (h0 : 0 ∈ J) {x : E}
    (hA : ContinuousOn (fun s ↦ A (s, x) (1, 0)) J) {s : ℝ} (hs : s ∈ J) :
    IsUnit (localCaloricTransformation A (s, x)) :=
  hA.isUnit_dysonSeries hJ h0 hs

/-- The gauge transformation to the local caloric gauge solves `∂_sO = O A_s` on `J`. -/
theorem hasDerivWithinAt_localCaloricTransformation (hJ : J.OrdConnected) (h0 : 0 ∈ J) {x : E}
    (hA : ContinuousOn (fun s ↦ A (s, x) (1, 0)) J) {s : ℝ} (hs : s ∈ J) :
    HasDerivWithinAt (fun r ↦ localCaloricTransformation A (r, x))
      (localCaloricTransformation A (s, x) * A (s, x) (1, 0)) J s :=
  hA.hasDerivWithinAt_dysonSeries hJ h0 hs

/-- If `A_s` is skew-adjoint, the gauge transformation to the local caloric gauge is unitary. -/
theorem localCaloricTransformation_mem_unitary [StarRing 𝔸] [ContinuousStar 𝔸]
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) {x : E} (hA : ContinuousOn (fun s ↦ A (s, x) (1, 0)) J)
    (hskew : ∀ r ∈ J, star (A (r, x) (1, 0)) = -A (r, x) (1, 0)) {s : ℝ} (hs : s ∈ J) :
    localCaloricTransformation A (s, x) ∈ unitary 𝔸 :=
  hA.dysonSeries_mem_unitary hJ h0 hskew hs

/-- If `A_s` is `C^n` on `J × Ω`, for `Ω` open, then the gauge transformation to the local caloric
gauge is `C^n` on `J × Ω`, up to the ends of `J`, for `n` finite or infinite. -/
theorem contDiffOn_localCaloricTransformation [CompleteSpace E] [HasContDiffBump E] {n : ℕ∞}
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) (hΩ : IsOpen Ω)
    (hA : ContDiffOn ℝ n (fun z ↦ A z (1, 0)) (J ×ˢ Ω)) :
    ContDiffOn ℝ n (localCaloricTransformation A) (J ×ˢ Ω) := by
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  obtain ⟨a, b, hab, h0, hs', hn⟩ := hJ.exists_Icc_mem_nhdsWithin h0 hs
  -- `ρ` maps `E` into `Ω` and is the identity near `x`, so `A_s(s, ρ y)` is `C^n` on `J × E`.
  obtain ⟨ρ, hρ, hρΩ, hρx⟩ := exists_contDiff_forall_mem_eventuallyEq_id (hΩ.mem_nhds hx)
  obtain ⟨g, hg, hgA⟩ := HalfSpaceExtension.exists_contDiff_eqOn_Icc_prod (a := a) (b := b)
    (f := fun z : ℝ × E ↦ A (z.1, ρ z.2) (1, 0))
    (hA.comp (contDiff_fst.prodMk ((hρ.of_le (by exact_mod_cast le_top)).comp
      contDiff_snd)).contDiffOn fun z hz ↦ ⟨hab hz.1, hρΩ z.2⟩)
  have hO : ContDiff ℝ n fun z : ℝ × E ↦ dysonSeries (fun s ↦ g (s, z.2)) z.1 :=
    (contDiff_parametric_dysonSeries (p := fun (x : E) s ↦ g (s, x))
      (hg.comp (contDiff_snd.prodMk contDiff_fst))).comp (contDiff_snd.prodMk contDiff_fst)
  have heq : EqOn (localCaloricTransformation A)
      (fun z : ℝ × E ↦ dysonSeries (fun s ↦ g (s, z.2)) z.1) (Icc a b ×ˢ {y | ρ y = id y}) :=
    fun z hz ↦ dysonSeries_congr fun r hr ↦ by
      rw [hgA (x := (r, z.2)) ⟨ordConnected_Icc.uIcc_subset h0 hz.1 hr, mem_univ z.2⟩]
      simp only [hz.2.out, id]
  refine hO.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem ?_) (heq ⟨hs', hρx.self_of_nhds⟩)
  rw [nhdsWithin_prod_eq]
  exact prod_mem_prod hn (mem_nhdsWithin_of_mem_nhds hρx)

/-- **The gauge transform by `O = localCaloricTransformation A` is in the local caloric gauge**:
`(O·A)_s = 0` at the interior times. -/
theorem gaugeAction_localCaloricTransformation_apply_eq_zero [CompleteSpace E] [HasContDiffBump E]
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) (hΩ : IsOpen Ω)
    (hA : ContDiffOn ℝ 1 (fun z ↦ A z (1, 0)) (J ×ˢ Ω)) {z : ℝ × E} (hz : z ∈ interior J ×ˢ Ω) :
    gaugeAction ℝ (localCaloricTransformation A) A z (1, 0) = 0 := by
  have hJz : J ∈ 𝓝 z.1 := mem_interior_iff_mem_nhds.1 hz.1
  have hs : z.1 ∈ J := interior_subset hz.1
  have hAs : ContinuousOn (fun s ↦ A (s, z.2) (1, 0)) J := continuousOn_slice hA.continuousOn hz.2
  have hO : DifferentiableAt ℝ (localCaloricTransformation A) (z.1, z.2) :=
    ((contDiffOn_localCaloricTransformation (n := 1) hJ h0 hΩ hA).contDiffAt
      (prod_mem_nhds hJz (hΩ.mem_nhds hz.2))).differentiableAt one_ne_zero
  exact (gaugeAction_apply_eq_zero_iff_fderiv_eq (isUnit_localCaloricTransformation hJ h0 hAs hs)
    A (1, 0)).2 ((hasDerivAt_slice_left hO).unique
      ((hasDerivWithinAt_localCaloricTransformation hJ h0 hAs hs).hasDerivAt hJz))

/-- **Uniqueness up to `s`-independent gauge transformations.** If `O'` is continuous on `J` and
`∂_sO' = O' A_s(·, x)` at the interior times, then `O'(s) = O'(0) O(s, x)`. -/
theorem eq_mul_localCaloricTransformation (hJ : J.OrdConnected) (h0 : 0 ∈ J) {x : E}
    (hA : ContinuousOn (fun s ↦ A (s, x) (1, 0)) J) {O' : ℝ → 𝔸} (hO' : ContinuousOn O' J)
    (hd : ∀ s ∈ interior J, HasDerivAt O' (O' s * A (s, x) (1, 0)) s) {s : ℝ} (hs : s ∈ J) :
    O' s = O' 0 * localCaloricTransformation A (s, x) :=
  hA.eq_mul_dysonSeries hJ h0 hO' hd hs

/-- **Uniqueness of the reduction.** Let `O'` be a gauge transformation whose restriction to
`J × {x}` is continuous, and which at the interior times is differentiable and invertible and
satisfies `(O'·A)_s = 0`. Then `O'(s, x) = O'(0, x) O(s, x)` for `O = localCaloricTransformation A`,
so `O'` is the product of a gauge transformation independent of `s` and `O`. -/
theorem eq_mul_localCaloricTransformation_of_gaugeAction (hJ : J.OrdConnected) (h0 : 0 ∈ J) {x : E}
    (hA : ContinuousOn (fun s ↦ A (s, x) (1, 0)) J) {O' : ℝ × E → 𝔸}
    (hO' : ContinuousOn (fun s ↦ O' (s, x)) J)
    (hd : ∀ s ∈ interior J, DifferentiableAt ℝ O' (s, x))
    (hu : ∀ s ∈ interior J, IsUnit (O' (s, x)))
    (hz : ∀ s ∈ interior J, gaugeAction ℝ O' A (s, x) (1, 0) = 0) {s : ℝ} (hs : s ∈ J) :
    O' (s, x) = O' (0, x) * localCaloricTransformation A (s, x) := by
  refine eq_mul_localCaloricTransformation (O' := fun r ↦ O' (r, x)) hJ h0 hA hO' (fun r hr ↦ ?_) hs
  rw [← (gaugeAction_apply_eq_zero_iff_fderiv_eq (hu r hr) A (1, 0)).1 (hz r hr)]
  exact hasDerivAt_slice_left (hd r hr)

end Transformation

/-! ### Reduction of the flow -/

/-- The derivatives of `O` in the directions of `E` vanish at `s = 0`, because `O(0, x) = 1`. -/
private theorem fderivWithin_localCaloricTransformation_zero_apply (h0 : 0 ∈ J) (hΩ : IsOpen Ω)
    {x : E} (hx : x ∈ Ω)
    (hO : DifferentiableWithinAt ℝ (localCaloricTransformation A) (J ×ˢ Ω) (0, x)) (v : E) :
    fderivWithin ℝ (localCaloricTransformation A) (J ×ˢ Ω) (0, x) (0, v) = 0 := by
  have h := (hO.hasFDerivWithinAt.comp x (f := fun y ↦ ((0 : ℝ), y)) (s := Ω)
    (hasFDerivAt_prodMk_right 0 x).hasFDerivWithinAt fun y hy ↦ ⟨h0, hy⟩).hasFDerivAt
      (hΩ.mem_nhds hx)
  have h' := h.unique ((hasFDerivAt_const (1 : 𝔸) x).congr_of_eventuallyEq
    (.of_forall (localCaloricTransformation_zero A)))
  simpa using DFunLike.congr_fun h' v

/-- **Reduction to the local caloric gauge.** Let `J` be an interval of heat times containing `0`
and with interior points, let `Ω` be open, and let `A` solve `F_{sv} = D^ℓ F_{ℓv}` on `J × Ω`, for
`D^ℓ F_ℓ` taken along any finite family of vectors. With `O = localCaloricTransformation A`, the
solution of `∂_sO = O A_s`, `O(0, x) = 1`, there is a solution `A'` on `J × Ω`, equal to the gauge
transform `O·A` at the interior times, with `A'_s = 0` on `J × Ω` and with the same components
`A'_v = A_v` as `A` at `s = 0`. -/
theorem IsYangMillsHeatFlowOn.exists_localCaloric {ι : Type*} [Fintype ι] [CompleteSpace E]
    [HasContDiffBump E] [CompleteSpace 𝔸] {e : ι → ℝ × E}
    (h : IsYangMillsHeatFlowOn (J ×ˢ Ω) (1, 0) e A) (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    (hint : (interior J).Nonempty) (hΩ : IsOpen Ω) :
    ∃ A' : ℝ × E → ℝ × E →L[ℝ] 𝔸, IsYangMillsHeatFlowOn (J ×ˢ Ω) (1, 0) e A' ∧
      EqOn A' (gaugeAction ℝ (localCaloricTransformation A) A) (interior J ×ˢ Ω) ∧
      (∀ z ∈ J ×ˢ Ω, A' z (1, 0) = 0) ∧ ∀ x ∈ Ω, ∀ v, A' (0, x) (0, v) = A (0, x) (0, v) := by
  have hA := h.contDiffOn
  have hAs : ContDiffOn ℝ ∞ (fun z ↦ A z (1, 0)) (J ×ˢ Ω) := hA.clm_apply contDiffOn_const
  have hO := contDiffOn_localCaloricTransformation (n := ⊤) hJ h0 hΩ hAs
  have hu (z : ℝ × E) (hz : z ∈ J ×ˢ Ω) : IsUnit (localCaloricTransformation A z) :=
    isUnit_localCaloricTransformation hJ h0 (continuousOn_slice hAs.continuousOn hz.2) hz.1
  have hintE : interior (J ×ˢ Ω) = interior J ×ˢ Ω := by rw [interior_prod_eq, hΩ.interior_eq]
  have hconv : Convex ℝ J := hJ.convex
  obtain ⟨A', hA', hbd, hOA⟩ := exists_contDiffOn_eqOn_gaugeAction (by simp)
    ((uniqueDiffOn_convex hconv hint).prod hΩ.uniqueDiffOn) hA hO (hO.inverse hu)
  refine ⟨A', h.congr_gaugeAction ((hO.mono interior_subset).of_le (by norm_cast))
    (fun z hz ↦ hu z (interior_subset hz)) hA' hOA, hintE ▸ hOA, ?_, fun x hx v ↦ ?_⟩
  · rw [hintE] at hOA
    have hzero : EqOn (fun z ↦ A' z (1, 0)) (fun _ ↦ 0) (interior J ×ˢ Ω) := fun z hz ↦ by
      simp only [hOA hz]
      exact gaugeAction_localCaloricTransformation_apply_eq_zero hJ h0 hΩ
        (hAs.of_le (by norm_cast)) hz
    refine hzero.of_subset_closure (hA'.continuousOn.clm_apply continuousOn_const)
      continuousOn_const (prod_mono_left interior_subset) ?_
    rw [closure_prod_eq, hconv.closure_interior_eq_closure_of_nonempty_interior hint]
    exact prod_mono subset_closure subset_closure
  · rw [hbd _ ⟨h0, hx⟩, fderivWithin_localCaloricTransformation_zero_apply h0 hΩ hx
      ((hO.differentiableOn (by simp)) _ ⟨h0, hx⟩)]
    simp

section Flows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace 𝔸]

/-- **Reduction of the covariant flow to the local caloric gauge.** Let `J` be an interval of heat
times containing `0` and with interior points. For every covariant Yang–Mills heat flow `A` on
`J × E` there is one, `A'`, with `A'_s = 0` on `J × E` and the same space components as `A` at
`s = 0`, which is equal to the gauge transform `O·A` at the interior times for
`O = localCaloricTransformation A`. -/
theorem IsCovariantYangMillsHeatFlow.exists_localCaloric {A : ℝ × E → ℝ × E →L[ℝ] 𝔸}
    (h : IsCovariantYangMillsHeatFlow J A) (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    (hint : (interior J).Nonempty) :
    ∃ A' : ℝ × E → ℝ × E →L[ℝ] 𝔸, IsCovariantYangMillsHeatFlow J A' ∧
      EqOn A' (gaugeAction ℝ (localCaloricTransformation A) A) (interior J ×ˢ univ) ∧
      (∀ z ∈ J ×ˢ univ, A' z (1, 0) = 0) ∧ ∀ x v, A' (0, x) (0, v) = A (0, x) (0, v) := by
  have := FiniteDimensional.completeSpace ℝ E
  simp only [isCovariantYangMillsHeatFlow_iff (stdOrthonormalBasis ℝ E)] at h ⊢
  simpa only [mem_univ, true_imp_iff] using h.exists_localCaloric hJ h0 hint isOpen_univ

/-- **Reduction of the dynamic flow to the local caloric gauge.** Let `J` be an interval of heat
times containing `0` and with interior points, and let `I` be an open set of dynamic times. For
every dynamic Yang–Mills heat flow `A` on `J × I × E` there is one, `A'`, with `A'_s = 0` on
`J × I × E` and the same time and space components as `A` at `s = 0`, which is equal to the gauge
transform `O·A` at the interior heat times for `O = localCaloricTransformation A`. -/
theorem IsDynamicYangMillsHeatFlow.exists_localCaloric {I : Set ℝ}
    {A : ℝ × ℝ × E → ℝ × ℝ × E →L[ℝ] 𝔸} (h : IsDynamicYangMillsHeatFlow J I A)
    (hJ : J.OrdConnected) (h0 : 0 ∈ J) (hint : (interior J).Nonempty) (hI : IsOpen I) :
    ∃ A' : ℝ × ℝ × E → ℝ × ℝ × E →L[ℝ] 𝔸, IsDynamicYangMillsHeatFlow J I A' ∧
      EqOn A' (gaugeAction ℝ (localCaloricTransformation A) A) (interior J ×ˢ I ×ˢ univ) ∧
      (∀ z ∈ J ×ˢ I ×ˢ univ, A' z (1, 0) = 0) ∧
      ∀ t ∈ I, ∀ x v, A' (0, t, x) (0, v) = A (0, t, x) (0, v) := by
  have := FiniteDimensional.completeSpace ℝ E
  simp only [isDynamicYangMillsHeatFlow_iff (stdOrthonormalBasis ℝ E)] at h ⊢
  obtain ⟨A', hA', hOA, hs, h0'⟩ := h.exists_localCaloric hJ h0 hint (hI.prod isOpen_univ)
  exact ⟨A', hA', hOA, hs, fun t ht x ↦ h0' (t, x) ⟨ht, mem_univ x⟩⟩

end Flows

end TauCeti
