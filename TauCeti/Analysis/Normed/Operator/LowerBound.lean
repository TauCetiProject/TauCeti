/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Analysis.Normed.Group.Lemmas
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Lower bounds for continuous linear maps

An injective operator `D` with a continuous linear right inverse `Q` is bounded below, with constant
`‖Q‖`: the right inverse is then also a left inverse.

## Transfer by an approximate factorization

Let `B : F →L[𝕜] E` and `π : E →L[𝕜] G` be continuous linear maps such that `π ∘ B` is bounded
below, `‖v‖ ≤ m ‖π (B v)‖`. If a vector `w` of `E` agrees with `B v` up to an error `c ‖v‖` that
is small, `m ‖π‖ c ≤ 1 / 2`, then `π` bounds `w` from below as well:
`‖w‖ ≤ (‖B‖ + c) (2 m) ‖π w‖`.

With `B` the derivative of an inverse chart and `w` a difference of two nearby points, this turns
a lower bound for `π` on a tangent space into a Lipschitz bound for a set that is a graph over
the target of `π`.

## Perturbation

A bound below for a linear map persists, with any larger constant, for the nearby linear maps;
quantitatively, a perturbation of size `δ` of a map bounded below by `σ` is bounded below by
`σ - δ`, and so is injective when `δ < σ`. If
`T` is antilipschitz with constant `K`, `Q` vanishes on the range of a linear map `T'`, and the
range of `S` lies in that of `T`, then `‖Q ∘ S‖ ≤ ‖Q‖ ‖T - T'‖ K ‖S‖`. So `Q ∘ S` is small in
comparison with `S` when `T` and `T'` are close to a common map which is bounded below: the ranges
of `T` and `T'` are close, and `Q` almost vanishes on that of `T`.

## Regrouping components

A bound below survives regrouping the components of the target. If `q ↦ (L₁ q, L₂ q)` is bounded
below and `e` identifies the target of `L₁` with a product `Y₀ × Y₁`, then so is
`q ↦ ((e (L₁ q)).1, ((e (L₁ q)).2, L₂ q))`.

## Main results

* `ContinuousLinearMap.norm_le_opNorm_mul_norm_of_comp_eq_id_of_ker_eq_bot`: the lower bound of an
  injective operator with a right inverse.
* `TauCeti.norm_le_mul_norm_apply_of_norm_sub_le`: the transferred lower bound.
* `AntilipschitzWith.eventually_nhds_continuousLinearMap`: a bound below persists nearby.
* `TauCeti.sub_mul_norm_le_norm_apply`: a perturbation of size `δ` of a map bounded below by
  `σ` is bounded below by `σ - δ`.
* `TauCeti.injective_of_forall_mul_norm_le`: an additive map bounded below by a positive
  constant is injective.
* `ContinuousLinearMap.norm_comp_le_of_range_subset`: the estimate of `Q ∘ S`.
* `ContinuousLinearMap.eventually_norm_comp_le_of_range_subset`: `Q ∘ S` is small in comparison with
  `S`, for families `T` and `T'` with the same limit.
* `ContinuousLinearMap.eventually_norm_comp_le_of_range_subset_prod`: the same for a family
  `T (y, z)` on a product, compared with its restriction to the slice `z = z₀`.
* `ContinuousLinearEquiv.exists_antilipschitzWith_prod_of_components`: regrouping the components.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **A lower bound transferred by an approximate factorization.** If `w` is `B v` up to an error
`c ‖v‖`, and `π` bounds `v` from below through `B`, `‖v‖ ≤ m ‖π (B v)‖`, with
`m ‖π‖ c ≤ 1 / 2`, then `π` bounds `w` from below: `‖w‖ ≤ (‖B‖ + c) (2 m) ‖π w‖`. -/
theorem norm_le_mul_norm_apply_of_norm_sub_le {B : F →L[𝕜] E} {π : E →L[𝕜] G} {c m : ℝ}
    (hc : 0 ≤ c) (hm0 : 0 ≤ m) (hmc : m * ‖π‖ * c ≤ 1 / 2) {w : E} {v : F}
    (hr : ‖w - B v‖ ≤ c * ‖v‖) (hv : ‖v‖ ≤ m * ‖π (B v)‖) :
    ‖w‖ ≤ (‖B‖ + c) * (2 * m) * ‖π w‖ := by
  -- The component of `v` seen by `π` controls it, up to the error.
  have hπr : ‖π (B v)‖ ≤ ‖π w‖ + ‖π‖ * (c * ‖v‖) := by
    have h₁ : π (B v) = π w - π (w - B v) := by
      rw [map_sub, sub_sub_cancel]
    rw [h₁]
    refine (norm_sub_le _ _).trans ?_
    gcongr
    exact (π.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  have hv' : ‖v‖ ≤ 2 * m * ‖π w‖ := by
    have h₂ : ‖v‖ ≤ m * ‖π w‖ + m * ‖π‖ * c * ‖v‖ := by
      calc ‖v‖ ≤ m * (‖π w‖ + ‖π‖ * (c * ‖v‖)) :=
            hv.trans (mul_le_mul_of_nonneg_left hπr hm0)
        _ = m * ‖π w‖ + m * ‖π‖ * c * ‖v‖ := by ring
    nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_right hmc (norm_nonneg v)]
  calc ‖w‖ ≤ ‖B v‖ + c * ‖v‖ := by
        have := norm_le_insert' w (B v)
        linarith
    _ ≤ ‖B‖ * ‖v‖ + c * ‖v‖ := by gcongr; exact B.le_opNorm _
    _ = (‖B‖ + c) * ‖v‖ := by ring
    _ ≤ (‖B‖ + c) * (2 * m * ‖π w‖) := by gcongr
    _ = (‖B‖ + c) * (2 * m) * ‖π w‖ := by ring

end TauCeti

/-- **An injective operator with a right inverse is bounded below**: if `D ∘ Q = id` and `D` has
zero kernel, then `‖y‖ ≤ ‖Q‖ ‖D y‖`. -/
theorem ContinuousLinearMap.norm_le_opNorm_mul_norm_of_comp_eq_id_of_ker_eq_bot {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {D : E →L[𝕜] F} {Q : F →L[𝕜] E}
    (hQ : D.comp Q = ContinuousLinearMap.id 𝕜 F) (hD : D.ker = ⊥) (y : E) :
    ‖y‖ ≤ ‖Q‖ * ‖D y‖ := by
  have h : Function.LeftInverse Q D := Function.RightInverse.leftInverse_of_injective
    (fun z ↦ congr($hQ z)) (LinearMap.ker_eq_bot.1 hD)
  simpa only [h y] using Q.le_opNorm (D y)

section Perturbation

variable {𝕜 D E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup D] [NormedSpace 𝕜 D] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **A bound below for a linear map persists nearby.** If `T₀` is antilipschitz with constant `K`,
then the continuous linear maps close to `T₀` are antilipschitz with any larger constant. -/
theorem AntilipschitzWith.eventually_nhds_continuousLinearMap {T₀ : E →L[𝕜] F} {K K' : ℝ≥0}
    (h : AntilipschitzWith K T₀) (hK : K < K') :
    ∀ᶠ T : E →L[𝕜] F in 𝓝 T₀, AntilipschitzWith K' T := by
  obtain ⟨M, hKM, hMK⟩ := exists_between hK
  have hM : 0 < M := pos_of_gt hKM
  have hinv : K'⁻¹ < M⁻¹ := (inv_lt_inv₀ (hM.trans hMK) hM).2 hMK
  have hM₀ : AntilipschitzWith M T₀ := fun x y ↦ (h x y).trans (by gcongr)
  filter_upwards [eventually_nnNorm_sub_lt T₀ (tsub_pos_of_lt hinv)] with T hT
  have hT' : ‖T - T₀‖₊ < M⁻¹ := hT.trans_le tsub_le_self
  have hle : (M⁻¹ - ‖T - T₀‖₊)⁻¹ ≤ K' :=
    inv_le_of_inv_le₀ (hM.trans hMK) (le_tsub_of_add_le_left (lt_tsub_iff_right.1 hT).le)
  have hT₁ := hM₀.add_sub_lipschitzWith (T - T₀).lipschitzWith hT'
  exact fun x y ↦ (hT₁ x y).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hle) _)

namespace ContinuousLinearMap

/-- If `T` is antilipschitz with constant `K`, the range of `S` lies in that of `T`, and `Q`
vanishes on the range of `T'`, then `‖Q ∘ S‖ ≤ ‖Q‖ ‖T - T'‖ K ‖S‖`. -/
theorem norm_comp_le_of_range_subset {T T' : E →L[𝕜] F} {S : D →L[𝕜] F} {Q : F →L[𝕜] G} {K : ℝ≥0}
    (hT : AntilipschitzWith K T) (hS : range S ⊆ range T) (hQ : Q.comp T' = 0) :
    ‖Q.comp S‖ ≤ ‖Q‖ * (‖T - T'‖ * (K * ‖S‖)) := by
  refine opNorm_le_bound _ (by positivity) fun w ↦ ?_
  obtain ⟨k, hk⟩ := hS ⟨w, rfl⟩
  have hk1 : ‖k‖ ≤ K * (‖S‖ * ‖w‖) := by
    refine (T.bound_of_antilipschitz hT k).trans ?_
    rw [hk]
    gcongr
    exact le_opNorm _ _
  have hQT : Q (S w) = Q ((T - T') k) := by
    have : Q (T' k) = 0 := congrArg (fun L : E →L[𝕜] G ↦ L k) hQ
    rw [sub_apply, map_sub, this, sub_zero, hk]
  calc ‖Q.comp S w‖ = ‖Q ((T - T') k)‖ := by rw [comp_apply, hQT]
    _ ≤ ‖Q‖ * (‖T - T'‖ * (K * (‖S‖ * ‖w‖))) := by
      refine (le_opNorm _ _).trans ?_
      gcongr
      exact (le_opNorm _ _).trans (by gcongr)
    _ = _ := by ring

/-- Let `T` and `T'` be families of linear maps which converge to the same map `T₀`, bounded below,
and let `Q` be a bounded family of linear maps. Eventually, if `Q y` vanishes on the range of
`T' y`, then `Q y ∘ S` is small in comparison with `S` for the linear maps `S` whose range lies in
that of `T y`. -/
theorem eventually_norm_comp_le_of_range_subset {Y : Type*} {l : Filter Y} {T T' : Y → E →L[𝕜] F}
    {T₀ : E →L[𝕜] F} {Q : Y → F →L[𝕜] G} {K : ℝ≥0} (hT₀ : AntilipschitzWith K T₀)
    (hT : Tendsto T l (𝓝 T₀)) (hT' : Tendsto T' l (𝓝 T₀))
    (hQ : l.IsBoundedUnder (· ≤ ·) fun y ↦ ‖Q y‖) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y in l, (Q y).comp (T' y) = 0 → ∀ S : D →L[𝕜] F, range S ⊆ range (T y) →
      ‖(Q y).comp S‖ ≤ c * ‖S‖ := by
  obtain ⟨C, hC⟩ := hQ
  rw [eventually_map] at hC
  -- `‖Q y‖ ‖T y - T' y‖ (K + 1)` is eventually smaller than `c`.
  have hlim : Tendsto (fun y ↦ C * (‖T y - T' y‖ * (K + 1 : ℝ≥0))) l (𝓝 0) := by
    simpa using ((hT.sub hT').norm.mul_const ((K + 1 : ℝ≥0) : ℝ)).const_mul C
  filter_upwards [hC, hlim.eventually (gt_mem_nhds hc),
    hT.eventually (hT₀.eventually_nhds_continuousLinearMap (lt_add_one K))]
    with y hCy hy hK hQ0 S hS
  calc ‖(Q y).comp S‖ ≤ ‖Q y‖ * (‖T y - T' y‖ * ((K + 1 : ℝ≥0) * ‖S‖)) :=
        norm_comp_le_of_range_subset hK hS hQ0
    _ ≤ C * (‖T y - T' y‖ * ((K + 1 : ℝ≥0) * ‖S‖)) := by gcongr
    _ = C * (‖T y - T' y‖ * (K + 1 : ℝ≥0)) * ‖S‖ := by ring
    _ ≤ c * ‖S‖ := by gcongr

/-- Let `T` be a family of linear maps on a product, continuous at `(y₀, z₀)` with `T (y₀, z₀)`
bounded below, and let `Q` be a family of linear maps continuous at `y₀`. For `(y, z)` near
`(y₀, z₀)`, if `Q y` vanishes on the range of `T (y, z₀)`, then `Q y ∘ S` is small in comparison
with `S` for the linear maps `S` whose range lies in that of `T (y, z)`. -/
theorem eventually_norm_comp_le_of_range_subset_prod {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {T : Y × Z → E →L[𝕜] F} {Q : Y → F →L[𝕜] G} {y₀ : Y} {z₀ : Z} {K : ℝ≥0}
    (hT₀ : AntilipschitzWith K (T (y₀, z₀))) (hT : ContinuousAt T (y₀, z₀))
    (hQ : ContinuousAt Q y₀) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ q in 𝓝 (y₀, z₀), (Q q.1).comp (T (q.1, z₀)) = 0 → ∀ S : D →L[𝕜] F,
      range S ⊆ range (T q) → ‖(Q q.1).comp S‖ ≤ c * ‖S‖ := by
  have hbase : Tendsto (fun q : Y × Z ↦ (q.1, z₀)) (𝓝 (y₀, z₀)) (𝓝 (y₀, z₀)) :=
    (by fun_prop : Continuous fun q : Y × Z ↦ (q.1, z₀)).tendsto (y₀, z₀)
  exact eventually_norm_comp_le_of_range_subset hT₀ hT.tendsto (hT.tendsto.comp hbase)
    (hQ.tendsto.comp (continuous_fst.tendsto (y₀, z₀))).norm.isBoundedUnder_le hc

end ContinuousLinearMap

end Perturbation

section Regroup

variable {𝕜 Y Y₀ Y₁ Y₃ Y₄ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y] [SeminormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀]
  [SeminormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [SeminormedAddCommGroup Y₃] [NormedSpace 𝕜 Y₃]
  [SeminormedAddCommGroup Y₄] [NormedSpace 𝕜 Y₄]

/-- **Regrouping the components of a map bounded below.** If `L = (L₁, L₂)` is bounded below and
`e` identifies the target of `L₁` with `Y₀ × Y₁`, then `q ↦ (S q, D q)` is bounded below, where
`S q = (e (L₁ q)).1` and `D q = ((e (L₁ q)).2, L₂ q)`. -/
theorem ContinuousLinearEquiv.exists_antilipschitzWith_prod_of_components (e : Y₃ ≃L[𝕜] Y₀ × Y₁)
    {L : Y →L[𝕜] Y₃ × Y₄} {S : Y → Y₀} {D : Y → Y₁ × Y₄} (hL : ∃ K, AntilipschitzWith K L)
    (hS : ∀ q, (e (L q).1).1 = S q) (hD : ∀ q, D q = ((e (L q).1).2, (L q).2)) :
    ∃ K, AntilipschitzWith K fun q ↦ (S q, D q) := by
  obtain ⟨K, hK⟩ := hL
  let e' : (Y₃ × Y₄) ≃L[𝕜] Y₀ × Y₁ × Y₄ := (e.prodCongr (.refl 𝕜 Y₄)).trans (.prodAssoc 𝕜 _ _ _)
  -- An isomorphism is bounded below, since its inverse is Lipschitz.
  have h := (e'.symm : Y₀ × Y₁ × Y₄ →L[𝕜] Y₃ × Y₄).lipschitzWith.to_rightInverse e'.left_inv
  have heq : (fun q ↦ (S q, D q)) = ⇑e' ∘ ⇑L := funext fun q ↦ by simp [e', hD, ← hS]
  exact ⟨_, heq ▸ h.comp hK⟩

end Regroup

namespace TauCeti

variable {E F : Type*}

/-- **A bound below persists under perturbation.** If `σ ‖v‖ ≤ ‖T v‖` and
`‖S v - T v‖ ≤ δ ‖v‖` for every `v`, then `(σ - δ) ‖v‖ ≤ ‖S v‖`. -/
theorem sub_mul_norm_le_norm_apply [Norm E] [SeminormedAddCommGroup F] {T S : E → F} {σ δ : ℝ}
    (hT : ∀ v, σ * ‖v‖ ≤ ‖T v‖) (hST : ∀ v, ‖S v - T v‖ ≤ δ * ‖v‖) (v : E) :
    (σ - δ) * ‖v‖ ≤ ‖S v‖ := by
  have h := norm_sub_le (S v) (S v - T v)
  rw [sub_sub_cancel] at h
  linarith [hT v, hST v, sub_mul σ δ ‖v‖]

/-- An additive map bounded below by a positive constant, `c ‖v‖ ≤ ‖T v‖` with `0 < c`, is
injective. -/
theorem injective_of_forall_mul_norm_le {𝓕 : Type*} [NormedAddGroup E] [SeminormedAddGroup F]
    [FunLike 𝓕 E F] [AddMonoidHomClass 𝓕 E F] {T : 𝓕} {c : ℝ} (hc : 0 < c)
    (hT : ∀ v, c * ‖v‖ ≤ ‖T v‖) : Function.Injective T := by
  refine (injective_iff_map_eq_zero T).2 fun v hv ↦ norm_le_zero_iff.1 ?_
  have := hT v
  rw [hv, norm_zero] at this
  exact nonpos_of_mul_nonpos_right this hc

end TauCeti
