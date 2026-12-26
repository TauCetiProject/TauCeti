/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Manifold.VectorBundle.NondegenerateMetric.Holder
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Holder
import TauCeti.Analysis.SpecialFunctions.Pow.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Christoffel symbols of a metric of class `C^{1,α}`: checks

For `0 < α ≤ 1`, the Lorentzian metric `−dt² + (1 + t |t|^α) dx²` on the strip
`(−1/2, 1/2) × ℝ` is of class `C^{1,α}_loc`
(`TauCeti.Examples.HolderMetric.isLocallyCkHolder_strip`) and, for `α < 1`, not of class `C²` at
any point with `t = 0` (`TauCeti.Examples.HolderMetric.not_contMDiffAt_two_strip`). Its
Christoffel symbols in every chart are `α`-Hölder near every point
(`exists_holderOnWith_christoffelSecondKindWithin_strip`). For `α = 1` the metric
`−dt² + (1 + t |t|) dx²` is of class `C^{1,1}_loc`, so its Christoffel symbols are locally
Lipschitz on the target of every chart
(`locallyLipschitzOn_christoffelSecondKindWithin_strip_one`).

The exponent is sharp. The Christoffel symbol `Γ^t_xx` at `(t, x)` is `(1 + α) |t|^α / 2`, that is
`−½ g^{tt} ∂_t g_xx` with `g^{tt} = −1` (`christoffelSecondKindWithin_strip_fst`), so for `β > α`
the Christoffel symbols are not `β`-Hölder on any neighbourhood of a point with `t = 0`
(`not_holderOnWith_christoffelSecondKindWithin_strip`).
-/

public section

open Filter Set TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped Manifold NNReal Topology

namespace TauCeti.Examples.HolderMetric

/-- **Check.** For `0 < α ≤ 1`, the Christoffel symbols of the metric `−dt² + (1 + t |t|^α) dx²`
on the strip `(−1/2, 1/2) × ℝ`, read in the chart at any point `a`, are `α`-Hölder near the chart
point of every point `p` of the chart domain. -/
theorem exists_holderOnWith_christoffelSecondKindWithin_strip {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {a p : stripDomain} (hp : p ∈ (extChartAt 𝓘(ℝ, ℝ × ℝ) a).source) :
    ∃ C : ℝ≥0, ∃ u ∈ 𝓝[range 𝓘(ℝ, ℝ × ℝ)] extChartAt 𝓘(ℝ, ℝ × ℝ) a p,
      HolderOnWith C α
        (christoffelSecondKindWithin ((strip α).chartMetric a) (range 𝓘(ℝ, ℝ × ℝ))) u :=
  ((isLocallyCkHolder_strip hα1).isLocallyCkHolderAt p
    ).exists_holderOnWith_christoffelSecondKindWithin_chartMetric le_rfl
      ((strip α).isStrong.isInvertible p) hα0 hα1 hp

/-- **Check.** The Christoffel symbols of the metric `−dt² + (1 + t |t|) dx²` on the strip
`(−1/2, 1/2) × ℝ`, which is of class `C^{1,1}_loc`, are locally Lipschitz on the target of every
chart. -/
theorem locallyLipschitzOn_christoffelSecondKindWithin_strip_one (a : stripDomain) :
    LocallyLipschitzOn (extChartAt 𝓘(ℝ, ℝ × ℝ) a).target
      (christoffelSecondKindWithin ((strip 1).chartMetric a) (range 𝓘(ℝ, ℝ × ℝ))) :=
  (isLocallyCkHolder_strip le_rfl).locallyLipschitzOn_christoffelSecondKindWithin_chartMetric
    le_rfl (strip 1).isStrong a

/-! ### The Christoffel symbol `Γ^t_xx` and sharpness of the exponent -/

/-- The derivative of the coefficients of `−dt² + (1 + t |t|^α) dx²` at `p = (t, x)`:
`Dg(u)(v, w) = (1 + α) |t|^α u_t v_x w_x`. -/
theorem fderiv_stripForm_apply (α : ℝ≥0) (p u v w : ℝ × ℝ) :
    fderiv ℝ (stripForm α) p u v w = (1 + α) * |p.1| ^ (α : ℝ) * u.1 * (v.2 * w.2) := by
  -- Evaluate the form on `(v, w)`: this gives `−v_t w_t + (1 + t |t|^α) v_x w_x`.
  let L : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ) v)
  have h₁ : HasFDerivAt (L ∘ stripForm α) (L.comp (fderiv ℝ (stripForm α) p)) p :=
    L.hasFDerivAt.comp p (((contDiff_stripForm α).differentiable one_ne_zero p).hasFDerivAt)
  have hL : L ∘ stripForm α = fun q ↦ -(v.1 * w.1) + (1 + mulAbsRpow α q.1) * (v.2 * w.2) :=
    funext fun q ↦ stripForm_apply α q v w
  have h₂ := ((((hasDerivAt_mulAbsRpow α p.1).comp_hasFDerivAt p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).const_add 1).mul_const (v.2 * w.2)).const_add
      (-(v.1 * w.1))
  rw [hL] at h₁
  have h := congrArg (fun φ : (ℝ × ℝ) →L[ℝ] ℝ ↦ φ u) (h₁.unique h₂)
  simpa [L, mul_assoc, mul_comm, mul_left_comm] using h

/-- **Check.** In the chart at any point, the Christoffel symbol `Γ^t_xx` of the metric
`−dt² + (1 + t |t|^α) dx²` at `(t, x)` is `(1 + α) |t|^α / 2`, which is `−½ g^{tt} ∂_t g_xx` with
`g^{tt} = −1`. -/
theorem christoffelSecondKindWithin_strip_fst (α : ℝ≥0) (a : stripDomain) {z : ℝ × ℝ}
    (hz : z ∈ stripDomain) :
    (christoffelSecondKindWithin ((strip α).chartMetric a) (range 𝓘(ℝ, ℝ × ℝ)) z (0, 1)
      (0, 1)).1 = (1 + α) * |z.1| ^ (α : ℝ) / 2 := by
  -- Near `z`, the chart metric is the coefficient field `stripForm α`.
  have heq : (strip α).chartMetric a =ᶠ[𝓝 z] stripForm α :=
    Filter.eventually_of_mem (stripDomain.isOpen.mem_nhds hz) fun y hy ↦
      chartMetric_strip α a hy
  have h := apply_christoffelSecondKind (nondegenerate_stripForm α hz) (0, 1) (0, 1) (1, 0)
  rw [christoffelSecondKindWithin_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    heq.fderiv_eq, heq.eq_of_nhds, ← christoffelSecondKind_def]
  simp only [stripForm_apply, christoffelFirstKind_apply, fderiv_stripForm_apply, mul_one,
    mul_zero, add_zero, zero_sub] at h
  linarith

/-- **Check.** For `0 < α < β`, the Christoffel symbols of the metric `−dt² + (1 + t |t|^α) dx²`,
read in the chart at any point, are not `β`-Hölder on any neighbourhood of a point with `t = 0`:
the exponent of `exists_holderOnWith_christoffelSecondKindWithin_strip` is sharp. -/
theorem not_holderOnWith_christoffelSecondKindWithin_strip {α β : ℝ≥0} (hα0 : 0 < α)
    (hαβ : α < β) (a : stripDomain) {z : ℝ × ℝ} (hz0 : z.1 = 0) {u : Set (ℝ × ℝ)} (hu : u ∈ 𝓝 z)
    (C : ℝ≥0) :
    ¬ HolderOnWith C β
      (christoffelSecondKindWithin ((strip α).chartMetric a) (range 𝓘(ℝ, ℝ × ℝ))) u := by
  intro h
  have hz : z ∈ stripDomain := mem_stripDomain.2 (by rw [hz0, abs_zero]; norm_num)
  -- Restrict to the line `t ↦ (t, x)` through `z` and read off `Γ^t_xx`.
  set ℓ : ℝ → ℝ × ℝ := fun t ↦ (t, z.2)
  -- The `t`-component of `A(∂ₓ, ∂ₓ)` is a continuous linear function of `A`.
  let P : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0, 1) : ℝ × ℝ)).comp
        (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ × ℝ) ((0, 1) : ℝ × ℝ)))
  have hℓ0 : ℓ 0 = z := Prod.ext hz0.symm rfl
  have hℓ : LipschitzWith 1 ℓ := by
    simpa using (LipschitzWith.id).prodMk (LipschitzWith.const z.2)
  have hℓc : ContinuousAt ℓ 0 := (continuous_id.prodMk continuous_const).continuousAt
  have hS : ℓ ⁻¹' (u ∩ stripDomain) ∈ 𝓝 0 := hℓc.preimage_mem_nhds <| by
    rw [hℓ0]
    exact inter_mem hu (stripDomain.isOpen.mem_nhds hz)
  -- The normed spaces of `ContinuousLinearMap.lipschitzWith` are given explicitly: unification
  -- cannot recover their instances from the strong topology on the type of `P`.
  have hH := (ContinuousLinearMap.lipschitzWith (σ₁₂ := RingHom.id ℝ)
    (E := (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (F := ℝ) P).comp_holderOnWith
      (h.comp (hℓ.holderWith.holderOnWith (ℓ ⁻¹' (u ∩ stripDomain))) fun _ ht ↦ ht.1)
  rw [mul_one] at hH
  refine not_holderOnWith_of_eqOn_add_mul_norm_rpow (NNReal.coe_pos.2 hα0).ne'
    (NNReal.coe_lt_coe.2 hαβ) hS 0 ((1 + α) / 2) (by positivity) (fun t ht ↦ ?_) _ hH
  simp only [P, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.coe_fst', Real.norm_eq_abs, zero_add]
  rw [christoffelSecondKindWithin_strip_fst α a ht.2]
  ring

end TauCeti.Examples.HolderMetric
