/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DisplacementIsotopy.FlowBox
public import TauCeti.Geometry.Manifold.Diffeomorph.GraphCutoff.Transverse
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Steering the exit trace of a slab into transverse position

Let `v` be a time-dependent vector field on `E × F`, for finite-dimensional real normed spaces `E`
and `F`, jointly `C^(n+1)` with `1 ≤ n` and with globally Lipschitz suspension, and let `φ` be its
time-dependent flow. Think of the time `τ` as a level function decreasing along a gradient-like
flow, so that the slab `τ₀ ≤ τ ≤ τ₁` is a slab of regular levels crossed by every trajectory in
time `τ₁ - τ₀`. On the entry level `τ₀`, let a compact piece of the graph of a `C^n` map
`b : E → F` be the trace of an unstable manifold, and let a linear subspace `L` of `E × F` be the
trace of a stable manifold read back to the entry level by the flow, whose trace on the exit level
`τ₁` is `φ(τ₀, τ₁) L`.

This file modifies `v` inside the slab so that, after the modification, the exit trace of the
graph becomes transverse to the target (see *Main results* below). There are a smooth map `b'`
whose graph is transverse to `L` and a `C^n` diffeomorphism `h` carrying the graph of `b` over the
compact piece onto that of `b'`, as provided by
`TauCeti.exists_contDiff_range_id_prod_fderiv_sup_eq_top_and_diffeomorph_image_graphOn_eq_graphOn`,
and a field `v'` with the following properties.

* `v'` is jointly `C^n`, so the modification loses one derivative of `v` and none of `b`.
* `v'` agrees with `v` outside the open slab, and at a time `τ` it differs from `v` only at points
  `y` whose flow-box coordinate `φ(τ, τ₀) y` lies in a prescribed neighbourhood `W` of the graph.
* `v'` is `C¹`-close to `v`: for every `δ > 0` it can be chosen with `‖v' τ y - v τ y‖ ≤ δ` and
  `‖D(v' τ - v τ)(y)‖ ≤ δ` everywhere.
* An integral curve of `(1, v')` entering the slab at `(τ₀, z)` leaves it at
  `(τ₁, φ(τ₀, τ₁) (h z))`, so the exit trace of the graph of `b` is the image under `φ(τ₀, τ₁)` of
  the graph of `b'`. It is transverse to the exit trace `φ(τ₀, τ₁) L` of the target: at every point
  of incidence the derivative of `φ(τ₀, τ₁)`, which is onto
  (`TauCeti.surjective_fderiv_timeDependentFlow`), carries the tangent space of the graph of `b'`
  and `L` to subspaces spanning `E × F`.

The field `v'` is the steered field of the displacement isotopy of `h` across the slab
(`TauCeti.timeDependentFlowBoxPushforward` of `TauCeti.displacementIsotopyGenerator`), for a
smooth cutoff `ρ` going from `0` at `τ₀` to `1` at `τ₁`. Its smallness comes from
`TauCeti.exists_forall_norm_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le`:
the displacement of `h` is supported in a fixed compact neighbourhood of the graph and, together
with its Lipschitz constant, can be made as small as wanted.

The regularity of `b` is only that of the field, `C^n`, and no Morse–Sard threshold is imposed on
it: only a smooth approximation of `b` is translated against `L`. This is the local step of the
density of Morse–Smale fields by perturbations in slabs of regular levels, in which the trace of an
unstable manifold on a level is made transverse to that of a stable manifold.

For a field `v` which is only jointly `C^n`, with the traces of two `C^n` immersions and `C^m`-small
changes for `m ≤ n`, see `TauCeti.Analysis.Calculus.DisplacementIsotopy.Steering`.

## Main results

* `TauCeti.exists_range_id_prod_fderiv_sup_eq_top_and_apply_add_sub_eq_timeDependentFlow`: a
  `C¹`-small `C^n` modification of `v` inside the slab whose transit map carries the graph of `b`
  over a compact set to the image under the flow of a graph transverse to `L`.

## References

* S. Smale, *On gradient dynamical systems*, Ann. of Math. **74** (1961), 199–206 (modifying a
  gradient-like field in a slab of regular levels to achieve transversality).
* M. Audin and M. Damian, *Théorie de Morse et homologie de Floer*, EDP Sciences, 2010,
  Lemme 2.2.8 (perturbing a pseudo-gradient field in a slab of regular levels).
-/

public section

open Function Metric Set
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- For `C ≥ 0` and `δ > 0` there is `ε ∈ (0, 1)` with `C ε ≤ δ` and `C (ε + ε / (1 - ε)) ≤ δ`:
the size of the displacement that makes the steered field `δ`-close to the field in `C¹`. -/
private theorem exists_pos_lt_one_mul_le_and_mul_add_div_le {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ε < 1 ∧ C * ε ≤ δ ∧ C * (ε + ε / (1 - ε)) ≤ δ := by
  set e : ℝ := min (1 / 2) (δ / (3 * C + 1))
  have he0 : 0 < e := lt_min (by norm_num) (div_pos hδ (by positivity))
  have he2 : e ≤ 1 / 2 := min_le_left _ _
  have h1 : e / (1 - e) ≤ 2 * e := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : (3 * C + 1) * e ≤ δ := by
    have := min_le_right (1 / 2) (δ / (3 * C + 1))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  refine ⟨(⟨e, he0.le⟩ : ℝ≥0), he0, NNReal.coe_lt_coe.1 (he2.trans_lt (by norm_num)),
    (by nlinarith : C * e ≤ δ), (by nlinarith : C * (e + e / (1 - e)) ≤ δ)⟩

/-- **Steering the exit trace of a slab transverse to a target.** Let `v` be a jointly `C^(n+1)`
time-dependent field on `E × F`, `1 ≤ n`, with globally Lipschitz suspension and flow `φ`, let
`τ₀ < τ₁`, let `b : E → F` be `C^n` on an open set `U`, `Kc ⊆ U` compact, `W` an open
neighbourhood of the graph of `b` over `Kc`, and `L` a linear subspace of `E × F`. For every
`δ > 0` there are a smooth map `b'` whose graph is transverse to `L` at every point of incidence,
and whose image under `φ(τ₀, τ₁)` is transverse there to the image of `L`, a `C^n`
diffeomorphism `h` of `E × F` carrying the graph of `b` over `Kc` onto that of `b'`, and a jointly
`C^n` field `v'` such that

* `v'` agrees with `v` outside the open slab `(τ₀, τ₁)`;
* `v' τ y ≠ v τ y` only if `φ(τ, τ₀) y ∈ W`;
* `‖v' τ y - v τ y‖ ≤ δ` and `‖D(v' τ - v τ)(y)‖ ≤ δ` for all `τ` and `y`;
* an integral curve of the suspension `(1, v')` which is at `(τ₀, z)` at time `a` is at
  `(τ₁, φ(τ₀, τ₁) (h z))` at time `a + (τ₁ - τ₀)`. -/
theorem exists_range_id_prod_fderiv_sup_eq_top_and_apply_add_sub_eq_timeDependentFlow
    {K : ℝ≥0} {v : ℝ → E × F → E × F} (hv : LipschitzWith K (timeDependentSuspension v))
    {n : ℕ} (hn : 1 ≤ n) (hvs : ContDiff ℝ (n + 1) fun p : ℝ × (E × F) ↦ v p.1 p.2)
    {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) {U Kc : Set E} {W : Set (E × F)} {b : E → F} (hU : IsOpen U)
    (hb : ContDiffOn ℝ n b U) (hK : IsCompact Kc) (hKU : Kc ⊆ U) (hW : IsOpen W)
    (hKW : Kc.graphOn b ⊆ W) (L : Submodule ℝ (E × F)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b' : E → F, ContDiff ℝ ∞ b' ∧
      (∀ x, (x, b' x) ∈ L →
        ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ b' x)).range ⊔ L = ⊤) ∧
      (∀ x, (x, b' x) ∈ L →
        ((fderiv ℝ (timeDependentFlow v hv τ₀ τ₁) (x, b' x)).comp
            ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ b' x))).range ⊔
          L.map (fderiv ℝ (timeDependentFlow v hv τ₀ τ₁) (x, b' x) : E × F →ₗ[ℝ] E × F) = ⊤) ∧
      ∃ h : (E × F) ≃ₘ^n⟮𝓘(ℝ, E × F), 𝓘(ℝ, E × F)⟯ (E × F), h '' Kc.graphOn b = Kc.graphOn b' ∧
      ∃ v' : ℝ → E × F → E × F, ContDiff ℝ n (fun p : ℝ × (E × F) ↦ v' p.1 p.2) ∧
        (∀ τ ∉ Ioo τ₀ τ₁, v' τ = v τ) ∧
        (∀ τ y, v' τ y ≠ v τ y → timeDependentFlow v hv τ τ₀ y ∈ W) ∧
        (∀ τ y, ‖v' τ y - v τ y‖ ≤ δ ∧ ‖fderiv ℝ (fun y ↦ v' τ y - v τ y) y‖ ≤ δ) ∧
        ∀ {η : ℝ → ℝ × (E × F)} {a : ℝ} {z : E × F},
          IsIntegralCurveOn η (fun _ ↦ timeDependentSuspension v') (Icc a (a + (τ₁ - τ₀))) →
          η a = (τ₀, z) → η (a + (τ₁ - τ₀)) = (τ₁, timeDependentFlow v hv τ₀ τ₁ (h z)) := by
  -- A smooth cutoff `ρ` of the slab, `0` up to `τ₀` and `1` from `τ₁` on.
  obtain ⟨ρ', hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℝ) (n := (⊤ : ℕ∞))
    isClosed_Iic isClosed_Ici (Iic_disjoint_Ici.2 (not_le.2 hτ))
  have hρs : ContDiff ℝ ∞ ρ' := contMDiff_iff_contDiff.1 ρ'.contMDiff
  have hρ (τ : ℝ) : |ρ' τ| ≤ 1 := abs_le.2 ⟨by linarith [(hρI τ).1], (hρI τ).2⟩
  -- The steering estimate for the times of the slab and a ball containing the graph.
  obtain ⟨R, hR⟩ := (hK.image_of_continuousOn
    (continuousOn_id.prodMk (hb.continuousOn.mono hKU))).isBounded.subset_ball (0 : E × F)
  obtain ⟨C, hC0, hC⟩ :=
    exists_forall_norm_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le
    (hv := hv) (τ₀ := τ₀) (hvs.of_le (by exact_mod_cast Nat.succ_le_succ hn)) isCompact_Icc
    (isCompact_closedBall (0 : E × F) R) hρ (hρs.of_le (by exact_mod_cast le_top))
  obtain ⟨ε, hε0, hε1, hCε, hCε'⟩ := exists_pos_lt_one_mul_le_and_mul_add_div_le hC0 hδ
  -- The diffeomorphism `h` moving the graph of `b` onto a graph transverse to `L`.
  obtain ⟨b', hb', htr, h, hhb, -, -, hsuppW, hlip, hnorm⟩ :=
    exists_contDiff_range_id_prod_fderiv_sup_eq_top_and_diffeomorph_image_graphOn_eq_graphOn
      (n := n) (by exact_mod_cast hn) hU hb hK hKU (hW.inter isOpen_ball)
      (fun p hp ↦ ⟨hKW hp, hR hp⟩) L hε0
  have hsupp : (support fun z ↦ h z - z) ⊆ W ∩ ball 0 R := subset_tsupport _ |>.trans hsuppW
  set v' := timeDependentFlowBoxPushforward hv τ₀ (displacementIsotopyGenerator hlip hε1 hρ)
  have hout (τ : ℝ) (hτ : τ ∉ Ioo τ₀ τ₁) : v' τ = v τ :=
    timeDependentFlowBoxPushforward_displacementIsotopyGenerator_of_notMem_Ioo hlip hε1 hρ
      (fun τ hτ ↦ (hρ0 hτ).trans (hρ0 (mem_Iic.2 le_rfl)).symm)
      (fun τ hτ ↦ (hρ1 hτ).trans (hρ1 (mem_Ici.2 le_rfl)).symm) hτ
  refine ⟨b', hb', htr, fun x hx ↦ ?_, h, hhb, v', ?_, hout, fun τ y hy ↦ ?_, fun τ y ↦ ?_,
    fun hη ha ↦ ?_⟩
  · -- The derivative of `φ(τ₀, τ₁)` is onto, so it carries the transversality to the exit level.
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, ← Submodule.map_sup,
      htr x hx, Submodule.map_top, LinearMap.range_eq_top]
    exact surjective_fderiv_timeDependentFlow hv (hvs.of_le (by exact_mod_cast le_add_self)) _ _ _
  · exact contDiff_timeDependentFlowBoxPushforward hv τ₀ n hvs
      (contDiff_displacementIsotopyGenerator hlip hε1 hρ h.contDiff
        (hρs.of_le (by exact_mod_cast le_top)))
  · -- Off the support of `h - id`, the generator vanishes and `v'` is `v`.
    by_contra hW'
    exact hy (timeDependentFlowBoxPushforward_apply_of_eq_zero hv τ₀
      (displacementIsotopyGenerator_apply_of_apply_eq hlip hε1 hρ τ
        (sub_eq_zero.1 (notMem_support.1 fun hs ↦ hW' (hsupp hs).1))))
  · by_cases hτ : τ ∈ Ioo τ₀ τ₁
    · obtain ⟨h0, h1⟩ := hC hlip hε1
        (h.contDiff.differentiable (by exact_mod_cast (by omega : n ≠ 0)))
        (hsupp.trans (inter_subset_right.trans ball_subset_closedBall)) hnorm τ
        (Ioo_subset_Icc_self hτ) y
      exact ⟨h0.trans hCε, h1.trans hCε'⟩
    · simp [hout τ hτ, hδ.le]
  · exact hη.apply_add_sub_eq_timeDependentFlow_of_displacementIsotopyGenerator
      (hvs.of_le (by exact_mod_cast le_add_self)) (hρs.of_le (by exact_mod_cast le_top))
      (hρ0 (mem_Iic.2 le_rfl)) (hρ1 (mem_Ici.2 le_rfl)) hτ.le ha

end TauCeti
