/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Flow.Basic
import TauCeti.Dynamics.Flow.Diffeomorph
import TauCeti.Dynamics.HyperbolicSet.Flow.TimeChange
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Characterisation and uniqueness of the stable and unstable subspaces of a hyperbolic flow

Let `Λ` be a hyperbolic set of a `C¹` flow `g` with generator `X`, and let
`T_xM = E^s_x ⊕ ℝX(x) ⊕ E^u_x` be a hyperbolic splitting over `Λ`, with constants `C` and `κ`. For
`x ∈ Λ`:

* `E^s_x ⊕ ℝX(x)` is the set of tangent vectors `v` whose forward derivative orbit
  `t ↦ |Dg^t v|`, `t ≥ 0`, is bounded
  (`TauCeti.FlowHyperbolicSplitting.mem_stable_sup_span_iff_exists_bound`);
* `E^s_x` is the set of `v` with `|Dg^t v| → 0` as `t → ∞`
  (`TauCeti.FlowHyperbolicSplitting.mem_stable_iff_tendsto_norm_mfderiv`).

Write `v = p + u` with `p ∈ E^s_x ⊕ ℝX(x)` and `u ∈ E^u_x`. The forward orbit of `p` is bounded,
since `Dg^t X(x) = X(g^t x)` and `|X|` is bounded on `Λ`, while `|u| ≤ Ce^(−κt)|Dg^t u|`, so a
bounded forward orbit forces `u = 0`. If moreover `|Dg^t v| → 0`, then writing `p = s + cX(x)`
with `s ∈ E^s_x`, the length `|c||X(g^t x)|` is at least `|c|` times the positive lower bound of
`|X|` on `Λ` and at most `|Dg^t v| + |Dg^t s| → 0`, so `c = 0`.

Hence the stable subspaces of a hyperbolic flow do not depend on the splitting
(`TauCeti.FlowHyperbolicSplitting.stable_eq_at`, `TauCeti.FlowHyperbolicSplitting.stable_eq`).

Applied to the reversed flow `t ↦ g^(−t)` (`TauCeti.FlowHyperbolicSplitting.reverse`), which
exchanges `E^s` and `E^u`, these give the symmetric statements for the unstable subspaces:
`E^u_x ⊕ ℝX(x)` is the set of `v` whose backward derivative orbit `t ↦ |Dg^(−t) v|`, `t ≥ 0`, is
bounded (`TauCeti.FlowHyperbolicSplitting.mem_unstable_sup_span_iff_exists_bound`), `E^u_x` the set
of `v` with `|Dg^(−t) v| → 0`
(`TauCeti.FlowHyperbolicSplitting.mem_unstable_iff_tendsto_norm_mfderiv`), and the unstable
subspaces do not depend on the splitting either
(`TauCeti.FlowHyperbolicSplitting.unstable_eq_at`, `TauCeti.FlowHyperbolicSplitting.unstable_eq`).
Hence two splittings over the same hyperbolic set with the same constants are equal
(`TauCeti.FlowHyperbolicSplitting.eq_of_C_rate_eq`).

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Filter Function Set
open scoped Manifold Topology

namespace TauCeti.FlowHyperbolicSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (TangentSpace I : M → Type _)] [IsManifold I 1 M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  {g : Flow ℝ M} {Λ : Set M} (S : FlowHyperbolicSplitting I g Λ)

/-- An unstable vector `u` at `x ∈ Λ` satisfies `|u| ≤ Ce^(−κt)|Dg^t u|` for `t ≥ 0`: the
backward estimate at `g^t x` applied to `Dg^t u`. -/
private theorem norm_le_of_mem_unstable (h : IsFlowHyperbolicSet I g Λ) {x : M} (hx : x ∈ Λ)
    {t : ℝ} (ht : 0 ≤ t) {u : TangentSpace I x} (hu : u ∈ S.unstable x) :
    ‖u‖ ≤ S.C * Real.exp (-(S.rate * t)) * ‖mfderiv I I (g t) x u‖ := by
  have hg (s : ℝ) : ContMDiff I I 1 (g s) :=
    h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  let D := g.toDiffeomorph hg t
  have hD : ⇑D = g t := Flow.coe_toDiffeomorph hg t
  have hDs : ⇑D.symm = g (-t) := Flow.coe_toDiffeomorph_symm hg t
  have hw : mfderiv I I (g t) x u ∈ S.unstable (g t x) := by
    rw [← S.map_unstable x hx t]
    exact Submodule.mem_map_of_mem hu
  have hb := S.norm_unstable_le (g t x) (h.isInvariant t hx) t ht _ hw
  rw [← hDs, ← hD] at hb
  rw [← hD]
  rwa [D.mfderiv_symm_apply_mfderiv_apply one_ne_zero x u, D.symm_apply_apply] at hb

/-- A vector of `E^s_x ⊕ ℝX(x)` has bounded forward derivative orbit. -/
theorem exists_bound_of_mem_stable_sup_span (h : IsFlowHyperbolicSet I g Λ) {x : M}
    (hx : x ∈ Λ) {v : TangentSpace I x}
    (hv : v ∈ S.stable x ⊔ Submodule.span ℝ {g.generator I x}) :
    ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → ‖mfderiv I I (g t) x v‖ ≤ B := by
  obtain ⟨a, b, -, hab⟩ := h.exists_pos_le_norm_generator_le
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  refine ⟨S.C * ‖s‖ + ‖c‖ * b, fun t ht ↦ ?_⟩
  rw [map_add, map_smul,
    Flow.mfderiv_time_generator (h.contMDiff.mdifferentiable one_ne_zero) t x]
  calc _ ≤ ‖mfderiv I I (g t) x s‖ + ‖c • g.generator I (g t x)‖ := norm_add_le _ _
    _ ≤ S.C * ‖s‖ + ‖c‖ * b := by
      rw [norm_smul]
      gcongr
      · exact (S.norm_stable_le x hx t ht s hs).trans
          (mul_le_mul_of_nonneg_right (S.C_mul_exp_le ht) (norm_nonneg s))
      · exact (hab _ (h.isInvariant t hx)).2

/-- A vector whose forward derivative orbit is eventually bounded lies in `E^s_x ⊕ ℝX(x)`. -/
theorem mem_stable_sup_span_of_eventually_le (h : IsFlowHyperbolicSet I g Λ) {x : M}
    (hx : x ∈ Λ) {v : TangentSpace I x} {B : ℝ}
    (hv : ∀ᶠ t in atTop, ‖mfderiv I I (g t) x v‖ ≤ B) :
    v ∈ S.stable x ⊔ Submodule.span ℝ {g.generator I x} := by
  have htop : v ∈ (S.stable x ⊔ Submodule.span ℝ {g.generator I x}) ⊔ S.unstable x :=
    (S.isCompl x hx).sup_eq_top ▸ Submodule.mem_top
  obtain ⟨p, hp, u, hu, rfl⟩ := Submodule.mem_sup.1 htop
  suffices hu0 : u = 0 by simpa only [hu0, add_zero] using hp
  obtain ⟨Bp, hBp⟩ := S.exists_bound_of_mem_stable_sup_span h hx hp
  have hev : ∀ᶠ t in atTop, ‖u‖ ≤ S.C * Real.exp (-(S.rate * t)) * (B + Bp) := by
    filter_upwards [hv, eventually_ge_atTop 0] with t hvt ht
    have := S.C_pos
    calc ‖u‖ ≤ S.C * Real.exp (-(S.rate * t)) * ‖mfderiv I I (g t) x u‖ :=
          S.norm_le_of_mem_unstable h hx ht hu
      _ ≤ S.C * Real.exp (-(S.rate * t)) * (B + Bp) := by
          gcongr
          calc ‖mfderiv I I (g t) x u‖
              = ‖mfderiv I I (g t) x (p + u) - mfderiv I I (g t) x p‖ := by simp
            _ ≤ ‖mfderiv I I (g t) x (p + u)‖ + ‖mfderiv I I (g t) x p‖ := norm_sub_le _ _
            _ ≤ B + Bp := add_le_add hvt (hBp t ht)
  exact norm_le_zero_iff.1 (ge_of_tendsto (S.tendsto_C_mul_exp_mul _) hev)

/-- **Characterisation of `E^s ⊕ ℝX`.** A tangent vector at `x ∈ Λ` lies in `E^s_x ⊕ ℝX(x)`
exactly when its forward derivative orbit `t ↦ |Dg^t v|`, `t ≥ 0`, is bounded. -/
theorem mem_stable_sup_span_iff_exists_bound (h : IsFlowHyperbolicSet I g Λ) {x : M}
    (hx : x ∈ Λ) (v : TangentSpace I x) :
    v ∈ S.stable x ⊔ Submodule.span ℝ {g.generator I x} ↔
      ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → ‖mfderiv I I (g t) x v‖ ≤ B := by
  refine ⟨S.exists_bound_of_mem_stable_sup_span h hx, fun ⟨B, hB⟩ ↦ ?_⟩
  exact S.mem_stable_sup_span_of_eventually_le h hx
    ((eventually_ge_atTop 0).mono fun t ht ↦ hB t ht)

/-- The forward derivative orbit of a stable vector decays: `|Dg^t v| → 0` as `t → ∞`. -/
theorem tendsto_norm_mfderiv_of_mem_stable {x : M} (hx : x ∈ Λ) {v : TangentSpace I x}
    (hv : v ∈ S.stable x) :
    Tendsto (fun t : ℝ ↦ ‖mfderiv I I (g t) x v‖) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun t ht ↦ S.norm_stable_le x hx t ht v hv)
    (S.tendsto_C_mul_exp_mul ‖v‖)

/-- **Characterisation of `E^s`.** A tangent vector at `x ∈ Λ` is stable exactly when
`|Dg^t v| → 0` as `t → ∞`. -/
theorem mem_stable_iff_tendsto_norm_mfderiv (h : IsFlowHyperbolicSet I g Λ) {x : M}
    (hx : x ∈ Λ) (v : TangentSpace I x) :
    v ∈ S.stable x ↔ Tendsto (fun t : ℝ ↦ ‖mfderiv I I (g t) x v‖) atTop (𝓝 0) := by
  refine ⟨S.tendsto_norm_mfderiv_of_mem_stable hx, fun hv ↦ ?_⟩
  obtain ⟨a, b, ha, hab⟩ := h.exists_pos_le_norm_generator_le
  have hsx := S.mem_stable_sup_span_of_eventually_le h hx (B := 1)
    ((hv.eventually (gt_mem_nhds one_pos)).mono fun _ ht ↦ ht.le)
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 hsx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  suffices hc : c = 0 by simpa only [hc, zero_smul, add_zero] using hs
  have hs0 := S.tendsto_norm_mfderiv_of_mem_stable hx hs
  have hlim := hs0.add hv
  rw [add_zero] at hlim
  have hev : ∀ᶠ t in atTop, ‖c‖ * a ≤ ‖mfderiv I I (g t) x s‖ +
      ‖mfderiv I I (g t) x (s + c • g.generator I x)‖ := by
    refine Eventually.of_forall fun t ↦ ?_
    calc ‖c‖ * a ≤ ‖c‖ * ‖g.generator I (g t x)‖ := by
          gcongr
          exact (hab _ (h.isInvariant t hx)).1
      _ = ‖mfderiv I I (g t) x (s + c • g.generator I x) - mfderiv I I (g t) x s‖ := by
          rw [map_add, add_sub_cancel_left, map_smul,
            Flow.mfderiv_time_generator (h.contMDiff.mdifferentiable one_ne_zero) t x,
            norm_smul]
      _ ≤ _ := (norm_sub_le _ _).trans_eq (add_comm _ _)
  have hca : ‖c‖ * a ≤ 0 := ge_of_tendsto hlim hev
  exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_left hca ha) (norm_nonneg c))

/-- **Uniqueness of the stable subspaces.** Two hyperbolic splittings of a flow have the same
stable subspace at a point of both hyperbolic sets. -/
theorem stable_eq_at {Λ' : Set M} (T : FlowHyperbolicSplitting I g Λ')
    (h : IsFlowHyperbolicSet I g Λ) (h' : IsFlowHyperbolicSet I g Λ') {x : M} (hx : x ∈ Λ)
    (hx' : x ∈ Λ') : S.stable x = T.stable x := by
  ext v
  rw [S.mem_stable_iff_tendsto_norm_mfderiv h hx, T.mem_stable_iff_tendsto_norm_mfderiv h' hx']

/-- Two hyperbolic splittings of a flow over the same hyperbolic set have the same stable
subspaces. -/
theorem stable_eq (T : FlowHyperbolicSplitting I g Λ) (h : IsFlowHyperbolicSet I g Λ) :
    S.stable = T.stable := by
  funext x
  by_cases hx : x ∈ Λ
  · exact S.stable_eq_at T h h hx hx
  · rw [S.stable_eq_bot x hx, T.stable_eq_bot x hx]

/-- **Characterisation of `E^u ⊕ ℝX`.** A tangent vector at `x ∈ Λ` lies in `E^u_x ⊕ ℝX(x)`
exactly when its backward derivative orbit `t ↦ |Dg^(−t) v|`, `t ≥ 0`, is bounded. -/
theorem mem_unstable_sup_span_iff_exists_bound (h : IsFlowHyperbolicSet I g Λ) {x : M}
    (hx : x ∈ Λ) (v : TangentSpace I x) :
    v ∈ S.unstable x ⊔ Submodule.span ℝ {g.generator I x} ↔
      ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → ‖mfderiv I I (g (-t)) x v‖ ≤ B := by
  have := S.reverse.mem_stable_sup_span_iff_exists_bound h.reverse hx v
  rwa [reverse_stable, Flow.generator_reverse, ← Set.neg_singleton, Submodule.span_neg,
    show ⇑g.reverse = fun t ↦ g (-t) from funext g.coe_reverse_apply] at this

/-- **Characterisation of `E^u`.** A tangent vector at `x ∈ Λ` is unstable exactly when
`|Dg^(−t) v| → 0` as `t → ∞`. -/
theorem mem_unstable_iff_tendsto_norm_mfderiv (h : IsFlowHyperbolicSet I g Λ) {x : M}
    (hx : x ∈ Λ) (v : TangentSpace I x) :
    v ∈ S.unstable x ↔ Tendsto (fun t : ℝ ↦ ‖mfderiv I I (g (-t)) x v‖) atTop (𝓝 0) := by
  rw [← reverse_stable, S.reverse.mem_stable_iff_tendsto_norm_mfderiv h.reverse hx v,
    show ⇑g.reverse = fun t ↦ g (-t) from funext g.coe_reverse_apply]

/-- **Uniqueness of the unstable subspaces.** Two hyperbolic splittings of a flow have the same
unstable subspace at a point of both hyperbolic sets. -/
theorem unstable_eq_at {Λ' : Set M} (T : FlowHyperbolicSplitting I g Λ')
    (h : IsFlowHyperbolicSet I g Λ) (h' : IsFlowHyperbolicSet I g Λ') {x : M} (hx : x ∈ Λ)
    (hx' : x ∈ Λ') : S.unstable x = T.unstable x := by
  simpa only [reverse_stable] using S.reverse.stable_eq_at T.reverse h.reverse h'.reverse hx hx'

/-- Two hyperbolic splittings of a flow over the same hyperbolic set have the same unstable
subspaces. -/
theorem unstable_eq (T : FlowHyperbolicSplitting I g Λ) (h : IsFlowHyperbolicSet I g Λ) :
    S.unstable = T.unstable := by
  funext x
  simpa only [reverse_stable] using congrFun (S.reverse.stable_eq T.reverse h.reverse) x

/-- Two hyperbolic splittings of a flow over the same hyperbolic set with the same constants are
equal: the subspaces themselves are determined by the flow. -/
theorem eq_of_C_rate_eq (T : FlowHyperbolicSplitting I g Λ) (h : IsFlowHyperbolicSet I g Λ)
    (hC : S.C = T.C) (hrate : S.rate = T.rate) : S = T :=
  ext hC hrate (fun _ hx ↦ S.stable_eq_at T h h hx hx) fun _ hx ↦ S.unstable_eq_at T h h hx hx

end TauCeti.FlowHyperbolicSplitting
