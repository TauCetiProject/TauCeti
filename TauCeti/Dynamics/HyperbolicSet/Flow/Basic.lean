/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Dynamics.Flow.Generator
public import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Hyperbolic sets of flows and Anosov flows

Let `g` be a real flow on a manifold `M` whose tangent spaces carry the norms of a continuous
Riemannian metric, registered through `Bundle.RiemannianBundle` and
`Bundle.IsContinuousRiemannianBundle`, and let `X = Flow.generator I g` be its
generator, the velocity of `t ↦ g^t x` at `t = 0`. A *hyperbolic splitting* of `g` over a set `Λ`
(`TauCeti.FlowHyperbolicSplitting`) consists of constants `C > 0`, `κ > 0` and, at every `x ∈ Λ`,
subspaces `E^s_x`, `E^u_x` of `T_xM` with `T_xM = E^s_x ⊕ ℝX(x) ⊕ E^u_x`, carried by every
`Dg^t_x` onto `E^s_(g^t x)` and `E^u_(g^t x)`, such that `|Dg^t v| ≤ Ce^(−κt)|v|` on `E^s_x` and
`|Dg^(−t) v| ≤ Ce^(−κt)|v|` on `E^u_x` for all `t ≥ 0`; off `Λ` the subspaces are zero. The
splitting is not required to be continuous in `x`.

For a flow `g` that is jointly `C¹` in time and space, a compact invariant set `Λ` on which the
generator has no zero is a *hyperbolic set* (`TauCeti.IsFlowHyperbolicSet`) when `g` has a
hyperbolic splitting over it. A flow is *Anosov* (`TauCeti.IsAnosovFlow`) when the whole
manifold is a hyperbolic set.

The direct sum `T_xM = E^s_x ⊕ ℝX(x) ⊕ E^u_x` is stated as `E^s_x ∩ ℝX(x) = 0` together with
`E^s_x ⊕ ℝX(x)` and `E^u_x` being complementary.

## Main definitions

* `TauCeti.FlowHyperbolicSplitting I g Λ`: a hyperbolic splitting of `g` over `Λ`, with its
  constants.
* `TauCeti.IsFlowHyperbolicSet I g Λ`: `Λ` is a compact invariant hyperbolic set of a `C¹` flow `g`.
  The generator is nonvanishing on `Λ`.
* `TauCeti.IsAnosovFlow I g`: `g` is `C¹`, `M` is compact, and `M` is a hyperbolic set of `g`.

## Main results

* `TauCeti.FlowHyperbolicSplitting.ext`: a hyperbolic splitting is determined by its constants and
  its subspaces at the points of `Λ`.
* `TauCeti.FlowHyperbolicSplitting.isCompl_unstable_sup_span`,
  `TauCeti.FlowHyperbolicSplitting.isCompl_span_generator` and
  `TauCeti.FlowHyperbolicSplitting.disjoint_stable_unstable`: the other groupings of the summands
  of `T_xM = E^s_x ⊕ ℝX(x) ⊕ E^u_x`.
* `TauCeti.IsFlowHyperbolicSet.subset`: a closed invariant subset of a hyperbolic set is
  hyperbolic.
* `TauCeti.isFlowHyperbolicSet_empty`: the empty set is a hyperbolic set of every jointly `C¹` flow.
* `TauCeti.IsFlowHyperbolicSet.exists_pos_le_norm_generator_le`: for a `C¹` flow, the length
  `|X|` of the generator is bounded below by a positive constant and bounded above on a hyperbolic
  set.
* `TauCeti.FlowHyperbolicSplitting.span_generator_eq_top_of_le_norm_mfderiv`: for a hyperbolic
  splitting over `Λ`, at a point `x ∈ Λ` where every `Dg^t_x` is norm-nondecreasing, the generator
  spans `T_xM`.
* `TauCeti.IsFlowHyperbolicSet.notMem_of_le_norm_mfderiv`: on a manifold with model
  dimension different from one, a hyperbolic set contains no point at which every `Dg^t_x`
  is norm-nondecreasing.
* `TauCeti.not_isAnosovFlow_of_le_norm_mfderiv`: on a manifold with model dimension
  different from one, a flow whose derivative is norm-nondecreasing at some point is not Anosov.
  This includes the flow of a constant vector field on a flat torus of dimension at least two.

The invariance `Dg^t X(x) = X(g^t x)` of the generator is `Flow.mfderiv_time_generator`.

## References

* R. Bowen, D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975), 181–202,
  §1.
* T. Fisher, B. Hasselblatt, *Hyperbolic Flows*, Zurich Lectures in Advanced Mathematics, EMS
  (2019), Ch. 5 (hyperbolic sets of flows) and Ch. 8 (Anosov flows).
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A hyperbolic splitting of a real flow `g` over a set `Λ`: constants `C > 0`, `κ > 0` and, at
every `x ∈ Λ`, subspaces `E^s_x`, `E^u_x` of `T_xM` with `T_xM = E^s_x ⊕ ℝX(x) ⊕ E^u_x` for the
generator `X`, carried by every `Dg^t_x` onto `E^s_(g^t x)` and `E^u_(g^t x)`, such that
`|Dg^t v| ≤ Ce^(−κt)|v|` for `v ∈ E^s_x` and `|Dg^(−t) v| ≤ Ce^(−κt)|v|` for `v ∈ E^u_x`, for all
`t ≥ 0`. Off `Λ` both subspaces are zero. The norms are those of the continuous Riemannian metric
on the tangent bundle. -/
structure FlowHyperbolicSplitting [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (g : Flow ℝ M) (Λ : Set M) where
  /-- The multiplicative constant `C` of the hyperbolicity estimates. -/
  C : ℝ
  /-- The exponential rate `κ` of the hyperbolicity estimates. -/
  rate : ℝ
  /-- The stable subspace `E^s_x` of `T_xM`. -/
  stable : ∀ x : M, Submodule ℝ (TangentSpace I x)
  /-- The unstable subspace `E^u_x` of `T_xM`. -/
  unstable : ∀ x : M, Submodule ℝ (TangentSpace I x)
  C_pos : 0 < C
  rate_pos : 0 < rate
  stable_eq_bot : ∀ x ∉ Λ, stable x = ⊥
  unstable_eq_bot : ∀ x ∉ Λ, unstable x = ⊥
  disjoint_span_generator : ∀ x ∈ Λ,
    Disjoint (stable x) (Submodule.span ℝ {g.generator I x})
  isCompl : ∀ x ∈ Λ,
    IsCompl (stable x ⊔ Submodule.span ℝ {g.generator I x}) (unstable x)
  map_stable : ∀ x ∈ Λ, ∀ t : ℝ,
    (stable x).map (mfderiv I I (g t) x).toLinearMap = stable (g t x)
  map_unstable : ∀ x ∈ Λ, ∀ t : ℝ,
    (unstable x).map (mfderiv I I (g t) x).toLinearMap = unstable (g t x)
  norm_stable_le : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ stable x,
    ‖mfderiv I I (g t) x v‖ ≤ C * Real.exp (-(rate * t)) * ‖v‖
  norm_unstable_le : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ unstable x,
    ‖mfderiv I I (g (-t)) x v‖ ≤ C * Real.exp (-(rate * t)) * ‖v‖

/-- A compact invariant set `Λ` is a hyperbolic set of a real flow `g`, for the norms of the
continuous Riemannian metric on the tangent bundle, when `g` is jointly `C¹`, its generator has
no zero on `Λ`, and `g` has a hyperbolic splitting over `Λ` [Bowen–Ruelle 1975, §1],
[Fisher–Hasselblatt 2019, Ch. 5]. -/
def IsFlowHyperbolicSet [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (g : Flow ℝ M) (Λ : Set M) :
    Prop :=
  ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry g.toFun) ∧
    IsCompact Λ ∧ IsInvariant g Λ ∧ (∀ x ∈ Λ, g.generator I x ≠ 0) ∧
    Nonempty (FlowHyperbolicSplitting I g Λ)

/-- A real flow `g` is Anosov when `(t, x) ↦ g^t x` is `C¹` on `ℝ × M`, `M` is compact, and `M`
is itself a hyperbolic set of `g` [Fisher–Hasselblatt 2019, Ch. 8]. -/
def IsAnosovFlow [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (g : Flow ℝ M) : Prop :=
  CompactSpace M ∧ IsFlowHyperbolicSet I g univ

variable {I} [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

namespace FlowHyperbolicSplitting

variable {g : Flow ℝ M} {Λ Λ' : Set M}

/-- A hyperbolic splitting is determined by its constants and its subspaces at the points
of `Λ`. -/
@[ext]
theorem ext {S T : FlowHyperbolicSplitting I g Λ} (hC : S.C = T.C) (hrate : S.rate = T.rate)
    (hs : ∀ x ∈ Λ, S.stable x = T.stable x) (hu : ∀ x ∈ Λ, S.unstable x = T.unstable x) :
    S = T := by
  have hs' : S.stable = T.stable := funext fun x ↦ by
    by_cases hx : x ∈ Λ
    · exact hs x hx
    · rw [S.stable_eq_bot x hx, T.stable_eq_bot x hx]
  have hu' : S.unstable = T.unstable := funext fun x ↦ by
    by_cases hx : x ∈ Λ
    · exact hu x hx
    · rw [S.unstable_eq_bot x hx, T.unstable_eq_bot x hx]
  cases S; cases T
  simp_all

open Classical in
/-- The restriction of a hyperbolic splitting over `Λ` to an invariant subset `Λ'`, with the same
constants and the same subspaces at the points of `Λ'`. -/
@[expose, simps]
def restrict (S : FlowHyperbolicSplitting I g Λ) (h : Λ' ⊆ Λ) (hinv : IsInvariant g Λ') :
    FlowHyperbolicSplitting I g Λ' where
  C := S.C
  rate := S.rate
  stable x := if x ∈ Λ' then S.stable x else ⊥
  unstable x := if x ∈ Λ' then S.unstable x else ⊥
  C_pos := S.C_pos
  rate_pos := S.rate_pos
  stable_eq_bot x hx := by simp only [hx, ↓reduceIte]
  unstable_eq_bot x hx := by simp only [hx, ↓reduceIte]
  disjoint_span_generator x hx := by
    simpa only [hx, ↓reduceIte] using S.disjoint_span_generator x (h hx)
  isCompl x hx := by simpa only [hx, ↓reduceIte] using S.isCompl x (h hx)
  map_stable x hx t := by
    simpa only [hx, hinv t hx, ↓reduceIte] using S.map_stable x (h hx) t
  map_unstable x hx t := by
    simpa only [hx, hinv t hx, ↓reduceIte] using S.map_unstable x (h hx) t
  norm_stable_le x hx := by simpa only [hx, ↓reduceIte] using S.norm_stable_le x (h hx)
  norm_unstable_le x hx := by simpa only [hx, ↓reduceIte] using S.norm_unstable_le x (h hx)

variable (I g) in
/-- The trivial hyperbolic splitting over the empty set, with zero subspaces and `C = κ = 1`. -/
@[expose, simps] def empty : FlowHyperbolicSplitting I g ∅ where
  C := 1
  rate := 1
  stable _ := ⊥
  unstable _ := ⊥
  C_pos := one_pos
  rate_pos := one_pos
  stable_eq_bot _ _ := rfl
  unstable_eq_bot _ _ := rfl
  disjoint_span_generator _ hx := hx.elim
  isCompl _ hx := hx.elim
  map_stable _ hx := hx.elim
  map_unstable _ hx := hx.elim
  norm_stable_le _ hx := hx.elim
  norm_unstable_le _ hx := hx.elim

/-- The derivative `Dg^t` maps the stable subspace at `x` into the stable subspace at `g^t x`. Off
`Λ` the stable subspace at `x` is zero. -/
theorem mfderiv_mem_stable (S : FlowHyperbolicSplitting I g Λ) {x : M} (t : ℝ)
    {v : TangentSpace I x} (hv : v ∈ S.stable x) : mfderiv I I (g t) x v ∈ S.stable (g t x) := by
  by_cases hx : x ∈ Λ
  · exact S.map_stable x hx t ▸ Submodule.mem_map_of_mem hv
  · rw [S.stable_eq_bot x hx, Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact zero_mem _

/-- The derivative `Dg^t` maps the unstable subspace at `x` into the unstable subspace at `g^t x`.
Off `Λ` the unstable subspace at `x` is zero. -/
theorem mfderiv_mem_unstable (S : FlowHyperbolicSplitting I g Λ) {x : M} (t : ℝ)
    {v : TangentSpace I x} (hv : v ∈ S.unstable x) :
    mfderiv I I (g t) x v ∈ S.unstable (g t x) := by
  by_cases hx : x ∈ Λ
  · exact S.map_unstable x hx t ▸ Submodule.mem_map_of_mem hv
  · rw [S.unstable_eq_bot x hx, Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact zero_mem _

/-- The weak unstable and stable subspaces are complementary: `T_xM = (E^u_x ⊕ ℝX(x)) ⊕ E^s_x`. -/
theorem isCompl_unstable_sup_span (S : FlowHyperbolicSplitting I g Λ) {x : M} (hx : x ∈ Λ) :
    IsCompl (S.unstable x ⊔ Submodule.span ℝ {g.generator I x}) (S.stable x) := by
  rw [sup_comm]
  exact (Disjoint.isCompl_sup_right_of_isCompl_sup_left (S.disjoint_span_generator x hx)
    (S.isCompl x hx)).symm

/-- The flow direction is complementary to `E^s_x ⊕ E^u_x`. -/
theorem isCompl_span_generator (S : FlowHyperbolicSplitting I g Λ) {x : M} (hx : x ∈ Λ) :
    IsCompl (Submodule.span ℝ {g.generator I x}) (S.stable x ⊔ S.unstable x) :=
  Disjoint.isCompl_sup_right_of_isCompl_sup_left (S.disjoint_span_generator x hx).symm
    (sup_comm (S.stable x) _ ▸ S.isCompl x hx)

/-- The stable and unstable subspaces of a flow meet only in zero. -/
theorem disjoint_stable_unstable (S : FlowHyperbolicSplitting I g Λ) {x : M} (hx : x ∈ Λ) :
    Disjoint (S.stable x) (S.unstable x) :=
  (S.isCompl x hx).disjoint.mono_left le_sup_left

/-- The hyperbolicity bound `Ce^(−κt)K` tends to zero as `t → ∞`. -/
theorem tendsto_C_mul_exp_mul (S : FlowHyperbolicSplitting I g Λ) (K : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ S.C * Real.exp (-(S.rate * t)) * K) Filter.atTop (nhds 0) := by
  have h := ((Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
    (Filter.tendsto_id.const_mul_atTop S.rate_pos))).const_mul S.C).mul_const K
  simpa only [mul_zero, zero_mul, Function.comp_apply, id_eq] using h

/-- For `t ≥ 0`, the hyperbolicity factor `Ce^(−κt)` is at most `C`. -/
theorem C_mul_exp_le (S : FlowHyperbolicSplitting I g Λ) {t : ℝ} (ht : 0 ≤ t) :
    S.C * Real.exp (-(S.rate * t)) ≤ S.C :=
  mul_le_of_le_one_right S.C_pos.le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg S.rate_pos.le ht)))

/-- A vector `v` with `|v| ≤ Ce^(−κt)|v|` for every `t ≥ 0`, for the constants of a hyperbolic
splitting, is zero. -/
private theorem eq_zero_of_norm_le (S : FlowHyperbolicSplitting I g Λ) {V : Type*}
    [NormedAddCommGroup V] {v : V}
    (h : ∀ t : ℝ, 0 ≤ t → ‖v‖ ≤ S.C * Real.exp (-(S.rate * t)) * ‖v‖) : v = 0 := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦ S.C * Real.exp (-(S.rate * t))) Filter.atTop
      (nhds 0) := by
    simpa only [mul_one] using S.tendsto_C_mul_exp_mul 1
  obtain ⟨t, hlt, ht⟩ :=
    ((hlim.eventually_lt_const one_pos).and (Filter.eventually_ge_atTop 0)).exists
  by_contra hv
  have := h t ht
  nlinarith [norm_pos_iff.2 hv]

/-- For a hyperbolic splitting over `Λ`, at a point `x ∈ Λ` where every `Dg^t_x` is
norm-nondecreasing, the generator spans `T_xM`. -/
theorem span_generator_eq_top_of_le_norm_mfderiv (S : FlowHyperbolicSplitting I g Λ) {x : M}
    (hx : x ∈ Λ) (h : ∀ (t : ℝ) (v : TangentSpace I x), ‖v‖ ≤ ‖mfderiv I I (g t) x v‖) :
    Submodule.span ℝ {g.generator I x} = ⊤ := by
  have hs : S.stable x = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv ↦
    S.eq_zero_of_norm_le fun t ht ↦ le_trans (h t v) (S.norm_stable_le x hx t ht v hv)
  have hu : S.unstable x = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv ↦
    S.eq_zero_of_norm_le fun t ht ↦ le_trans (h (-t) v) (S.norm_unstable_le x hx t ht v hv)
  have := S.isCompl x hx
  rw [hs, hu, bot_sup_eq] at this
  exact eq_top_of_isCompl_bot this

end FlowHyperbolicSplitting

variable {g : Flow ℝ M} {Λ Λ' : Set M}

/-- `Λ` is a hyperbolic set of a jointly `C¹` flow `g` exactly when it is compact and invariant,
the generator has no zero on `Λ`, and `g` has a hyperbolic splitting over `Λ`. -/
theorem isFlowHyperbolicSet_iff :
    IsFlowHyperbolicSet I g Λ ↔ ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry g.toFun) ∧
      IsCompact Λ ∧ IsInvariant g Λ ∧
      (∀ x ∈ Λ, g.generator I x ≠ 0) ∧ Nonempty (FlowHyperbolicSplitting I g Λ) :=
  Iff.rfl

/-- A hyperbolic splitting over a compact invariant set on which the generator has no zero makes
it a hyperbolic set of a jointly `C¹` flow. -/
theorem FlowHyperbolicSplitting.isFlowHyperbolicSet (S : FlowHyperbolicSplitting I g Λ)
    (hg : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry g.toFun)) (hc : IsCompact Λ)
    (hinv : IsInvariant g Λ) (hX : ∀ x ∈ Λ, g.generator I x ≠ 0) :
    IsFlowHyperbolicSet I g Λ :=
  ⟨hg, hc, hinv, hX, ⟨S⟩⟩

theorem IsFlowHyperbolicSet.contMDiff (h : IsFlowHyperbolicSet I g Λ) :
    ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry g.toFun) :=
  h.1

theorem IsFlowHyperbolicSet.isCompact (h : IsFlowHyperbolicSet I g Λ) : IsCompact Λ :=
  h.2.1

theorem IsFlowHyperbolicSet.isInvariant (h : IsFlowHyperbolicSet I g Λ) : IsInvariant g Λ :=
  h.2.2.1

/-- The generator of a flow has no zero on a hyperbolic set. -/
theorem IsFlowHyperbolicSet.generator_ne_zero (h : IsFlowHyperbolicSet I g Λ) {x : M}
    (hx : x ∈ Λ) : g.generator I x ≠ 0 :=
  h.2.2.2.1 x hx

theorem IsFlowHyperbolicSet.nonempty_flowHyperbolicSplitting (h : IsFlowHyperbolicSet I g Λ) :
    Nonempty (FlowHyperbolicSplitting I g Λ) :=
  h.2.2.2.2

/-- A closed invariant subset of a hyperbolic set of a flow is hyperbolic. -/
theorem IsFlowHyperbolicSet.subset (h : IsFlowHyperbolicSet I g Λ) (hcl : IsClosed Λ')
    (hsub : Λ' ⊆ Λ) (hinv : IsInvariant g Λ') : IsFlowHyperbolicSet I g Λ' :=
  ⟨h.contMDiff, h.isCompact.of_isClosed_subset hcl hsub, hinv,
    fun _ hx ↦ h.generator_ne_zero (hsub hx),
    ⟨h.nonempty_flowHyperbolicSplitting.some.restrict hsub hinv⟩⟩

variable (I g) in
/-- The empty set is a hyperbolic set of every jointly `C¹` real flow. -/
theorem isFlowHyperbolicSet_empty (hg : ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry g.toFun)) :
    IsFlowHyperbolicSet I g ∅ :=
  ⟨hg, isCompact_empty, fun _ ↦ mapsTo_empty _ _, fun _ hx ↦ hx.elim,
    ⟨FlowHyperbolicSplitting.empty I g⟩⟩

/-- On a hyperbolic set of a `C¹` flow, the length of the generator is bounded below by a positive
constant and bounded above. -/
theorem IsFlowHyperbolicSet.exists_pos_le_norm_generator_le
    (h : IsFlowHyperbolicSet I g Λ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x ∈ Λ, a ≤ ‖g.generator I x‖ ∧ ‖g.generator I x‖ ≤ b := by
  have hcont : Continuous fun x ↦ ‖g.generator I x‖ :=
    (Flow.continuous_generator h.contMDiff).norm_bundle
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 0, one_pos, fun _ hx ↦ hx.elim⟩
  obtain ⟨x₀, hx₀, hmin⟩ := h.isCompact.exists_isMinOn hne hcont.continuousOn
  obtain ⟨x₁, -, hmax⟩ := h.isCompact.exists_isMaxOn hne hcont.continuousOn
  exact ⟨‖g.generator I x₀‖, ‖g.generator I x₁‖, norm_pos_iff.2 (h.generator_ne_zero hx₀),
    fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩

/-- A flow is Anosov exactly when `M` is compact and is a hyperbolic set of the flow. -/
theorem isAnosovFlow_iff :
    IsAnosovFlow I g ↔ CompactSpace M ∧ IsFlowHyperbolicSet I g univ :=
  Iff.rfl

theorem IsAnosovFlow.contMDiff (h : IsAnosovFlow I g) :
    ContMDiff (𝓘(ℝ).prod I) I 1 (uncurry g.toFun) :=
  h.2.contMDiff

theorem IsAnosovFlow.compactSpace (h : IsAnosovFlow I g) : CompactSpace M :=
  h.1

theorem IsAnosovFlow.isFlowHyperbolicSet (h : IsAnosovFlow I g) : IsFlowHyperbolicSet I g univ :=
  h.2

/-- The length of the generator of an Anosov flow is bounded below by a positive constant and
bounded above. -/
theorem IsAnosovFlow.exists_pos_le_norm_generator_le (h : IsAnosovFlow I g) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x, a ≤ ‖g.generator I x‖ ∧ ‖g.generator I x‖ ≤ b := by
  obtain ⟨a, b, ha, hab⟩ := h.isFlowHyperbolicSet.exists_pos_le_norm_generator_le
  exact ⟨a, b, ha, fun x ↦ hab x (mem_univ x)⟩

/-- When the model space does not have dimension one, a hyperbolic set of a flow contains no
point `x` at which `Dg^t_x` is norm-nondecreasing for every `t`. -/
theorem IsFlowHyperbolicSet.notMem_of_le_norm_mfderiv (h : IsFlowHyperbolicSet I g Λ)
    (hE : Module.finrank ℝ E ≠ 1) {x : M}
    (hx : ∀ (t : ℝ) (v : TangentSpace I x), ‖v‖ ≤ ‖mfderiv I I (g t) x v‖) : x ∉ Λ := by
  intro hxΛ
  obtain ⟨S⟩ := h.nonempty_flowHyperbolicSplitting
  have htop := S.span_generator_eq_top_of_le_norm_mfderiv hxΛ hx
  have h1 := finrank_span_singleton (K := ℝ) (h.generator_ne_zero hxΛ)
  rw [htop, finrank_top] at h1
  exact hE h1

/-- On a manifold with model dimension different from one, a flow whose derivative `Dg^t_x`
is norm-nondecreasing for every `t` at some point `x` is not Anosov. -/
theorem not_isAnosovFlow_of_le_norm_mfderiv (hE : Module.finrank ℝ E ≠ 1) {x : M}
    (hx : ∀ (t : ℝ) (v : TangentSpace I x), ‖v‖ ≤ ‖mfderiv I I (g t) x v‖) :
    ¬IsAnosovFlow I g := fun h ↦
  h.isFlowHyperbolicSet.notMem_of_le_norm_mfderiv hE hx (mem_univ x)

end TauCeti
