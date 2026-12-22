/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Basic
public import TauCeti.Dynamics.HyperbolicSet.Flow.Basic
public import TauCeti.Geometry.Manifold.Diffeomorph.Regularity
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus
import TauCeti.Analysis.SpecialFunctions.Pow.Geometric
import TauCeti.Dynamics.HyperbolicSet.Flow.Uniqueness
import TauCeti.Geometry.Manifold.Instances.MappingTorus.FiberNorm
import TauCeti.Geometry.Manifold.VectorField.MappingTorus.Linearization

/-!
# The suspension of an Anosov diffeomorphism is an Anosov flow

Let `φ` be a smooth diffeomorphism of a compact manifold `M` that is Anosov for a continuous
Riemannian metric. Its suspension flow `[t, x] ↦ [t + s, x]` on the smooth mapping torus
`Y_φ = (ℝ × M) / ((t + 1, x) ∼ (t, φ x))` is an Anosov flow for every continuous Riemannian metric
on `Y_φ` (`TauCeti.SmoothMappingTorus.isAnosovFlow_flow_of_isAnosov`). Its stable and unstable
subspaces at `[t, x]` are the images of those of `φ` at `x` under the differential of the fibre
inclusion `x ↦ [t, x]` (`TauCeti.FlowHyperbolicSplitting.stable_flow_mk`,
`TauCeti.FlowHyperbolicSplitting.unstable_flow_mk`).

## Proof

Write `ι_t` for the fibre inclusion `x ↦ [t, x]`. The linearized flow is
`DΦ_s (Dι_t v) = Dι_(t + s) v`, and `Dι_(r + n) v = Dι_r (Dφⁿ v)` for an integer `n`. The norms
`|Dι_r v|` and `|v|` are uniformly comparable for `r ∈ [0, 1]`, by compactness of the unit sphere
bundle of `M`. So with `t ∈ [0, 1]` and `n` the integer part of `t + s`, the decay `Cλⁿ` of `Dφⁿ` on
the stable subspaces gives the decay `e^(-κs)` of `DΦ_s` with `κ = -log λ`, up to a constant; the
unstable subspaces are treated in the same way in backward time.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  Chapter 17.
-/

public section

noncomputable section

open Bundle Filter Function Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### The suspension flow of an Anosov diffeomorphism -/

section Anosov

open SmoothMappingTorus

/-- A natural power of a smooth `φ` is an iterate of `φ` seen as a `C¹` diffeomorphism. -/
private theorem coe_zpow_natCast (φ : M ≃ₘ⟮I, I⟯ M) (n : ℕ) :
    ⇑(φ ^ (n : ℤ)) = (⇑(φ.ofLE (m := 1) (by simp)))^[n] := by
  rw [zpow_natCast, Diffeomorph.coe_pow, Diffeomorph.coe_ofLE]

/-- A negative power of a smooth `φ` is an iterate of the inverse of `φ` seen as a `C¹`
diffeomorphism. -/
private theorem coe_zpow_neg_natCast (φ : M ≃ₘ⟮I, I⟯ M) (n : ℕ) :
    ⇑(φ ^ (-(n : ℤ))) = (⇑(φ.ofLE (m := 1) (by simp)).symm)^[n] := by
  rw [Diffeomorph.coe_zpow_neg_natCast, Diffeomorph.ofLE_symm, Diffeomorph.coe_ofLE]

variable [CompactSpace M] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (TangentSpace I : M → Type _)] {φ : M ≃ₘ⟮I, I⟯ M}
  [RiemannianBundle (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)]
  [IsContinuousRiemannianBundle (ℝ × E)
    (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)]

/-- A nonnegative real number is a point of `[0, 1]` plus a natural number. -/
private theorem exists_add_natCast_eq {a : ℝ} (ha : 0 ≤ a) :
    ∃ (n : ℕ) (r : ℝ), r ∈ Icc (0 : ℝ) 1 ∧ a = r + n :=
  ⟨⌊a⌋₊, a - ⌊a⌋₊, ⟨sub_nonneg.2 (Nat.floor_le ha), by linarith [Nat.lt_floor_add_one a]⟩,
    by ring⟩

/-- A real number at most `1` is a point of `[0, 1]` minus a natural number. -/
private theorem exists_sub_natCast_eq {a : ℝ} (ha : a ≤ 1) :
    ∃ (n : ℕ) (r : ℝ), r ∈ Icc (0 : ℝ) 1 ∧ a = r - n := by
  refine ⟨⌈-a⌉₊, a + ⌈-a⌉₊, ⟨by linarith [Nat.le_ceil (-a)], ?_⟩, by ring⟩
  rcases le_total (-a) 0 with h | h
  · rwa [Nat.ceil_eq_zero.2 h, Nat.cast_zero, add_zero]
  · linarith [Nat.ceil_lt_add_one h]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [IsContinuousRiemannianBundle (ℝ × E)
    (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)] in
/-- The estimate for a fibre vector `w` obtained from `v` by `n` steps of the return map, between
heights `t` and `r` in `[0, 1]`. -/
private theorem norm_mfderiv_mk_le {K C a : ℝ} (hK : 0 < K) (hC : 0 < C) (ha0 : 0 < a)
    (ha1 : a < 1)
    (hKv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : M) (v : TangentSpace I x),
      ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖ ≤ K * ‖v‖ ∧
        ‖v‖ ≤ K * ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖)
    {t r s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) {n : ℕ} (hs : s ≤ n + 1)
    {x z : M} {v : TangentSpace I x} {w : TangentSpace I z} (hw : ‖w‖ ≤ C * a ^ n * ‖v‖) :
    ‖mfderiv I (𝓘(ℝ).prod I) (mk φ r) z w‖ ≤ K * C * K * a⁻¹ *
      Real.exp (-(-Real.log a * s)) * ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖ :=
  calc _ ≤ K * ‖w‖ := (hKv r hr z w).1
    _ ≤ K * (C * (a⁻¹ * Real.exp (-(-Real.log a * s))) *
        (K * ‖mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v‖)) := by
      gcongr
      refine hw.trans ?_
      gcongr
      exacts [(Real.pow_le_inv_mul_exp_log_mul ha0 ha1.le hs).trans_eq (by rw [neg_mul, neg_neg]),
        (hKv t ht x v).2]
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle (ℝ × E)
    (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)] in
/-- If `t + s = r + k` for an integer `k`, the linearized flow at time `s` carries `Dι_t v` to
`Dι_r (Dφᵏ v)`. The two vectors lie in the fibres over equal points written differently, so this is
stated for their norms. -/
private theorem norm_mfderiv_flow_mfderiv_mk {t s r : ℝ} {k : ℤ} (h : t + s = r + k) (x : M)
    (v : TangentSpace I x) :
    ‖mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (flow φ s) (mk φ t x)
        (mfderiv I (𝓘(ℝ).prod I) (mk φ t) x v)‖ =
      ‖mfderiv I (𝓘(ℝ).prod I) (mk φ r) ((φ ^ k) x) (mfderiv I I (φ ^ k) x v)‖ := by
  have hcongr {y y' : SmoothMappingTorus φ} (hy : y = y')
      (w : TangentSpace (𝓘(ℝ).prod I) y) (w' : TangentSpace (𝓘(ℝ).prod I) y')
      (hw : (show ℝ × E from w) = w') : ‖w‖ = ‖w'‖ := by
    subst hy
    exact congrArg norm hw
  refine (hcongr (flow_mk φ s t x) _ _ (mfderiv_flow_mfderiv_mk φ s t x v)).trans ?_
  rw [h]
  exact hcongr (mk_add_intCast φ r k x) _ _ (mfderiv_mk_add_intCast φ (by simp) r k x v)

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- A bound on the derivative of a map holds for an equal map. -/
private theorem norm_mfderiv_le_of_eq {g g' : M → M} (h : g = g') {x : M} {v : TangentSpace I x}
    {c : ℝ} (hc : ‖mfderiv I I g' x v‖ ≤ c) : ‖mfderiv I I g x v‖ ≤ c := by
  subst h
  exact hc

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (TangentSpace I : M → Type _)] in
/-- Invariance of a family of subspaces under a map holds for an equal map. -/
private theorem map_mfderiv_of_eq {g g' : M → M} (h : g = g')
    {V : ∀ x : (univ : Set M), Submodule ℝ (TangentSpace I (x : M))}
    (hV : ∀ x : (univ : Set M), (V x).map (mfderiv I I g' x).toLinearMap = V ⟨g' x, mem_univ _⟩)
    (x : M) : (V ⟨x, mem_univ x⟩).map (mfderiv I I g x).toLinearMap = V ⟨g x, mem_univ _⟩ := by
  subst h
  exact hV ⟨x, mem_univ x⟩

/-- **The splitting of a suspension flow.** A hyperbolic splitting of a smooth diffeomorphism `φ` of
a compact manifold induces a hyperbolic splitting of the suspension flow, for any continuous metric
on the mapping torus: its rate is `κ = -log λ`, and its subspaces at `[t, x]` are the images of
those of `φ` at `x` under the differential of `x ↦ [t, x]`. -/
theorem HyperbolicSplitting.exists_flowHyperbolicSplitting_flow
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (S : HyperbolicSplitting I (φ.ofLE (m := 1) (by simp)) univ) :
    ∃ T : FlowHyperbolicSplitting (𝓘(ℝ).prod I) (flow φ) univ, T.rate = -Real.log S.rate ∧
      (∀ t x, T.stable (SmoothMappingTorus.mk φ t x) =
        (S.stable ⟨x, mem_univ x⟩).map
          (mfderiv I (𝓘(ℝ).prod I) (SmoothMappingTorus.mk φ t) x).toLinearMap) ∧
      ∀ t x, T.unstable (SmoothMappingTorus.mk φ t x) =
        (S.unstable ⟨x, mem_univ x⟩).map
          (mfderiv I (𝓘(ℝ).prod I) (SmoothMappingTorus.mk φ t) x).toLinearMap := by
  obtain ⟨K, hK, hKv⟩ := exists_norm_mfderiv_mk_le φ
  have hφ : ⇑φ = ⇑(φ.ofLE (m := 1) (by simp)) := (φ.coe_ofLE _).symm
  have hP := map_mfderiv_of_eq hφ S.map_stable
  have hQ := map_mfderiv_of_eq hφ S.map_unstable
  have hsplit (y : SmoothMappingTorus φ) :=
    isCompl_fiberSubspace φ (P := fun x ↦ S.stable ⟨x, mem_univ x⟩)
      (Q := fun x ↦ S.unstable ⟨x, mem_univ x⟩) hP hQ (fun x ↦ S.isCompl ⟨x, mem_univ x⟩) y
  refine ⟨{
    C := K * S.C * K * S.rate⁻¹
    rate := -Real.log S.rate
    stable := fiberSubspace φ fun x ↦ S.stable ⟨x, mem_univ x⟩
    unstable := fiberSubspace φ fun x ↦ S.unstable ⟨x, mem_univ x⟩
    C_pos := by have := S.C_pos; have := S.rate_pos; positivity
    rate_pos := neg_pos.2 (Real.log_neg S.rate_pos S.rate_lt_one)
    stable_eq_bot := fun x hx ↦ (hx (mem_univ x)).elim
    unstable_eq_bot := fun x hx ↦ (hx (mem_univ x)).elim
    disjoint_span_generator := fun y _ ↦ by rw [generator_flow]; exact (hsplit y).1
    isCompl := fun y _ ↦ by rw [generator_flow]; exact (hsplit y).2
    map_stable := fun y _ s ↦
      map_mfderiv_flow_fiberSubspace φ (P := fun x ↦ S.stable ⟨x, mem_univ x⟩) hP y s
    map_unstable := fun y _ s ↦
      map_mfderiv_flow_fiberSubspace φ (P := fun x ↦ S.unstable ⟨x, mem_univ x⟩) hQ y s
    norm_stable_le := fun y _ s hs v hv ↦ ?_
    norm_unstable_le := fun y _ s hs v hv ↦ ?_ }, rfl,
    fun t x ↦ fiberSubspace_mk φ (P := fun x ↦ S.stable ⟨x, mem_univ x⟩) hP t x,
    fun t x ↦ fiberSubspace_mk φ (P := fun x ↦ S.unstable ⟨x, mem_univ x⟩) hQ t x⟩
  -- Represent `y` as `[t, x]` with `t ∈ [0, 1]`.
  · obtain ⟨t, ht, x, rfl⟩ := exists_mem_Icc_mk_eq φ y
    rw [fiberSubspace_mk φ (P := fun x ↦ S.stable ⟨x, mem_univ x⟩) hP] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    -- In time `s` the flow passes the fibre at height one `n` times.
    obtain ⟨n, r, hr, hrn⟩ := exists_add_natCast_eq (add_nonneg ht.1 hs)
    refine (norm_mfderiv_flow_mfderiv_mk (k := n) (by rw [hrn, Int.cast_natCast]) x v).trans_le
      (norm_mfderiv_mk_le hK S.C_pos S.rate_pos S.rate_lt_one hKv ht hr (n := n)
        (by linarith [ht.1, hr.2]) ?_)
    exact norm_mfderiv_le_of_eq (coe_zpow_natCast φ n) (S.norm_stable_le ⟨x, mem_univ x⟩ n v hv)
  · obtain ⟨t, ht, x, rfl⟩ := exists_mem_Icc_mk_eq φ y
    rw [fiberSubspace_mk φ (P := fun x ↦ S.unstable ⟨x, mem_univ x⟩) hQ] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨n, r, hr, hrn⟩ := exists_sub_natCast_eq (a := t + -s) (by linarith [ht.2])
    refine (norm_mfderiv_flow_mfderiv_mk (k := -n) (by rw [hrn]; push_cast; ring) x v).trans_le
      (norm_mfderiv_mk_le hK S.C_pos S.rate_pos S.rate_lt_one hKv ht hr (n := n)
        (by linarith [ht.2, hr.1]) ?_)
    exact norm_mfderiv_le_of_eq (coe_zpow_neg_natCast φ n)
      (S.norm_unstable_le ⟨x, mem_univ x⟩ n v hv)

/-- If the smooth diffeomorphism `φ` has a hyperbolic splitting over the compact manifold `M`, then
the whole mapping torus is a hyperbolic set of the suspension flow. -/
theorem HyperbolicSplitting.isFlowHyperbolicSet_flow
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (S : HyperbolicSplitting I (φ.ofLE (m := 1) (by simp)) univ) :
    IsFlowHyperbolicSet (𝓘(ℝ).prod I) (flow φ) univ := by
  obtain ⟨T, -⟩ := S.exists_flowHyperbolicSplitting_flow
  exact T.isFlowHyperbolicSet ((contMDiff_uncurry_flow φ).of_le (by simp)) isCompact_univ
    (fun _ ↦ mapsTo_univ _ _) fun y _ ↦ by
      rw [generator_flow]; exact timeVectorField_ne_zero φ y

namespace FlowHyperbolicSplitting

variable [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  (T : FlowHyperbolicSplitting (𝓘(ℝ).prod I) (flow φ) univ)
  (S : HyperbolicSplitting I (φ.ofLE (m := 1) (by simp)) univ) (t : ℝ) (x : M)

/-- For every hyperbolic splitting `S` of `φ` and `T` of its suspension flow, the stable subspace of
`T` at `[t, x]` is the image of that of `S` at `x` under the differential of `x ↦ [t, x]`. -/
theorem stable_flow_mk : T.stable (SmoothMappingTorus.mk φ t x) =
    (S.stable ⟨x, mem_univ x⟩).map
      (mfderiv I (𝓘(ℝ).prod I) (SmoothMappingTorus.mk φ t) x).toLinearMap := by
  obtain ⟨T', -, hT', -⟩ := S.exists_flowHyperbolicSplitting_flow
  rw [T.stable_eq T' S.isFlowHyperbolicSet_flow, hT']

/-- For every hyperbolic splitting `S` of `φ` and `T` of its suspension flow, the unstable subspace
of `T` at `[t, x]` is the image of that of `S` at `x` under the differential of `x ↦ [t, x]`. -/
theorem unstable_flow_mk : T.unstable (SmoothMappingTorus.mk φ t x) =
    (S.unstable ⟨x, mem_univ x⟩).map
      (mfderiv I (𝓘(ℝ).prod I) (SmoothMappingTorus.mk φ t) x).toLinearMap := by
  obtain ⟨T', -, -, hT'⟩ := S.exists_flowHyperbolicSplitting_flow
  rw [T.unstable_eq T' S.isFlowHyperbolicSet_flow, hT']

end FlowHyperbolicSplitting

end Anosov

namespace SmoothMappingTorus

variable [T2Space M] [LocallyCompactSpace M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (TangentSpace I : M → Type _)] (φ : M ≃ₘ⟮I, I⟯ M)
  [RiemannianBundle (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)]
  [IsContinuousRiemannianBundle (ℝ × E)
    (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)]

/-- **The suspension of an Anosov diffeomorphism is an Anosov flow.** Let `φ` be a smooth
diffeomorphism of a compact manifold that is Anosov for a continuous Riemannian metric. Then the
suspension flow `[t, x] ↦ [t + s, x]` is an Anosov flow on the mapping torus of `φ`, for every
continuous Riemannian metric there. -/
theorem isAnosovFlow_flow_of_isAnosov (h : IsAnosov I (φ.ofLE (m := 1) (by simp))) :
    IsAnosovFlow (𝓘(ℝ).prod I) (flow φ) := by
  have := h.compactSpace
  have := h.isContinuousRiemannianBundle
  exact isAnosovFlow_iff.2 ⟨inferInstance,
    h.isHyperbolicSet.nonempty_hyperbolicSplitting.some.isFlowHyperbolicSet_flow⟩

end SmoothMappingTorus

end TauCeti
