/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Normal
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric.Variation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

/-!
# The Gauss lemma for a nondegenerate metric

Let `g` be a nondegenerate metric, of any signature and of class `C^k` with `3 ≤ k`, on a smooth
Hausdorff manifold without boundary, and let `∇` be a Levi-Civita connection of `g`, which is then
of class `C²`. The **Gauss lemma** says that the differential of the exponential map of `∇`
preserves pairings with the radial direction:

`g(d(exp_p)_v v, d(exp_p)_v w) = g_p(v, w)`

for every `v` in the domain of `exp_p` and every `w ∈ T_p M`.

On a normal neighbourhood `exp_p '' U` of `p` consider the function `q (exp_p v) = g_p(v, v)`, the
*normal quadratic function*, and the position vector field `P (exp_p v) = γ_v'(1)`. Then
`q = g(P, P)`. At the points `exp_p v` at which `d(exp_p)_v` is invertible, the Gauss lemma becomes
`dq = 2 g(P, ·)`, that is, `grad q = 2 P`. A normal domain need not have invertible differentials
throughout, but those given by `CovariantDerivative.exists_isNormalDomain_subset` do.

The proof of the Gauss lemma uses the radial variation `F u t = exp_p (t (v + u w))` with variation
field `V`. Its curves are geodesics, so `g(∂_t F, ∂_t F) = g_p(v + u w, v + u w)`; differentiating
in `u` at `u = 0` gives `g(D_t V, γ') = g_p(v, w)`, so that `g(V, γ')` has derivative `g_p(v, w)`
in `t` and vanishes at `t = 0`.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.normalQuadratic`: the function `q`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsMetricCompatible.apply_curveVelocity_maximalGeodesic_self`: `g(γ_v', γ_v') = g_p(v, v)`.
* `IsLeviCivitaConnection.apply_mfderivExp_radial`: **the Gauss lemma.**
* `IsMetricCompatible.apply_mfderivExp_self`: the case `w = v`, which needs only that the
  connection is compatible with `g`.
* `IsMetricCompatible.normalQuadratic_eq_apply_positionField`: `q = g(P, P)`.
* `contMDiffAt_normalQuadratic`: `q` is `C^n` if the connection is, at the points `exp_p v` of a
  normal neighbourhood at which `d(exp_p)_v` is invertible.
* `IsLeviCivitaConnection.mvfderiv_normalQuadratic`: **`dq = 2 g(P, ·)`** at the points
  `exp_p v` of a normal neighbourhood at which `d(exp_p)_v` is invertible.
* `IsLeviCivitaConnection.gradient_normalQuadratic`: `grad q = 2 P` at the same points.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3: geodesics and the exponential map of a semi-Riemannian metric.
* E. Minguzzi, *Lorentzian causality theory*, Living Reviews in Relativity 22 (2019), 3,
  Theorem 2.6, p. 27: the Gauss lemma and the position vector field.
* The proof of the Gauss lemma, the radial-variation argument of the Riemannian Gauss lemma
  generalized to a metric of any signature, follows the organization of
  `DoCarmoLib/Riemannian/Exponential/GaussLemma.lean` in the Apache-2.0
  [`frenzymath/Poincare-Conjecture`](https://github.com/frenzymath/Poincare-Conjecture)
  repository, revision `24f32e4d600878bfaac6bc2f2f9324175571c321`.
-/

public section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The normal quadratic function** `q (exp_p v) = g_p(v, v)` of the set `U ⊆ T_p M`, for the
exponential map of the connection `cov`. It is meaningful on `exp_p '' U` for a normal domain
`U`. -/
def normalQuadratic {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (p : M)
    (U : Set (TangentSpace I p)) (x : M) : ℝ :=
  g p (cov.log p U x) (cov.log p U x)

/-- The defining formula for the normal quadratic function. -/
theorem normalQuadratic_apply {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (p : M)
    (U : Set (TangentSpace I p)) (x : M) :
    g.normalQuadratic cov p U x = g p (cov.log p U x) (cov.log p U x) :=
  (rfl)

/-- On a normal domain, `q (exp_p v) = g_p(v, v)`. -/
@[simp]
theorem normalQuadratic_exp {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} {p : M}
    {U : Set (TangentSpace I p)} (hU : cov.IsNormalDomain p U) {v : TangentSpace I p}
    (hv : v ∈ U) : g.normalQuadratic cov p U (cov.exp p v) = g p v v := by
  rw [normalQuadratic_apply, hU.log_exp hv]

variable {k : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- A Levi-Civita connection of a `C³` metric is `C¹`. -/
private theorem IsLeviCivitaConnection.contMDiffCovariantDerivative_one
    (h : g.IsLeviCivitaConnection cov) (hk : 3 ≤ k) : ContMDiffCovariantDerivative cov 1 :=
  h.contMDiffCovariantDerivative (by simp) ((by norm_num : (1 : ℕ∞ω) + 1 ≤ 3).trans hk)

variable [T2Space M] [I.Boundaryless]
  {p : M} {U : Set (TangentSpace I p)} {v w : TangentSpace I p} {t : ℝ}

/-- **The squared speed of a maximal geodesic** is that of its initial velocity:
`g(γ_v'(t), γ_v'(t)) = g_p(v, v)`, for a `C¹` connection compatible with `g`. -/
theorem IsMetricCompatible.apply_curveVelocity_maximalGeodesic_self
    [ContMDiffCovariantDerivative cov 1] (h : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (ht : t ∈ cov.geodesicInterval p v) :
    g (cov.maximalGeodesic p v t) (curveVelocity I (cov.maximalGeodesic p v) t)
      (curveVelocity I (cov.maximalGeodesic p v) t) = g p v v := by
  have hopen := cov.isOpen_geodesicInterval p v
  have h0 := cov.zero_mem_geodesicInterval p v
  have hconst := (cov.isGeodesicOn_maximalGeodesic p v).apply_curveVelocityWithin_self_eq h hk
    (cov.isPreconnected_geodesicInterval p v) ht h0
  rw [curveVelocityWithin_of_mem_nhds (hopen.mem_nhds ht),
    curveVelocityWithin_of_mem_nhds (hopen.mem_nhds h0),
    CovariantDerivative.curveVelocity_maximalGeodesic_zero] at hconst
  exact hconst.trans (g.apply_congr (cov.maximalGeodesic_zero p v) rfl rfl)

/-- **The differential of the exponential map preserves the squared length of the radial
direction**, whatever its sign: `g(d(exp_p)_v v, d(exp_p)_v v) = g_p(v, v)`. This is the constancy
of the squared speed of geodesics, so the connection may have torsion. -/
theorem IsMetricCompatible.apply_mfderivExp_self
    [ContMDiffCovariantDerivative cov 1] (h : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hv : v ∈ cov.expDomain p) :
    g (cov.exp p v) (cov.mfderivExp p v v) (cov.mfderivExp p v v) = g p v v := by
  have h1 : (1 : ℝ) ∈ cov.geodesicInterval p v := cov.mem_expDomain_iff.1 hv
  have hvel := cov.curveVelocity_maximalGeodesic h1
  rw [one_smul] at hvel
  rw [← h.apply_curveVelocity_maximalGeodesic_self hk h1]
  exact g.apply_congr (cov.exp_def p v) hvel.symm hvel.symm

/-- Along the radial variation, `g(V, γ')` has derivative `g_p(v, w)`. -/
private theorem IsLeviCivitaConnection.hasDerivAt_radialVariation
    (h : g.IsLeviCivitaConnection cov) (hk : 3 ≤ k) {F : ℝ → ℝ → M}
    (hF : ∀ u t : ℝ, F u t = cov.exp p (t • (v + u • w))) (ht : t ∈ cov.geodesicInterval p v) :
    HasDerivAt (fun r ↦ g (F 0 r) (variationField I F r) (curveVelocity I (F 0) r))
      (g p v w) t := by
  have hk0 : k ≠ 0 := (zero_lt_three.trans_le hk).ne'
  have := h.contMDiffCovariantDerivative_one hk
  have : ContMDiffCovariantDerivative cov ((2 : ℕ∞) : ℕ∞ω) :=
    h.contMDiffCovariantDerivative (mod_cast le_top) ((by norm_num : (2 : ℕ∞ω) + 1 = 3).trans_le hk)
  have hdom : t • (v + (0 : ℝ) • w) ∈ cov.expDomain p := by simpa using ht
  have hsurface : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) :=
    cov.contMDiffAt_radialVariation (n := 2) (mod_cast one_le_two) hF hdom
  -- For small `u` the curve `F u` still reaches time `t`, with squared speed that of `v + u w`.
  have hspeed : (fun u ↦ g (F u t) (curveVelocity I (F u) t) (curveVelocity I (F u) t)) =ᶠ[𝓝 0]
      fun u : ℝ ↦ g p (v + u • w) (v + u • w) := by
    filter_upwards [cov.eventually_mem_geodesicInterval_add_smul ht] with u hu
    rw [cov.radialVariation_eq_maximalGeodesic hF u,
      h.isMetricCompatible.apply_curveVelocity_maximalGeodesic_self hk0 hu]
  have htransverse := mul_left_cancel₀ two_ne_zero
    ((h.hasDerivAt_apply_curveVelocity_self hk0 hsurface).unique
      ((g.hasDerivAt_apply_add_smul_self v w).congr_of_eventuallyEq hspeed))
  rw [← variationField_def] at htransverse
  have hacc : acceleration cov (F 0) t = 0 :=
    cov.acceleration_radialVariation_eq_zero hF (cov.smul_mem_expDomain_iff.1 hdom)
  have hprod := h.isMetricCompatible.hasDerivAt_apply_variationField_curveVelocity hk0 hsurface
  rwa [hacc, map_zero, add_zero, htransverse] at hprod

/-- **The Gauss lemma** for a nondegenerate metric `g` of any signature: the differential of the
exponential map of a Levi-Civita connection of `g` preserves pairings with the radial direction,
`g(d(exp_p)_v v, d(exp_p)_v w) = g_p(v, w)`, at every `v` in its domain. -/
theorem IsLeviCivitaConnection.apply_mfderivExp_radial (h : g.IsLeviCivitaConnection cov)
    (hk : 3 ≤ k) (hv : v ∈ cov.expDomain p) (w : TangentSpace I p) :
    g (cov.exp p v) (cov.mfderivExp p v v) (cov.mfderivExp p v w) = g p v w := by
  have := h.contMDiffCovariantDerivative_one hk
  let F : ℝ → ℝ → M := fun u t ↦ cov.exp p (t • (v + u • w))
  have hF : ∀ u t : ℝ, F u t = cov.exp p (t • (v + u • w)) := fun _ _ ↦ rfl
  have h1 : (1 : ℝ) ∈ cov.geodesicInterval p v := cov.mem_expDomain_iff.1 hv
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := h.hasDerivAt_radialVariation hk hF
    ((cov.ordConnected_geodesicInterval p v).out (cov.zero_mem_geodesicInterval p v) h1 ht)
  -- `g(V, γ')` and `t g_p(v, w)` have the same derivative on `[0, 1]` and vanish at `0`.
  have hone := eq_of_has_deriv_right_eq (f' := fun _ ↦ g p v w) (g := fun r : ℝ ↦ r * g p v w)
    (fun t ht ↦ (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_mul_const _).hasDerivWithinAt)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (continuous_id.mul continuous_const).continuousOn
    (by rw [variationField_eq_zero (.of_forall fun s ↦ by simp [F]), map_zero, zero_apply,
      zero_mul]) 1 (by simp)
  have hbase : F 0 1 = cov.exp p v := by simp [F]
  have hradial : F 0 = cov.maximalGeodesic p v := by
    simpa using cov.radialVariation_eq_maximalGeodesic hF 0
  have hV := cov.variationField_radialVariation hF h1
  rw [one_smul ℝ v, one_smul ℝ w] at hV
  have hvel := cov.curveVelocity_maximalGeodesic h1
  rw [one_smul, ← hradial] at hvel
  rw [one_mul, g.apply_congr hbase hV hvel] at hone
  rw [g.apply_comm, hone]

/-! ### The normal quadratic function -/

/-- The normal quadratic function vanishes at the base point. -/
@[simp]
theorem normalQuadratic_self (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    [ContMDiffCovariantDerivative cov 1] (hU : cov.IsNormalDomain p U) :
    g.normalQuadratic cov p U p = 0 := by
  rw [normalQuadratic_apply, hU.log_self, map_zero]

/-- **The normal quadratic function is the squared length of the position vector field**:
`q = g(P, P)` on a normal neighbourhood. -/
theorem IsMetricCompatible.normalQuadratic_eq_apply_positionField
    [ContMDiffCovariantDerivative cov 1] (h : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hU : cov.IsNormalDomain p U) {x : M} (hx : x ∈ cov.exp p '' U) :
    g.normalQuadratic cov p U x = g x (cov.positionField p U x) (cov.positionField p U x) := by
  obtain ⟨v, hv, rfl⟩ := hx
  rw [g.normalQuadratic_exp hU hv, hU.positionField_exp hv,
    h.apply_mfderivExp_self hk (hU.subset_expDomain hv)]

/-- For a connection of class `C^n` with `1 ≤ n ≤ ∞`, the normal quadratic function is `C^n` at
`exp_p v`, for every `v` in the normal domain at which the differential of the exponential map is
invertible. It involves the metric only at the point `p`, so the metric need not be compatible with
the connection, and may have any regularity. -/
theorem contMDiffAt_normalQuadratic (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)
    {n : ℕ∞} (hn : 1 ≤ n) [ContMDiffCovariantDerivative cov n] (hU : cov.IsNormalDomain p U)
    (hv : v ∈ U) (hinv : (cov.mfderivExp p v).IsInvertible) :
    ContMDiffAt I 𝓘(ℝ) n (g.normalQuadratic cov p U) (cov.exp p v) := by
  let L := tangentSpaceCastModel I p
  -- In the model space `q` is the quadratic polynomial `e ↦ g_p(e, e)` of the logarithm.
  let B : E →L[ℝ] E →L[ℝ] ℝ :=
    (L.symm.toContinuousLinearMap.precomp ℝ).comp ((g p).comp L.symm.toContinuousLinearMap)
  have hB : ContDiff ℝ n fun e : E ↦ B e e := B.contDiff.clm_apply contDiff_id
  refine (hB.contMDiff.contMDiffAt.comp _
    (hU.contMDiffAt_log hn hv hinv)).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
  simp [normalQuadratic_apply, B, L]

/-- **The Gauss lemma on a normal neighbourhood**: `dq = 2 g(P, ·)` at `exp_p v`, for every `v` in
the normal domain at which the differential of the exponential map is invertible, where
`q (exp_p v) = g_p(v, v)` and `P` is the position vector field. -/
theorem IsLeviCivitaConnection.mvfderiv_normalQuadratic
    (h : g.IsLeviCivitaConnection cov) (hk : 3 ≤ k) (hU : cov.IsNormalDomain p U) (hv : v ∈ U)
    (hinv : (cov.mfderivExp p v).IsInvertible) (a : TangentSpace I (cov.exp p v)) :
    mvfderiv I (g.normalQuadratic cov p U) (cov.exp p v) a =
      2 * g (cov.exp p v) (cov.positionField p U (cov.exp p v)) a := by
  have := h.contMDiffCovariantDerivative_one hk
  obtain ⟨w, rfl⟩ := hinv.surjective a
  rw [hU.positionField_exp hv, h.apply_mfderivExp_radial hk (hU.subset_expDomain hv)]
  -- Differentiate `q` along `s ↦ exp_p (v + s w)`, on which it is `g_p(v + s w, v + s w)`.
  have hv0 : v + (0 : ℝ) • w = v := by simp
  have hdom : v + (0 : ℝ) • w ∈ cov.expDomain p := hv0.symm ▸ hU.subset_expDomain hv
  have hline : Continuous fun s : ℝ ↦ v + s • w := by fun_prop
  have hq : MDifferentiableAt I 𝓘(ℝ) (g.normalQuadratic cov p U)
      (cov.exp p (v + (0 : ℝ) • w)) :=
    hv0.symm ▸ (g.contMDiffAt_normalQuadratic (n := 1) le_rfl hU hv hinv).mdifferentiableAt
      one_ne_zero
  have hchain := deriv_comp_curve hq (cov.mdifferentiableAt_exp_add_smul hdom)
  rw [cov.curveVelocity_exp_add_smul hdom, hv0] at hchain
  rw [← hchain]
  have heq : g.normalQuadratic cov p U ∘ (fun s : ℝ ↦ cov.exp p (v + s • w)) =ᶠ[𝓝 0]
      fun s : ℝ ↦ g p (v + s • w) (v + s • w) := by
    filter_upwards [hline.continuousAt.preimage_mem_nhds (hU.isOpen.mem_nhds (hv0.symm ▸ hv))]
      with s hs
    rw [Function.comp_apply, g.normalQuadratic_exp hU hs]
  rw [heq.deriv_eq, (g.hasDerivAt_apply_add_smul_self v w).deriv]

/-- **The gradient of the normal quadratic function is twice the position vector field**,
`grad q = 2 P`, at `exp_p v` for every `v` in the normal domain at which the differential of the
exponential map is invertible. -/
theorem IsLeviCivitaConnection.gradient_normalQuadratic
    (h : g.IsLeviCivitaConnection cov) (hk : 3 ≤ k) (hU : cov.IsNormalDomain p U) (hv : v ∈ U)
    (hinv : (cov.mfderivExp p v).IsInvertible) :
    g.gradient (g.normalQuadratic cov p U) (cov.exp p v) =
      (2 : ℝ) • cov.positionField p U (cov.exp p v) :=
  (g.eq_gradient_iff.2 fun a ↦ by
    rw [h.mvfderiv_normalQuadratic hk hU hv hinv, map_smul, smul_apply, smul_eq_mul]).symm

end TauCeti.Manifold.ContMDiffNondegenerateMetric

end
