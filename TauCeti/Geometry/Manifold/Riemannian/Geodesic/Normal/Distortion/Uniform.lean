/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Radius
import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Tendsto

/-!
# Uniform norm distortion of the exponential map

The differential of the exponential map at `0` is the identity, so near `0` it distorts norms by a
factor close to one. `TauCeti.Manifold.eventually_norm_mfderiv_riemannianExp_bounds` states this at
one centre. Here the radius is uniform in the centre: over a compact set `K` of centres and for
`c > 1` there is a single `r > 0` such that

`c⁻¹ ‖w‖ ≤ ‖d(exp_q)_v w‖ ≤ c ‖w‖` for all `q ∈ K`, `‖v‖ < r` and `w ∈ T_q M`.

The bounds hold on a neighbourhood of each zero vector in the tangent bundle: in a trivialization
of the tangent bundle, `(q, y) ↦ exp_q y` is a family of maps on a fixed vector space, and its
derivative in `y`, applied to a vector, is continuous in all variables.

## Main results

* `TauCeti.Manifold.eventually_forall_norm_mfderiv_riemannianExp_bounds`: the bounds hold at all
  tangent vectors in a neighbourhood of a zero vector in the tangent bundle.
* `IsCompact.exists_pos_forall_norm_mfderiv_riemannianExp_bounds`: over a compact set of centres,
  one radius serves for the bounds, and tangent vectors shorter than it lie in the domain of the
  exponential map.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Chapter 3, Proposition 2.9 and
  Theorem 3.7.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The inverse of the trivialization of the tangent bundle at `p` is smooth over `p`. -/
private theorem contMDiffAt_mk_symmL_trivializationAt (p : M) :
    ContMDiffAt (I.prod 𝓘(ℝ, E)) I.tangent ∞ (fun a : M × E ↦
      (⟨a.1, (trivializationAt E (TangentSpace I) p).symmL ℝ a.1 a.2⟩ : TangentBundle I M))
      (p, 0) := by
  let e := trivializationAt E (TangentSpace I) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  exact (e.contMDiffOn_symmL_comp contMDiffOn_fst contMDiffOn_snd
    (s := Prod.fst ⁻¹' e.baseSet) fun _ ha ↦ ha).contMDiffAt
      (continuousAt_fst.preimage_mem_nhds (e.open_baseSet.mem_nhds hp))

/-- Near `(p, 0)`, the vectors `e_q⁻¹ y`, for the trivialization `e` of the tangent bundle at `p`,
lie in the domain of the exponential map. -/
private theorem eventually_symmL_mem_expDomain (p : M) :
    ∀ᶠ a : M × E in 𝓝 (p, 0),
      (trivializationAt E (TangentSpace I) p).symmL ℝ a.1 a.2 ∈ expDomain I M a.1 :=
  (contMDiffAt_mk_symmL_trivializationAt p).continuousAt.preimage_mem_nhds
    (isOpen_setOfPred_mem_expDomain.mem_nhds (by
      rw [mem_ofPred_eq, map_zero]
      exact zero_mem_expDomain p))

/-- In the trivialization `e` of the tangent bundle at `p`, the derivative of `exp_q` at `e_q⁻¹ y`,
applied to `e_q⁻¹ v`, converges to `e_p⁻¹ v` as `(q, y) → (p, 0)`. -/
private theorem tendsto_mfderiv_riemannianExp_symmL (p : M) (v : E) :
    let e := trivializationAt E (TangentSpace I) p
    Tendsto (fun a : M × E ↦ (⟨riemannianExp I M a.1 (e.symmL ℝ a.1 a.2),
        mfderiv 𝓘(ℝ, TangentSpace I a.1) I (riemannianExp I M a.1) (e.symmL ℝ a.1 a.2)
          (e.symmL ℝ a.1 v)⟩ : TangentBundle I M))
      (𝓝 (p, 0)) (𝓝 ⟨p, e.symmL ℝ p v⟩) := by
  intro e
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hdom := eventually_symmL_mem_expDomain (I := I) p
  have h0 : e.symmL ℝ p 0 ∈ expDomain I M p := hdom.self_of_nhds
  have hF : ContMDiffAt (I.prod 𝓘(ℝ, E)) I ∞ (uncurry fun (q : M) (y : E) ↦
      riemannianExp I M q (e.symmL ℝ q y)) (p, 0) :=
    (contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
      (isOpen_setOfPred_mem_expDomain.mem_nhds h0)).comp (p, 0)
      (contMDiffAt_mk_symmL_trivializationAt p)
  -- The derivative in `y` is the derivative of the uncurried family on the vectors `(0, v)`.
  have hs : ContMDiffAt (I.prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)).tangent 0 (fun a : M × E ↦
      (⟨a, ((0 : E), v)⟩ : TangentBundle (I.prod 𝓘(ℝ, E)) (M × E))) (p, 0) :=
    (contMDiff_equivTangentBundleProd_symm.comp
      (((contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp contMDiff_fst).prodMk
        (contMDiff_tangentBundle_mk_modelSpace contMDiff_snd contMDiff_const))).contMDiffAt
  have hT := (hF.mfderiv_apply_sectionAlong (b := id) hs (by simp)).continuousAt.tendsto
  have hD (a : M × E) (ha : ContMDiffAt (I.prod 𝓘(ℝ, E)) I 1 (uncurry fun (q : M) (y : E) ↦
      riemannianExp I M q (e.symmL ℝ q y)) a) (hv : e.symmL ℝ a.1 a.2 ∈ expDomain I M a.1) :
      mfderiv (I.prod 𝓘(ℝ, E)) I (uncurry fun (q : M) (y : E) ↦
        riemannianExp I M q (e.symmL ℝ q y)) a ((0 : E), v) =
      mfderiv 𝓘(ℝ, TangentSpace I a.1) I (riemannianExp I M a.1) (e.symmL ℝ a.1 a.2)
        (e.symmL ℝ a.1 v) := by
    refine ((ha.mdifferentiableAt one_ne_zero).mfderiv_uncurry_apply_zero_mk v).trans ?_
    exact congrArg (fun L ↦ L v)
      (hasMFDerivAt_riemannianExp_comp_clm (e.symmL ℝ a.1) hv).mfderiv
  have h1 := hF.of_le (m := 1) (by simp)
  have hlim : (⟨riemannianExp I M p (e.symmL ℝ p 0),
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (e.symmL ℝ p 0)
        (e.symmL ℝ p v)⟩ : TangentBundle I M) = ⟨p, e.symmL ℝ p v⟩ := by
    rw [map_zero, mfderiv_riemannianExp_apply_zero]
    exact congrArg (fun x ↦ (⟨x, (e.symmL ℝ p v : E)⟩ : TangentBundle I M)) (riemannianExp_zero p)
  rw [← hlim]
  have hval := congrArg (TotalSpace.mk' E (riemannianExp I M p (e.symmL ℝ p 0))) (hD (p, 0) h1 h0)
  refine (hval ▸ hT).congr' ?_
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h1, hdom] with a ha hv
  exact congrArg (TotalSpace.mk' E (riemannianExp I M a.1 (e.symmL ℝ a.1 a.2))) (hD a ha hv)

/-- The bounds of `eventually_forall_norm_mfderiv_riemannianExp_bounds` in the trivialization `e` of
the tangent bundle at `p`: they hold at `e_q⁻¹ y` and on every vector `e_q⁻¹ v`, for `(q, y)` near
`(p, 0)`. -/
private theorem eventually_forall_norm_mfderiv_riemannianExp_symmL_bounds (p : M) {c : ℝ}
    (hc : 1 < c) :
    let e := trivializationAt E (TangentSpace I) p
    ∀ᶠ a : M × E in 𝓝 (p, 0), ∀ v : E,
      c⁻¹ * ‖e.symmL ℝ a.1 v‖ ≤
        ‖mfderiv 𝓘(ℝ, TangentSpace I a.1) I (riemannianExp I M a.1) (e.symmL ℝ a.1 a.2)
          (e.symmL ℝ a.1 v)‖ ∧
      ‖mfderiv 𝓘(ℝ, TangentSpace I a.1) I (riemannianExp I M a.1) (e.symmL ℝ a.1 a.2)
          (e.symmL ℝ a.1 v)‖ ≤ c * ‖e.symmL ℝ a.1 v‖ := by
  intro e
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let D (a : M × E) : E →L[ℝ] TangentSpace I (riemannianExp I M a.1 (e.symmL ℝ a.1 a.2)) :=
    (mfderiv 𝓘(ℝ, TangentSpace I a.1) I (riemannianExp I M a.1) (e.symmL ℝ a.1 a.2)).comp
      (e.symmL ℝ a.1)
  -- The strict bounds hold near `(p, 0)` on the unit sphere of the model space.
  have hsphere : ∀ᶠ a : M × E in 𝓝 (p, 0), ∀ v ∈ Metric.sphere (0 : E) 1,
      c⁻¹ * ‖e.symmL ℝ a.1 v‖ < ‖D a v‖ ∧ ‖D a v‖ < c * ‖e.symmL ℝ a.1 v‖ := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun v hv ↦ ?_
    have hN : ContinuousAt (fun b : (M × E) × E ↦ ‖e.symmL ℝ b.1.1 b.2‖) ((p, 0), v) :=
      e.continuousAt_norm_symmL (by fun_prop) (by fun_prop) hp
    have hT : Tendsto (fun b : (M × E) × E ↦ ‖D b.1 b.2‖) (𝓝 ((p, 0), v))
        (𝓝 ‖e.symmL ℝ p v‖) :=
      ((TauCeti.continuous_norm_bundle E (TangentSpace I : M → Type _)).tendsto _).comp
        (Bundle.tendsto_mk_apply (𝕜 := ℝ) (F := E) (Φ := fun b : (M × E) × E ↦ D b.1)
          (Φ₀ := e.symmL ℝ p)
          (fun v ↦ (tendsto_mfderiv_riemannianExp_symmL p v).comp
            (continuous_fst.tendsto ((p, (0 : E)), _))) (continuous_snd.tendsto _))
    have hpos : 0 < ‖e.symmL ℝ p v‖ := norm_pos_iff.2 fun h ↦ by
      have h' := e.continuousLinearMapAt_symmL (R := ℝ) hp v
      rw [h, map_zero] at h'
      simp [← h'] at hv
    exact ((hN.tendsto.const_mul c⁻¹).eventually_lt hT (by
      simpa using mul_lt_of_lt_one_left hpos (inv_lt_one_of_one_lt₀ hc))).and
      (hT.eventually_lt (hN.tendsto.const_mul c) (by simpa using lt_mul_of_one_lt_left hpos hc))
  -- By homogeneity they hold weakly on the whole model space.
  filter_upwards [hsphere] with a ha v
  change c⁻¹ * ‖e.symmL ℝ a.1 v‖ ≤ ‖D a v‖ ∧ ‖D a v‖ ≤ c * ‖e.symmL ℝ a.1 v‖
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨h1, h2⟩ := ha (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne'])
  simp only [map_smul, norm_smul, norm_inv, norm_norm, mul_left_comm _ ‖v‖⁻¹] at h1 h2
  exact ⟨(lt_of_mul_lt_mul_left h1 (by positivity)).le,
    (lt_of_mul_lt_mul_left h2 (by positivity)).le⟩

/-- **Uniform norm distortion near a zero vector.** For `c > 1`, all tangent vectors `z` in a
neighbourhood of the zero vector `0_p` in the tangent bundle lie in the domain of the exponential
map, and the derivative of the exponential map at `z` distorts norms by a factor at most `c`. The
base point of `z` varies here, unlike in
`TauCeti.Manifold.eventually_norm_mfderiv_riemannianExp_bounds`. -/
theorem eventually_forall_norm_mfderiv_riemannianExp_bounds (p : M) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ z : TangentBundle I M in 𝓝 (zeroSection E (TangentSpace I) p),
      z.snd ∈ expDomain I M z.proj ∧ ∀ w : TangentSpace I z.proj,
        c⁻¹ * ‖w‖ ≤
          ‖mfderiv 𝓘(ℝ, TangentSpace I z.proj) I (riemannianExp I M z.proj) z.snd w‖ ∧
        ‖mfderiv 𝓘(ℝ, TangentSpace I z.proj) I (riemannianExp I M z.proj) z.snd w‖ ≤
          c * ‖w‖ := by
  set e := trivializationAt E (TangentSpace I) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have hez : e (zeroSection E (TangentSpace I) p) = (p, 0) := e.zeroSection ℝ hp
  have hec : ContinuousAt e (zeroSection E (TangentSpace I) p) :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.2 hp))
  filter_upwards [isOpen_setOfPred_mem_expDomain.mem_nhds (zero_mem_expDomain (I := I) p),
    e.open_source.mem_nhds (e.mem_source.2 hp), hec.eventually (hez ▸
      eventually_forall_norm_mfderiv_riemannianExp_symmL_bounds (I := I) p hc)]
    with ⟨q, u⟩ hdom hq hs
  refine ⟨hdom, fun w ↦ ?_⟩
  have hq' : q ∈ e.baseSet := e.mem_source.1 hq
  -- Read `u` and `w` in the trivialization.
  have hsymm (x : TangentSpace I q) : ∃ y, e.symmL ℝ q y = x :=
    ⟨_, e.symmL_continuousLinearMapAt (R := ℝ) hq' x⟩
  obtain ⟨y, rfl⟩ := hsymm u
  obtain ⟨v, rfl⟩ := hsymm w
  have he : e ⟨q, e.symmL ℝ q y⟩ = (q, y) := by
    rw [e.apply_eq_prod_continuousLinearEquivAt ℝ q hq', e.coe_continuousLinearEquivAt_eq hq',
      e.continuousLinearMapAt_symmL hq']
  rw [he] at hs
  exact hs v

end TauCeti.Manifold

/-- **Uniform norm distortion over a compact set.** Over a compact set `K` of centres and for
`c > 1` there is one radius `r > 0` such that, for `q ∈ K` and `‖v‖ < r`, the vector `v` lies in the
domain of `exp_q` and the derivative of `exp_q` at `v` distorts norms by a factor at most `c`. -/
theorem IsCompact.exists_pos_forall_norm_mfderiv_riemannianExp_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {K : Set M} (hK : IsCompact K) {c : ℝ} (hc : 1 < c) :
    ∃ r > 0, ∀ q ∈ K, ∀ v : TangentSpace I q, ‖v‖ < r →
      v ∈ TauCeti.Manifold.expDomain I M q ∧ ∀ w : TangentSpace I q,
        c⁻¹ * ‖w‖ ≤
          ‖mfderiv 𝓘(ℝ, TangentSpace I q) I (TauCeti.Manifold.riemannianExp I M q) v w‖ ∧
        ‖mfderiv 𝓘(ℝ, TangentSpace I q) I (TauCeti.Manifold.riemannianExp I M q) v w‖ ≤
          c * ‖w‖ := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨r, hr, h⟩ := hK.exists_pos_forall_norm_le_subset_bundle isOpen_interior fun q _ ↦
    mem_interior_iff_mem_nhds.2
      (TauCeti.Manifold.eventually_forall_norm_mfderiv_riemannianExp_bounds (I := I) q hc)
  exact ⟨r, hr, fun q hq v hv ↦ interior_subset (h q hq v hv.le)⟩
