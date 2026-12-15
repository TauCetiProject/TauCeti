/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
public import TauCeti.Geometry.Manifold.Riemannian.IndexForm.Negative
public import TauCeti.Geometry.Manifold.Riemannian.SecondVariation.Length
public import TauCeti.Geometry.Manifold.Riemannian.EVariationComparison
public import TauCeti.Topology.MappingSpace.FreeLoop
public import TauCeti.Topology.Homotopy.Homotopic.With

/-!
# Second-variation contradiction for a minimizing closed geodesic

This file combines the negative index-form direction of
`TauCeti.Geometry.Manifold.Riemannian.IndexForm.Negative` with the second variation of length
of a smoothly closed geodesic from TauCeti.  The resulting conditional
contradiction is the closed-geodesic second-variation step: a nonconstant closed geodesic which is
a local length minimizer in its free homotopy class cannot carry a nonzero periodic parallel
normal field when the sectional curvature is positive.

## Main results

* `TauCeti.Manifold.exponentialVariation_apply_eq_of_endpoint`: a field periodic at the
  endpoints (`hVend : hγ1 ▸ V 1 = V 0` along `hγ1 : γ 1 = γ 0`) has an exponential variation
  whose curves are all closed loops.
* `TauCeti.Manifold.loopOfClosedCurve`: a closed curve on `[0, 1]` as a free loop
  `C(Circle, M)`.
* `TauCeti.Manifold.eventually_joined_exponentialVariation`: for small `s`, the closed loop
  of the exponential variation `F s` is joined to the loop of `γ` in `C(Circle, M)`, i.e. the
  exponential variation is a free homotopy through closed loops.  This is what turns local length
  minimality in the free homotopy class into the length inequality required by the second variation.
* `TauCeti.Manifold.false_of_isLocalMin_of_parallel_periodic_normal`: the contradiction for a
  closed geodesic with a periodic parallel normal field, assuming the exponential variation has a
  local minimum of length at `s = 0`.
* `TauCeti.Manifold.false_of_length_le_of_parallel_periodic_normal`: the same contradiction
  with the length-minimality hypothesis phrased as `pathELength γ ≤ pathELength (F s)` for `s`
  near `0`, which is what local length minimality in the free homotopy class provides.
* `TauCeti.Manifold.false_of_freeLoop_length_min`: the contradiction from the shortest-loop
  minimizer hypothesis itself: `γ` is no longer than every free loop in its free homotopy class,
  measured by the total variation of unit-interval representatives.

## Conventions on hypotheses

* `hγ : IsGeodesicCurve I γ` is an all-time geodesic; `hγ1 : γ 1 = γ 0` is closedness at the
  endpoints, `hvel : curveVelocityLift I γ 0 = curveVelocityLift I γ 1` is the matching-velocity
  condition, and `hvelne : ∀ t, curveVelocity I γ t ≠ 0` is nonconstancy.
* `V : ∀ t, TangentSpace I (γ t)` is a global field along `γ`, smooth to order `3` (order `3` is
  all that the second variation needs; `C^∞` suffices), parallel (`alongCurve ... = 0`), normal to
  the velocity, nowhere zero, and periodic at the endpoints in the dependent tangent-space sense
  `hVend : hγ1 ▸ V 1 = V 0`.  Here `hγ1 ▸ V 1` transports `V 1 ∈ TangentSpace I (γ 1)` along
  `hγ1 : γ 1 = γ 0` to `TangentSpace I (γ 0)`; equivalently, `V` is periodic in the total space of
  the tangent bundle: `TotalSpace.mk' E (γ 0) (V 0) = TotalSpace.mk' E (γ 1) (V 1)`.
* `hK` is positivity of the sectional curvature on every linearly independent pair of tangent
  vectors, in the curvature convention of `TauCeti.Manifold.indexForm`.

## References

* J. Milnor, *Morse Theory*, Princeton University Press, 1963, Part II (second variation of
  length and the index form).
* R. L. Bishop, *Riemannian Geometry*, arXiv:1303.5390v2, §7 (closed-geodesic second variation in
  Synge's theorem).
-/

public section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M] in
/-- **Closed loops from endpoint-periodic fields.**  Let `γ` be a closed curve with
`hγ1 : γ 1 = γ 0`, and let `V` be a field along `γ` whose values at the endpoints agree after
transport along `hγ1` (`hVend : hγ1 ▸ V 1 = V 0`).  Then every curve of the exponential variation
`(s, t) ↦ exp_{γ t}(s • V t)` is a closed loop `F s 0 = F s 1`.

The hypothesis `hVend` is the dependent tangent-space form of endpoint periodicity: `V 1` is an
element of `TangentSpace I (γ 1)`, transported along `hγ1 : γ 1 = γ 0` to `TangentSpace I (γ 0)`,
where it equals `V 0`.  Equivalently, `TotalSpace.mk' E (γ 0) (V 0) = TotalSpace.mk' E (γ 1) (V 1)`
in the tangent bundle. -/
theorem exponentialVariation_apply_eq_of_endpoint {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hγ1 : γ 1 = γ 0) (hVend : hγ1 ▸ V 1 = V 0) (s : ℝ) :
    TauCeti.Manifold.exponentialVariation I γ V s 0 =
      TauCeti.Manifold.exponentialVariation I γ V s 1 := by
  have hVheq : HEq (V 0) (V 1) := by
    rw [← hVend]
    exact eqRec_heq hγ1 (V 1)
  have htot : TotalSpace.mk' E (γ 0) (V 0) = TotalSpace.mk' E (γ 1) (V 1) :=
    TotalSpace.ext hγ1.symm hVheq
  have hsmul : TotalSpace.mk' E (γ 0) (s • V 0) = TotalSpace.mk' E (γ 1) (s • V 1) :=
    congrArg (fun z : TangentBundle I M ↦ TotalSpace.mk' E z.proj (s • z.snd)) htot
  have hexp :=
    congrArg (fun z : TangentBundle I M ↦ TauCeti.Manifold.riemannianExp I M z.proj z.snd) hsmul
  simpa only [TauCeti.Manifold.exponentialVariation_apply] using hexp

/-- The free loop `C(Circle, M)` represented by a closed curve `γ` on `[0, 1]`.  The circle point
`unitToCircle t` is sent to `γ t`. -/
def loopOfClosedCurve (γ : ℝ → M) (hcont : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hclosed : γ 0 = γ 1) : C(Circle, M) :=
  TauCeti.circleMapHomeomorphClosedUnitPath.symm
    ⟨⟨fun t : unitInterval => γ (t : ℝ),
        hcont.comp_continuous continuous_subtypeVal (fun t => t.property)⟩,
      by simpa using hclosed⟩

omit [T2Space M] in
/-- The loop `loopOfClosedCurve γ hcont hclosed` sends `unitToCircle t` to `γ t`. -/
@[simp] theorem loopOfClosedCurve_unitToCircle (γ : ℝ → M)
    (hcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hclosed : γ 0 = γ 1) (t : unitInterval) :
    loopOfClosedCurve γ hcont hclosed (TauCeti.unitToCircle t) = γ (t : ℝ) := by
  simpa only [loopOfClosedCurve, ContinuousMap.coe_mk] using
    TauCeti.circleMapHomeomorphClosedUnitPath_symm_unitToCircle
      (⟨⟨fun r : unitInterval => γ (r : ℝ),
          hcont.comp_continuous continuous_subtypeVal (fun r => r.property)⟩,
        by simpa using hclosed⟩ : TauCeti.ClosedUnitPath M) t

omit [T2Space M] in
/-- A free loop whose values on `unitToCircle` agree with `γ` is the loop of `γ`. -/
theorem eq_loopOfClosedCurve_of_eqOn_unitToCircle {γ : ℝ → M}
    (hcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hclosed : γ 0 = γ 1)
    {ℓ : C(Circle, M)} (h : ∀ t : unitInterval, ℓ (TauCeti.unitToCircle t) = γ (t : ℝ)) :
    ℓ = loopOfClosedCurve γ hcont hclosed := by
  apply ContinuousMap.ext_unitToCircle
  intro t
  rw [h t, loopOfClosedCurve_unitToCircle]

/-- **Uniform domain control near `s = 0`.**  If the lift of `V` is `C³`, then for all sufficiently
small `s` and all `u ∈ [0, 1]` and `t ∈ [0, 1]`, the vector `(u * s) • V t` lies in the domain of
the exponential map at `γ t`.  This is a consequence of compactness of `[0, 1]` and openness of
`expDomain`. -/
theorem eventually_forall_smul_mem_expDomain {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t))) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (u * s) • V t ∈ TauCeti.Manifold.expDomain I M (γ t) := by
  let W : Set (ℝ × ℝ) := {z | z.1 • V z.2 ∈ TauCeti.Manifold.expDomain I M (γ z.2)}
  have hWopen : IsOpen W := by
    simpa [W] using TauCeti.Manifold.isOpen_setOfPred_smul_mem_expDomain γ V isOpen_univ
      hVsmooth.continuous.continuousOn
  have hW : ({0} : Set ℝ) ×ˢ (Icc (0 : ℝ) 1) ⊆ W := by
    rintro ⟨r, t⟩ ⟨hr, ht⟩
    rw [mem_singleton_iff] at hr
    subst hr
    change (0 : ℝ) • V t ∈ TauCeti.Manifold.expDomain I M (γ t)
    rw [zero_smul]
    exact TauCeti.Manifold.zero_mem_expDomain (I := I) (M := M) (p := γ t)
  obtain ⟨U, Vset, hUo, _, h0U, hIccV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hWopen hW
  have h0U' : (0 : ℝ) ∈ U := h0U rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo 0 h0U'
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs u hu t ht
  have hsmem : s ∈ Metric.ball (0 : ℝ) ε := hs
  have hmemU : u * s ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq] at hsmem ⊢
    have huabs : |u| ≤ 1 := by
      rw [abs_of_nonneg hu.1]
      exact hu.2
    rw [sub_zero, abs_mul]
    calc |u| * |s| ≤ 1 * |s| := mul_le_mul_of_nonneg_right huabs (abs_nonneg s)
      _ = |s| := one_mul _
      _ < ε := by simpa [sub_zero] using hsmem
  have hmemV : t ∈ Vset := hIccV ht
  have hprod : (u * s, t) ∈ U ×ˢ Vset := ⟨hmemU, hmemV⟩
  exact hUV hprod

/-- **Smoothness of a fixed slice of the exponential variation.**  If `s • V t` lies in the
exponential domain at every `t ∈ [0, 1]`, then `t ↦ exp_{γ t}(s • V t)` is `C³` on `[0, 1]`. -/
theorem contMDiffOn_exponentialVariation_of_mem_expDomain
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    {s : ℝ} (hs : ∀ t ∈ Icc (0 : ℝ) 1, s • V t ∈ TauCeti.Manifold.expDomain I M (γ t)) :
    ContMDiffOn 𝓘(ℝ) I 3 (fun t ↦ TauCeti.Manifold.exponentialVariation I γ V s t)
      (Icc (0 : ℝ) 1) := by
  let W : Set (ℝ × ℝ) :=
    {z | z.2 ∈ (univ : Set ℝ) ∧ z.1 • V z.2 ∈ TauCeti.Manifold.expDomain I M (γ z.2)}
  have hWopen : IsOpen W :=
    TauCeti.Manifold.isOpen_setOfPred_smul_mem_expDomain γ V isOpen_univ
      hVsmooth.continuous.continuousOn
  have hdiff : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3
      (fun z : ℝ × ℝ ↦ TauCeti.Manifold.exponentialVariation I γ V z.1 z.2) W :=
    TauCeti.Manifold.contMDiffOn_exponentialVariation (γ := γ) (V := V) (n := 3)
      hVsmooth.contMDiffOn
  intro t ht
  have hAt : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3
      (fun z : ℝ × ℝ ↦ TauCeti.Manifold.exponentialVariation I γ V z.1 z.2) (s, t) :=
    hdiff.contMDiffAt (hWopen.mem_nhds ⟨mem_univ _, hs t ht⟩)
  have hφ : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) 3 (fun r : ℝ ↦ (s, r)) t :=
    (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  exact (hAt.comp t hφ).contMDiffWithinAt

/-- **Continuity of a fixed slice of the exponential variation.**  If `s • V t` lies in the
exponential domain at every `t ∈ [0, 1]`, then `t ↦ exp_{γ t}(s • V t)` is continuous on
`[0, 1]`. -/
theorem continuousOn_exponentialVariation_of_mem_expDomain
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    {s : ℝ} (hs : ∀ t ∈ Icc (0 : ℝ) 1, s • V t ∈ TauCeti.Manifold.expDomain I M (γ t)) :
    ContinuousOn (fun t ↦ TauCeti.Manifold.exponentialVariation I γ V s t) (Icc (0 : ℝ) 1) :=
  (contMDiffOn_exponentialVariation_of_mem_expDomain hVsmooth hs).continuousOn

/-- The unit-interval representative of a curve `γ` as a continuous map. -/
private def curveLoop (γ : ℝ → M) (hγcont : ContinuousOn γ (Icc (0 : ℝ) 1)) :
    C(unitInterval, M) :=
  ⟨fun t : unitInterval => γ (t : ℝ),
    hγcont.comp_continuous continuous_subtypeVal (fun t => t.property)⟩

/-- The unit-interval representative of the exponential variation `F s` as a continuous map. -/
private def exponentialVariationLoop {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    {s : ℝ} (hs : ∀ t ∈ Icc (0 : ℝ) 1, s • V t ∈ TauCeti.Manifold.expDomain I M (γ t)) :
    C(unitInterval, M) :=
  ⟨fun t : unitInterval => TauCeti.Manifold.exponentialVariation I γ V s (t : ℝ),
    (continuousOn_exponentialVariation_of_mem_expDomain hVsmooth hs).comp_continuous
      continuous_subtypeVal (fun t => t.property)⟩

/-- Continuity of the homotopy `(u, t) ↦ F (u * s) t` on `[0, 1] × [0, 1]`. -/
private lemma continuousOn_exponentialVariation_mul
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    {s : ℝ} (hs' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (u * s) • V t ∈ TauCeti.Manifold.expDomain I M (γ t)) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      TauCeti.Manifold.exponentialVariation I γ V (p.1 * s) p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  let W : Set (ℝ × ℝ) :=
    {z | z.2 ∈ (univ : Set ℝ) ∧ z.1 • V z.2 ∈ TauCeti.Manifold.expDomain I M (γ z.2)}
  have hWopen : IsOpen W :=
    TauCeti.Manifold.isOpen_setOfPred_smul_mem_expDomain γ V isOpen_univ
      hVsmooth.continuous.continuousOn
  have hdiff : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3
      (fun z : ℝ × ℝ ↦ TauCeti.Manifold.exponentialVariation I γ V z.1 z.2) W :=
    TauCeti.Manifold.contMDiffOn_exponentialVariation (γ := γ) (V := V) (n := 3)
      hVsmooth.contMDiffOn
  intro p hp
  have hAt : ContinuousAt
      (fun z : ℝ × ℝ ↦ TauCeti.Manifold.exponentialVariation I γ V z.1 z.2) (p.1 * s, p.2) :=
    hdiff.continuousOn.continuousAt (hWopen.mem_nhds ⟨mem_univ _, hs' p.1 hp.1 p.2 hp.2⟩)
  have hφ : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 * s, p.2)) p :=
    ((continuous_fst.mul continuous_const).prodMk continuous_snd).continuousAt
  exact (hAt.comp' (f := fun p : ℝ × ℝ ↦ (p.1 * s, p.2)) hφ).continuousWithinAt

/-- Continuity of the exponential-variation homotopy on the unit square. -/
private lemma continuous_exponentialVariation_mul
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    {s : ℝ} (hs' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (u * s) • V t ∈ TauCeti.Manifold.expDomain I M (γ t)) :
    Continuous (fun p : unitInterval × unitInterval =>
      TauCeti.Manifold.exponentialVariation I γ V ((p.1 : ℝ) * s) (p.2 : ℝ)) := by
  have hsub : ∀ p : unitInterval × unitInterval,
      (((p.1 : unitInterval) : ℝ), ((p.2 : unitInterval) : ℝ)) ∈
        Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun p => ⟨p.1.property, p.2.property⟩
  have hfcont : Continuous (fun p : unitInterval × unitInterval =>
      (((p.1 : unitInterval) : ℝ), ((p.2 : unitInterval) : ℝ))) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd)
  exact (continuousOn_exponentialVariation_mul hVsmooth hs').comp_continuous hfcont hsub

/-- The homotopy `(u, t) ↦ exp_{γ t}((u * s) • V t)` joins the loop of `γ` to the loop of the
exponential variation `F s`, among loops satisfying the endpoint condition `p 0 = p 1`. -/
private lemma homotopicWith_loopOfClosedCurve_exponentialVariation
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hγcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hγ1 : γ 1 = γ 0)
    (hVend : hγ1 ▸ V 1 = V 0)
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    {s : ℝ} (hs : ∀ t ∈ Icc (0 : ℝ) 1, s • V t ∈ TauCeti.Manifold.expDomain I M (γ t))
    (hs' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (u * s) • V t ∈ TauCeti.Manifold.expDomain I M (γ t)) :
    (curveLoop γ hγcont).HomotopicWith (exponentialVariationLoop hVsmooth hs)
      (fun p => p 0 = p 1) := by
  let H : C(unitInterval × unitInterval, M) :=
    ⟨fun p : unitInterval × unitInterval =>
      TauCeti.Manifold.exponentialVariation I γ V ((p.1 : ℝ) * s) (p.2 : ℝ),
      continuous_exponentialVariation_mul hVsmooth hs'⟩
  refine ⟨{
    toFun := H
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    change TauCeti.Manifold.exponentialVariation I γ V
        (((0 : unitInterval) : ℝ) * s) ((t : unitInterval) : ℝ) = γ ((t : unitInterval) : ℝ)
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_mul,
      TauCeti.Manifold.exponentialVariation_zero]
  · intro t
    change TauCeti.Manifold.exponentialVariation I γ V
        (((1 : unitInterval) : ℝ) * s) ((t : unitInterval) : ℝ) =
      TauCeti.Manifold.exponentialVariation I γ V s ((t : unitInterval) : ℝ)
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_mul]
  · intro u
    change TauCeti.Manifold.exponentialVariation I γ V ((u : ℝ) * s)
        ((0 : unitInterval) : ℝ) =
      TauCeti.Manifold.exponentialVariation I γ V ((u : ℝ) * s)
        ((1 : unitInterval) : ℝ)
    simpa using exponentialVariation_apply_eq_of_endpoint hγ1 hVend ((u : ℝ) * s)

/-- **The exponential variation is a free homotopy through closed loops.**  Let `γ` be closed
(`hγ1 : γ 1 = γ 0`), `V` endpoint-periodic (`hVend : hγ1 ▸ V 1 = V 0`) with a `C³` lift, and assume
`(u * s) • V t ∈ expDomain` for all `u, t ∈ [0, 1]`.  Then the loop of the closed curve
`t ↦ exp_{γ t}(s • V t)` is joined to the loop of `γ` in the free loop space `C(Circle, M)`.

The joining homotopy is `(u, t) ↦ exp_{γ t}((u * s) • V t)`; it runs from `γ` at `u = 0` to the
curve of the exponential variation at `u = 1`, and each intermediate curve is closed by
`exponentialVariation_apply_eq_of_endpoint`. -/
theorem joined_loopOfClosedCurve_exponentialVariation
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hγcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hγ1 : γ 1 = γ 0)
    (hVend : hγ1 ▸ V 1 = V 0)
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    {s : ℝ} (hs : ∀ t ∈ Icc (0 : ℝ) 1, s • V t ∈ TauCeti.Manifold.expDomain I M (γ t))
    (hs' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (u * s) • V t ∈ TauCeti.Manifold.expDomain I M (γ t)) :
    Joined (loopOfClosedCurve γ hγcont hγ1.symm)
      (loopOfClosedCurve (fun t ↦ TauCeti.Manifold.exponentialVariation I γ V s t)
        (continuousOn_exponentialVariation_of_mem_expDomain hVsmooth hs)
        (exponentialVariation_apply_eq_of_endpoint hγ1 hVend s)) := by
  let f₀ : C(unitInterval, M) := curveLoop γ hγcont
  let f₁ : C(unitInterval, M) := exponentialVariationLoop hVsmooth hs
  have hf₀ : f₀ 0 = f₀ 1 := by simpa [f₀, curveLoop] using hγ1.symm
  have hf₁ : f₁ 0 = f₁ 1 := by
    simpa [f₁, exponentialVariationLoop] using
      exponentialVariation_apply_eq_of_endpoint hγ1 hVend s
  have hHom : f₀.HomotopicWith f₁ (fun p => p 0 = p 1) := by
    simpa only [f₀, f₁] using
      homotopicWith_loopOfClosedCurve_exponentialVariation hγcont hγ1 hVend hVsmooth hs hs'
  have hJoined : Joined (TauCeti.circleMapHomeomorphClosedUnitPath.symm ⟨f₀, hf₀⟩)
      (TauCeti.circleMapHomeomorphClosedUnitPath.symm ⟨f₁, hf₁⟩) := by
    have h := (ContinuousMap.homotopicWith_iff_joined (f := f₀) (g := f₁) hf₀ hf₁).mp hHom
    exact h.map (TauCeti.circleMapHomeomorphClosedUnitPath (Q := M)).symm.continuous
  simpa only [loopOfClosedCurve, f₀, f₁, curveLoop, exponentialVariationLoop] using hJoined

/-- **Eventual free homotopy through closed loops.**  If `γ` is closed and `V` is
endpoint-periodic with a `C³` lift along `γ`, then for all `s` near `0` the loop
`t ↦ exp_{γ t}(s • V t)` is a closed free loop freely homotopic to the loop of `γ`.

The loop `ℓ` returned is the loop of the exponential variation:
`ℓ (unitToCircle t) = exponentialVariation I γ V s t`, and `ℓ` is joined to
`loopOfClosedCurve γ` in `C(Circle, M)`. -/
theorem eventually_joined_exponentialVariation
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hγcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hγ1 : γ 1 = γ 0)
    (hVend : hγ1 ▸ V 1 = V 0)
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t))) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      ∃ ℓ : C(Circle, M),
        (∀ t : unitInterval, ℓ (TauCeti.unitToCircle t) =
          TauCeti.Manifold.exponentialVariation I γ V s (t : ℝ)) ∧
        Joined (loopOfClosedCurve γ hγcont hγ1.symm) ℓ := by
  filter_upwards [eventually_forall_smul_mem_expDomain (γ := γ) (V := V) hVsmooth] with s hs
  have hsmul : ∀ t ∈ Icc (0 : ℝ) 1, s • V t ∈ TauCeti.Manifold.expDomain I M (γ t) :=
    fun t ht => by simpa using hs 1 (by norm_num) t ht
  refine ⟨loopOfClosedCurve (fun t ↦ TauCeti.Manifold.exponentialVariation I γ V s t)
      (continuousOn_exponentialVariation_of_mem_expDomain hVsmooth hsmul)
      (exponentialVariation_apply_eq_of_endpoint hγ1 hVend s), ?_, ?_⟩
  · exact loopOfClosedCurve_unitToCircle _ _ _
  · exact joined_loopOfClosedCurve_exponentialVariation hγcont hγ1 hVend hVsmooth hsmul
      (fun u hu t ht => hs u hu t ht)

open TauCeti.Manifold in
/-- The normal part of `V` has nonnegative index form at a local length minimum of the exponential
variation. -/
private lemma indexForm_sub_starProjection_nonneg_of_isLocalMin_exponentialVariation
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hγ : TauCeti.Manifold.IsGeodesicCurve I γ)
    (hγ1 : γ 1 = γ 0)
    (hvel : TauCeti.Manifold.curveVelocityLift I γ 0 =
      TauCeti.Manifold.curveVelocityLift I γ 1)
    (hvelne : ∀ t, TauCeti.Manifold.curveVelocity I γ t ≠ 0)
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    (hVend : hγ1 ▸ V 1 = V 0)
    (hmin : IsLocalMin (fun s ↦ Manifold.pathELength I
      (TauCeti.Manifold.exponentialVariation I γ V s) 0 1) 0) :
    0 ≤ TauCeti.Manifold.indexForm I γ
      (fun t ↦ V t - (ℝ ∙ TauCeti.Manifold.curveVelocity I γ t).starProjection (V t))
      (fun t ↦ V t - (ℝ ∙ TauCeti.Manifold.curveVelocity I γ t).starProjection (V t)) 0 1 := by
  -- The geodesic `γ` is a geodesic on the open interval `(0, 1)`.
  have hγIoo : TauCeti.Manifold.IsGeodesicCurveOn I γ (Ioo (0 : ℝ) 1) :=
    (TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).2
      ⟨hγ.contMDiff.contMDiffOn, fun t _ ↦ hγ.acceleration_eq_zero t⟩
  -- The constant speed `C = ‖γ'(0)‖` is positive.
  let C : ℝ := ‖TauCeti.Manifold.curveVelocity I γ 0‖
  have hC : 0 < C := norm_pos_iff.mpr (hvelne 0)
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖TauCeti.Manifold.curveVelocity I γ t‖ = C :=
    fun t _ ↦ (hγ.norm_curveVelocity_eq 0 t).symm
  -- The exponential variation is a `C³` closed-loop variation of `γ` with variation field `V`.
  have h :=
    indexForm_sub_starProjection_nonneg_of_isLocalMin_pathELength_of_curveVelocityLift_eq
      (a := (0 : ℝ)) (b := 1) (F := TauCeti.Manifold.exponentialVariation I γ V) (by norm_num)
      (fun t _ ↦ TauCeti.Manifold.contMDiffAt_exponentialVariation_zero γ V (hVsmooth t))
      (by rw [TauCeti.Manifold.exponentialVariation_zero]; exact hγIoo)
      hC
      (by rw [TauCeti.Manifold.exponentialVariation_zero]; exact hspeed)
      (Eventually.of_forall (fun s ↦ exponentialVariation_apply_eq_of_endpoint hγ1 hVend s))
      (by rw [TauCeti.Manifold.exponentialVariation_zero]; exact hvel)
      hmin
  rw [TauCeti.Manifold.exponentialVariation_zero] at h
  simpa only [TauCeti.Manifold.variationField_exponentialVariation_eq] using h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- If `V` is orthogonal to the curve velocity, its projection onto the velocity line is zero. -/
private lemma sub_starProjection_eq_of_inner_eq_zero
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hVnormal : ∀ t, inner ℝ (V t) (TauCeti.Manifold.curveVelocity I γ t) = 0) :
    (fun t ↦ V t - (ℝ ∙ TauCeti.Manifold.curveVelocity I γ t).starProjection (V t)) = V := by
  funext t
  rw [Submodule.starProjection_singleton,
    real_inner_comm (V t) (TauCeti.Manifold.curveVelocity I γ t), hVnormal t,
    zero_div, zero_smul, sub_zero]

open TauCeti.Manifold in
/-- **The second-variation contradiction for a minimizing closed geodesic.**

Let `γ : ℝ → M` be a nonconstant all-time geodesic (`hγ`), closed at the endpoints (`hγ1`), with
matching endpoint velocity lifts (`hvel`) and nowhere-zero velocity (`hvelne`).  Let `V` be a
parallel normal field along `γ`, smooth to order `3` (in fact `C³` is all the second variation
needs; `C^∞` or any higher order suffices), nowhere zero, and periodic at the endpoints in the
dependent sense `hVend : hγ1 ▸ V 1 = V 0` (equivalently, periodic in the total space of the
tangent bundle).  If the sectional curvature is positive on every linearly independent pair of
tangent vectors (`hK`), and the exponential variation `F s t = exp_{γ t}(s • V t)` has a local
minimum of length at `s = 0` (`hmin`), then `False`.

The proof applies
`indexForm_sub_starProjection_nonneg_of_isLocalMin_pathELength_of_curveVelocityLift_eq`
to the closed exponential variation to obtain `0 ≤ indexForm I γ V V 0 1` (the field is normal,
so its normal part is itself), and contradicts
`TauCeti.Manifold.indexForm_neg_of_parallel_normal`.

The smoothness hypothesis `hVsmooth` is global `C³`; the parallel, normal and nonzero hypotheses
are global as well.  They are what
`TauCeti.Manifold.indexForm_neg_of_parallel_normal` consumes, and a global parallel field
produced from a parallel frame along an all-time geodesic has all of them. -/
theorem false_of_isLocalMin_of_parallel_periodic_normal
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hγ : TauCeti.Manifold.IsGeodesicCurve I γ)
    (hγ1 : γ 1 = γ 0)
    (hvel : TauCeti.Manifold.curveVelocityLift I γ 0 =
      TauCeti.Manifold.curveVelocityLift I γ 1)
    (hvelne : ∀ t, TauCeti.Manifold.curveVelocity I γ t ≠ 0)
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    (hVpar : ∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0)
    (hVnormal : ∀ t, inner ℝ (V t) (TauCeti.Manifold.curveVelocity I γ t) = 0)
    (hVne : ∀ t, V t ≠ 0)
    (hVend : hγ1 ▸ V 1 = V 0)
    (hK : ∀ x (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      0 < inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v v) u)
    (hmin : IsLocalMin (fun s ↦ Manifold.pathELength I
      (TauCeti.Manifold.exponentialVariation I γ V s) 0 1) 0) :
    False := by
  -- Since `V` is normal, its normal part is `V` itself.
  have hproj := sub_starProjection_eq_of_inner_eq_zero (γ := γ) (V := V) hVnormal
  have hnonnegV : 0 ≤ TauCeti.Manifold.indexForm I γ V V 0 1 := by
    simpa only [hproj] using
      indexForm_sub_starProjection_nonneg_of_isLocalMin_exponentialVariation hγ hγ1 hvel hvelne
        hVsmooth hVend hmin
  -- The parallel normal field gives a strictly negative index-form direction.
  have hneg : TauCeti.Manifold.indexForm I γ V V 0 1 < 0 :=
    indexForm_neg_of_parallel_normal (a := (0 : ℝ)) (b := 1) (by norm_num)
      (hVsmooth.of_le (by norm_num)) hVpar hVnormal hVne hvelne hK
  linarith

/-- **Length-minimality form of the contradiction.**  The hypothesis `hmin` asks only that all
nearby curves `F s` of the exponential variation are at least as long as `γ`:
`pathELength I γ 0 1 ≤ pathELength I (exponentialVariation I γ V s) 0 1` for `s` near `0`.

This is exactly what local length minimality of `γ` in its free homotopy class yields: by
`eventually_joined_exponentialVariation`, every `F s` (for small `s`) is a closed loop freely
homotopic to `γ`, so an ambient length minimizer in the free homotopy class cannot be shorter.  The
present theorem isolates that single length inequality as the only minimality input. -/
theorem false_of_length_le_of_parallel_periodic_normal
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hγ : TauCeti.Manifold.IsGeodesicCurve I γ) (hγ1 : γ 1 = γ 0)
    (hvel : TauCeti.Manifold.curveVelocityLift I γ 0 =
      TauCeti.Manifold.curveVelocityLift I γ 1)
    (hvelne : ∀ t, TauCeti.Manifold.curveVelocity I γ t ≠ 0)
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3 (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    (hVpar : ∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0)
    (hVnormal : ∀ t, inner ℝ (V t) (TauCeti.Manifold.curveVelocity I γ t) = 0)
    (hVne : ∀ t, V t ≠ 0) (hVend : hγ1 ▸ V 1 = V 0)
    (hK : ∀ x (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      0 < inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v v) u)
    (hmin : ∀ᶠ s in 𝓝 (0 : ℝ), Manifold.pathELength I γ 0 1 ≤
      Manifold.pathELength I (TauCeti.Manifold.exponentialVariation I γ V s) 0 1) :
    False :=
  false_of_isLocalMin_of_parallel_periodic_normal hγ hγ1 hvel hvelne hVsmooth hVpar hVnormal hVne
    hVend hK (by
      rw [IsLocalMin, IsMinFilter, TauCeti.Manifold.exponentialVariation_zero]
      exact hmin)

end TauCeti.Manifold

namespace TauCeti.Manifold

/-! ### Length minimality in the free homotopy class

The following theorem is stated with `[PseudoEMetricSpace M]` (and no separate `TopologicalSpace M`
instance), so that the topology of `M` is the one induced by its extended metric; this is what
`eVariationOn` and `TauCeti.Manifold.eVariationOn_eq_pathELength` expect. -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoEMetricSpace M] [T2Space M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsRiemannianManifold I M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On `[0, 1]`, the total variation of the exponential variation equals its Riemannian path
length. -/
private lemma eVariationOn_exponentialVariation_eq_pathELength
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    {s : ℝ} (hs : ∀ t ∈ Icc (0 : ℝ) 1, s • V t ∈ TauCeti.Manifold.expDomain I M (γ t)) :
    eVariationOn (fun t : unitInterval =>
        TauCeti.Manifold.exponentialVariation I γ V s (t : ℝ)) univ =
      Manifold.pathELength I (TauCeti.Manifold.exponentialVariation I γ V s) 0 1 := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hcomp : eVariationOn (fun t : unitInterval =>
        TauCeti.Manifold.exponentialVariation I γ V s (t : ℝ)) univ =
      eVariationOn (fun t : ℝ =>
        TauCeti.Manifold.exponentialVariation I γ V s t) (Icc (0 : ℝ) 1) := by
    have h := eVariationOn.comp_eq_of_monotoneOn
      (f := fun t : ℝ => TauCeti.Manifold.exponentialVariation I γ V s t)
      (t := (univ : Set unitInterval)) (φ := fun t : unitInterval => (t : ℝ))
      (fun _ _ _ _ hxy => hxy)
    have himg : (fun t : unitInterval => (t : ℝ)) '' (univ : Set unitInterval) =
        Icc (0 : ℝ) 1 := by
      rw [Set.image_univ, Subtype.range_coe_subtype]
      rfl
    rw [himg] at h
    rw [show (fun t : unitInterval =>
          TauCeti.Manifold.exponentialVariation I γ V s (t : ℝ)) =
        (fun t : ℝ => TauCeti.Manifold.exponentialVariation I γ V s t) ∘
          (fun t : unitInterval => (t : ℝ)) from rfl]
    exact h
  have hFsC1 : ContMDiffOn 𝓘(ℝ) I 1 (fun t : ℝ =>
      TauCeti.Manifold.exponentialVariation I γ V s t) (Icc (0 : ℝ) 1) :=
    (contMDiffOn_exponentialVariation_of_mem_expDomain hVsmooth hs).of_le (by norm_num)
  have hpath : eVariationOn (fun t : ℝ =>
        TauCeti.Manifold.exponentialVariation I γ V s t) (Icc (0 : ℝ) 1) =
      Manifold.pathELength I (TauCeti.Manifold.exponentialVariation I γ V s) 0 1 :=
    TauCeti.Manifold.eVariationOn_eq_pathELength (I := I) (M := M) hFsC1
  rw [hcomp, hpath]

omit [IsRiemannianManifold I M] in
/-- For small `s`, the loop of the exponential variation `F s` is at least as long as `γ` in the
total-variation sense. -/
private lemma eventually_pathELength_le_eVariationOn_exponentialVariation
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hγcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hγ1 : γ 1 = γ 0)
    (hVend : hγ1 ▸ V 1 = V 0)
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    (hmin : ∀ ⦃ℓ : C(Circle, M)⦄,
      Joined (loopOfClosedCurve γ hγcont hγ1.symm) ℓ →
      Manifold.pathELength I γ 0 1 ≤
        eVariationOn (fun t : unitInterval => ℓ (TauCeti.unitToCircle t)) univ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), Manifold.pathELength I γ 0 1 ≤
      eVariationOn (fun t : unitInterval =>
        TauCeti.Manifold.exponentialVariation I γ V s (t : ℝ)) univ := by
  filter_upwards [eventually_joined_exponentialVariation hγcont hγ1 hVend hVsmooth] with s hjoin
  obtain ⟨ℓ, hℓval, hℓjoined⟩ := hjoin
  have hle : Manifold.pathELength I γ 0 1 ≤
      eVariationOn (fun t : unitInterval => ℓ (TauCeti.unitToCircle t)) univ :=
    hmin hℓjoined
  have hℓeq : (fun t : unitInterval => ℓ (TauCeti.unitToCircle t)) =
      (fun t : unitInterval => TauCeti.Manifold.exponentialVariation I γ V s (t : ℝ)) := by
    funext t
    exact hℓval t
  rwa [hℓeq] at hle

/-- **Contradiction from length minimality in the free homotopy class.**  The hypothesis `hmin`
says that `γ` is no longer than every free loop in its free homotopy class: every loop
`ℓ : C(Circle, M)` joined to the loop of `γ` in `C(Circle, M)` has total variation at least
`pathELength I γ 0 1`, where the length of `ℓ` is measured by
`eVariationOn (fun t : unitInterval => ℓ (unitToCircle t)) univ`.  This is the form produced by a
shortest-loop minimizer in a free homotopy class.

The exponential variation `F s` is a closed loop for all `s` and is freely homotopic to `γ` for
small `s` by `eventually_joined_exponentialVariation`; since it is `C³` on `[0, 1]`, its total
variation equals its Riemannian path length (`TauCeti.Manifold.eVariationOn_eq_pathELength`), so
`hmin` gives `pathELength I γ 0 1 ≤ pathELength I (F s) 0 1` near `0`, and the result follows from
`false_of_length_le_of_parallel_periodic_normal`.  The `hγcont` hypothesis is `ContinuousOn γ
(Icc 0 1)`; for a geodesic it is `hγ.contMDiff.continuous.continuousOn`. -/
theorem false_of_freeLoop_length_min
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hγ : TauCeti.Manifold.IsGeodesicCurve I γ)
    (hγcont : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hγ1 : γ 1 = γ 0)
    (hvel : TauCeti.Manifold.curveVelocityLift I γ 0 =
      TauCeti.Manifold.curveVelocityLift I γ 1)
    (hvelne : ∀ t, TauCeti.Manifold.curveVelocity I γ t ≠ 0)
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    (hVpar : ∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0)
    (hVnormal : ∀ t, inner ℝ (V t) (TauCeti.Manifold.curveVelocity I γ t) = 0)
    (hVne : ∀ t, V t ≠ 0)
    (hVend : hγ1 ▸ V 1 = V 0)
    (hK : ∀ x (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      0 < inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v v) u)
    (hmin : ∀ ⦃ℓ : C(Circle, M)⦄,
      Joined (loopOfClosedCurve γ hγcont hγ1.symm) ℓ →
      Manifold.pathELength I γ 0 1 ≤
        eVariationOn (fun t : unitInterval => ℓ (TauCeti.unitToCircle t)) univ) :
    False := by
  refine false_of_length_le_of_parallel_periodic_normal hγ hγ1 hvel hvelne hVsmooth
    hVpar hVnormal hVne hVend hK ?_
  filter_upwards [eventually_pathELength_le_eVariationOn_exponentialVariation hγcont hγ1
      hVend hVsmooth hmin,
    eventually_forall_smul_mem_expDomain (γ := γ) (V := V) hVsmooth] with s hle hs
  have hsmul : ∀ t ∈ Icc (0 : ℝ) 1, s • V t ∈ TauCeti.Manifold.expDomain I M (γ t) :=
    fun t ht => by simpa using hs 1 (by norm_num) t ht
  rwa [eVariationOn_exponentialVariation_eq_pathELength hVsmooth hsmul] at hle

end TauCeti.Manifold
