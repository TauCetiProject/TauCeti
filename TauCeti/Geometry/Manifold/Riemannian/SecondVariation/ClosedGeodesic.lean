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
public import TauCeti.Topology.Circle.Loop
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation
import TauCeti.Topology.Path.Basic

/-!
# Second-variation contradiction from a parallel normal field

This file combines the negative index-form direction of
`TauCeti.Geometry.Manifold.Riemannian.IndexForm.Negative` with the second variation of length
of a smoothly closed geodesic from TauCeti. The resulting conditional contradiction is the
closed-geodesic second-variation step: a nonconstant geodesic with a nonzero parallel normal field
cannot have its exponential variation locally minimal in length when the sectional curvature is
positive. The homotopy and shortest-loop results add closedness and endpoint periodicity.

## Main results

* `TauCeti.Manifold.eventually_joined_exponentialVariation`: for small `s`, the closed loop
  of the exponential variation `F s` is joined to the loop of `γ` in `C(Circle, M)`, i.e. the
  exponential variation is a free homotopy through closed loops.  This is what turns local length
  minimality in the free homotopy class into the length inequality required by the second variation.
* `TauCeti.Manifold.false_of_isLocalMin_of_parallel_normal`: the contradiction for a
  nonconstant geodesic with a parallel normal field, assuming the exponential variation has a
  local minimum of length at `s = 0`.
* `TauCeti.Manifold.false_of_freeLoop_length_min`: the contradiction from the shortest-loop
  minimizer hypothesis itself: `γ` is no longer than every free loop in its free homotopy class,
  measured by the total variation of unit-interval representatives.

## Conventions on hypotheses

* `hγ : IsGeodesicCurve I γ` is an all-time geodesic and `hvelne : ∀ t, curveVelocity I γ t ≠ 0`
  is nonconstancy. Closedness `hγ1 : γ 1 = γ 0` and endpoint periodicity `hVend` are used only by
  the homotopy and free-loop results, not by `false_of_isLocalMin_of_parallel_normal`.
* `V : ∀ t, TangentSpace I (γ t)` is a global field along `γ`, smooth to order `3` (order `3` is
  all that the second variation needs; `C^∞` suffices), parallel (`alongCurve ... = 0`), normal to
  the velocity, and nowhere zero. For the homotopy and free-loop results it is additionally
  endpoint-periodic in the dependent tangent-space sense `hVend : hγ1 ▸ V 1 = V 0`, where
  `hγ1 ▸ V 1` transports `V 1 ∈ TangentSpace I (γ 1)` along `hγ1 : γ 1 = γ 0` to
  `TangentSpace I (γ 0)`; equivalently, `V` is periodic in the total space of the tangent bundle:
  `TotalSpace.mk' E (γ 0) (V 0) = TotalSpace.mk' E (γ 1) (V 1)`.
* `hK` is positivity of the sectional curvature on every linearly independent pair of tangent
  vectors, in the curvature convention of `TauCeti.Manifold.indexForm`.

## References

* J. Milnor, *Morse Theory*, Princeton University Press, 1963, Part II (second variation of
  length and the index form).
* R. L. Bishop, *Riemannian Geometry*, arXiv:1303.5390v2, §7 (closed-geodesic second variation in
  Synge's theorem).
-/

public section

open Bundle CovariantDerivative Filter Set TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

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
  intro p hp
  have hAt : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3
      (fun z : ℝ × ℝ ↦ TauCeti.Manifold.exponentialVariation I γ V z.1 z.2)
      (p.1 * s, p.2) :=
    TauCeti.Manifold.contMDiffAt_exponentialVariation (γ := γ) (V := V)
      (s := p.1 * s) (t := p.2) (hVsmooth p.2) (hs' p.1 hp.1 p.2 hp.2)
  have hφ : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 * s, p.2)) p :=
    ((continuous_fst.mul continuous_const).prodMk continuous_snd).continuousAt
  exact (ContinuousAt.comp (f := fun p : ℝ × ℝ ↦ (p.1 * s, p.2))
    hAt.continuousAt hφ).continuousWithinAt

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

omit [I.Boundaryless] [T2Space M] in
/-- The `u = 1` specialisation of a uniform exponential-domain bound. -/
theorem smul_mem_expDomain_of_forall_unitInterval {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    {s : ℝ} (hs : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (u * s) • V t ∈ TauCeti.Manifold.expDomain I M (γ t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, s • V t ∈ TauCeti.Manifold.expDomain I M (γ t) :=
  fun t ht => by simpa using hs 1 (by norm_num) t ht

/-- On the unit interval, a fixed slice of the exponential variation is `C^3`. -/
theorem contMDiffOn_exponentialVariation_Icc {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    {s : ℝ} (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, s • V t ∈ TauCeti.Manifold.expDomain I M (γ t)) :
    ContMDiffOn 𝓘(ℝ) I 3 (fun t ↦ TauCeti.Manifold.exponentialVariation I γ V s t)
      (Icc (0 : ℝ) 1) :=
  contMDiffOn_exponentialVariation_of_mem_expDomain (n := 3) (S := Icc (0 : ℝ) 1)
    (fun t _ ↦ hVsmooth t) hs

/-- The homotopy `(u, t) ↦ exp_{γ t}((u * s) • V t)` joins the loop of `γ` to the loop of the
exponential variation `F s`, among loops satisfying the endpoint condition `p 0 = p 1`. -/
private lemma homotopicWith_loopOfClosedCurve_exponentialVariation
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hγcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hγ1 : γ 1 = γ 0)
    (hVend : hγ1 ▸ V 1 = V 0)
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    {s : ℝ} (hs' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (u * s) • V t ∈ TauCeti.Manifold.expDomain I M (γ t)) :
    (Path.ofLine hγcont (rfl : γ 0 = γ 0) hγ1).toContinuousMap.HomotopicWith
      (Path.ofLine
        ((contMDiffOn_exponentialVariation_Icc hVsmooth
          (smul_mem_expDomain_of_forall_unitInterval hs')).continuousOn)
        (rfl : TauCeti.Manifold.exponentialVariation I γ V s 0 =
          TauCeti.Manifold.exponentialVariation I γ V s 0)
        (exponentialVariation_apply_eq_of_eq hγ1 hVend s)).toContinuousMap
      (fun p => p 0 = p 1) := by
  let H : C(unitInterval × unitInterval, M) :=
    ⟨fun p : unitInterval × unitInterval =>
      TauCeti.Manifold.exponentialVariation I γ V ((p.1 : ℝ) * s) (p.2 : ℝ),
      continuous_exponentialVariation_mul hVsmooth hs'⟩
  have hH_apply (p : unitInterval × unitInterval) :
      H p = TauCeti.Manifold.exponentialVariation I γ V ((p.1 : ℝ) * s) (p.2 : ℝ) := rfl
  refine ⟨{
    toFun := H
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    rw [hH_apply (0, t)]
    simp [Path.ofLine_apply]
  · intro t
    rw [hH_apply (1, t)]
    simp [Path.ofLine_apply]
  · intro u
    -- The component maps are `H (u, ·)`; expose their endpoint values before rewriting.
    change H (u, 0) = H (u, 1)
    rw [hH_apply (u, 0), hH_apply (u, 1)]
    simpa only [exponentialVariation_apply, Set.Icc.coe_zero, Set.Icc.coe_one] using
      (exponentialVariation_apply_eq_of_eq hγ1 hVend ((u : ℝ) * s)).symm

/-- **The exponential variation is a free homotopy through closed loops.**  Let `γ` be closed
(`hγ1 : γ 1 = γ 0`), `V` endpoint-periodic (`hVend : hγ1 ▸ V 1 = V 0`) with a `C³` lift, and assume
`(u * s) • V t ∈ expDomain` for all `u, t ∈ [0, 1]`.  Then the loop of the closed curve
`t ↦ exp_{γ t}(s • V t)` is joined to the loop of `γ` in the free loop space `C(Circle, M)`.

The joining homotopy is `(u, t) ↦ exp_{γ t}((u * s) • V t)`; it runs from `γ` at `u = 0` to the
curve of the exponential variation at `u = 1`, and each intermediate curve is closed by
`exponentialVariation_apply_eq_of_eq`. -/
theorem joined_loopOfClosedCurve_exponentialVariation
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hγcont : ContinuousOn γ (Icc (0 : ℝ) 1)) (hγ1 : γ 1 = γ 0)
    (hVend : hγ1 ▸ V 1 = V 0)
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    {s : ℝ} (hs' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (u * s) • V t ∈ TauCeti.Manifold.expDomain I M (γ t)) :
    Joined (loopOfClosedCurve γ hγcont hγ1)
      (loopOfClosedCurve (fun t ↦ TauCeti.Manifold.exponentialVariation I γ V s t)
        ((contMDiffOn_exponentialVariation_Icc hVsmooth
          (smul_mem_expDomain_of_forall_unitInterval hs')).continuousOn)
        (exponentialVariation_apply_eq_of_eq hγ1 hVend s)) := by
  have hsmul := smul_mem_expDomain_of_forall_unitInterval hs'
  have hC3 := contMDiffOn_exponentialVariation_Icc hVsmooth hsmul
  let p₀ : Path (γ 0) (γ 0) := Path.ofLine hγcont rfl hγ1
  let p₁ : Path (TauCeti.Manifold.exponentialVariation I γ V s 0)
      (TauCeti.Manifold.exponentialVariation I γ V s 0) :=
    Path.ofLine hC3.continuousOn rfl
      (exponentialVariation_apply_eq_of_eq hγ1 hVend s)
  have hHom : p₀.toContinuousMap.HomotopicWith p₁.toContinuousMap (fun p => p 0 = p 1) :=
    homotopicWith_loopOfClosedCurve_exponentialVariation hγcont hγ1 hVend hVsmooth hs'
  have hJoined : Joined p₀.toCircle p₁.toCircle :=
    (Path.joined_toCircle_iff_homotopicWith p₀ p₁).mpr hHom
  have hp₀ : p₀.toCircle = loopOfClosedCurve γ hγcont hγ1 :=
    eq_loopOfClosedCurve_of_eqOn_unitToCircle hγcont hγ1 (fun t ↦ by
      simp [p₀])
  have hp₁ : p₁.toCircle =
      loopOfClosedCurve (fun t ↦ TauCeti.Manifold.exponentialVariation I γ V s t)
        hC3.continuousOn
        (exponentialVariation_apply_eq_of_eq hγ1 hVend s) :=
    eq_loopOfClosedCurve_of_eqOn_unitToCircle
      hC3.continuousOn
      (exponentialVariation_apply_eq_of_eq hγ1 hVend s) (fun t ↦ by
        simp [p₁])
  simpa only [hp₀, hp₁] using hJoined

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
        Joined (loopOfClosedCurve γ hγcont hγ1) ℓ := by
  filter_upwards [eventually_forall_unitInterval_smul_mem_expDomain (γ := γ) (V := V)
    (a := (0 : ℝ)) (b := 1) (hVsmooth.continuous.continuousOn)] with s hs
  have hsmul : ∀ t ∈ Icc (0 : ℝ) 1, s • V t ∈ TauCeti.Manifold.expDomain I M (γ t) :=
    smul_mem_expDomain_of_forall_unitInterval hs
  have hC3 := contMDiffOn_exponentialVariation_Icc hVsmooth hsmul
  refine ⟨loopOfClosedCurve (fun t ↦ TauCeti.Manifold.exponentialVariation I γ V s t)
      hC3.continuousOn
      (exponentialVariation_apply_eq_of_eq hγ1 hVend s), ?_, ?_⟩
  · exact loopOfClosedCurve_unitToCircle _ _ _
  · exact joined_loopOfClosedCurve_exponentialVariation hγcont hγ1 hVend hVsmooth hs

open TauCeti.Manifold in
/-- **The second-variation contradiction for a nonconstant geodesic with a parallel normal field.**

Let `γ : ℝ → M` be a nonconstant all-time geodesic (`hγ`) with nonzero initial velocity (`hvelne`).
Let `V` be a parallel normal field along `γ`, smooth to order `3` (in fact `C³` is all the second
variation needs; `C^∞` or any higher order suffices), and nowhere zero.  If the sectional
curvature is positive on every linearly independent pair of tangent vectors (`hK`), and the
exponential variation `F s t = exp_{γ t}(s • V t)` has a local minimum of length at `s = 0`
(`hmin`), then `False`. The smoothness hypothesis `hVsmooth` is global `C³`; the parallel, normal,
nonzero and curvature hypotheses are only needed on `[0, 1]`. -/
theorem false_of_isLocalMin_of_parallel_normal
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hγ : TauCeti.Manifold.IsGeodesicCurve I γ)
    (hvelne : TauCeti.Manifold.curveVelocity I γ 0 ≠ 0)
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    (hVpar : ∀ t ∈ Icc (0 : ℝ) 1, alongCurve (leviCivitaConnection I M) γ V t = 0)
    (hVnormal : ∀ t ∈ Icc (0 : ℝ) 1,
      inner ℝ (V t) (TauCeti.Manifold.curveVelocity I γ t) = 0)
    (hVne : ∀ t ∈ Icc (0 : ℝ) 1, V t ≠ 0)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : TangentSpace I (γ t),
      LinearIndependent ℝ ![u, v] →
        0 < inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) u v v) u)
    (hmin : IsLocalMin (fun s ↦ Manifold.pathELength I
      (TauCeti.Manifold.exponentialVariation I γ V s) 0 1) 0) :
    False := by
  -- The exponential variation gives `0 ≤ indexForm I γ V V 0 1`, since `V` is normal and
  -- `hmin` is a local minimality assumption; `indexForm_neg_of_parallel_normal` gives the
  -- opposite inequality.
  -- Since `V` is normal on `[0, 1]`, its normal part is `V` itself there.
  have hproj : ∀ t ∈ uIoo (0 : ℝ) 1,
      V t - (ℝ ∙ TauCeti.Manifold.curveVelocity I γ t).starProjection (V t) = V t := by
    intro t ht
    rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [Submodule.starProjection_singleton,
      real_inner_comm (V t) (TauCeti.Manifold.curveVelocity I γ t),
      hVnormal t (Ioo_subset_Icc_self ht), zero_div, zero_smul, sub_zero]
  have hγIoo : TauCeti.Manifold.IsGeodesicCurveOn I γ (Ioo (0 : ℝ) 1) :=
    (TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).2
      ⟨hγ.contMDiff.contMDiffOn, fun t _ ↦ hγ.acceleration_eq_zero t⟩
  have hvelne_all : ∀ t, TauCeti.Manifold.curveVelocity I γ t ≠ 0 :=
    fun t ↦ hγ.curveVelocity_ne_zero hvelne
  let C : ℝ := ‖TauCeti.Manifold.curveVelocity I γ 0‖
  have hC : 0 < C := norm_pos_iff.mpr hvelne
  have hspeed : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖TauCeti.Manifold.curveVelocity I γ t‖ = C :=
    fun t _ ↦ (hγ.norm_curveVelocity_eq 0 t).symm
  have hnonnegV : 0 ≤ TauCeti.Manifold.indexForm I γ V V 0 1 := by
    have hcongr : TauCeti.Manifold.indexForm I γ
        (fun t ↦ V t - (ℝ ∙ TauCeti.Manifold.curveVelocity I γ t).starProjection (V t))
        (fun t ↦ V t - (ℝ ∙ TauCeti.Manifold.curveVelocity I γ t).starProjection (V t)) 0 1 =
        TauCeti.Manifold.indexForm I γ V V 0 1 :=
      TauCeti.Manifold.indexForm_congr (by intro t _; rfl)
        (fun t ht ↦ heq_of_eq (hproj t ht)) (fun t ht ↦ heq_of_eq (hproj t ht))
    rw [← hcongr]
    exact indexForm_sub_starProjection_nonneg_of_isLocalMin_pathELength_exponentialVariation
      (a := (0 : ℝ)) (b := 1) (by norm_num) (hVsmooth.contMDiffOn) hγIoo hC hspeed hmin
  -- The parallel normal field gives a strictly negative index-form direction.
  have hneg : TauCeti.Manifold.indexForm I γ V V 0 1 < 0 :=
    indexForm_neg_of_parallel_normal (a := (0 : ℝ)) (b := 1) (by norm_num)
      (hVsmooth.of_le (by norm_num)) hVpar hVnormal hVne
      (fun t _ ↦ hvelne_all t) hK
  linarith

/-- **Length-minimality form of the contradiction.**  The hypothesis `hmin` asks only that all
nearby curves `F s` of the exponential variation are at least as long as `γ`:
`pathELength I γ 0 1 ≤ pathELength I (exponentialVariation I γ V s) 0 1` for `s` near `0`.

This is exactly what local length minimality of `γ` in its free homotopy class yields: by
`eventually_joined_exponentialVariation`, every `F s` (for small `s`) is a closed loop freely
homotopic to `γ`, so an ambient length minimizer in the free homotopy class cannot be shorter.  The
present theorem isolates that single length inequality as the only minimality input. -/
private theorem false_of_length_le_of_parallel_normal
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hγ : TauCeti.Manifold.IsGeodesicCurve I γ)
    (hvelne : TauCeti.Manifold.curveVelocity I γ 0 ≠ 0)
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3 (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    (hVpar : ∀ t ∈ Icc (0 : ℝ) 1, alongCurve (leviCivitaConnection I M) γ V t = 0)
    (hVnormal : ∀ t ∈ Icc (0 : ℝ) 1,
      inner ℝ (V t) (TauCeti.Manifold.curveVelocity I γ t) = 0)
    (hVne : ∀ t ∈ Icc (0 : ℝ) 1, V t ≠ 0)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : TangentSpace I (γ t),
      LinearIndependent ℝ ![u, v] →
        0 < inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) u v v) u)
    (hmin : ∀ᶠ s in 𝓝 (0 : ℝ), Manifold.pathELength I γ 0 1 ≤
      Manifold.pathELength I (TauCeti.Manifold.exponentialVariation I γ V s) 0 1) :
    False :=
  false_of_isLocalMin_of_parallel_normal hγ hvelne hVsmooth hVpar hVnormal hVne
    hK (by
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
      rw [Set.image_univ]
      simpa [unitInterval] using (Subtype.range_coe (s := unitInterval))
    simpa only [Function.comp_def, himg] using h
  have hFsC1 : ContMDiffOn 𝓘(ℝ) I 1 (fun t : ℝ =>
      TauCeti.Manifold.exponentialVariation I γ V s t) (Icc (0 : ℝ) 1) :=
    (contMDiffOn_exponentialVariation_Icc hVsmooth hs).of_le (by norm_num)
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
      Joined (loopOfClosedCurve γ hγcont hγ1) ℓ →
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
shortest-loop minimizer in a free homotopy class. -/
theorem false_of_freeLoop_length_min
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hγ : TauCeti.Manifold.IsGeodesicCurve I γ)
    (hγ1 : γ 1 = γ 0)
    (hvelne : TauCeti.Manifold.curveVelocity I γ 0 ≠ 0)
    (hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)))
    (hVpar : ∀ t ∈ Icc (0 : ℝ) 1, alongCurve (leviCivitaConnection I M) γ V t = 0)
    (hVnormal : ∀ t ∈ Icc (0 : ℝ) 1,
      inner ℝ (V t) (TauCeti.Manifold.curveVelocity I γ t) = 0)
    (hVne : ∀ t ∈ Icc (0 : ℝ) 1, V t ≠ 0)
    (hVend : hγ1 ▸ V 1 = V 0)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : TangentSpace I (γ t),
      LinearIndependent ℝ ![u, v] →
        0 < inner ℝ ((leviCivitaConnection I M).curvatureTensor (γ t) u v v) u)
    (hmin : ∀ ⦃ℓ : C(Circle, M)⦄,
      Joined (loopOfClosedCurve γ hγ.contMDiff_infty.continuous.continuousOn hγ1) ℓ →
      Manifold.pathELength I γ 0 1 ≤
        eVariationOn (fun t : unitInterval => ℓ (TauCeti.unitToCircle t)) univ) :
    False := by
  -- For small `s`, `F s` is a closed loop freely homotopic to `γ`, and its total variation
  -- equals its Riemannian path length; `hmin` then gives the path-length inequality.
  have hγcont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    hγ.contMDiff_infty.continuous.continuousOn
  refine false_of_length_le_of_parallel_normal hγ hvelne hVsmooth
    hVpar hVnormal hVne hK ?_
  filter_upwards [eventually_pathELength_le_eVariationOn_exponentialVariation hγcont hγ1
      hVend hVsmooth hmin,
    eventually_forall_unitInterval_smul_mem_expDomain (γ := γ) (V := V)
      (a := (0 : ℝ)) (b := 1) (hVsmooth.continuous.continuousOn)] with s hle hs
  have hsmul : ∀ t ∈ Icc (0 : ℝ) 1, s • V t ∈ TauCeti.Manifold.expDomain I M (γ t) :=
    smul_mem_expDomain_of_forall_unitInterval hs
  rwa [eVariationOn_exponentialVariation_eq_pathELength hVsmooth hsmul] at hle

end TauCeti.Manifold
