/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Topology.VectorBundle.Radius
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Uniformly normal neighbourhoods

The exponential map with a variable base point, `(x, v) ↦ (x, exp_x v)`, is a local
diffeomorphism at every zero vector of the tangent bundle
(`TauCeti.Manifold.isLocalDiffeomorphAt_prodMk_proj_riemannianExp_zeroSection`).
Consequently every point `p` has a *uniformly normal* neighbourhood: there are a neighbourhood
`W` of `p` and a radius `r > 0` such that, for every `q ∈ W`, the ball of radius `r` in `T_q M`
is a normal domain at `q` and its exponential image contains all of `W`. The radius is uniform
in the base point, unlike the radius of `TauCeti.Manifold.exists_isNormalDomain_ball`, which
depends on the point. Near a compact set of base points a single positive radius gives normal
domains at all of them.

These neighbourhoods are the starting point for geodesically convex neighbourhoods and for
coordinates built from the Riemannian distance to finitely many nearby centres.

## Main definitions and results

* `TauCeti.Manifold.IsUniformlyNormal`: a subset `U` of `M` admits a single positive radius `r`
  such that at every `q ∈ U`, the tangent ball `B(0, r)` is a normal domain whose exponential image
  contains `U`; monotone under inclusion (`IsUniformlyNormal.mono`) and closed under intersections
  of nonempty families (`IsUniformlyNormal.iInter`, `IsUniformlyNormal.biInter`).
* `TauCeti.Manifold.exists_mem_nhds_forall_isNormalDomain_ball` and
  `TauCeti.Manifold.exists_isOpen_mem_isUniformlyNormal`: every point has an open uniformly normal
  neighbourhood.
* `TauCeti.Manifold.IsNormalDomain.eventually_isNormalDomain_ball`: any strictly smaller
  positive radius than a normal ball remains normal at nearby centres.
* `IsCompact.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball`: on an open
  neighbourhood of a compact set, one positive radius gives normal domains at every point.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §3, Theorem 3.7 (totally normal
  neighbourhoods), whose proof applies the inverse function theorem to the same map.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176, 2018, Ch. 6
  (uniformly normal neighbourhoods).
* E. Mäder-Baumdicker and J. Seidel, *The Injectivity Radius of Souls of Alexandrov Spaces*,
  Proposition 4.20, https://arxiv.org/abs/2310.03369v3.
-/

public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section UniformlyNormal

variable (I) in
/-- A subset `U` of a Riemannian manifold is *uniformly normal* (in the sense of Lee, Ch. 6) if
there exists a single radius `r > 0` such that at every point `q ∈ U`, the tangent ball `B(0, r)`
is a normal domain whose exponential image contains `U`. -/
def IsUniformlyNormal (U : Set M) : Prop :=
  ∃ r > 0, ∀ ⦃q⦄, q ∈ U → IsNormalDomain I M q (Metric.ball 0 r) ∧
    U ⊆ riemannianExp I M q '' Metric.ball 0 r

theorem isUniformlyNormal_def {U : Set M} :
    IsUniformlyNormal I U ↔
      ∃ r > 0, ∀ ⦃q⦄, q ∈ U → IsNormalDomain I M q (Metric.ball 0 r) ∧
        U ⊆ riemannianExp I M q '' Metric.ball 0 r := by
  rw [IsUniformlyNormal]

@[simp]
theorem isUniformlyNormal_empty : IsUniformlyNormal I (∅ : Set M) :=
  ⟨1, one_pos, fun _ hq ↦ hq.elim⟩

/-- Uniform normality passes to arbitrary subsets, keeping the same uniform normal radius. -/
theorem IsUniformlyNormal.mono {U V : Set M} (hU : IsUniformlyNormal I U) (hVU : V ⊆ U) :
    IsUniformlyNormal I V := by
  obtain ⟨r, hr, h⟩ := isUniformlyNormal_def.1 hU
  exact ⟨r, hr, fun q hq ↦ ⟨(h (hVU hq)).1, hVU.trans (h (hVU hq)).2⟩⟩

theorem IsUniformlyNormal.inter_left {U V : Set M} (hU : IsUniformlyNormal I U) :
    IsUniformlyNormal I (U ∩ V) :=
  hU.mono inter_subset_left

theorem IsUniformlyNormal.inter_right {U V : Set M} (hV : IsUniformlyNormal I V) :
    IsUniformlyNormal I (U ∩ V) :=
  hV.mono inter_subset_right

/-- The intersection of any nonempty indexed family of uniformly normal sets is uniformly
normal. -/
theorem IsUniformlyNormal.iInter {ι : Sort*} [Nonempty ι] {U : ι → Set M}
    (hU : ∀ i, IsUniformlyNormal I (U i)) : IsUniformlyNormal I (⋂ i, U i) :=
  (hU (Classical.arbitrary ι)).mono (iInter_subset _ _)

/-- The intersection of any nonempty family of uniformly normal sets is uniformly normal. -/
theorem IsUniformlyNormal.biInter {ι : Type*} {s : Set ι} {U : ι → Set M} (hs : s.Nonempty)
    (hU : ∀ i ∈ s, IsUniformlyNormal I (U i)) : IsUniformlyNormal I (⋂ i ∈ s, U i) :=
  (hU hs.some hs.some_mem).mono (biInter_subset_of_mem hs.some_mem)

/-- Chosen positive uniform normal radius of a uniformly normal set `U`. -/
def IsUniformlyNormal.normalRadius {U : Set M} (hU : IsUniformlyNormal I U) : ℝ :=
  (isUniformlyNormal_def.1 hU).choose

theorem IsUniformlyNormal.normalRadius_pos {U : Set M} (hU : IsUniformlyNormal I U) :
    0 < hU.normalRadius :=
  (isUniformlyNormal_def.1 hU).choose_spec.1

theorem IsUniformlyNormal.isNormalDomain_ball {U : Set M} (hU : IsUniformlyNormal I U) {q : M}
    (hq : q ∈ U) : IsNormalDomain I M q (Metric.ball 0 hU.normalRadius) :=
  ((isUniformlyNormal_def.1 hU).choose_spec.2 hq).1

theorem IsUniformlyNormal.subset_image_riemannianExp_ball {U : Set M}
    (hU : IsUniformlyNormal I U) {q : M} (hq : q ∈ U) :
    U ⊆ riemannianExp I M q '' Metric.ball 0 hU.normalRadius :=
  ((isUniformlyNormal_def.1 hU).choose_spec.2 hq).2

end UniformlyNormal

section Existence

variable [I.Boundaryless] [T2Space M]

/-- A tangent ball at `q` is a normal domain as soon as all its vectors lie in a set of tangent
vectors on which `(x, v) ↦ (x, exp_x v)` is injective, a local diffeomorphism and defined. -/
private theorem isNormalDomain_ball_of_injOn {O : Set (TangentBundle I M)}
    (hinj : InjOn (fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd)) O)
    (hO : ∀ z ∈ O, IsLocalDiffeomorphAt I.tangent (I.prod I) ∞
      (fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd)) z ∧
        z.snd ∈ expDomain I M z.proj)
    {q : M} {r : ℝ} (hr : 0 < r)
    (hball : ∀ v : TangentSpace I q, ‖v‖ < r → TotalSpace.mk' E q v ∈ O) :
    IsNormalDomain I M q (Metric.ball 0 r) := by
  have hmem (v : TangentSpace I q) (hv : v ∈ Metric.ball 0 r) := hO _ (hball v
    (mem_ball_zero_iff.1 hv))
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hr,
    (convex_ball 0 r).starConvex (Metric.mem_ball_self hr), fun v hv ↦ (hmem v hv).2,
    fun v hv w hw hvw ↦ TotalSpace.mk_inj.1 (hinj (hball v (mem_ball_zero_iff.1 hv))
      (hball w (mem_ball_zero_iff.1 hw)) (by simp only [hvw])),
    fun v ↦ isLocalDiffeomorphAt_riemannianExp_of_prodMk (hmem v v.property).2
        (hmem v v.property).1⟩

/-- A smaller positive radius gives a normal tangent ball at all nearby centres. -/
theorem IsNormalDomain.eventually_isNormalDomain_ball {p : M} {r R : ℝ}
    (h : IsNormalDomain I M p (Metric.ball 0 R)) (hr : 0 < r) (hrR : r < R) :
    ∀ᶠ q in 𝓝 p, IsNormalDomain I M q (Metric.ball 0 r) := by
  -- The closed smaller ball is compact and the variable-base exponential is injective
  -- and locally invertible there.
  let F := fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd)
  let K : Set (TangentBundle I M) := {z | z.proj ∈ ({p} : Set M) ∧ ‖z.snd‖ ≤ r}
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hK : IsCompact K := isCompact_singleton.norm_le_bundle r
  have hnormal (q : M) (hq : q ∈ ({p} : Set M)) :
      IsNormalDomain I M q (Metric.ball 0 R) := (mem_singleton_iff.mp hq).symm ▸ h
  have hsub : K ⊆ {z | z.proj ∈ ({p} : Set M) ∧ ‖z.snd‖ < R} :=
    fun _ hz ↦ ⟨hz.1, hz.2.trans_lt hrR⟩
  have hinj : InjOn F K :=
    (injOn_prodMk_proj_riemannianExp (fun q hq ↦ (hnormal q hq).injOn)).mono hsub
  have hloc := isLocalDiffeomorphOn_prodMk_proj_riemannianExp
    (fun q hq ↦ (hnormal q hq).subset_expDomain)
    (fun q hq ↦ (hnormal q hq).isLocalDiffeomorphOn)
  obtain ⟨U, hU, hKU, hinjU, hlocU⟩ :=
    hinj.exists_isOpen_superset_isLocalDiffeomorphOn hK (fun z hz ↦ hloc ⟨z, hsub hz⟩)
  let D : Set (TangentBundle I M) := {z | z.snd ∈ expDomain I M z.proj}
  have hD : IsOpen D := isOpen_setOfPred_mem_expDomain
  have hb (v : TangentSpace I p) (hv : ‖v‖ ≤ r) :
      (TotalSpace.mk' E p v) ∈ U ∩ D :=
    ⟨hKU ⟨rfl, hv⟩, h.subset_expDomain (mem_ball_zero_iff.2 (hv.trans_lt hrR))⟩
  filter_upwards [(hU.inter hD).eventually_forall_norm_le_subset_bundle hb] with q hq
  exact isNormalDomain_ball_of_injOn (hinjU.mono inter_subset_left)
    (fun z hz ↦ ⟨hlocU ⟨z, hz.1⟩, hz.2⟩) hr (fun v hv ↦ hq v hv.le)

/-- A vector in the radius `r` tangent ball where the exponential is a local diffeomorphism
witnesses that nearby endpoints are in the corresponding exponential images. -/
theorem eventually_mem_exp_image {q : M} {v : TangentSpace I q} {r : ℝ}
    (hv : v ∈ Metric.ball 0 r) (hdom : v ∈ expDomain I M q)
    (hloc : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I q) I ∞ (riemannianExp I M q) v) :
    ∀ᶠ y : M × M in 𝓝 (q, riemannianExp I M q v),
      y.2 ∈ riemannianExp I M y.1 '' Metric.ball 0 r := by
  let F (z : TangentBundle I M) := (z.proj, riemannianExp I M z.proj z.snd)
  let z : TangentBundle I M := ⟨q, v⟩
  have he : IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ F z :=
    isLocalDiffeomorphAt_prodMk_proj_riemannianExp hdom hloc
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let U : Set (TangentBundle I M) := {w | ‖w.snd‖ < r}
  have hz : U ∈ 𝓝 z :=
    (isOpen_lt (TauCeti.continuous_norm_bundle E _) continuous_const).mem_nhds
      (mem_ball_zero_iff.1 hv)
  have hL : he.localInverse ⁻¹' U ∈ 𝓝 (F z) := by
    have hinv := he.localInverse_left_inv he.localInverse_mem_target
    apply he.continuousAt_localInverse.preimage_mem_nhds
    rwa [hinv]
  have himg : F '' U ∈ 𝓝 (F z) := by
    filter_upwards [hL, he.localInverse_eventuallyEq_right] with y hy hFy
    exact ⟨he.localInverse y, hy, hFy⟩
  filter_upwards [himg] with y hy
  obtain ⟨⟨x, w⟩, hw, rfl⟩ := hy
  exact ⟨w, mem_ball_zero_iff.2 hw, rfl⟩

/-- **Uniformly normal neighbourhoods.** Every point `p` has a neighbourhood `W` with a radius
`r > 0` such that, for every `q ∈ W`, the tangent ball of radius `r` at `q` is a normal domain whose
exponential image contains `W`. In particular `W` lies in a normal neighbourhood of each of its
points. -/
theorem exists_mem_nhds_forall_isNormalDomain_ball (p : M) :
    ∃ r : ℝ, 0 < r ∧ ∃ W ∈ 𝓝 p, ∀ q ∈ W, IsNormalDomain I M q (Metric.ball 0 r) ∧
      W ⊆ riemannianExp I M q '' Metric.ball 0 r := by
  set F := fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.snd)
  have hloc := isLocalDiffeomorphAt_prodMk_proj_riemannianExp_zeroSection (I := I) (M := M) p
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  -- On `O`, the map `F` is a local diffeomorphism, injective (it has the left inverse
  -- `hloc.localInverse`), and the exponential map is defined.
  set O : Set (TangentBundle I M) := hloc.localInverse.target ∩
    ({z | IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ F z} ∩
      {z | z.snd ∈ expDomain I M z.proj})
  have hOopen : IsOpen O := hloc.localInverse.open_target.inter
    ((isOpen_iff_mem_nhds.2 fun _ (hz : IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ F _) ↦
      hz.eventually).inter isOpen_setOfPred_mem_expDomain)
  have hpO : zeroSection E (TangentSpace I) p ∈ O :=
    ⟨hloc.localInverse_mem_target, hloc, zero_mem_expDomain p⟩
  obtain ⟨r, hr, hball⟩ := hOopen.exists_pos_forall_norm_le_subset_bundle hpO
  obtain ⟨A, hAball, hAopen, hpA⟩ := eventually_nhds_iff.1 hball
  have hnorm : Continuous fun z : TangentBundle I M ↦ ‖z.snd‖ :=
    TauCeti.continuous_norm_bundle E (TangentSpace I)
  set S : Set (TangentBundle I M) :=
    O ∩ (TotalSpace.proj ⁻¹' A ∩ {z | ‖z.snd‖ < r})
  have hSopen : IsOpen S := hOopen.inter
    ((hAopen.preimage (FiberBundle.continuous_proj E _)).inter
      (isOpen_lt hnorm continuous_const))
  -- The zero of the fibre and that of its Riemannian normed group agree only up to instances,
  -- so `norm_zero` is applied after `convert` rather than by `simp`.
  have hpS : zeroSection E (TangentSpace I) p ∈ S :=
    ⟨hpO, hpA, by rw [mem_ofPred_eq]; convert hr using 1; exact norm_zero (E := TangentSpace I p)⟩
  -- The image of `S` is a neighbourhood of `F (0_p) = (p, p)`.
  have hFS : F '' S ∈ 𝓝 (p, p) := by
    have hlocS : IsLocalDiffeomorphOn I.tangent (I.prod I) ∞ F S := fun z ↦ z.property.1.2.1
    have hFp : F (zeroSection E (TangentSpace I) p) = (p, p) := by simp [F, zeroSection]
    exact (hlocS.isLocalHomeomorphOn.isOpen_image hSopen).mem_nhds ⟨_, hpS, hFp⟩
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1 hFS
  refine ⟨r, hr, W₁ ∩ W₂ ∩ A, inter_mem (inter_mem hW₁ hW₂) (hAopen.mem_nhds hpA),
    fun q hq ↦ ⟨?_, ?_⟩⟩
  · -- `F` is injective on `O`, where it has the left inverse `hloc.localInverse`.
    exact isNormalDomain_ball_of_injOn
      (fun z (hz : z ∈ O) z' (hz' : z' ∈ O) h ↦ (hloc.localInverse_left_inv hz.1).symm.trans
        ((congrArg hloc.localInverse h).trans (hloc.localInverse_left_inv hz'.1)))
      (fun z (hz : z ∈ O) ↦ hz.2) hr fun v hv ↦ hAball q hq.2 v hv.le
  · intro q' hq'
    obtain ⟨⟨b, w⟩, ⟨-, -, hzr⟩, hz⟩ := hW (mk_mem_prod hq.1.1 hq'.1.2)
    simp only [F, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨w, mem_ball_zero_iff.2 hzr, rfl⟩

/-- Every point has an open uniformly normal neighbourhood. -/
theorem exists_isOpen_mem_isUniformlyNormal (p : M) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ IsUniformlyNormal I W := by
  obtain ⟨r, hr, W, hW, hnorm⟩ := exists_mem_nhds_forall_isNormalDomain_ball (I := I) (M := M) p
  refine ⟨interior W, isOpen_interior, mem_interior_iff_mem_nhds.2 hW,
    ⟨r, hr, fun q hq ↦ ⟨(hnorm q (interior_subset hq)).1,
      interior_subset.trans (hnorm q (interior_subset hq)).2⟩⟩⟩

/-- **A uniform normal radius near a compact set.** For a compact set `K` of points there are a
radius `r > 0` and an open set `U ⊇ K` such that the tangent ball of radius `r` at every point of
`U` is a normal domain. -/
theorem _root_.IsCompact.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball {K : Set M}
    (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧
      ∀ q ∈ U, IsNormalDomain I M q (Metric.ball 0 r) := by
  choose! R hR W hW hRW using exists_mem_nhds_forall_isNormalDomain_ball (I := I) (M := M)
  obtain ⟨t, -, hKt⟩ :=
    hK.elim_nhds_subcover (fun p ↦ interior (W p)) fun p _ ↦ interior_mem_nhds.2 (hW p)
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact ⟨1, one_pos, ∅, isOpen_empty, by simpa using hKt, fun q hq ↦ hq.elim⟩
  have hRt : 0 < t.inf' ht R := (Finset.lt_inf'_iff ht).2 fun p _ ↦ hR p
  refine ⟨t.inf' ht R, hRt, ⋃ p ∈ t, interior (W p),
    isOpen_biUnion fun _ _ ↦ isOpen_interior, hKt, fun q hq ↦ ?_⟩
  obtain ⟨p, hpt, hqp⟩ := mem_iUnion₂.1 hq
  exact (hRW p q (interior_subset hqp)).1.ball (Metric.ball_subset_ball (Finset.inf'_le R hpt)) hRt

end Existence

end TauCeti.Manifold
