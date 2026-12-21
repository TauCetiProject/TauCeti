/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Basic
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Smooth convergence of normal-frame transitions

An orthonormal frame `a` at a point of a Riemannian manifold `M` gives normal coordinates
`v ↦ exp (a v)` from the model space `V`. Two frames `a` and `b` give the transition between
their normal coordinates, `normalFrameTransition a b r = b⁻¹ ∘ log_b ∘ exp_a ∘ a`, where the
logarithm at the centre of `b` is the inverse of the exponential on the ball of radius `r`.

## Main results

* `TauCeti.Manifold.contDiffAt_normalFrameTransition`: the transition is smooth at every
  coordinate vector in the exponential domain of the first frame whose image lies in the normal
  chart of the second.
* `TauCeti.Manifold.tendstoContDiffAt_normalFrameTransition`: when frames `aᵢ → a₀` and
  `bᵢ → b₀` converge in the orthonormal frame bundle, every derivative of the transitions
  converges near such a coordinate vector: the transitions converge in `C^∞`.

The proof reads the transition in the tangent trivializations at the limiting centres, where it
becomes a jointly smooth function of the centres, the frame matrices and the coordinate vector.
-/

public noncomputable section

open Bundle Filter Function Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Frames" => OrthonormalFrameBundle ℝ E (TangentSpace I : M → Type _) V
local notation "TB" => TangentBundle I M
local notation "Triv" => Trivialization E (TotalSpace.proj : TB → M)

/-- The change from coordinates in frame `a` to coordinates in frame `b`, using the radius
`r` at the second centre. -/
@[expose] def normalFrameTransition (a b : Frames) (r : ℝ) (v : V) : V :=
  b.frame.symm (riemannianLog I M b.proj (ball 0 r) (riemannianExp I M a.proj (a.frame v)))

omit [FiniteDimensional ℝ V] in
/-- The transition is smooth at any point in the first exponential domain whose image is in
the second normal chart. -/
theorem contDiffAt_normalFrameTransition {a b : Frames} {r : ℝ} {v : V}
    (hv : a.frame v ∈ expDomain I M a.proj)
    (hb : IsNormalDomain I M b.proj (ball 0 r))
    (himg : riemannianExp I M a.proj (a.frame v) ∈ riemannianExp I M b.proj '' ball 0 r) :
    ContDiffAt ℝ ∞ (normalFrameTransition a b r) v := by
  have he : ContMDiffAt 𝓘(ℝ, V) I ∞ (fun w ↦ riemannianExp I M a.proj (a.frame w)) v :=
    (contMDiffAt_riemannianExp hv).comp v
      a.frame.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt
  have hl := hb.contMDiffOn_riemannianLog.contMDiffAt (hb.isOpen_image.mem_nhds himg)
  exact (b.frame.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp v
    (hl.comp v he)).contDiffAt

private theorem eventually_mem_exp_image {q p : M} {r : ℝ}
    (hq : IsNormalDomain I M q (ball 0 r)) (hp : p ∈ riemannianExp I M q '' ball 0 r) :
    ∀ᶠ y : M × M in 𝓝 (q, p), y.2 ∈ riemannianExp I M y.1 '' ball 0 r := by
  obtain ⟨v, hv, rfl⟩ := hp
  obtain ⟨s, hs, hsr⟩ := exists_between (mem_ball_zero_iff.1 hv)
  have hn : {q' : M | IsNormalDomain I M q' (ball 0 s)} ∈ 𝓝 q :=
    hq.eventually_isNormalDomain_ball ((norm_nonneg v).trans_lt hs) hsr
  obtain ⟨U, hU, hUopen, hqU⟩ := _root_.mem_nhds_iff.1 hn
  have hnormal (q' : M) (hq' : q' ∈ U) : IsNormalDomain I M q' (ball 0 s) := hU hq'
  have hopen := isOpen_setOf_mem_riemannianExp_image_ball (I := I) (r := s) hUopen
    (fun q' hq' ↦ (hnormal q' hq').subset_expDomain)
    (fun q' hq' ↦ (hnormal q' hq').isLocalDiffeomorphOn)
  have hmem : (q, riemannianExp I M q v) ∈
      {y : M × M | y.1 ∈ U ∧ y.2 ∈ riemannianExp I M y.1 '' ball 0 s} :=
    ⟨hqU, mem_image_of_mem _ (mem_ball_zero_iff.2 hs)⟩
  have hev : ∀ᶠ y in 𝓝 (q, riemannianExp I M q v),
      y.1 ∈ U ∧ y.2 ∈ riemannianExp I M y.1 '' ball 0 s := hopen.mem_nhds hmem
  exact hev.mono fun _ hy ↦ image_mono (ball_subset_ball hsr.le) hy.2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ V] in
private theorem symmL_coord (τ : Triv) [τ.IsLinear ℝ] (e : Frames)
    (he : e.proj ∈ τ.baseSet) (v : V) :
    τ.symmL ℝ e.proj (OrthonormalFrameBundle.coord τ e v) = e.frame v := by
  rw [OrthonormalFrameBundle.coord_apply he, τ.symmL_apply he, τ.symm_apply_apply_mk he]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ V] in
private theorem isInvertible_coord (τ : Triv) [τ.IsLinear ℝ] (e : Frames)
    (he : e.proj ∈ τ.baseSet) :
    (OrthonormalFrameBundle.coord τ e).IsInvertible := by
  refine ⟨e.frame.toContinuousLinearEquiv.trans (τ.continuousLinearEquivAt ℝ _ he), ?_⟩
  ext v
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, OrthonormalFrameBundle.coord_apply he,
    τ.coe_continuousLinearEquivAt_eq he]
  exact τ.continuousLinearMapAt_apply_of_mem (R := ℝ) he _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ V] in
private theorem inverse_coord_apply (τ : Triv) [τ.IsLinear ℝ] (e : Frames) (he : e.proj ∈ τ.baseSet)
    (w : TangentSpace I e.proj) :
    (OrthonormalFrameBundle.coord τ e).inverse (τ ⟨e.proj, w⟩).2 = e.frame.symm w := by
  have h := isInvertible_coord τ e he
  apply h.injective
  rw [h.self_apply_inverse, OrthonormalFrameBundle.coord_apply he, e.frame.apply_symm_apply]

private theorem contMDiffAt_exp_in_trivialization (τ : Triv) [MemTrivializationAtlas τ]
    {q : M} {v : E} (hq : q ∈ τ.baseSet) (hv : τ.symmL ℝ q v ∈ expDomain I M q) :
    ContMDiffAt (I.prod 𝓘(ℝ, E)) I ∞
      (fun p : M × E ↦ riemannianExp I M p.1 (τ.symmL ℝ p.1 p.2)) (q, v) := by
  let L (p : M × E) : TB := ⟨p.1, τ.symmL ℝ p.1 p.2⟩
  have hL : ContMDiffAt (I.prod 𝓘(ℝ, E)) I.tangent ∞ L (q, v) := by
    have h := τ.contMDiffOn_symm (IB := I) (n := ∞)
    rw [τ.target_eq] at h
    refine (h.contMDiffAt ((τ.open_baseSet.prod isOpen_univ).mem_nhds
      ⟨hq, mem_univ v⟩)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (τ.open_baseSet.mem_nhds hq)] with p hp
    change L p = τ.toOpenPartialHomeomorph.symm p
    rw [show L p = ⟨p.1, τ.symmL ℝ p.1 p.2⟩ from rfl, τ.symmL_apply hp]
    exact τ.mk_symm hp _
  exact (contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
    (isOpen_setOfPred_mem_expDomain.mem_nhds hv)).comp (q, v) hL

local notation "Par" => (M × (V →L[ℝ] E)) × (M × (E →L[ℝ] V))

/-- The coordinates of a pair of frames in the tangent trivializations `τa` and `τb`: the centre
and frame matrix of the first, and the centre and inverse frame matrix of the second. -/
private def transitionParams (τa τb : Triv) [MemTrivializationAtlas τa] [MemTrivializationAtlas τb]
    (e f : Frames) : Par :=
  ((e.proj, OrthonormalFrameBundle.coord τa e),
    (f.proj, (OrthonormalFrameBundle.coord τb f).inverse))

/-- The second centre, and the image of a coordinate vector under the exponential at the first
centre, read from the coordinates of a pair of frames. -/
private def transitionPair (τa : Triv) [MemTrivializationAtlas τa] (q : Par × V) : M × M :=
  (q.1.2.1, riemannianExp I M q.1.1.1 (τa.symmL ℝ q.1.1.1 (q.1.1.2 q.2)))

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ V] in
private theorem transitionPair_transitionParams (τa τb : Triv) [MemTrivializationAtlas τa]
    [MemTrivializationAtlas τb]
    {e f : Frames} (he : e.proj ∈ τa.baseSet) (v : V) :
    transitionPair τa (transitionParams τa τb e f, v) =
      (f.proj, riemannianExp I M e.proj (e.frame v)) := by
  change (f.proj, riemannianExp I M e.proj
    (τa.symmL ℝ e.proj (OrthonormalFrameBundle.coord τa e v))) = _
  rw [symmL_coord τa e he]

omit [FiniteDimensional ℝ V] in
private theorem contMDiffAt_transitionPair (τa τb : Triv) [MemTrivializationAtlas τa]
    [MemTrivializationAtlas τb] {a₀ b₀ : Frames} {v₀ : V} (hτa : a₀.proj ∈ τa.baseSet)
    (hdom : a₀.frame v₀ ∈ expDomain I M a₀.proj) :
    ContMDiffAt (((I.prod 𝓘(ℝ, V →L[ℝ] E)).prod (I.prod 𝓘(ℝ, E →L[ℝ] V))).prod 𝓘(ℝ, V))
      (I.prod I) ∞ (transitionPair τa) (transitionParams τa τb a₀ b₀, v₀) := by
  let C := (I.prod 𝓘(ℝ, V →L[ℝ] E)).prod (I.prod 𝓘(ℝ, E →L[ℝ] V))
  let q₀ : Par × V := (transitionParams τa τb a₀ b₀, v₀)
  have hA : ContMDiffAt (C.prod 𝓘(ℝ, V)) 𝓘(ℝ, V →L[ℝ] E) ∞ (fun q : Par × V ↦ q.1.1.2) q₀ :=
    contMDiffAt_fst.fst.snd
  have hq : ContMDiffAt (C.prod 𝓘(ℝ, V)) I ∞ (fun q : Par × V ↦ q.1.1.1) q₀ :=
    contMDiffAt_fst.fst.fst
  have hx : τa.symmL ℝ a₀.proj (OrthonormalFrameBundle.coord τa a₀ v₀) ∈
      expDomain I M a₀.proj := by simpa only [symmL_coord τa a₀ hτa] using hdom
  exact contMDiffAt_fst.snd.fst.prodMk ((contMDiffAt_exp_in_trivialization τa hτa hx).comp q₀
    (hq.prodMk (hA.clm_apply (contMDiffAt_snd (I := C)))))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem tendsto_transitionParams {ι : Type*} {l : Filter ι} {a b : ι → Frames}
    {a₀ b₀ : Frames} (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun i ↦ transitionParams (trivializationAt E (TangentSpace I : M → Type _) a₀.proj)
      (trivializationAt E (TangentSpace I : M → Type _) b₀.proj) (a i) (b i)) l
      (𝓝 (transitionParams (trivializationAt E (TangentSpace I : M → Type _) a₀.proj)
        (trivializationAt E (TangentSpace I : M → Type _) b₀.proj) a₀ b₀)) := by
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hcoord (e : Frames) :
      ContinuousAt (OrthonormalFrameBundle.coord
        (trivializationAt E (TangentSpace I : M → Type _) e.proj)) e :=
    (OrthonormalFrameBundle.continuousOn_coord _).continuousAt
      (((trivializationAt E (TangentSpace I : M → Type _) e.proj).open_baseSet.preimage
        OrthonormalFrameBundle.continuous_proj).mem_nhds (mem_baseSet_trivializationAt E _ _))
  have hinv := (isInvertible_coord _ b₀
    (mem_baseSet_trivializationAt E _ _)).contDiffAt_map_inverse (n := ∞)
  exact (((OrthonormalFrameBundle.continuous_proj.tendsto a₀).comp ha).prodMk_nhds
    ((hcoord a₀).tendsto.comp ha)).prodMk_nhds
    (((OrthonormalFrameBundle.continuous_proj.tendsto b₀).comp hb).prodMk_nhds
      (hinv.continuousAt.tendsto.comp ((hcoord b₀).tendsto.comp hb)))

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ V] in
private theorem transitionRep_eq (τa τb : Triv) [MemTrivializationAtlas τa]
    [MemTrivializationAtlas τb] {L : M × M → TB} {r : ℝ} {e f : Frames} {v : V}
    (hf : f.proj ∈ τb.baseSet)
    (hh : L (transitionPair τa (transitionParams τa τb e f, v)) =
      ⟨f.proj, riemannianLog I M f.proj (ball 0 r) (riemannianExp I M e.proj (e.frame v))⟩) :
    (transitionParams τa τb e f).2.2
        (τb (L (transitionPair τa (transitionParams τa τb e f, v)))).2 =
      normalFrameTransition e f r v := by
  rw [hh]
  exact inverse_coord_apply τb f hf _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ V] in
private theorem eventually_proj_mem_baseSet {ι : Type*} {l : Filter ι} {c : ι → Frames}
    {c₀ : Frames} (hc : Tendsto c l (𝓝 c₀)) :
    ∀ᶠ i in l, (c i).proj ∈ (trivializationAt E (TangentSpace I : M → Type _) c₀.proj).baseSet :=
  ((OrthonormalFrameBundle.continuous_proj.tendsto c₀).comp hc).eventually
    ((trivializationAt E _ c₀.proj).open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ _))

/-- At a point in the normal overlap of the two limiting frames, convergence of both frames
gives convergence of all coordinate derivatives of their actual transition maps. -/
theorem tendstoContDiffAt_normalFrameTransition {ι : Type*} {l : Filter ι}
    {a b : ι → Frames} {a₀ b₀ : Frames} {r : ℝ} {v₀ : V}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hdom : a₀.frame v₀ ∈ expDomain I M a₀.proj)
    (hU₀ : IsNormalDomain I M b₀.proj (ball 0 r))
    (hU : ∀ᶠ i in l, IsNormalDomain I M (b i).proj (ball 0 r))
    (himg : riemannianExp I M a₀.proj (a₀.frame v₀) ∈ riemannianExp I M b₀.proj '' ball 0 r) :
    TendstoContDiffAt ℝ ⊤ (fun i ↦ normalFrameTransition (a i) (b i) r)
      (normalFrameTransition a₀ b₀ r) l v₀ := by
  let p₀ := riemannianExp I M a₀.proj (a₀.frame v₀)
  obtain ⟨L, hL, hLlog⟩ := exists_contMDiffAt_eventuallyEq_riemannianLog hU₀ himg
  let logBundle (y : M × M) : TB := ⟨y.1, riemannianLog I M y.1 (ball 0 r) y.2⟩
  let τa := trivializationAt E (TangentSpace I : M → Type _) a₀.proj
  let τb := trivializationAt E (TangentSpace I : M → Type _) b₀.proj
  obtain ⟨hτa, hτb⟩ : a₀.proj ∈ τa.baseSet ∧ b₀.proj ∈ τb.baseSet :=
    ⟨mem_baseSet_trivializationAt E _ _, mem_baseSet_trivializationAt E _ _⟩
  let C := (I.prod 𝓘(ℝ, V →L[ℝ] E)).prod (I.prod 𝓘(ℝ, E →L[ℝ] V))
  let q₀ : Par × V := (transitionParams τa τb a₀ b₀, v₀)
  let F (q : Par × V) : V := q.1.2.2 (τb (L (transitionPair τa q))).2
  have hpair := contMDiffAt_transitionPair τa τb (b₀ := b₀) hτa hdom
  have hpair₀ : transitionPair τa q₀ = (b₀.proj, p₀) :=
    transitionPair_transitionParams τa τb hτa v₀
  have hF : ContMDiffAt (C.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ F q₀ := by
    have hτ : ContMDiffAt I.tangent 𝓘(ℝ, E) ∞ (fun w : TB ↦ (τb w).2)
        (L (transitionPair τa q₀)) := by
      rw [hpair₀, hLlog.eq_of_nhdsWithin (mem_normalDomainPairs.2 ⟨hU₀, himg⟩)]
      exact TotalSpace.contMDiffAt_trivializationAt_snd (logBundle (b₀.proj, p₀))
    have hread : ContMDiffAt (C.prod 𝓘(ℝ, V)) 𝓘(ℝ, E) ∞
        ((fun w : TB ↦ (τb w).2) ∘ (L ∘ transitionPair τa)) q₀ :=
      hτ.comp q₀ ((hpair₀.symm ▸ hL).comp q₀ hpair)
    exact contMDiffAt_fst.snd.snd.clm_apply hread
  have hmove : Tendsto (fun p : ι × V ↦ (transitionParams τa τb (a p.1) (b p.1), p.2))
      (l ×ˢ 𝓝 v₀) (𝓝 q₀) :=
    ((tendsto_transitionParams ha hb).comp tendsto_fst).prodMk_nhds tendsto_snd
  have hjet : TendstoContDiffAt ℝ ⊤ (fun i v ↦ F (transitionParams τa τb (a i) (b i), v))
      (fun v ↦ F (q₀.1, v)) l v₀ := by
    have hF' : ContMDiffAt (C.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (uncurry fun p v ↦ F (p, v)) q₀ := hF
    exact tendstoContDiffAt_iff.2 fun k _ ↦ ((hF'.iteratedFDeriv_right (i := k) (m := 0)
      (by simp)).continuousAt.tendsto).comp hmove
  have hlog : ∀ᶠ q in 𝓝[{q : Par × V | IsNormalDomain I M q.1.2.1 (ball 0 r)}] q₀,
      L (transitionPair τa q) = logBundle (transitionPair τa q) := by
    have hlim : Tendsto (transitionPair τa)
        (𝓝[{q : Par × V | IsNormalDomain I M q.1.2.1 (ball 0 r)}] q₀) (𝓝 (b₀.proj, p₀)) :=
      hpair₀ ▸ hpair.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hLlog.comp_tendsto (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (eventually_mem_exp_image hU₀ himg)]
      with q hq hq'
    exact mem_normalDomainPairs.2 ⟨hq, hq'⟩
  refine hjet.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [tendsto_fst.eventually (eventually_proj_mem_baseSet ha),
      tendsto_fst.eventually (eventually_proj_mem_baseSet hb),
      (tendsto_nhdsWithin_iff.2 ⟨hmove, tendsto_fst.eventually hU⟩).eventually hlog]
      with p hp hp' hh
    exact transitionRep_eq τa τb hp'
      (hh.trans (congrArg logBundle (transitionPair_transitionParams τa τb hp _)))
  · filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds tendsto_id,
      .of_forall fun _ ↦ hU₀⟩).eventually hlog] with v hv
    exact transitionRep_eq τa τb hτb
      (hv.trans (congrArg logBundle (transitionPair_transitionParams τa τb hτa _)))

end TauCeti.Manifold
