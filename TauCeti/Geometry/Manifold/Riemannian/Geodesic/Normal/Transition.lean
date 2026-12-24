/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Basic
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
  `bᵢ → b₀` converge in the orthonormal frame bundle and the balls of radius `r` are eventually
  normal domains at the centres of `bᵢ`, the transitions converge in `C^∞` at such a vector.

The proof reads the transition in the tangent trivializations at the limiting centres, where it
becomes a jointly smooth function of the centres, the frame matrices and the coordinate vector.
This allows smooth convergence of local graphs or maps to be compared in different normal charts.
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
def normalFrameTransition (a b : Frames) (r : ℝ) (v : V) : V :=
  b.frame.symm (riemannianLog I M b.proj (ball 0 r) (riemannianExp I M a.proj (a.frame v)))

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ V] in
/-- Read the exponential image of the first frame's vector in the second normal chart. -/
theorem normalFrameTransition_apply (a b : Frames) (r : ℝ) (v : V) :
    normalFrameTransition a b r v =
      b.frame.symm (riemannianLog I M b.proj (ball 0 r)
        (riemannianExp I M a.proj (a.frame v))) := by
  rw [normalFrameTransition]

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ V] in
/-- Exponentiating the vector in the second frame gives the same point on the overlap. -/
@[simp] theorem riemannianExp_normalFrameTransition {a b : Frames} {r : ℝ} {v : V}
    (himg : riemannianExp I M a.proj (a.frame v) ∈ riemannianExp I M b.proj '' ball 0 r) :
    riemannianExp I M b.proj (b.frame (normalFrameTransition a b r v)) =
      riemannianExp I M a.proj (a.frame v) := by
  rw [normalFrameTransition_apply, LinearIsometryEquiv.apply_symm_apply,
    riemannianExp_riemannianLog himg]

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ V] in
/-- The coordinates of a point in the second normal chart have norm less than its radius. -/
theorem norm_normalFrameTransition_lt {a b : Frames} {r : ℝ} {v : V}
    (himg : riemannianExp I M a.proj (a.frame v) ∈ riemannianExp I M b.proj '' ball 0 r) :
    ‖normalFrameTransition a b r v‖ < r := by
  rw [normalFrameTransition_apply, LinearIsometryEquiv.norm_map]
  exact mem_ball_zero_iff.1 (riemannianLog_mem himg)

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ V] in
/-- On the overlap, composing transitions through an intermediate frame gives the direct change
of coordinates. -/
theorem normalFrameTransition_comp_apply {a b c : Frames} {r s : ℝ} {v : V}
    (himg : riemannianExp I M a.proj (a.frame v) ∈ riemannianExp I M b.proj '' ball 0 r) :
    normalFrameTransition b c s (normalFrameTransition a b r v) =
      normalFrameTransition a c s v := by
  rw [normalFrameTransition_apply b c, riemannianExp_normalFrameTransition himg,
    normalFrameTransition_apply]

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ V] in
/-- The transition from a normal frame to itself fixes coordinates of norm less than the radius. -/
@[simp] theorem normalFrameTransition_self {a : Frames} {r : ℝ} {v : V}
    (hU : IsNormalDomain I M a.proj (ball 0 r)) (hv : ‖v‖ < r) :
    normalFrameTransition a a r v = v := by
  have hmem : a.frame v ∈ ball (0 : TangentSpace I a.proj) r := by
    simpa [mem_ball_zero_iff] using hv
  rw [normalFrameTransition_apply, hU.riemannianLog_riemannianExp hmem,
    LinearIsometryEquiv.symm_apply_apply]

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ V] in
/-- On the overlap, the reverse transition recovers the original normal coordinates. -/
theorem normalFrameTransition_inv_apply {a b : Frames} {r s : ℝ} {v : V}
    (himg : riemannianExp I M a.proj (a.frame v) ∈ riemannianExp I M b.proj '' ball 0 r)
    (hU : IsNormalDomain I M a.proj (ball 0 s)) (hv : ‖v‖ < s) :
    normalFrameTransition b a s (normalFrameTransition a b r v) = v :=
  (normalFrameTransition_comp_apply himg).trans (normalFrameTransition_self hU hv)

omit [FiniteDimensional ℝ V] in
/-- The transition is smooth at any point in the first exponential domain whose image is in
the second normal chart. -/
theorem contDiffAt_normalFrameTransition {a b : Frames} {r : ℝ} {v : V}
    (hv : a.frame v ∈ expDomain I M a.proj)
    (hb : IsNormalDomain I M b.proj (ball 0 r))
    (himg : riemannianExp I M a.proj (a.frame v) ∈ riemannianExp I M b.proj '' ball 0 r) :
    ContDiffAt ℝ ∞ (normalFrameTransition a b r) v := by
  rw [funext (normalFrameTransition_apply a b r)]
  have he : ContMDiffAt 𝓘(ℝ, V) I ∞ (fun w ↦ riemannianExp I M a.proj (a.frame w)) v :=
    (contMDiffAt_riemannianExp hv).comp v
      a.frame.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt
  have hl := hb.contMDiffOn_riemannianLog.contMDiffAt (hb.isOpen_image.mem_nhds himg)
  exact (b.frame.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp v
    (hl.comp v he)).contDiffAt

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
  dsimp only [transitionPair, transitionParams]
  rw [OrthonormalFrameBundle.symmL_coord τa e he]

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
      expDomain I M a₀.proj := by
    simpa only [OrthonormalFrameBundle.symmL_coord τa a₀ hτa] using hdom
  exact contMDiffAt_fst.snd.fst.prodMk ((contMDiffAt_exp_in_trivialization τa hτa hx).comp q₀
    (hq.prodMk (hA.clm_apply (contMDiffAt_snd (I := C)))))

omit [FiniteDimensional ℝ V] in
/-- The coordinate representative of the transition is jointly smooth in the parameters and the
coordinate vector, for any smooth map `L` in place of the logarithm at the limiting pair. -/
private theorem contMDiffAt_transitionRep (τa : Triv) [MemTrivializationAtlas τa] {a₀ b₀ : Frames}
    {v₀ : V} {L : M × M → TB} {u : TangentSpace I b₀.proj} (hτa : a₀.proj ∈ τa.baseSet)
    (hdom : a₀.frame v₀ ∈ expDomain I M a₀.proj)
    (hL : ContMDiffAt (I.prod I) I.tangent ∞ L
      (b₀.proj, riemannianExp I M a₀.proj (a₀.frame v₀)))
    (hL₀ : L (b₀.proj, riemannianExp I M a₀.proj (a₀.frame v₀)) = ⟨b₀.proj, u⟩) :
    ContMDiffAt (((I.prod 𝓘(ℝ, V →L[ℝ] E)).prod (I.prod 𝓘(ℝ, E →L[ℝ] V))).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
      (uncurry fun (p : Par) (v : V) ↦
        p.2.2 (trivializationAt E (TangentSpace I : M → Type _) b₀.proj
          (L (transitionPair τa (p, v)))).2)
      (transitionParams τa (trivializationAt E (TangentSpace I : M → Type _) b₀.proj) a₀ b₀,
        v₀) := by
  let τb := trivializationAt E (TangentSpace I : M → Type _) b₀.proj
  have hpair := contMDiffAt_transitionPair τa τb (b₀ := b₀) hτa hdom
  have hpair₀ := transitionPair_transitionParams τa τb (f := b₀) hτa v₀
  have hL' : ContMDiffAt (I.prod I) I.tangent ∞ L
      (transitionPair τa (transitionParams τa τb a₀ b₀, v₀)) := hpair₀ ▸ hL
  have hτ : ContMDiffAt I.tangent 𝓘(ℝ, E) ∞ (fun w : TB ↦ (τb w).2)
      (L (transitionPair τa (transitionParams τa τb a₀ b₀, v₀))) := by
    rw [hpair₀, hL₀]
    exact TotalSpace.contMDiffAt_trivializationAt_snd (⟨b₀.proj, u⟩ : TB)
  have hread : ContMDiffAt (((I.prod 𝓘(ℝ, V →L[ℝ] E)).prod (I.prod 𝓘(ℝ, E →L[ℝ] V))).prod 𝓘(ℝ, V))
      𝓘(ℝ, E) ∞ ((fun w : TB ↦ (τb w).2) ∘ (L ∘ transitionPair τa))
      (transitionParams τa τb a₀ b₀, v₀) :=
    hτ.comp (transitionParams τa τb a₀ b₀, v₀) (hL'.comp (transitionParams τa τb a₀ b₀, v₀) hpair)
  exact contMDiffAt_fst.snd.snd.clm_apply hread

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
  have hinv := (OrthonormalFrameBundle.isInvertible_coord _ b₀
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
  rw [hh, normalFrameTransition_apply]
  exact OrthonormalFrameBundle.inverse_coord_apply τb f hf _

/-- At a vector in the first limiting exponential domain whose image is in the second limiting
normal chart, the transitions converge in `C^∞` when both frames converge and radius `r` is
eventually a normal radius at the second centres. -/
theorem tendstoContDiffAt_normalFrameTransition {ι : Type*} {l : Filter ι}
    {a b : ι → Frames} {a₀ b₀ : Frames} {r : ℝ} {v₀ : V}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hdom : a₀.frame v₀ ∈ expDomain I M a₀.proj)
    (hU₀ : IsNormalDomain I M b₀.proj (ball 0 r))
    (hU : ∀ᶠ i in l, IsNormalDomain I M (b i).proj (ball 0 r))
    (himg : riemannianExp I M a₀.proj (a₀.frame v₀) ∈ riemannianExp I M b₀.proj '' ball 0 r) :
    TendstoContDiffAt ℝ ⊤ (fun i ↦ normalFrameTransition (a i) (b i) r)
      (normalFrameTransition a₀ b₀ r) l v₀ := by
  obtain ⟨L, hL, hLlog⟩ := exists_contMDiffAt_eventuallyEq_riemannianLog hU₀ himg
  let logBundle (y : M × M) : TB := ⟨y.1, riemannianLog I M y.1 (ball 0 r) y.2⟩
  let τa := trivializationAt E (TangentSpace I : M → Type _) a₀.proj
  let τb := trivializationAt E (TangentSpace I : M → Type _) b₀.proj
  obtain ⟨hτa, hτb⟩ : a₀.proj ∈ τa.baseSet ∧ b₀.proj ∈ τb.baseSet :=
    ⟨mem_baseSet_trivializationAt E _ _, mem_baseSet_trivializationAt E _ _⟩
  let q₀ : Par × V := (transitionParams τa τb a₀ b₀, v₀)
  -- The coordinate representative is jointly smooth, so its jets converge with the parameters.
  have hjet := (contMDiffAt_transitionRep τa hτa hdom hL
    (hLlog.eq_of_nhdsWithin hU₀)).tendstoContDiffAt_of_tendsto (tendsto_transitionParams ha hb)
  have hmove : Tendsto (fun p : ι × V ↦ (transitionParams τa τb (a p.1) (b p.1), p.2))
      (l ×ˢ 𝓝 v₀) (𝓝 q₀) :=
    ((tendsto_transitionParams ha hb).comp tendsto_fst).prodMk_nhds tendsto_snd
  -- Near the limiting parameters, `L` is the logarithm wherever the second centre is normal.
  have hlog : ∀ᶠ q in 𝓝[{q : Par × V | IsNormalDomain I M q.1.2.1 (ball 0 r)}] q₀,
      L (transitionPair τa q) = logBundle (transitionPair τa q) :=
    hLlog.comp_tendsto <| tendsto_nhdsWithin_iff.2
      ⟨transitionPair_transitionParams τa τb (f := b₀) hτa v₀ ▸
        (contMDiffAt_transitionPair τa τb hτa hdom).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds, self_mem_nhdsWithin⟩
  -- So the representative is the transition, along the family and at the limiting frames.
  refine hjet.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [tendsto_fst.eventually
      (OrthonormalFrameBundle.eventually_proj_mem_baseSet ha hτa),
      tendsto_fst.eventually (OrthonormalFrameBundle.eventually_proj_mem_baseSet hb hτb),
      (tendsto_nhdsWithin_iff.2 ⟨hmove, tendsto_fst.eventually hU⟩).eventually hlog]
      with p hp hp' hh
    exact transitionRep_eq τa τb hp'
      (hh.trans (congrArg logBundle (transitionPair_transitionParams τa τb hp _)))
  · filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds tendsto_id,
      .of_forall fun _ ↦ hU₀⟩).eventually hlog] with v hv
    exact transitionRep_eq τa τb hτb
      (hv.trans (congrArg logBundle (transitionPair_transitionParams τa τb hτa _)))

end TauCeti.Manifold
