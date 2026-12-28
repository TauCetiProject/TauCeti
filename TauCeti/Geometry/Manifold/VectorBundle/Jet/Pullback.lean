/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Jet.FirstJet
public import TauCeti.Geometry.Manifold.VectorBundle.Jet.OpenRestriction
public import TauCeti.Geometry.Manifold.VectorBundle.Jet.Symbol
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Topology.FiberBundle.Pullback

/-!
# Pullback of jets of every order

Let `V → M` be a vector bundle and `f : N → M` a map of manifolds which is `C^r` at `x`. By the
higher-order chain rule, the `r`-jet at `x` of the pulled-back section `s ∘ f` of `f*V` only
depends on the `r`-jet of `s` at `f x`. This file constructs the resulting map of jets

`f^* : (JᵣV)_{f x} → (Jᵣ(f*V))_x`,  `f^*(jʳs(f x)) = jʳ(s ∘ f)(x)`.

In the charts at `x` and `f x` and the trivialization of `V` at `f x`, whose pullback is the
trivialization of `f*V` at `x`, it is the transformation `TauCeti.symmetricJetCoordChange` of
symmetric jets by the change of base coordinates `f` written in charts, with the identity on the
fibre `F`. The pullback commutes with the truncations `JᵣV → Jᵣ'V`, is the identity on values and
acts on the top-order jets by precomposition with `df_x`, so it is a morphism of the exact
sequences `0 → Sym^(r+1)(T*M) ⊗ V → Jᵣ₊₁V → JᵣV → 0`. It is functorial, and it is a `C^n` bundle
morphism `f*(JᵣV) → Jᵣ(f*V)` when `f` is `C^(n+r)`. Along a local diffeomorphism, in particular a
diffeomorphism of the base, it is an isomorphism on each fibre.

## Main definitions and results

* `TauCeti.JetBundle.pullbackMap`: the pullback of `r`-jets.
* `TauCeti.JetBundle.pullbackMap_jet`: it sends `jʳs(f x)` to `jʳ(s ∘ f)(x)`, for `f` of class
  `C^r` at `x` and `s` of class `C^r` at `f x`; by `TauCeti.JetBundle.eq_pullbackMap_of_forall_jet`
  this characterizes it.
* `TauCeti.JetBundle.truncate_pullbackMap`, `TauCeti.JetBundle.value_pullbackMap` and
  `TauCeti.JetBundle.pullbackMap_ofTop`: compatibility with the exact sequences of jet bundles.
* `TauCeti.JetBundle.pullbackMap_id` and `TauCeti.JetBundle.pullbackMap_comp`: functoriality.
* `TauCeti.JetBundle.pullbackEquiv`: the pullback along a local diffeomorphism is a continuous
  linear equivalence.
* `TauCeti.JetBundle.pullbackMap_subtypeVal`: along the inclusion of an open subset, the pullback
  is the restriction `TopologicalSpace.Opens.restrictJetEquiv` of jets.
* `TauCeti.JetBundle.firstJetBundleEquiv_pullbackMap`: in order one, it is the pullback
  `TauCeti.FirstJetBundle.pullbackMap` of first jets.
* `TauCeti.JetBundle.trivializationAt_pullbackMap` and
  `TauCeti.JetBundle.inCoordinates_pullbackMap`: the pullback in the jet charts.
* `TauCeti.JetBundle.contMDiffAt_pullbackMap`, `TauCeti.JetBundle.contMDiff_pullbackMap` and
  `TauCeti.JetBundle.contMDiff_infty_pullbackMap`: the pullback along a `C^(n+r)` map is a `C^n`
  section of `Hom(f*(JᵣV), Jᵣ(f*V))`.
* `TauCeti.JetBundle.contMDiffAt_pullbackMap_apply` and
  `TauCeti.JetBundle.contMDiff_pullbackMap_apply`: the pullback of a `C^n` section of `JᵣV` along a
  `C^(n+r)` map is a `C^n` section of `Jᵣ(f*V)`.

## References

* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*,
  §§12.2–12.5 and 12.16–12.17.
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

open SymmetricJet
open FirstJetBundle (localRep localRep_extChartAt localRep_pullback mem_baseSet_iff
  mem_baseSet_self contDiffAt_localRep)

namespace JetBundle

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners 𝕜 E' H') [J.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {K : Type*} [FunLike K N M] [ContinuousMapClass K N M] (r : ℕ)

section Order

variable [IsManifold I r M] [IsManifold J r N] [ContMDiffVectorBundle r F V I]

/-- The **pullback of `r`-jets** `(JᵣV)_{f x} → (Jᵣ(f*V))_x` along a map `f : N → M`. In the charts
and trivializations at `f x` and `x` it is the transformation of symmetric jets by `f` written in
charts, with the identity on the fibre. If `f` is `C^r` at `x`, it sends the `r`-jet at `f x` of a
section `s` that is `C^r` there to the `r`-jet at `x` of the pulled-back section `s ∘ f`
(`TauCeti.JetBundle.pullbackMap_jet`). -/
def pullbackMap (f : K) [ContMDiffVectorBundle r F ((f : N → M) *ᵖ V) J] (x : N) :
    JetBundle I F V r (f x) →L[𝕜] JetBundle J F ((f : N → M) *ᵖ V) r x :=
  symmetricJetCoordChange r (writtenInExtChartAt J I x f) (fun _ ↦ ContinuousLinearMap.id 𝕜 F)
    (extChartAt J x x)

variable {I J F r}

variable (f : K) [ContMDiffVectorBundle r F ((f : N → M) *ᵖ V) J]

/-- In the fibre at `x`, the pullback of jets is the transformation of symmetric jets by `f`
written in the charts at `x` and `f x`. -/
theorem pullbackMap_apply (x : N) (A : JetBundle I F V r (f x)) :
    pullbackMap I J F r f x A = symmetricJetCoordChange r (writtenInExtChartAt J I x f)
      (fun _ ↦ ContinuousLinearMap.id 𝕜 F) (extChartAt J x x) A :=
  (rfl)

/-! ### Coordinate changes with identity fibre maps -/

omit [I.Boundaryless] [J.Boundaryless] in
/-- If `h₁ ∘ h₂` is the identity near `z`, the transformation of symmetric jets by `h₁` at `h₂ z`
is undone by the transformation by `h₂` at `z`. -/
private theorem symmetricJetCoordChange_apply_of_comp_eventuallyEq_id {h₁ : E' → E} {h₂ : E → E'}
    {z : E} (hh₁ : ContDiffAt 𝕜 r h₁ (h₂ z)) (hh₂ : ContDiffAt 𝕜 r h₂ z)
    (h : h₁ ∘ h₂ =ᶠ[𝓝 z] id) (A : SymmetricJet 𝕜 E F r) :
    symmetricJetCoordChange r h₂ (fun _ ↦ ContinuousLinearMap.id 𝕜 F) z
      (symmetricJetCoordChange r h₁ (fun _ ↦ ContinuousLinearMap.id 𝕜 F) (h₂ z) A) = A := by
  rw [symmetricJetCoordChange_comp hh₁ contDiffAt_const hh₂ contDiffAt_const (by simp),
    ContinuousLinearMap.id_comp, symmetricJetCoordChange_congr h .rfl, symmetricJetCoordChange_id,
    ContinuousLinearMap.id_apply]

/-! ### Jets of sections -/

omit [I.Boundaryless] [J.Boundaryless] [NormedSpace 𝕜 F] [IsManifold I r M] [IsManifold J r N]
  [ContMDiffVectorBundle r F V I] [ContMDiffVectorBundle r F ((f : N → M) *ᵖ V) J]
  [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V] in
/-- Near the image of `y`, the local representative of a pulled-back section is the local
representative of the section after `f` written in charts. -/
private theorem localRep_pullback_eventuallyEq (s : ∀ y, V y) {i y : N}
    (hy : y ∈ (chartAt H' i).source) (hfy : f y ∈ (chartAt H (f i)).source) :
    localRep J F (V := (f : N → M) *ᵖ V) (fun y ↦ s (f y)) i =ᶠ[𝓝 (extChartAt J i y)]
      fun z ↦ localRep I F s (f i) (writtenInExtChartAt J I i f z) := by
  have hy' : y ∈ (extChartAt J i).source := by rwa [extChartAt_source]
  filter_upwards [extChartAt_preimage_mem_nhds' hy' ((map_continuous f).continuousAt
    ((chartAt H (f i)).open_source.mem_nhds hfy))] with z hz
  rw [localRep_pullback]
  exact (localRep_extChartAt I F s hz).symm

variable {f}

/-- The first-jet chart domains of `f*V` and `V` at `i` and `f i` correspond. -/
private theorem mem_baseSet_pullback {i y : N} (hy : y ∈ (chartAt H' i).source)
    (hfy : f y ∈ FirstJetBundle.baseSet (H := H) F V (f i)) :
    y ∈ FirstJetBundle.baseSet (H := H') F ((f : N → M) *ᵖ V) i :=
  (mem_baseSet_iff _ _).2 ⟨by
    simpa only [trivializationAt, FiberBundle.pullback_trivializationAt',
      Trivialization.pullback_baseSet, mem_preimage] using ((mem_baseSet_iff F V).1 hfy).1, hy⟩

/-- In the jet charts at `f i` and `i`, the transformation of symmetric jets by `f` written in
charts sends the `r`-jet of `s` to the `r`-jet of `s ∘ f`. -/
private theorem symmetricJetCoordChange_trivializationAt_jet {s : ∀ y, V y} {i y : N}
    (hf : ContMDiffAt J I r f y)
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) r (fun y ↦ TotalSpace.mk' F y (s y)) (f y))
    (hy : y ∈ (chartAt H' i).source) (hfy : f y ∈ FirstJetBundle.baseSet (H := H) F V (f i)) :
    symmetricJetCoordChange r (writtenInExtChartAt J I i f) (fun _ ↦ ContinuousLinearMap.id 𝕜 F)
        (extChartAt J i y) (trivializationAt (SymmetricJet 𝕜 E F r) (JetBundle I F V r) (f i)
          ⟨f y, jet I F r s (f y)⟩).2 =
      (trivializationAt (SymmetricJet 𝕜 E' F r) (JetBundle J F ((f : N → M) *ᵖ V) r) i
        ⟨y, jet (V := (f : N → M) *ᵖ V) J F r (fun y ↦ s (f y)) y⟩).2 := by
  have hfy' := ((mem_baseSet_iff F V).1 hfy).2
  have hy' : y ∈ (extChartAt J i).source := by rwa [extChartAt_source]
  have hσ : ContDiffAt 𝕜 r (localRep I F s (f i))
      (writtenInExtChartAt J I i f (extChartAt J i y)) := by
    rw [writtenInExtChartAt_apply_extChartAt hy']
    exact contDiffAt_localRep I F hs hfy
  have hφ : ContDiffAt 𝕜 r (writtenInExtChartAt J I i f) (extChartAt J i y) := by
    have h := ((contMDiffAt_iff_of_mem_source hy hfy').1 hf).2
    rwa [J.range_eq_univ, contDiffWithinAt_univ] at h
  have hr : minSmoothness 𝕜 (r : ℕ∞ω) ≤ r := by simp
  have hjet : (trivializationAt (SymmetricJet 𝕜 E F r) (JetBundle I F V r) (f i)
      ⟨f y, jet I F r s (f y)⟩).2 = mk _ (iteratedFDeriv_mem_symmetricJets (r := r) hσ hr) :=
    toJets_injective ((toJets_trivializationAt_jet hs hfy).trans (by
      rw [toJets_mk, writtenInExtChartAt_apply_extChartAt hy']))
  have hsf : ContMDiffAt J (J.prod 𝓘(𝕜, F)) r
      (fun z ↦ TotalSpace.mk' F (E := (f : N → M) *ᵖ V) z (s (f z))) y :=
    (Pullback.contMDiffAt_iff f hf).2 ⟨contMDiffAt_id, hs.comp y hf⟩
  refine toJets_injective ?_
  rw [hjet]
  refine (toJets_symmetricJetCoordChange_iteratedFDeriv hσ hr hφ contDiffAt_const).trans
    (Eq.trans ?_ (toJets_trivializationAt_jet hsf (mem_baseSet_pullback hy hfy)).symm)
  funext k
  exact ((localRep_pullback_eventuallyEq f s hy hfy').iteratedFDeriv (𝕜 := 𝕜)
    k.val).eq_of_nhds.symm

/-- **Jets pull back by the chain rule.** If `f` is `C^r` at `x`, the pullback of the `r`-jet at
`f x` of a section `s` that is `C^r` there is the `r`-jet at `x` of the pulled-back section
`s ∘ f`. -/
theorem pullbackMap_jet {s : ∀ y, V y} {x : N} (hf : ContMDiffAt J I r f x)
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) r (fun y ↦ TotalSpace.mk' F y (s y)) (f x)) :
    pullbackMap I J F r f x (jet I F r s (f x)) =
      jet (V := (f : N → M) *ᵖ V) J F r (fun y ↦ s (f y)) x := by
  -- The preferred trivializations at `f x` and `x` are the identity on the fibres there.
  have h := symmetricJetCoordChange_trivializationAt_jet hf hs (mem_chart_source H' x)
    (mem_baseSet_self F V (f x))
  have hM := (trivializationAt_apply_snd (f x) ⟨f x, jet I F r s (f x)⟩).trans
    (coordChange_self_apply (mem_baseSet_self F V (f x)) _)
  have hN := (trivializationAt_apply_snd x
    ⟨x, jet (V := (f : N → M) *ᵖ V) J F r (fun y ↦ s (f y)) x⟩).trans
      (coordChange_self_apply (mem_baseSet_self F ((f : N → M) *ᵖ V) x) _)
  exact (pullbackMap_apply f x _).trans ((congrArg _ hM).symm.trans (h.trans hN))

/-- **The pullback of jets is characterized by its action on jets of sections.** If `f` is `C^r` at
`x`, a map of `r`-jets which sends the `r`-jet at `f x` of every section `s` that is `C^r` there to
the `r`-jet of `s ∘ f` at `x` is the pullback along `f`. -/
theorem eq_pullbackMap_of_forall_jet {x : N} (hf : ContMDiffAt J I r f x)
    (T : JetBundle I F V r (f x) → JetBundle J F ((f : N → M) *ᵖ V) r x)
    (hT : ∀ s : ∀ y, V y,
      ContMDiffAt I (I.prod 𝓘(𝕜, F)) r (fun y ↦ TotalSpace.mk' F y (s y)) (f x) →
        T (jet I F r s (f x)) = jet (V := (f : N → M) *ᵖ V) J F r (fun y ↦ s (f y)) x) :
    T = pullbackMap I J F r f x := by
  funext A
  obtain ⟨s, hs, rfl⟩ := exists_contMDiffAt_jet_eq (n := r) (f x) A
  rw [hT s hs, pullbackMap_jet hf hs]

/-- **The pullback of jets in the jet charts.** If `f` is `C^r` at `y`, then in the preferred
trivializations of `JᵣV` at `f i` and of `Jᵣ(f*V)` at `i`, the pullback of jets at `y` is the
transformation of symmetric jets by `f` written in the charts at `i` and `f i`. -/
theorem trivializationAt_pullbackMap {i y : N} (hf : ContMDiffAt J I r f y)
    (hy : y ∈ (chartAt H' i).source) (hfy : f y ∈ FirstJetBundle.baseSet (H := H) F V (f i))
    (A : JetBundle I F V r (f y)) :
    (trivializationAt (SymmetricJet 𝕜 E' F r) (JetBundle J F ((f : N → M) *ᵖ V) r) i
        ⟨y, pullbackMap I J F r f y A⟩).2 =
      symmetricJetCoordChange r (writtenInExtChartAt J I i f)
        (fun _ ↦ ContinuousLinearMap.id 𝕜 F) (extChartAt J i y)
        (trivializationAt (SymmetricJet 𝕜 E F r) (JetBundle I F V r) (f i) ⟨f y, A⟩).2 := by
  obtain ⟨s, hs, rfl⟩ := exists_contMDiffAt_jet_eq (n := r) (f y) A
  rw [pullbackMap_jet hf hs, symmetricJetCoordChange_trivializationAt_jet hf hs hy hfy]

/-! ### Compatibility with values, truncations and top-order jets -/

variable (f) in
/-- The pullback of jets lies over the identity of `V_{f x} = (f*V)_x` on values. -/
@[simp]
theorem value_pullbackMap (x : N) (A : JetBundle I F V r (f x)) :
    value x (pullbackMap I J F r f x A) = value (f x) A := by
  rw [value_apply, value_apply, pullbackMap_apply]
  -- The transformation with the identity on the fibre keeps the component of order zero.
  have h (B : SymmetricJet 𝕜 E F r) : toJets 𝕜 E' F r (symmetricJetCoordChange r
      (writtenInExtChartAt J I x f) (fun _ ↦ ContinuousLinearMap.id 𝕜 F) (extChartAt J x x) B) 0 0 =
        toJets 𝕜 E F r B 0 0 := by
    rw [← valueL_apply, symmetricJetCoordChange_apply, valueL_symmetrizeJets]
    exact linearJetCoordChange_apply_zero _ _ _ _ _ _
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt']
  exact (congrArg _ (h A)).trans
    ((trivializationAt F V (f x)).symm_pullback f (mem_baseSet_trivializationAt F V (f x)) _)

/-- **The pullback of jets commutes with truncation**: for `r' ≤ r` and `f` of class `C^r'` at `x`,
truncating the pullback of an `r`-jet to order `r'` is pulling back its truncation. -/
theorem truncate_pullbackMap {r' : ℕ} [IsManifold I r' M] [IsManifold J r' N]
    [ContMDiffVectorBundle r' F V I] [ContMDiffVectorBundle r' F ((f : N → M) *ᵖ V) J]
    (hr : r' ≤ r) {x : N} (hf : ContMDiffAt J I r' f x) (A : JetBundle I F V r (f x)) :
    truncate hr x (pullbackMap I J F r f x A) =
      pullbackMap I J F r' f x (truncate hr (f x) A) := by
  rw [truncate_apply, pullbackMap_apply, pullbackMap_apply, truncate_apply]
  exact truncate_symmetricJetCoordChange hr hf.contDiffAt_writtenInExtChartAt contDiffAt_const A

/-- **The pullback on top-order jets.** The pullback along a map `f` that is `C^r` at `x` sends the
top-order jet of a multilinear map `A : T_{f x}M × ⋯ × T_{f x}M → V_{f x}` to the top-order jet of
`A ∘ (df_x × ⋯ × df_x)`: only the first derivative of `f` enters. -/
theorem pullbackMap_ofTop [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] {x : N}
    (hf : ContMDiffAt J I r f x)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin r ↦ TangentSpace I (f x)) (V (f x))) :
    pullbackMap I J F r f x (ofTop I F V r (f x) A) =
      ofTop J F ((f : N → M) *ᵖ V) r x
        (A.compContinuousLinearMap fun _ ↦ mfderiv J I f x) := by
  refine (pullbackMap_apply f x _).trans ((congrArg _ (ofTop_apply (f x) A)).trans
    ((symmetricJetCoordChange_ofTop hf.contDiffAt_writtenInExtChartAt contDiffAt_const _).trans
      (Eq.trans (congrArg (SymmetricJet.ofTop 𝕜 E' F r) ?_) (ofTop_apply x _).symm)))
  -- The trivialization of `f*V` at `x` reads `V_{f x}` as the trivialization of `V` at `f x` does.
  have ht := (trivializationAt F V (f x)).continuousLinearMapAt_pullback (𝕜 := 𝕜) f x
  refine ContinuousMultilinearMap.ext fun v ↦ ?_
  have hv : (fun i ↦ fderiv 𝕜 (writtenInExtChartAt J I x f) (extChartAt J x x) (v i)) =
      fun i ↦ mfderiv J I f x (v i) := by
    funext i
    -- In positive order `f` is differentiable at `x`, and `df_x` is its derivative in the charts.
    have hd := hf.mdifferentiableAt (Nat.cast_ne_zero.2 (Fin.pos i).ne')
    rw [mfderiv, ite_eq_left hd, J.range_eq_univ, fderivWithin_univ]
    rfl
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt']
  exact (congrArg (fun w ↦ (trivializationAt F V (f x)).continuousLinearMapAt 𝕜 (f x) (A w))
    hv).trans (congrArg (fun T : V (f x) →L[𝕜] F ↦ T (A fun i ↦ mfderiv J I f x (v i))) ht).symm

/-! ### Functoriality -/

/-- **The pullback of jets along the identity is the identity.** -/
theorem pullbackMap_id (x : M) (A : JetBundle I F V r x) :
    pullbackMap I I F r (ContMDiffMap.id : C^r⟮I, M; I, M⟯) x A = A := by
  have h : writtenInExtChartAt I I x (ContMDiffMap.id : C^r⟮I, M; I, M⟯)
      =ᶠ[𝓝 (extChartAt I x x)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := I) x] with z hz
    exact (extChartAt I x).right_inv hz
  refine (pullbackMap_apply (ContMDiffMap.id : C^r⟮I, M; I, M⟯) x A).trans ?_
  rw [symmetricJetCoordChange_congr h .rfl, symmetricJetCoordChange_id]
  exact ContinuousLinearMap.id_apply A

/-- **The pullback of jets is functorial**: pulling back along `f ∘ g` is pulling back along `f`
and then along `g`. The jets of `(f ∘ g)*V = g*(f*V)` are compared in the same coordinates. -/
theorem pullbackMap_comp {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*}
    [TopologicalSpace H''] {L : ModelWithCorners 𝕜 E'' H''} [L.Boundaryless] {P : Type*}
    [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold L r P]
    (f : C^r⟮J, N; I, M⟯) (g : C^r⟮L, P; J, N⟯) (z : P) (A : JetBundle I F V r (f (g z))) :
    pullbackMap I L F r (f.comp g) z A =
      pullbackMap (V := (f : N → M) *ᵖ V) J L F r g z (pullbackMap I J F r f (g z) A) := by
  have hf := (f.contMDiff (g z)).contDiffAt_writtenInExtChartAt
  have hg := (g.contMDiff z).contDiffAt_writtenInExtChartAt
  have hz : writtenInExtChartAt L J z g (extChartAt L z z) = extChartAt J (g z) (g z) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source z)
  -- Near the image of `z`, the map `f ∘ g` in charts is the composite of `f` and `g` in charts.
  have hfg : writtenInExtChartAt L I z (f.comp g) =ᶠ[𝓝 (extChartAt L z z)]
      writtenInExtChartAt J I (g z) f ∘ writtenInExtChartAt L J z g := by
    have h := writtenInExtChartAt_comp (I := L) (I' := J) (I'' := I) (g := f)
      (g.contMDiff.continuous.continuousAt (x := z)).continuousWithinAt (s := univ)
    rwa [preimage_univ, univ_inter, L.range_eq_univ, nhdsWithin_univ] at h
  refine (pullbackMap_apply (f.comp g) z A).trans ?_
  refine Eq.trans ?_ (pullbackMap_apply (V := (f : N → M) *ᵖ V) g z _).symm
  refine Eq.trans ?_ (congrArg (symmetricJetCoordChange r (writtenInExtChartAt L J z g)
    (fun _ ↦ ContinuousLinearMap.id 𝕜 F) (extChartAt L z z)) (pullbackMap_apply f (g z) A)).symm
  rw [← hz] at hf ⊢
  refine Eq.trans ?_ (symmetricJetCoordChange_comp
    (g₁ := fun _ ↦ ContinuousLinearMap.id 𝕜 F) (g₂ := fun _ ↦ ContinuousLinearMap.id 𝕜 F) hf
    contDiffAt_const hg contDiffAt_const (by simp) A).symm
  rw [ContinuousLinearMap.id_comp, symmetricJetCoordChange_congr hfg .rfl]

/-! ### Local diffeomorphisms and open subsets -/

section LocalDiffeomorph

/-- The local inverse of `f` written in the charts at `f x` and `x`. The map
`writtenInExtChartAt I J (f x) hf.localInverse` uses instead the chart at `hf.localInverse (f x)`,
which is equal to `x` but not by definition. -/
private def writtenLocalInverse {x : N} (hf : IsLocalDiffeomorphAt J I r f x) : E → E' :=
  extChartAt J x ∘ hf.localInverse ∘ (extChartAt I (f x)).symm

omit [I.Boundaryless] [J.Boundaryless] [ContinuousMapClass K N M] [IsManifold I r M]
  [IsManifold J r N] in
/-- The local inverse of `f` written in charts sends the image of `f x` to the image of `x`. -/
private theorem writtenLocalInverse_extChartAt {x : N} (hf : IsLocalDiffeomorphAt J I r f x) :
    writtenLocalInverse hf (extChartAt I (f x) (f x)) = extChartAt J x x := by
  simp only [writtenLocalInverse, Function.comp_apply, extChartAt_to_inv,
    hf.localInverse_left_inv hf.localInverse_mem_target]

omit [J.Boundaryless] [ContinuousMapClass K N M] [IsManifold I r M] [IsManifold J r N] in
/-- The local inverse of `f` written in charts is `C^r` at the image of `f x`. -/
private theorem contDiffAt_writtenLocalInverse {x : N} (hf : IsLocalDiffeomorphAt J I r f x) :
    ContDiffAt 𝕜 r (writtenLocalInverse hf) (extChartAt I (f x) (f x)) := by
  have h := hf.contMDiffAt_localInverse.contDiffAt_writtenInExtChartAt
  rwa [writtenInExtChartAt, hf.localInverse_left_inv hf.localInverse_mem_target] at h

omit [J.Boundaryless] [ContinuousMapClass K N M] [IsManifold I r M] [IsManifold J r N] in
/-- Near the image of `f x`, the local inverse of `f` written in charts is a right inverse of `f`
written in charts. -/
private theorem writtenInExtChartAt_comp_writtenLocalInverse {x : N}
    (hf : IsLocalDiffeomorphAt J I r f x) :
    writtenInExtChartAt J I x f ∘ writtenLocalInverse hf =ᶠ[𝓝 (extChartAt I (f x) (f x))] id := by
  have ht : Tendsto (extChartAt I (f x)).symm (𝓝 (extChartAt I (f x) (f x))) (𝓝 (f x)) := by
    simpa only [ContinuousAt, extChartAt_to_inv] using continuousAt_extChartAt_symm (I := I) (f x)
  have hsource : ∀ᶠ y in 𝓝 (f x), hf.localInverse y ∈ (extChartAt J x).source :=
    hf.continuousAt_localInverse.preimage_mem_nhds (by
      rw [hf.localInverse_left_inv hf.localInverse_mem_target]
      exact extChartAt_source_mem_nhds x)
  filter_upwards [extChartAt_target_mem_nhds (I := I) (f x), ht.eventually hsource,
    ht.eventually hf.localInverse_eventuallyEq_right] with z hz hzx hzf
  simp only [Function.comp_apply, id_eq] at hzf
  simp only [writtenInExtChartAt, writtenLocalInverse, Function.comp_apply, id_eq,
    (extChartAt J x).left_inv hzx, hzf, (extChartAt I (f x)).right_inv hz]

omit [I.Boundaryless] [IsManifold I r M] [IsManifold J r N] in
/-- Near the image of `x`, the local inverse of `f` written in charts is a left inverse of `f`
written in charts. -/
private theorem writtenLocalInverse_comp_writtenInExtChartAt {x : N}
    (hf : IsLocalDiffeomorphAt J I r f x) :
    writtenLocalInverse hf ∘ writtenInExtChartAt J I x f =ᶠ[𝓝 (extChartAt J x x)] id := by
  have ht : Tendsto (extChartAt J x).symm (𝓝 (extChartAt J x x)) (𝓝 x) := by
    simpa only [ContinuousAt, extChartAt_to_inv] using continuousAt_extChartAt_symm (I := J) x
  have hsource : ∀ᶠ y in 𝓝 x, f y ∈ (extChartAt I (f x)).source :=
    (map_continuous f).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x))
  filter_upwards [extChartAt_target_mem_nhds (I := J) x, ht.eventually hsource,
    ht.eventually hf.localInverse_eventuallyEq_left] with z hz hzx hzf
  simp only [Function.comp_apply, id_eq] at hzf
  simp only [writtenInExtChartAt, writtenLocalInverse, Function.comp_apply, id_eq,
    (extChartAt I (f x)).left_inv hzx, hzf, (extChartAt J x).right_inv hz]

variable (I J F r) (f)

/-- **The pullback of `r`-jets along a local diffeomorphism** `f` at `x` is a continuous linear
equivalence `(JᵣV)_{f x} ≃L[𝕜] (Jᵣ(f*V))_x`. Its inverse is the transformation of symmetric jets
by the local inverse of `f` written in charts. This covers diffeomorphisms and the inclusions of
open subsets. -/
def pullbackEquiv {x : N} (hf : IsLocalDiffeomorphAt J I r f x) :
    JetBundle I F V r (f x) ≃L[𝕜] JetBundle J F ((f : N → M) *ᵖ V) r x :=
  have hc := hf.contMDiffAt.contDiffAt_writtenInExtChartAt
  have hx := writtenInExtChartAt_apply_extChartAt (I := J) (I' := I) (f := f)
    (mem_extChartAt_source (I := J) x)
  ContinuousLinearEquiv.ofContinuousLinearMap (pullbackMap I J F r f x)
    (symmetricJetCoordChange r (writtenLocalInverse hf) (fun _ ↦ ContinuousLinearMap.id 𝕜 F)
      (extChartAt I (f x) (f x)))
    (ContinuousLinearMap.ext fun A ↦ by
      have h := symmetricJetCoordChange_apply_of_comp_eventuallyEq_id
        (by rw [hx]; exact contDiffAt_writtenLocalInverse hf) hc
        (writtenLocalInverse_comp_writtenInExtChartAt hf) A
      rw [hx] at h
      exact h)
    (ContinuousLinearMap.ext fun A ↦ by
      have h := symmetricJetCoordChange_apply_of_comp_eventuallyEq_id
        (by rw [writtenLocalInverse_extChartAt]; exact hc) (contDiffAt_writtenLocalInverse hf)
        (writtenInExtChartAt_comp_writtenLocalInverse hf) A
      rw [writtenLocalInverse_extChartAt] at h
      exact h)

variable {I J F r}

/-- The pullback of jets along a local diffeomorphism acts as the pullback of jets along the
underlying map. -/
@[simp]
theorem pullbackEquiv_apply {x : N} (hf : IsLocalDiffeomorphAt J I r f x)
    (A : JetBundle I F V r (f x)) :
    pullbackEquiv I J F r f hf A = pullbackMap I J F r f x A :=
  (rfl)

/-- As a continuous linear map, the pullback of jets along a local diffeomorphism is the pullback
of jets along the underlying map. -/
@[simp]
theorem coe_pullbackEquiv {x : N} (hf : IsLocalDiffeomorphAt J I r f x) :
    (pullbackEquiv (V := V) I J F r f hf).toContinuousLinearMap = pullbackMap I J F r f x :=
  ContinuousLinearMap.ext (pullbackEquiv_apply f hf)

/-- The inverse of the pullback of jets along a local diffeomorphism `f` at `x` sends the `r`-jet
at `x` of a pulled-back section `s ∘ f` to the `r`-jet of `s` at `f x`. -/
theorem pullbackEquiv_symm_jet {x : N} (hf : IsLocalDiffeomorphAt J I r f x) {s : ∀ y, V y}
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) r (fun y ↦ TotalSpace.mk' F y (s y)) (f x)) :
    (pullbackEquiv I J F r f hf).symm
        (jet (V := (f : N → M) *ᵖ V) J F r (fun y ↦ s (f y)) x) = jet I F r s (f x) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, pullbackEquiv_apply, pullbackMap_jet hf.contMDiffAt hs]

end LocalDiffeomorph

/-- **Along the inclusion of an open subset, the pullback of jets is their restriction**
`TopologicalSpace.Opens.restrictJetEquiv`, which keeps the derivative tuple. -/
theorem pullbackMap_subtypeVal (U : Opens M) (x : U) (A : JetBundle I F V r (x : M)) :
    pullbackMap I I F r (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) x A =
      U.restrictJetEquiv I F V r x A := by
  have h : writtenInExtChartAt I I x (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M))
      =ᶠ[𝓝 (extChartAt I x x)] id := by
    filter_upwards [extChartAt_target_mem_nhds (I := I) x] with z hz
    exact (U.extChartAt_apply x _).symm.trans ((extChartAt I x).right_inv hz)
  refine toJets_injective (Eq.trans (congrArg (toJets 𝕜 E F r) ?_)
    (U.toJets_restrictJetEquiv x A).symm)
  refine (pullbackMap_apply (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) x A).trans ?_
  rw [symmetricJetCoordChange_congr h .rfl, symmetricJetCoordChange_id]
  exact ContinuousLinearMap.id_apply A

/-! ### The pullback in coordinates -/

/-- **The pullback of jets as a section of `Hom(f*(JᵣV), Jᵣ(f*V))`, in coordinates.** Read in the
preferred trivializations of `f*(JᵣV)` and `Jᵣ(f*V)` at `x₀`, the pullback at a point `y` of their
domains, where `f` is `C^r`, is the transformation of symmetric jets by `f` written in the charts
at `x₀` and `f x₀`. -/
theorem inCoordinates_pullbackMap {x₀ y : N} (hf : ContMDiffAt J I r f y)
    (hy : y ∈ (chartAt H' x₀).source) (hfy : f y ∈ FirstJetBundle.baseSet (H := H) F V (f x₀)) :
    ContinuousLinearMap.inCoordinates (SymmetricJet 𝕜 E F r) ((f : N → M) *ᵖ (JetBundle I F V r))
        (SymmetricJet 𝕜 E' F r) (JetBundle J F ((f : N → M) *ᵖ V) r) x₀ y x₀ y
        (pullbackMap I J F r f y) =
      symmetricJetCoordChange r (writtenInExtChartAt J I x₀ f)
        (fun _ ↦ ContinuousLinearMap.id 𝕜 F) (extChartAt J x₀ y) := by
  have hyV : f y ∈
      (trivializationAt (SymmetricJet 𝕜 E F r) (JetBundle I F V r) (f x₀)).baseSet := by
    rwa [baseSet_trivializationAt]
  have hyV' : y ∈ (trivializationAt (SymmetricJet 𝕜 E' F r)
      (JetBundle J F ((f : N → M) *ᵖ V) r) x₀).baseSet := by
    rw [baseSet_trivializationAt]
    exact mem_baseSet_pullback hy hfy
  refine ContinuousLinearMap.ext fun A ↦ ?_
  -- The jet over `f y` with coordinates `A`.
  set B : JetBundle I F V r (f y) :=
    (trivializationAt (SymmetricJet 𝕜 E F r) (JetBundle I F V r) (f x₀)).symm (f y) A
  have hB : (trivializationAt (SymmetricJet 𝕜 E F r) ((f : N → M) *ᵖ (JetBundle I F V r)) x₀).symmL
      𝕜 y A = B := by
    simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
      Trivialization.pullback_symmL_apply]
    exact Trivialization.symmL_apply _ hyV A
  have hcoord : ContinuousLinearMap.inCoordinates (SymmetricJet 𝕜 E F r)
      ((f : N → M) *ᵖ (JetBundle I F V r)) (SymmetricJet 𝕜 E' F r)
      (JetBundle J F ((f : N → M) *ᵖ V) r) x₀ y x₀ y (pullbackMap I J F r f y) A =
      (trivializationAt (SymmetricJet 𝕜 E' F r) (JetBundle J F ((f : N → M) *ᵖ V) r) x₀
        ).continuousLinearMapAt 𝕜 y (pullbackMap I J F r f y B) := by
    rw [← hB]
    -- `inCoordinates` is by definition the composite of the two charts with the map; the fibres
    -- of `f*(JᵣV)` and `JᵣV` over `y` and `f y` agree only after unfolding the pullback, so the
    -- composite cannot be split by `ContinuousLinearMap.comp_apply`.
    rfl
  rw [hcoord]
  refine (Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hyV' _).trans
    ((trivializationAt_pullbackMap hf hy hfy B).trans ?_)
  rw [Trivialization.apply_mk_symm _ hyV]

/-! ### Smoothness of the pullback -/

variable (f) in
/-- **The pullback of jets along a `C^(n+r)` map is a `C^n` bundle morphism**: if `f` is `C^(n+r)`
at `x₀`, then `y ↦ f^*_y` is a `C^n` section at `x₀` of `Hom(f*(JᵣV), Jᵣ(f*V))`. -/
theorem contMDiffAt_pullbackMap {n : ℕ∞ω} {x₀ : N} (hf : ContMDiffAt J I (n + r) f x₀) :
    ContMDiffAt J (J.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E' F r)) n
      (fun y ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E' F r)
        (E := fun y ↦ ((f : N → M) *ᵖ (JetBundle I F V r)) y →L[𝕜]
          JetBundle J F ((f : N → M) *ᵖ V) r y) y (pullbackMap I J F r f y)) x₀ := by
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  -- In the charts at `x₀`, the pullback is the transformation of symmetric jets by `f` written in
  -- charts, which depends `C^n` on the chart coordinate.
  have hQ : ContMDiffAt J 𝓘(𝕜, SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E' F r) n
      (symmetricJetCoordChange r (writtenInExtChartAt J I x₀ f)
        (fun _ ↦ ContinuousLinearMap.id 𝕜 F) ∘ extChartAt J x₀) x₀ :=
    (hf.contDiffAt_writtenInExtChartAt.symmetricJetCoordChange contDiffAt_const
      le_rfl).contMDiffAt.comp x₀ contMDiffAt_extChartAt
  refine hQ.congr_of_eventuallyEq ?_
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := r) (by simp)).1 (hf.of_le le_add_self),
    (chartAt H' x₀).open_source.mem_nhds (mem_chart_source H' x₀),
    hf.continuousAt.preimage_mem_nhds
      ((FirstJetBundle.isOpen_baseSet (H := H) F V (f x₀)).mem_nhds (mem_baseSet_self F V (f x₀)))]
    with y hfy hy hyV
  exact inCoordinates_pullbackMap hfy hy hyV

variable (f) in
/-- **The pullback of jets along a `C^(n+r)` map is a `C^n` bundle morphism**: if `f` is
`C^(n+r)`, then `y ↦ f^*_y` is a `C^n` section of `Hom(f*(JᵣV), Jᵣ(f*V))`. -/
theorem contMDiff_pullbackMap {n : ℕ∞ω} (hf : ContMDiff J I (n + r) f) :
    ContMDiff J (J.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E' F r)) n
      fun y ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E' F r)
        (E := fun y ↦ ((f : N → M) *ᵖ (JetBundle I F V r)) y →L[𝕜]
          JetBundle J F ((f : N → M) *ᵖ V) r y) y (pullbackMap I J F r f y) :=
  fun x₀ ↦ contMDiffAt_pullbackMap f (hf x₀)

variable (f) in
/-- **The pullback of jets along a smooth map is a smooth bundle morphism**
`f*(JᵣV) → Jᵣ(f*V)`. -/
theorem contMDiff_infty_pullbackMap (hf : ContMDiff J I ∞ f) :
    ContMDiff J (J.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E' F r)) ∞
      fun y ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E' F r)
        (E := fun y ↦ ((f : N → M) *ᵖ (JetBundle I F V r)) y →L[𝕜]
          JetBundle J F ((f : N → M) *ᵖ V) r y) y (pullbackMap I J F r f y) := by
  have h : (∞ : ℕ∞ω) + r = ∞ := by exact_mod_cast top_add (r : ℕ∞)
  exact contMDiff_pullbackMap (n := ∞) f (by rw [h]; exact hf)

/-- **Pullback of `C^n` sections of jet bundles.** If `σ` is a section of `JᵣV` which is `C^n` at
`f x₀`, and `f` is `C^(n+r)` at `x₀`, then its pullback `y ↦ f^*_y (σ (f y))` is a section of
`Jᵣ(f*V)` which is `C^n` at `x₀`. -/
theorem contMDiffAt_pullbackMap_apply {n : ℕ∞ω} {σ : ∀ x, JetBundle I F V r x} {x₀ : N}
    (hf : ContMDiffAt J I (n + r) f x₀)
    (hσ : ContMDiffAt I (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) n
      (fun x ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F r) x (σ x)) (f x₀)) :
    ContMDiffAt J (J.prod 𝓘(𝕜, SymmetricJet 𝕜 E' F r)) n
      (fun y ↦ TotalSpace.mk' (SymmetricJet 𝕜 E' F r) (E := JetBundle J F ((f : N → M) *ᵖ V) r) y
        (pullbackMap I J F r f y (σ (f y)))) x₀ := by
  have hf' : ContMDiffAt J I n f x₀ := hf.of_le le_self_add
  -- `y ↦ σ (f y)` is a `C^n` section of `f*(JᵣV)`, to which the `C^n` bundle morphism applies.
  have hσf : ContMDiffAt J (J.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) n
      (fun y ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F r)
        (E := (f : N → M) *ᵖ (JetBundle I F V r)) y (σ (f y))) x₀ :=
    (Pullback.contMDiffAt_iff f hf').2 ⟨contMDiffAt_id, hσ.comp x₀ hf'⟩
  exact ContMDiffAt.clm_bundle_apply (E₁ := (f : N → M) *ᵖ (JetBundle I F V r))
    (E₂ := JetBundle J F ((f : N → M) *ᵖ V) r) (contMDiffAt_pullbackMap f hf) hσf

/-- **Pullback of `C^n` sections of jet bundles.** If `σ` is a `C^n` section of `JᵣV` and `f` is
`C^(n+r)`, then its pullback `y ↦ f^*_y (σ (f y))` is a `C^n` section of `Jᵣ(f*V)`. -/
theorem contMDiff_pullbackMap_apply {n : ℕ∞ω} {σ : ∀ x, JetBundle I F V r x}
    (hf : ContMDiff J I (n + r) f)
    (hσ : ContMDiff I (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) n
      (fun x ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F r) x (σ x))) :
    ContMDiff J (J.prod 𝓘(𝕜, SymmetricJet 𝕜 E' F r)) n
      fun y ↦ TotalSpace.mk' (SymmetricJet 𝕜 E' F r) (E := JetBundle J F ((f : N → M) *ᵖ V) r) y
        (pullbackMap I J F r f y (σ (f y))) :=
  fun x₀ ↦ contMDiffAt_pullbackMap_apply (hf x₀) (hσ (f x₀))

end Order

/-! ### Order one -/

section OrderOne

variable {I J F}
variable [IsManifold I 1 M] [IsManifold J 1 N] [ContMDiffVectorBundle 1 F V I]

/-! The bundle of `1`-jets asks for smoothness at the cast `((1 : ℕ) : ℕ∞ω)` of its order; these
local instances supply it from smoothness at `1 : ℕ∞ω`. -/

local instance : IsManifold I ((1 : ℕ) : ℕ∞ω) M := by rwa [Nat.cast_one]

local instance : IsManifold J ((1 : ℕ) : ℕ∞ω) N := by rwa [Nat.cast_one]

local instance : ContMDiffVectorBundle ((1 : ℕ) : ℕ∞ω) F V I := by rwa [Nat.cast_one]

local instance (f : C^1⟮J, N; I, M⟯) :
    ContMDiffVectorBundle ((1 : ℕ) : ℕ∞ω) F ((f : N → M) *ᵖ V) J := by
  rw [Nat.cast_one]; infer_instance

/-- **In order one, the pullback of jets is that of first jets**: the identification
`TauCeti.JetBundle.firstJetBundleEquiv` of the bundle of `1`-jets with the first-jet bundle
intertwines `TauCeti.JetBundle.pullbackMap` and `TauCeti.FirstJetBundle.pullbackMap`. -/
theorem firstJetBundleEquiv_pullbackMap (f : C^1⟮J, N; I, M⟯) (x : N)
    (A : JetBundle I F V 1 (f x)) :
    firstJetBundleEquiv J F ((f : N → M) *ᵖ V) x (pullbackMap I J F 1 f x A) =
      FirstJetBundle.pullbackMap I J F f x (firstJetBundleEquiv I F V (f x) A) := by
  obtain ⟨s, hs, rfl⟩ := exists_contMDiffAt_jet_eq (n := 1) (f x) A
  rw [pullbackMap_jet (by simpa using f.contMDiff.contMDiffAt) (by simpa using hs),
    firstJetBundleEquiv_jet, FirstJetBundle.pullbackMap_jet f (hs.mdifferentiableAt one_ne_zero)]
  exact firstJetBundleEquiv_jet (V := (f : N → M) *ᵖ V) (fun y ↦ s (f y)) x

end OrderOne

end JetBundle

end TauCeti
