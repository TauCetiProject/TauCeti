/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Diffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates.Inverse
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Smooth pullback of first-jet bundles

Pulling back sections along a base map induces a morphism from the pullback of the first-jet
bundle to the first-jet bundle of the pullback. In fixed charts the morphism keeps the value
coordinate and precomposes the derivative coordinate with the differential in those charts.
We prove this formula using `FirstJetBundle.pullbackMap_jet` and the coordinate description
of jets of sections. In particular a smooth diffeomorphism of bases induces a smooth
identification of the two bundles.

See Kolář, Michor and Slovák, *Natural Operations in Differential Geometry*, §§12.16–12.17
for first jets and their transformation under changes of coordinates.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.FirstJetBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommMonoid (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

local notation "JModel" => F × (E →L[𝕜] F)
local notation "JModel'" => F × (E' →L[𝕜] F)

section Coordinates

variable [IsManifold I 1 M] [IsManifold J 1 N] [ContMDiffVectorBundle 1 F V I]
  (f : C^1⟮J, N; I, M⟯)

omit [NormedSpace 𝕜 F] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  [IsManifold I 1 M] [IsManifold J 1 N] [ContMDiffVectorBundle 1 F V I] in
private theorem localRep_pullback (s : ∀ y, V y) (x₀ : N) :
    localRep J F (V := (f : N → M) *ᵖ V) (fun y ↦ s (f y)) x₀ =
      ((fun y ↦ (trivializationAt F V (f x₀) ⟨y, s y⟩).2) ∘ f) ∘ (extChartAt J x₀).symm := by
  funext z
  refine (localRep_apply J F (V := (f : N → M) *ᵖ V) (fun y ↦ s (f y)) x₀ z).trans ?_
  simp only [trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.pullback_apply, Function.comp_apply]
  rfl

private theorem fderivWithin_localRep_pullback {s : ∀ y, V y} {x₀ x : N}
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun y ↦ TotalSpace.mk' F y (s y)) (f x))
    (hx : x ∈ (chartAt H' x₀).source) (hy : f x ∈ baseSet (H := H) F V (f x₀)) :
    fderivWithin 𝕜 (localRep J F (V := (f : N → M) *ᵖ V) (fun y ↦ s (f y)) x₀)
        (range J) (extChartAt J x₀ x) =
      (fderivWithin 𝕜 (localRep I F s (f x₀)) (range I) (extChartAt I (f x₀) (f x))).comp
        (inTangentCoordinates J I id f (mfderiv J I f) x₀ x) := by
  let g : M → F := fun y ↦ (trivializationAt F V (f x₀) ⟨y, s y⟩).2
  have hy₀ := (mem_baseSet_iff F V).1 hy
  have hg : MDifferentiableAt I 𝓘(𝕜, F) g (f x) :=
    ((trivializationAt F V (f x₀)).mdifferentiableAt_section_iff I s hy₀.1).1 hs
  have hf := f.contMDiff.mdifferentiableAt (x := x) one_ne_zero
  have hx' : x ∈ (extChartAt J x₀).source := by rwa [extChartAt_source]
  have hy' := mem_extChartAt_source_of_mem_baseSet I hy
  have hxt := (extChartAt J x₀).map_source hx'
  have hyt := (extChartAt I (f x₀)).map_source hy'
  have h₁ := mfderiv_comp_mfderivWithin_of_eq hg (mdifferentiableWithinAt_extChartAt_symm hyt)
    (I.uniqueMDiffOn _ (extChartAt_target_subset_range _ hyt)) ((extChartAt I (f x₀)).left_inv hy')
  have h₂ := mfderiv_comp_mfderivWithin_of_eq (hg.comp x hf)
    (mdifferentiableWithinAt_extChartAt_symm hxt)
    (J.uniqueMDiffOn _ (extChartAt_target_subset_range _ hxt)) ((extChartAt J x₀).left_inv hx')
  rw [mfderivWithin_eq_fderivWithin] at h₁ h₂
  -- In model spaces the canonical tangent-space identification is the identity on vectors.
  have hcancel := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hy'
  have hbase : localRep I F s (f x₀) = g ∘ (extChartAt I (f x₀)).symm :=
    funext (localRep_apply I F s (f x₀))
  rw [localRep_pullback, hbase]
  have h₁' : fderivWithin 𝕜 (g ∘ (extChartAt I (f x₀)).symm) (range I) (extChartAt I (f x₀) (f x)) =
      (mfderiv I 𝓘(𝕜, F) g (f x) : E →L[𝕜] F).comp
        (mfderivWithin 𝓘(𝕜, E) I (extChartAt I (f x₀)).symm (range I)
          (extChartAt I (f x₀) (f x))) := h₁
  have h₂' : fderivWithin 𝕜 ((g ∘ f) ∘ (extChartAt J x₀).symm) (range J) (extChartAt J x₀ x) =
      (mfderiv J 𝓘(𝕜, F) (g ∘ f) x : E' →L[𝕜] F).comp
        (mfderivWithin 𝓘(𝕜, E') J (extChartAt J x₀).symm (range J) (extChartAt J x₀ x)) := h₂
  have hcomp : (mfderiv J 𝓘(𝕜, F) (g ∘ f) x : E' →L[𝕜] F) =
      (mfderiv I 𝓘(𝕜, F) g (f x) : E →L[𝕜] F).comp (mfderiv J I f x) :=
    mfderiv_comp x hg hf
  have hcoords : inTangentCoordinates J I id f (mfderiv J I f) x₀ x =
      (mfderiv I 𝓘(𝕜, E) (extChartAt I (f x₀)) (f x) : E →L[𝕜] E).comp
        ((mfderiv J I f x : E' →L[𝕜] E).comp
          (mfderivWithin 𝓘(𝕜, E') J (extChartAt J x₀).symm (range J) (extChartAt J x₀ x))) :=
    inTangentCoordinates_eq_mfderiv_comp_abuse (f := id) hx hy₀.2
  rw [h₁', h₂', hcomp, hcoords]
  let L : E →L[𝕜] F := mfderiv I 𝓘(𝕜, F) g (f x)
  let D : E' →L[𝕜] E := mfderiv J I f x
  let S : E →L[𝕜] E :=
    mfderivWithin 𝓘(𝕜, E) I (extChartAt I (f x₀)).symm (range I) (extChartAt I (f x₀) (f x))
  let T : E →L[𝕜] E := mfderiv I 𝓘(𝕜, E) (extChartAt I (f x₀)) (f x)
  let S' : E' →L[𝕜] E' :=
    mfderivWithin 𝓘(𝕜, E') J (extChartAt J x₀).symm (range J) (extChartAt J x₀ x)
  have hST : S.comp T = ContinuousLinearMap.id 𝕜 E := hcancel
  -- Read the derivatives as maps of model spaces so the composition lemmas use common types.
  change (L.comp D).comp S' = (L.comp S).comp (T.comp (D.comp S'))
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc S T, hST, ContinuousLinearMap.id_comp]

/-- In the fixed first-jet charts at `f x₀` and `x₀`, pullback preserves the value coordinate
and precomposes the derivative coordinate by the differential in the fixed tangent charts. -/
theorem trivializationAt_pullbackMap {x₀ x : N} (hx : x ∈ (chartAt H' x₀).source)
    (hy : f x ∈ baseSet (H := H) F V (f x₀)) (p : FirstJetBundle I F V (f x)) :
    (trivializationAt JModel' (FirstJetBundle J F ((f : N → M) *ᵖ V)) x₀
      ⟨x, pullbackMap I J F f x p⟩).2 =
      (ContinuousLinearMap.id 𝕜 F).firstJetPullback 0
        (inTangentCoordinates J I id f (mfderiv J I f) x₀ x)
        (trivializationAt JModel (FirstJetBundle I F V) (f x₀) ⟨f x, p⟩).2 := by
  obtain ⟨s, hs, rfl⟩ := exists_contMDiffAt_jet_eq I F (n := 1) (f x) p
  have hs' := hs.mdifferentiableAt one_ne_zero
  have hpb : ContMDiffAt J (J.prod 𝓘(𝕜, F)) 1
      (fun y ↦ TotalSpace.mk' F (E := (f : N → M) *ᵖ V) y (s (f y))) x :=
    (Pullback.contMDiffAt_iff f f.contMDiff.contMDiffAt).2
      ⟨contMDiffAt_id, hs.comp x f.contMDiff.contMDiffAt⟩
  have hx' : x ∈ baseSet (H := H') F ((f : N → M) *ᵖ V) x₀ := by
    rw [mem_baseSet_iff]
    exact ⟨by simpa only [trivializationAt, FiberBundle.pullback_trivializationAt',
      Trivialization.pullback_baseSet, Set.mem_preimage] using ((mem_baseSet_iff F V).1 hy).1, hx⟩
  rw [pullbackMap_jet (I := I) (J := J) (F := F) (f := f) hs',
    trivializationAt_jet J F (V := (f : N → M) *ᵖ V) (hpb.mdifferentiableAt one_ne_zero) hx',
    trivializationAt_jet I F hs' hy, ContinuousLinearMap.firstJetPullback_apply]
  refine Prod.ext ?_ ?_
  · simp only [ContinuousLinearMap.id_apply, trivializationAt,
      FiberBundle.pullback_trivializationAt', Trivialization.pullback_apply]
    rfl
  · simpa only [ContinuousLinearMap.flip_zero, zero_apply, zero_add,
      ContinuousLinearMap.id_comp] using fderivWithin_localRep_pullback f hs' hx hy

end Coordinates

section Regularity

variable {n : ℕ∞ω} [IsManifold I (n + 1) M] [IsManifold J (n + 1) N]
  [ContMDiffVectorBundle 1 F V I]
  (f : C^1⟮J, N; I, M⟯)

local notation "SourceJets" => ((f : N → M) *ᵖ (FirstJetBundle I F V))
local notation "TargetJets" => FirstJetBundle J F ((f : N → M) *ᵖ V)

/-- The morphism on first-jet total spaces induced by a `C^(n+1)` base map is `C^n`. -/
theorem contMDiff_totalSpace_pullbackMap (hf : ContMDiff J I (n + 1) f) :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := n + 1) le_add_self
    ContMDiff (J.prod 𝓘(𝕜, JModel)) (J.prod 𝓘(𝕜, JModel')) n
      (fun p : TotalSpace JModel SourceJets ↦
        TotalSpace.mk' JModel' (E := TargetJets) p.proj (pullbackMap I J F f p.proj p.snd)) := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : IsManifold J 1 N := .of_le (n := n + 1) le_add_self
  intro p₀
  let x₀ := p₀.proj
  let coord : TotalSpace JModel SourceJets → JModel :=
    fun p ↦ (trivializationAt JModel (FirstJetBundle I F V) (f x₀) (Pullback.lift f p)).2
  have hcoord : ContMDiffAt (J.prod 𝓘(𝕜, JModel)) 𝓘(𝕜, JModel) n coord p₀ := by
    have h := (contMDiffAt_totalSpace_iff.1
      (Pullback.contMDiffAt_lift f (hf.of_le le_self_add).contMDiffAt
        (p := p₀) : ContMDiffAt (J.prod 𝓘(𝕜, JModel)) (I.prod 𝓘(𝕜, JModel)) n _ p₀)).2
    exact h
  have hproj : ContMDiffAt (J.prod 𝓘(𝕜, JModel)) J n
      (TotalSpace.proj : TotalSpace JModel SourceJets → N) p₀ :=
    (contMDiff_proj _).contMDiffAt
  have hD := (hf.contMDiffAt.mfderiv_inTangentCoordinates le_rfl
    (mem_chart_source H' x₀) (mem_chart_source H (f x₀))).comp p₀ hproj
  refine contMDiffAt_totalSpace_iff.2 ⟨hproj, ?_⟩
  have hc := (contMDiffAt_prod_module_iff coord).1 hcoord
  have hmodel := hc.1.prodMk_space (hc.2.clm_comp hD)
  refine hmodel.congr_of_eventuallyEq ?_
  filter_upwards [
    hproj.continuousAt.preimage_mem_nhds ((chartAt H' x₀).open_source.mem_nhds
      (mem_chart_source H' x₀)),
    (f.contMDiff.continuous.continuousAt.comp hproj.continuousAt).preimage_mem_nhds
      ((isOpen_baseSet (H := H) F V (f x₀)).mem_nhds
        (mem_baseSet_self (H := H) F V (f x₀)))] with p hx hy
  simp only [coord, Function.comp_apply, Pullback.lift]
  simpa only [ContinuousLinearMap.firstJetPullback_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_zero, zero_apply, zero_add, ContinuousLinearMap.id_comp] using
    trivializationAt_pullbackMap f hx hy p.snd

end Regularity

section Diffeomorphism

variable {n : ℕ∞ω} [IsManifold I (n + 1) M] [IsManifold J (n + 1) N]
  [ContMDiffVectorBundle 1 F V I]
  (φ : N ≃ₘ^(n + 1)⟮J, I⟯ M)

local instance : ContinuousMapClass (N ≃ₘ^(n + 1)⟮J, I⟯ M) N M where
  map_continuous := Diffeomorph.continuous

local notation "φ₁" =>
  (Subtype.mk (φ : N → M) (φ.contMDiff.of_le le_add_self) : C^1⟮J, N; I, M⟯)
local notation "SourceJets" => ((φ : N → M) *ᵖ (FirstJetBundle I F V))
local notation "TargetJets" => FirstJetBundle J F ((φ : N → M) *ᵖ V)

/-- The inverse first-jet pullback preserves the value coordinate and precomposes the derivative
coordinate by the differential of the inverse diffeomorphism in the exchanged tangent charts. -/
theorem trivializationAt_pullbackEquiv_symm (x₀ : N) :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F ((φ : N → M) *ᵖ V) J :=
      ContMDiffVectorBundle.pullback F V J φ₁
    ∀ q : TotalSpace JModel' TargetJets, q.proj ∈ (chartAt H' x₀).source →
      φ q.proj ∈ baseSet (H := H) F V (φ x₀) →
      (trivializationAt JModel (FirstJetBundle I F V) (φ x₀)
        ⟨φ q.proj, (pullbackEquiv I J F φ₁
          (φ.isLocalDiffeomorph_of_le le_add_self q.proj)).symm q.snd⟩).2 =
        (ContinuousLinearMap.id 𝕜 F).firstJetPullback 0
          (inTangentCoordinates I J id φ.symm (mfderiv I J φ.symm) (φ x₀) (φ q.proj))
          (trivializationAt JModel' TargetJets x₀ q).2 := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : IsManifold J 1 N := .of_le (n := n + 1) le_add_self
  have : ContMDiffVectorBundle 1 F ((φ : N → M) *ᵖ V) J :=
    ContMDiffVectorBundle.pullback F V J φ₁
  let f : C^1⟮J, N; I, M⟯ := φ₁
  intro q hx hy
  let e' := trivializationAt JModel' TargetJets x₀
  let x := q.proj
  have hφ : IsLocalDiffeomorphAt J I 1 f x := φ.isLocalDiffeomorph_of_le le_add_self x
  let e := pullbackEquiv (V := V) I J F f hφ
  let j := e.symm q.snd
  let D := inTangentCoordinates J I id φ (mfderiv J I φ) x₀ x
  let p := (trivializationAt JModel (FirstJetBundle I F V) (φ x₀)
    (TotalSpace.mk' JModel (φ x) j)).2
  have h : (e' q).2 = (p.1, p.2.comp D) := by
    have h := trivializationAt_pullbackMap (V := V) f (x₀ := x₀) (x := x) hx hy j
    have hej : pullbackMap I J F f x j = q.snd :=
      (pullbackEquiv_apply f hφ j).symm.trans (e.apply_symm_apply q.snd)
    rw [hej] at h
    simp only [ContinuousLinearMap.firstJetPullback_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_zero, zero_apply, zero_add, ContinuousLinearMap.id_comp] at h
    exact h
  have hinv : D.IsInvertible :=
    (ContinuousLinearMap.isInvertible_inCoordinates_iff
      (by rw [TangentBundle.trivializationAt_baseSet]; exact hx)
      (by rw [TangentBundle.trivializationAt_baseSet]
          exact ((mem_baseSet_iff F V).1 hy).2)).2
      (φ.isInvertible_mfderiv (by simp))
  have hDinv := φ.inTangentCoordinates_mfderiv_inverse (by simp) x₀ x
  simp only [ContinuousLinearMap.firstJetPullback_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_zero, zero_apply, zero_add, ContinuousLinearMap.id_comp]
  -- Fold the fixed chart expressions used in the forward coordinate formula.
  change p = ((e' q).2.1, (e' q).2.2.comp
    (inTangentCoordinates I J id φ.symm (mfderiv I J φ.symm) (φ x₀) (φ x)))
  rw [← hDinv, h, ContinuousLinearMap.comp_assoc, hinv.self_comp_inverse,
    ContinuousLinearMap.comp_id]

/-- The inverse first-jet equivalence of a diffeomorphism is `C^n` on total spaces. -/
private theorem contMDiff_totalSpace_pullbackEquiv_symm :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F ((φ : N → M) *ᵖ V) J :=
      ContMDiffVectorBundle.pullback F V J φ₁
    ContMDiff (J.prod 𝓘(𝕜, JModel')) (J.prod 𝓘(𝕜, JModel)) n
      (fun q : TotalSpace JModel' TargetJets ↦
        TotalSpace.mk' JModel (E := SourceJets) q.proj
          ((pullbackEquiv I J F φ₁
            (φ.isLocalDiffeomorph_of_le le_add_self q.proj)).symm q.snd)) := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : IsManifold J 1 N := .of_le (n := n + 1) le_add_self
  have : ContMDiffVectorBundle 1 F ((φ : N → M) *ᵖ V) J :=
    ContMDiffVectorBundle.pullback F V J φ₁
  intro q₀
  let x₀ := q₀.proj
  let e' := trivializationAt JModel' TargetJets x₀
  have hcoord := (contMDiffAt_totalSpace_iff.1 (contMDiffAt_id
    (I := J.prod 𝓘(𝕜, JModel')) (x := q₀) (n := n))).2
  have hproj : ContMDiffAt (J.prod 𝓘(𝕜, JModel')) J n
      (TotalSpace.proj : TotalSpace JModel' TargetJets → N) q₀ :=
    (contMDiff_proj _).contMDiffAt
  have hbase := (φ.contMDiff.of_le (m := n) le_self_add).contMDiffAt.comp q₀ hproj
  have hD := (φ.symm.contMDiffAt.mfderiv_inTangentCoordinates le_rfl
      (mem_chart_source H (φ x₀)) (mem_chart_source H' (φ.symm (φ x₀)))) |>.comp q₀ hbase
  have hc := (contMDiffAt_prod_module_iff (fun q ↦ (e' q).2)).1 hcoord
  have hmodel := hc.1.prodMk_space (hc.2.clm_comp hD)
  refine contMDiffAt_totalSpace_iff.2 ⟨hproj, hmodel.congr_of_eventuallyEq ?_⟩
  filter_upwards [
    hproj.continuousAt.preimage_mem_nhds ((chartAt H' x₀).open_source.mem_nhds
      (mem_chart_source H' x₀)),
    hbase.continuousAt.preimage_mem_nhds ((isOpen_baseSet (H := H) F V (φ x₀)).mem_nhds
      (mem_baseSet_self (H := H) F V (φ x₀)))] with q hx hy
  simp only [Function.comp_apply, trivializationAt, FiberBundle.pullback_trivializationAt',
    Trivialization.pullback_apply, Pullback.lift]
  have h := trivializationAt_pullbackEquiv_symm (V := V) φ x₀ q hx hy
  simp only [ContinuousLinearMap.firstJetPullback_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_zero, zero_apply, zero_add, ContinuousLinearMap.id_comp] at h
  exact h

/-- The `C^n` bundle isomorphism from the pullback of the first-jet bundle to the first-jet
bundle of the pullback along a `C^(n+1)` diffeomorphism. Its fiber map is `pullbackEquiv`. -/
def pullbackDiffeomorph :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F ((φ : N → M) *ᵖ V) J :=
      ContMDiffVectorBundle.pullback F V J φ₁
    TotalSpace JModel SourceJets ≃ₘ^n⟮J.prod 𝓘(𝕜, JModel), J.prod 𝓘(𝕜, JModel')⟯
      TotalSpace JModel' TargetJets := by
  letI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  letI : IsManifold J 1 N := .of_le (n := n + 1) le_add_self
  letI : ContMDiffVectorBundle 1 F ((φ : N → M) *ᵖ V) J :=
    ContMDiffVectorBundle.pullback F V J φ₁
  let f : C^1⟮J, N; I, M⟯ := φ₁
  have hφ : IsLocalDiffeomorph J I 1 f := φ.isLocalDiffeomorph_of_le le_add_self
  refine
    { toFun := fun p ↦ ⟨p.proj, pullbackEquiv I J F f (hφ p.proj) p.snd⟩
      invFun := fun q ↦ ⟨q.proj, (pullbackEquiv I J F f (hφ q.proj)).symm q.snd⟩
      left_inv := fun p ↦ congrArg (TotalSpace.mk' JModel p.proj)
        ((pullbackEquiv I J F f (hφ p.proj)).symm_apply_apply p.snd)
      right_inv := fun q ↦ congrArg (TotalSpace.mk' JModel' q.proj)
        ((pullbackEquiv I J F f (hφ q.proj)).apply_symm_apply q.snd)
      contMDiff_toFun := ?_
      contMDiff_invFun := contMDiff_totalSpace_pullbackEquiv_symm (F := F) (V := V) φ }
  refine (contMDiff_totalSpace_pullbackMap (F := F) (V := V) f φ.contMDiff).congr fun p ↦ ?_
  exact congrArg (TotalSpace.mk' JModel' p.proj) (pullbackEquiv_apply f (hφ p.proj) p.snd)

/-- The first-jet bundle diffeomorphism acts on each fiber by first-jet pullback. -/
@[simp]
theorem pullbackDiffeomorph_apply :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F ((φ : N → M) *ᵖ V) J :=
      ContMDiffVectorBundle.pullback F V J φ₁
    ∀ p : TotalSpace JModel SourceJets,
      pullbackDiffeomorph (F := F) (V := V) φ p =
        TotalSpace.mk' JModel' (E := TargetJets) p.proj (pullbackMap I J F φ₁ p.proj p.snd) := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : IsManifold J 1 N := .of_le (n := n + 1) le_add_self
  intro p
  let f : C^1⟮J, N; I, M⟯ := φ₁
  exact congrArg (TotalSpace.mk' JModel' p.proj)
    (pullbackEquiv_apply f (φ.isLocalDiffeomorph_of_le le_add_self p.proj) p.snd)

/-- The inverse diffeomorphism acts on each fiber by the inverse first-jet equivalence. -/
@[simp]
theorem pullbackDiffeomorph_symm_apply :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F ((φ : N → M) *ᵖ V) J :=
      ContMDiffVectorBundle.pullback F V J φ₁
    ∀ q : TotalSpace JModel' TargetJets,
      (pullbackDiffeomorph (F := F) (V := V) φ).symm q =
        TotalSpace.mk' JModel (E := SourceJets) q.proj
          ((pullbackEquiv I J F φ₁ (φ.isLocalDiffeomorph_of_le le_add_self q.proj)).symm q.snd) :=
  fun _ ↦ rfl

end Diffeomorphism

end TauCeti.FirstJetBundle
