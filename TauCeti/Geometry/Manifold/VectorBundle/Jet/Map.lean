/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Map
public import TauCeti.Geometry.Manifold.VectorBundle.Jet.FirstJet
public import TauCeti.Geometry.Manifold.VectorBundle.Jet.Symbol
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Jets of vector bundle morphisms

A family `Φ y : V y →L[𝕜] W y` of fibre maps between two vector bundles over the same base, which
is `C^r` as a section of the bundle `Hom(V, W)`, acts on `r`-jets of sections:

`JᵣΦ (jʳs(x)) = jʳ(Φ s)(x)`.

In the chart and trivializations at `x`, where the local representative of `Φ` is the operator
valued function `φ(z) = e^W ∘ Φ(z) ∘ (e^V)⁻¹`, the prolongation `JᵣΦ` is the transformation of
symmetric jets by the higher-order product rule for `z ↦ φ(z) (σ(z))`, that is
`TauCeti.symmetricJetCoordChange` with the identity change of base coordinates. This file defines
the prolongation `TauCeti.JetBundle.map` and proves that it is natural: it sends jets of sections
to jets of their images, it commutes with the truncations `JᵣV → Jᵣ'V`, it covers `Φ` on values
and acts by composition with `Φ` on the top-order jets, so it is a morphism of the exact sequences
`0 → Sym^(r+1)(T*M) ⊗ V → Jᵣ₊₁V → JᵣV → 0`, it is functorial, and it is a `C^n` bundle morphism
when `Φ` is `C^(n+r)`. For `r = 1` it is the prolongation `TauCeti.FirstJetBundle.map` of first
jets when `Φ` is differentiable at the point.

In particular a vector bundle isomorphism that is `C^r` in both directions induces isomorphisms of
the fibres of the jet bundles, and one that is `C^(n+r)` in both directions induces a `C^n`
diffeomorphism of their total spaces: the jet bundles do not depend on the bundle beyond its
isomorphism class.

## Main definitions and results

* `TauCeti.JetBundle.map`: the prolongation `JᵣΦ : JᵣV → JᵣW`.
* `TauCeti.JetBundle.map_jet`: `JᵣΦ (jʳs(x)) = jʳ(Φ s)(x)` for `Φ` and `s` of class `C^r` at `x`;
  by `TauCeti.JetBundle.eq_map_of_forall_jet` this characterizes `JᵣΦ`.
* `TauCeti.JetBundle.truncate_map`, `TauCeti.JetBundle.value_map` and
  `TauCeti.JetBundle.map_ofTop`: `JᵣΦ` commutes with truncation, covers `Φ` on values, and sends
  the top-order jet of a multilinear map `A` to that of `Φₓ ∘ A`.
* `TauCeti.JetBundle.map_id` and `TauCeti.JetBundle.map_comp`: functoriality.
* `TauCeti.JetBundle.firstJetBundleEquiv_map`: in order one, `J₁Φ` is the first-jet prolongation
  when `Φ` is differentiable at the point.
* `TauCeti.JetBundle.trivializationAt_map` and `TauCeti.JetBundle.inCoordinates_map`: in every
  jet chart, `JᵣΦ` is the transformation of symmetric jets by the local representative of `Φ` in
  that chart.
* `TauCeti.JetBundle.mapEquiv`: a vector bundle isomorphism induces isomorphisms of the fibres of
  the jet bundles.
* `TauCeti.JetBundle.contMDiffAt_map`, `TauCeti.JetBundle.contMDiffOn_map`,
  `TauCeti.JetBundle.contMDiff_map` and `TauCeti.JetBundle.contMDiff_infty_map`: the prolongation
  of a `C^(n+r)` bundle morphism is a `C^n` section of `Hom(JᵣV, JᵣW)`.
* `TauCeti.JetBundle.totalSpaceMap` and `TauCeti.JetBundle.totalSpaceDiffeomorph`: the
  prolongation as a map of total spaces, `C^n` when `Φ` is `C^(n+r)`
  (`TauCeti.JetBundle.contMDiffAt_totalSpaceMap` and
  `TauCeti.JetBundle.contMDiff_totalSpaceMap`), and the `C^n` diffeomorphism of total spaces
  induced by a bundle isomorphism that is `C^(n+r)` in both directions.
* `TauCeti.JetBundle.map_trivial`: the prolongation for trivial bundles over a model space.

## References

* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*,
  §§12.2–12.5 and 12.16–12.17.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

open SymmetricJet
open FirstJetBundle (localRep localRep_apply localRep_apply_localRep localRep_extChartAt
  mem_baseSet_iff mem_baseSet_self mem_baseSet_hom contDiffAt_localRep
  eventually_extChartAt_symm_mem_baseSet_nhds)

namespace JetBundle

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace 𝕜 G']
  {W' : M → Type*} [TopologicalSpace (TotalSpace G' W')] [∀ x, AddCommGroup (W' x)]
  [∀ x, Module 𝕜 (W' x)] [∀ x, TopologicalSpace (W' x)] [FiberBundle G' W']
  [VectorBundle 𝕜 G' W'] (r : ℕ)
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]

section Order

variable [IsManifold I r M] [ContMDiffVectorBundle r F V I] [ContMDiffVectorBundle r G W I]

/-- The **prolongation** `JᵣΦ : JᵣV → JᵣW` to `r`-jets, at `x`, of a family of fibre maps
`Φ y : V y →L[𝕜] W y`. In the chart and trivializations at `x` it is the transformation of
symmetric jets by the higher-order product rule for `z ↦ φ(z) (σ(z))`, where `φ` is the local
representative of `Φ` as a section of `Hom(V, W)`. If `Φ` is `C^r` at `x`, it sends the `r`-jet of
a section `s` that is `C^r` at `x` to the `r`-jet of `Φ s` (`TauCeti.JetBundle.map_jet`). -/
def map (Φ : ∀ y, V y →L[𝕜] W y) (x : M) : JetBundle I F V r x →L[𝕜] JetBundle I G W r x :=
  symmetricJetCoordChange r id (localRep I (F →L[𝕜] G) Φ x) (extChartAt I x x)

variable {I F G r}

/-- In the fibre at `x`, the prolongation is the transformation of symmetric jets by the local
representative of `Φ` at `x`. -/
theorem map_apply (Φ : ∀ y, V y →L[𝕜] W y) (x : M) (A : JetBundle I F V r x) :
    map I F G r Φ x A =
      symmetricJetCoordChange r id (localRep I (F →L[𝕜] G) Φ x) (extChartAt I x x) A :=
  (rfl)

/-! ### Jets of sections -/

/-- In the jet chart at `i`, the transformation of symmetric jets by the local representative of
`Φ` sends the `r`-jet of `s` to the `r`-jet of `Φ s`. -/
private theorem symmetricJetCoordChange_trivializationAt_jet {Φ : ∀ y, V y →L[𝕜] W y}
    {s : ∀ y, V y} {i y : M}
    (hΦ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] G)) r
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) y)
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) r (fun y ↦ TotalSpace.mk' F y (s y)) y)
    (hV : y ∈ FirstJetBundle.baseSet (H := H) F V i)
    (hW : y ∈ FirstJetBundle.baseSet (H := H) G W i) :
    symmetricJetCoordChange r id (localRep I (F →L[𝕜] G) Φ i) (extChartAt I i y)
        (trivializationAt (SymmetricJet 𝕜 E F r) (JetBundle I F V r) i ⟨y, jet I F r s y⟩).2 =
      (trivializationAt (SymmetricJet 𝕜 E G r) (JetBundle I G W r) i
        ⟨y, jet I G r (fun y ↦ Φ y (s y)) y⟩).2 := by
  have hφ := contDiffAt_localRep I (F →L[𝕜] G) hΦ
    (mem_baseSet_hom hV ((mem_baseSet_iff _ _).1 hW).1)
  have hσ := contDiffAt_localRep I F hs hV
  have hr : minSmoothness 𝕜 (r : ℕ∞ω) ≤ r := by simp
  have hjet : (trivializationAt (SymmetricJet 𝕜 E F r) (JetBundle I F V r) i
      ⟨y, jet I F r s y⟩).2 =
        mk _ (iteratedFDeriv_mem_symmetricJets (r := r) hσ hr) :=
    toJets_injective ((toJets_trivializationAt_jet hs hV).trans (toJets_mk _ _).symm)
  refine toJets_injective ?_
  rw [hjet, toJets_trivializationAt_jet (hΦ.clm_bundle_apply hs) hW]
  refine (toJets_symmetricJetCoordChange_iteratedFDeriv (h := id) hσ hr contDiffAt_id hφ).trans ?_
  -- Near the base point the local representative of `Φ s` is that of `Φ` applied to that of `s`.
  funext k
  refine (EventuallyEq.iteratedFDeriv (𝕜 := 𝕜) ?_ k.val).eq_of_nhds
  have hc := ((mem_baseSet_iff _ _).1 hV).2
  filter_upwards [eventually_extChartAt_symm_mem_baseSet_nhds I hV hc,
    eventually_extChartAt_symm_mem_baseSet_nhds I hW hc] with z hzV hzW
  exact localRep_apply_localRep Φ s ((mem_baseSet_iff _ _).1 hzV).1 ((mem_baseSet_iff _ _).1 hzW).1

/-- **Naturality of jets.** The prolongation of a bundle morphism `Φ` that is `C^r` at `x` sends
the `r`-jet at `x` of a section `s` that is `C^r` at `x` to the `r`-jet of `Φ s`. -/
theorem map_jet {Φ : ∀ y, V y →L[𝕜] W y} {s : ∀ y, V y} {x : M}
    (hΦ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] G)) r
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) x)
    (hs : ContMDiffAt I (I.prod 𝓘(𝕜, F)) r (fun y ↦ TotalSpace.mk' F y (s y)) x) :
    map I F G r Φ x (jet I F r s x) = jet I G r (fun y ↦ Φ y (s y)) x := by
  have h := symmetricJetCoordChange_trivializationAt_jet hΦ hs (mem_baseSet_self F V x)
    (mem_baseSet_self G W x)
  exact (map_apply Φ x _).trans <|
    (congrArg _ (trivializationAt_self_apply_snd ⟨x, jet I F r s x⟩).symm).trans <|
      h.trans (trivializationAt_self_apply_snd _)

/-- **The prolongation is characterized by naturality of jet extension.** A map of `r`-jets at `x`
that sends the `r`-jet of every section `C^r` at `x` to the `r`-jet of its image under `Φ` is the
prolongation `JᵣΦ`. -/
theorem eq_map_of_forall_jet {Φ : ∀ y, V y →L[𝕜] W y} {x : M}
    (hΦ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] G)) r
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) x)
    (T : JetBundle I F V r x → JetBundle I G W r x)
    (hT : ∀ s : ∀ y, V y,
      ContMDiffAt I (I.prod 𝓘(𝕜, F)) r (fun y ↦ TotalSpace.mk' F y (s y)) x →
        T (jet I F r s x) = jet I G r (fun y ↦ Φ y (s y)) x) :
    T = map I F G r Φ x := by
  funext A
  obtain ⟨s, hs, rfl⟩ := exists_contMDiffAt_jet_eq (n := r) x A
  rw [hT s hs, map_jet hΦ hs]

/-- **The prolongation in the jet charts.** In the preferred trivializations of `JᵣV` and `JᵣW` at
`i`, the prolongation of a bundle morphism `Φ` that is `C^r` at `y` is the transformation of
symmetric jets by the local representative of `Φ` in the chart and trivializations at `i`. -/
theorem trivializationAt_map {Φ : ∀ y, V y →L[𝕜] W y} {i y : M}
    (hΦ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] G)) r
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) y)
    (hV : y ∈ FirstJetBundle.baseSet (H := H) F V i)
    (hW : y ∈ FirstJetBundle.baseSet (H := H) G W i) (A : JetBundle I F V r y) :
    (trivializationAt (SymmetricJet 𝕜 E G r) (JetBundle I G W r) i ⟨y, map I F G r Φ y A⟩).2 =
      symmetricJetCoordChange r id (localRep I (F →L[𝕜] G) Φ i) (extChartAt I i y)
        (trivializationAt (SymmetricJet 𝕜 E F r) (JetBundle I F V r) i ⟨y, A⟩).2 := by
  obtain ⟨s, hs, rfl⟩ := exists_contMDiffAt_jet_eq (n := r) y A
  rw [map_jet hΦ hs, symmetricJetCoordChange_trivializationAt_jet hΦ hs hV hW]

/-! ### Compatibility with values, truncation and top-order jets -/

/-- **The prolongation covers `Φ` on values**: the value of `JᵣΦ A` is `Φ` applied to the value of
`A`. -/
@[simp]
theorem value_map (Φ : ∀ y, V y →L[𝕜] W y) (x : M) (A : JetBundle I F V r x) :
    value x (map I F G r Φ x A) = Φ x (value x A) := by
  rw [value_apply, value_apply, map_apply,
    ← FirstJetBundle.symm_localRep_extChartAt_apply (I := I) (F := F) (G := G)]
  -- The component of order zero of the transformed jet is `φ` applied to that of `A`.
  have h (B : SymmetricJet 𝕜 E F r) : toJets 𝕜 E G r (symmetricJetCoordChange r id
      (localRep I (F →L[𝕜] G) Φ x) (extChartAt I x x) B) 0 0 =
        localRep I (F →L[𝕜] G) Φ x (extChartAt I x x) (toJets 𝕜 E F r B 0 0) := by
    rw [← valueL_apply, symmetricJetCoordChange_apply, valueL_symmetrizeJets]
    exact linearJetCoordChange_apply_zero _ _ _ _ _ _
  exact congrArg ((trivializationAt G W x).symm x) (h A)

/-- **The prolongation commutes with truncation**: for `r' ≤ r` and `Φ` of class `C^r'` at `x`,
truncating `JᵣΦ A` to order `r'` is applying `Jᵣ'Φ` to the truncation of `A`. -/
theorem truncate_map {r' : ℕ} [IsManifold I r' M] [ContMDiffVectorBundle r' F V I]
    [ContMDiffVectorBundle r' G W I] (hr : r' ≤ r) {Φ : ∀ y, V y →L[𝕜] W y} {x : M}
    (hΦ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] G)) r'
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) x)
    (A : JetBundle I F V r x) :
    truncate hr x (map I F G r Φ x A) = map I F G r' Φ x (truncate hr x A) := by
  rw [truncate_apply, map_apply, map_apply, truncate_apply]
  exact truncate_symmetricJetCoordChange hr contDiffAt_id
    (FirstJetBundle.contDiffAt_localRep_self I _ hΦ) A

/-- **The prolongation on top-order jets.** The prolongation of a bundle morphism `Φ` that is `C^r`
at `x` sends the top-order jet of a multilinear map `A : TₓM × ⋯ × TₓM → Vₓ` to the top-order jet
of `Φₓ ∘ A`: no derivative of `Φ` enters. With `TauCeti.JetBundle.truncate_map` this makes the
prolongation a morphism of the exact sequences of jet bundles. -/
theorem map_ofTop [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
    {Φ : ∀ y, V y →L[𝕜] W y} {x : M}
    (hΦ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] G)) r
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) x)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin r ↦ TangentSpace I x) (V x)) :
    map I F G r Φ x (ofTop I F V r x A) =
      ofTop I G W r x ((Φ x).compContinuousMultilinearMap A) := by
  rw [map_apply, ofTop_apply, ofTop_apply]
  refine (symmetricJetCoordChange_ofTop contDiffAt_id
    (FirstJetBundle.contDiffAt_localRep_self I _ hΦ) _).trans
    (congrArg (SymmetricJet.ofTop 𝕜 E G r) ?_)
  rw [fderiv_id, localRep_extChartAt I _ Φ (mem_chart_source H x), hom_trivializationAt_apply]
  -- Both sides are `e^W ∘ Φₓ ∘ A`, once `(e^V)⁻¹ ∘ e^V = id` is cancelled on each value of `A`.
  refine ContinuousMultilinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply]
  -- `A` takes arguments in `TangentSpace I x`, which is `E` only by definition, so `simp` cannot
  -- unfold its composites with `e^V` and `e^W`; on `v` they are `e^V (A v)` and `e^W (Φₓ (A v))`.
  exact congrArg (fun w ↦ (trivializationAt G W x).continuousLinearMapAt 𝕜 x (Φ x w))
    (Trivialization.symmL_continuousLinearMapAt _ (mem_baseSet_trivializationAt F V x) (A v))

/-! ### Functoriality -/

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  [ContMDiffVectorBundle r G W I] in
/-- The prolongation of the identity is the identity. -/
@[simp]
theorem map_id [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] (x : M) :
    map I F F r (fun y ↦ ContinuousLinearMap.id 𝕜 (V y)) x = ContinuousLinearMap.id 𝕜 _ := by
  -- Near the base point the local representative of the identity is constantly the identity.
  have hrep : localRep I (F →L[𝕜] F) (fun y ↦ ContinuousLinearMap.id 𝕜 (V y)) x
      =ᶠ[𝓝 (extChartAt I x x)] fun _ ↦ ContinuousLinearMap.id 𝕜 F := by
    have hx := mem_baseSet_self (H := H) F V x
    filter_upwards [eventually_extChartAt_symm_mem_baseSet_nhds I hx
      ((mem_baseSet_iff _ _).1 hx).2] with z hz
    simp only [localRep_apply, hom_trivializationAt_apply]
    exact ContinuousLinearMap.inCoordinates_id ((mem_baseSet_iff _ _).1 hz).1
  rw [map, symmetricJetCoordChange_congr .rfl hrep]
  exact symmetricJetCoordChange_id _

/-- **Functoriality of the prolongation**: the prolongation of a composite of bundle morphisms that
are `C^r` at `x` is the composite of their prolongations. -/
theorem map_comp [ContMDiffVectorBundle r G' W' I]
    [∀ x, IsTopologicalAddGroup (W' x)] [∀ x, ContinuousSMul 𝕜 (W' x)]
    {Φ : ∀ y, V y →L[𝕜] W y} {Ψ : ∀ y, W y →L[𝕜] W' y} {x : M}
    (hΦ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] G)) r
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) x)
    (hΨ : ContMDiffAt I (I.prod 𝓘(𝕜, G →L[𝕜] G')) r
      (fun y ↦ TotalSpace.mk' (G →L[𝕜] G') (E := fun y ↦ W y →L[𝕜] W' y) y (Ψ y)) x) :
    map I F G' r (fun y ↦ (Ψ y).comp (Φ y)) x = (map I G G' r Ψ x).comp (map I F G r Φ x) := by
  refine DFunLike.coe_injective (eq_map_of_forall_jet (hΨ.clm_bundle_comp hΦ) _ fun s hs ↦ ?_).symm
  rw [ContinuousLinearMap.comp_apply, map_jet hΦ hs, map_jet hΨ (hΦ.clm_bundle_apply hs)]
  simp only [ContinuousLinearMap.comp_apply]

section Equiv

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]

variable (I F G r) in
/-- **Bundle isomorphisms induce isomorphisms of `r`-jets.** If the fibre maps
`Φ y : V y ≃L[𝕜] W y` and their inverses are `C^r` at `x` as sections of `Hom(V, W)` and
`Hom(W, V)`, the prolongations of `Φ` and of its inverse are mutually inverse isomorphisms between
the fibres of `JᵣV` and `JᵣW` at `x`. -/
def mapEquiv (Φ : ∀ y, V y ≃L[𝕜] W y) (x : M)
    (hΦ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] G)) r
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y
        (Φ y : V y →L[𝕜] W y)) x)
    (hΦ' : ContMDiffAt I (I.prod 𝓘(𝕜, G →L[𝕜] F)) r
      (fun y ↦ TotalSpace.mk' (G →L[𝕜] F) (E := fun y ↦ W y →L[𝕜] V y) y
        ((Φ y).symm : W y →L[𝕜] V y)) x) :
    JetBundle I F V r x ≃L[𝕜] JetBundle I G W r x :=
  ContinuousLinearEquiv.ofContinuousLinearMap (map I F G r (fun y ↦ (Φ y : V y →L[𝕜] W y)) x)
    (map I G F r (fun y ↦ ((Φ y).symm : W y →L[𝕜] V y)) x)
    (by
      rw [← map_comp hΦ' hΦ]
      simp only [ContinuousLinearEquiv.coe_comp_coe_symm, map_id])
    (by
      rw [← map_comp hΦ hΦ']
      simp only [ContinuousLinearEquiv.coe_symm_comp_coe, map_id])

/-- The isomorphism of `r`-jets induced by `Φ` acts as the prolongation of `Φ`. -/
@[simp]
theorem mapEquiv_apply (Φ : ∀ y, V y ≃L[𝕜] W y) (x : M) (hΦ hΦ') (A : JetBundle I F V r x) :
    mapEquiv I F G r Φ x hΦ hΦ' A = map I F G r (fun y ↦ (Φ y : V y →L[𝕜] W y)) x A :=
  congrFun (ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _) A

/-- As a continuous linear map, the isomorphism of `r`-jets induced by `Φ` is the prolongation of
`Φ`. -/
@[simp]
theorem coe_mapEquiv (Φ : ∀ y, V y ≃L[𝕜] W y) (x : M) (hΦ hΦ') :
    (mapEquiv I F G r Φ x hΦ hΦ' : JetBundle I F V r x →L[𝕜] JetBundle I G W r x) =
      map I F G r (fun y ↦ (Φ y : V y →L[𝕜] W y)) x :=
  ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap _ _ _ _

/-- The inverse of the isomorphism of `r`-jets induced by `Φ` is the one induced by the inverse of
`Φ`. -/
@[simp]
theorem symm_mapEquiv (Φ : ∀ y, V y ≃L[𝕜] W y) (x : M) (hΦ hΦ') :
    (mapEquiv I F G r Φ x hΦ hΦ').symm =
      mapEquiv I G F r (fun y ↦ (Φ y).symm) x hΦ'
        (by simpa only [ContinuousLinearEquiv.symm_symm] using hΦ) :=
  ContinuousLinearEquiv.symm_ofContinuousLinearMap _ _ _ _

end Equiv

/-! ### The prolongation in coordinates -/

/-- **The prolongation as a section of `Hom(JᵣV, JᵣW)`, in coordinates.** Read in the preferred
trivializations of `JᵣV` and `JᵣW` at `x₀`, the prolongation at a point `y` of their domains, where
`Φ` is `C^r`, is the transformation of symmetric jets by the local representative of `Φ` at `x₀`. -/
theorem inCoordinates_map {Φ : ∀ y, V y →L[𝕜] W y} {x₀ y : M}
    (hΦ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] G)) r
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) y)
    (hV : y ∈ FirstJetBundle.baseSet (H := H) F V x₀)
    (hW : y ∈ FirstJetBundle.baseSet (H := H) G W x₀) :
    ContinuousLinearMap.inCoordinates (SymmetricJet 𝕜 E F r) (JetBundle I F V r)
        (SymmetricJet 𝕜 E G r) (JetBundle I G W r) x₀ y x₀ y (map I F G r Φ y) =
      symmetricJetCoordChange r id (localRep I (F →L[𝕜] G) Φ x₀) (extChartAt I x₀ y) := by
  refine ContinuousLinearMap.ext fun A ↦ ?_
  refine (congrArg (fun T ↦ T A) (VectorBundleCore.inCoordinates_eq (jetBundleCore I F V r)
    (jetBundleCore I G W r) (map I F G r Φ y)
    (by rw [jetBundleCore_baseSet, jetBundleCore_indexAt]; exact hV)
    (by rw [jetBundleCore_baseSet, jetBundleCore_indexAt]; exact hW))).trans ?_
  simp only [jetBundleCore_indexAt, jetBundleCore_coordChange]
  -- The prolongation is the transformation by `φ` in the chart at `x₀` (`trivializationAt_map`),
  -- and the two coordinate changes of `r`-jets around it cancel.
  have h := trivializationAt_map hΦ hV hW (coordChange I F V r x₀ y y A)
  rw [trivializationAt_apply_snd, trivializationAt_apply_snd] at h
  refine h.trans ?_
  rw [coordChange_comp_apply hV (mem_baseSet_self F V y) hV, coordChange_self_apply hV]

end Order

variable {I F G r}

section OrderOne

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] [ContMDiffVectorBundle 1 G W I]

/-! The bundle of `1`-jets asks for smoothness at the cast `((1 : ℕ) : ℕ∞ω)` of its order; these
local instances supply it from smoothness at `1 : ℕ∞ω`. -/

local instance : IsManifold I ((1 : ℕ) : ℕ∞ω) M := by rwa [Nat.cast_one]

local instance : ContMDiffVectorBundle ((1 : ℕ) : ℕ∞ω) F V I := by rwa [Nat.cast_one]

local instance : ContMDiffVectorBundle ((1 : ℕ) : ℕ∞ω) G W I := by rwa [Nat.cast_one]

/-- **In order one, the prolongation is that of first jets**: when `Φ` is differentiable at `x`,
the identification `TauCeti.JetBundle.firstJetBundleEquiv` of `J₁V` with the first-jet bundle `J¹V`
intertwines `J₁Φ` and `TauCeti.FirstJetBundle.map` at `x`. -/
theorem firstJetBundleEquiv_map {Φ : ∀ y, V y →L[𝕜] W y} {x : M}
    (hΦ : MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) x)
    (A : JetBundle I F V 1 x) :
    firstJetBundleEquiv I G W x (map I F G 1 Φ x A) =
      FirstJetBundle.map I F G Φ x (firstJetBundleEquiv I F V x A) := by
  have hφ := FirstJetBundle.differentiableWithinAt_localRep I (F →L[𝕜] G) hΦ
    (mem_baseSet_hom (mem_baseSet_self F V x) (mem_baseSet_trivializationAt G W x))
  rw [I.range_eq_univ, differentiableWithinAt_univ] at hφ
  rw [firstJetBundleEquiv_apply, map_apply]
  refine (oneEquiv_symmetricJetCoordChange differentiableAt_id hφ A).trans ?_
  rw [FirstJetBundle.map_apply, I.range_eq_univ, fderivWithin_univ, fderiv_id,
    firstJetBundleEquiv_apply]

end OrderOne

/-! ### Smoothness of the prolongation -/

section Smooth

/-- **The prolongation of a `C^(n+r)` bundle morphism is a `C^n` bundle morphism** of bundles of
`r`-jets: if `Φ` is a `C^(n+r)` section of `Hom(V, W)` at `x₀`, then `JᵣΦ` is a `C^n` section of
`Hom(JᵣV, JᵣW)` at `x₀`. -/
theorem contMDiffAt_map {n : ℕ∞ω} [IsManifold I (n + r) M] [ContMDiffVectorBundle (n + r) F V I]
    [ContMDiffVectorBundle (n + r) G W I] {Φ : ∀ y, V y →L[𝕜] W y} {x₀ : M}
    (hΦ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] G)) (n + r)
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) x₀) :
    haveI : IsManifold I r M := .of_le (n := n + r) le_add_self
    haveI : ContMDiffVectorBundle r F V I := .of_le (n := n + r) le_add_self
    haveI : ContMDiffVectorBundle r G W I := .of_le (n := n + r) le_add_self
    ContMDiffAt I (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E G r)) n
      (fun y ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E G r)
        (E := fun y ↦ JetBundle I F V r y →L[𝕜] JetBundle I G W r y) y (map I F G r Φ y)) x₀ := by
  have : IsManifold I r M := .of_le (n := n + r) le_add_self
  have : ContMDiffVectorBundle r F V I := .of_le (n := n + r) le_add_self
  have : ContMDiffVectorBundle r G W I := .of_le (n := n + r) le_add_self
  -- `Φ` is `C^r` on a neighbourhood `u` of `x₀`.
  obtain ⟨u, hu, hΦu⟩ :=
    (contMDiffAt_iff_contMDiffOn_nhds (n := r) (by simp)).1 (hΦ.of_le le_add_self)
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  -- In the chart at `x₀`, the prolongation is the transformation of symmetric jets by the local
  -- representative of `Φ`, which depends `C^n` on the chart coordinate.
  have hQ : ContMDiffAt I 𝓘(𝕜, SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E G r) n
      (symmetricJetCoordChange r id (localRep I (F →L[𝕜] G) Φ x₀) ∘ extChartAt I x₀) x₀ :=
    (contDiffAt_id.symmetricJetCoordChange (FirstJetBundle.contDiffAt_localRep_self I _ hΦ)
      le_rfl).contMDiffAt.comp x₀ contMDiffAt_extChartAt
  refine hQ.congr_of_eventuallyEq ?_
  filter_upwards [eventually_eventually_nhds.2 hu,
    (FirstJetBundle.isOpen_baseSet F V x₀).mem_nhds (mem_baseSet_self (H := H) F V x₀),
    (FirstJetBundle.isOpen_baseSet G W x₀).mem_nhds (mem_baseSet_self (H := H) G W x₀)]
    with y hyu hyV hyW
  exact inCoordinates_map (hΦu.contMDiffAt hyu) hyV hyW

/-- **The prolongation of a `C^(n+r)` bundle morphism is a `C^n` bundle morphism** of bundles of
`r`-jets, over an open set: if `Φ` is a `C^(n+r)` section of `Hom(V, W)` on an open set `U`, then
`JᵣΦ` is a `C^n` section of `Hom(JᵣV, JᵣW)` on `U`. -/
theorem contMDiffOn_map {n : ℕ∞ω} [IsManifold I (n + r) M] [ContMDiffVectorBundle (n + r) F V I]
    [ContMDiffVectorBundle (n + r) G W I] {Φ : ∀ y, V y →L[𝕜] W y} {U : Set M} (hU : IsOpen U)
    (hΦ : ContMDiffOn I (I.prod 𝓘(𝕜, F →L[𝕜] G)) (n + r)
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) U) :
    haveI : IsManifold I r M := .of_le (n := n + r) le_add_self
    haveI : ContMDiffVectorBundle r F V I := .of_le (n := n + r) le_add_self
    haveI : ContMDiffVectorBundle r G W I := .of_le (n := n + r) le_add_self
    ContMDiffOn I (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E G r)) n
      (fun y ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E G r)
        (E := fun y ↦ JetBundle I F V r y →L[𝕜] JetBundle I G W r y) y (map I F G r Φ y)) U :=
  fun _ hx ↦ (contMDiffAt_map (hΦ.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

/-- **The prolongation of a `C^(n+r)` bundle morphism is a `C^n` bundle morphism** of bundles of
`r`-jets: if `Φ` is a `C^(n+r)` section of `Hom(V, W)`, then `JᵣΦ` is a `C^n` section of
`Hom(JᵣV, JᵣW)`. -/
theorem contMDiff_map {n : ℕ∞ω} [IsManifold I (n + r) M] [ContMDiffVectorBundle (n + r) F V I]
    [ContMDiffVectorBundle (n + r) G W I] {Φ : ∀ y, V y →L[𝕜] W y}
    (hΦ : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) (n + r)
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y))) :
    haveI : IsManifold I r M := .of_le (n := n + r) le_add_self
    haveI : ContMDiffVectorBundle r F V I := .of_le (n := n + r) le_add_self
    haveI : ContMDiffVectorBundle r G W I := .of_le (n := n + r) le_add_self
    ContMDiff I (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E G r)) n
      fun y ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E G r)
        (E := fun y ↦ JetBundle I F V r y →L[𝕜] JetBundle I G W r y) y (map I F G r Φ y) :=
  fun x₀ ↦ contMDiffAt_map (hΦ x₀)

/-- **The prolongation of a smooth bundle morphism is a smooth bundle morphism** of bundles of
`r`-jets. -/
theorem contMDiff_infty_map [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I] {Φ : ∀ y, V y →L[𝕜] W y}
    (hΦ : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y))) :
    ContMDiff I (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E G r)) ∞
      fun y ↦ TotalSpace.mk' (SymmetricJet 𝕜 E F r →L[𝕜] SymmetricJet 𝕜 E G r)
        (E := fun y ↦ JetBundle I F V r y →L[𝕜] JetBundle I G W r y) y (map I F G r Φ y) := by
  have h : (∞ : ℕ∞ω) + r = ∞ := by exact_mod_cast top_add (r : ℕ∞)
  have : IsManifold I (∞ + r) M := by rw [h]; infer_instance
  have : ContMDiffVectorBundle (∞ + r) F V I := by rw [h]; infer_instance
  have : ContMDiffVectorBundle (∞ + r) G W I := by rw [h]; infer_instance
  exact contMDiff_map (n := ∞) (by rw [h]; exact hΦ)

end Smooth

/-! ### The prolongation on total spaces -/

section TotalSpace

section Order

variable [IsManifold I r M] [ContMDiffVectorBundle r F V I] [ContMDiffVectorBundle r G W I]

variable (I F G r) in
/-- The prolongation `JᵣΦ` of a family of fibre maps `Φ y : V y →L[𝕜] W y`, as a map of the total
spaces of the bundles of `r`-jets: it sends an `r`-jet `A` over `x` to `JᵣΦₓ A`, again over
`x`. -/
def totalSpaceMap (Φ : ∀ y, V y →L[𝕜] W y)
    (A : TotalSpace (SymmetricJet 𝕜 E F r) (JetBundle I F V r)) :
    TotalSpace (SymmetricJet 𝕜 E G r) (JetBundle I G W r) :=
  ⟨A.proj, map I F G r Φ A.proj A.snd⟩

/-- The prolongation sends `⟨x, A⟩` to `⟨x, JᵣΦₓ A⟩`. -/
@[simp]
theorem totalSpaceMap_mk (Φ : ∀ y, V y →L[𝕜] W y) (x : M) (A : JetBundle I F V r x) :
    totalSpaceMap I F G r Φ ⟨x, A⟩ = ⟨x, map I F G r Φ x A⟩ :=
  (rfl)

/-- The prolongation acts on the fibre of an `r`-jet by `JᵣΦ` at its base point. -/
@[simp]
theorem snd_totalSpaceMap (Φ : ∀ y, V y →L[𝕜] W y)
    (A : TotalSpace (SymmetricJet 𝕜 E F r) (JetBundle I F V r)) :
    (totalSpaceMap I F G r Φ A).snd = map I F G r Φ A.proj A.snd :=
  (rfl)

/-- The prolongation lies over the identity of the base. -/
@[simp]
theorem proj_totalSpaceMap (Φ : ∀ y, V y →L[𝕜] W y)
    (A : TotalSpace (SymmetricJet 𝕜 E F r) (JetBundle I F V r)) :
    (totalSpaceMap I F G r Φ A).proj = A.proj :=
  (rfl)

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]
  [ContMDiffVectorBundle r G W I] in
/-- The prolongation of the identity is the identity. -/
@[simp]
theorem totalSpaceMap_id [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] :
    totalSpaceMap I F F r (fun y ↦ ContinuousLinearMap.id 𝕜 (V y)) = id := by
  funext ⟨x, A⟩
  rw [totalSpaceMap_mk, map_id, ContinuousLinearMap.id_apply, id_eq]

/-- **Functoriality of the prolongation on total spaces**: the prolongation of a composite of `C^r`
bundle morphisms is the composite of their prolongations. -/
theorem totalSpaceMap_comp [ContMDiffVectorBundle r G' W' I]
    [∀ x, IsTopologicalAddGroup (W' x)] [∀ x, ContinuousSMul 𝕜 (W' x)]
    {Φ : ∀ y, V y →L[𝕜] W y} {Ψ : ∀ y, W y →L[𝕜] W' y}
    (hΦ : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) r
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)))
    (hΨ : ContMDiff I (I.prod 𝓘(𝕜, G →L[𝕜] G')) r
      (fun y ↦ TotalSpace.mk' (G →L[𝕜] G') (E := fun y ↦ W y →L[𝕜] W' y) y (Ψ y))) :
    totalSpaceMap I F G' r (fun y ↦ (Ψ y).comp (Φ y)) =
      totalSpaceMap I G G' r Ψ ∘ totalSpaceMap I F G r Φ := by
  funext ⟨x, A⟩
  rw [Function.comp_apply, totalSpaceMap_mk, totalSpaceMap_mk, totalSpaceMap_mk,
    map_comp (hΦ x) (hΨ x), ContinuousLinearMap.comp_apply]

end Order

/-- **The prolongation of a bundle morphism that is `C^(n+r)` at a point is `C^n` over it**: if
`Φ` is a `C^(n+r)` section of `Hom(V, W)` at `x₀`, then `JᵣΦ : JᵣV → JᵣW` is `C^n` at every
`r`-jet over `x₀`. -/
theorem contMDiffAt_totalSpaceMap {n : ℕ∞ω} [IsManifold I (n + r) M]
    [ContMDiffVectorBundle (n + r) F V I] [ContMDiffVectorBundle (n + r) G W I]
    {Φ : ∀ y, V y →L[𝕜] W y} {x₀ : M}
    (hΦ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] G)) (n + r)
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) x₀) :
    haveI : IsManifold I r M := .of_le (n := n + r) le_add_self
    haveI : ContMDiffVectorBundle r F V I := .of_le (n := n + r) le_add_self
    haveI : ContMDiffVectorBundle r G W I := .of_le (n := n + r) le_add_self
    ∀ A : TotalSpace (SymmetricJet 𝕜 E F r) (JetBundle I F V r), A.proj = x₀ →
      ContMDiffAt (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E G r)) n
        (totalSpaceMap I F G r Φ) A := by
  have : IsManifold I r M := .of_le (n := n + r) le_add_self
  have : ContMDiffVectorBundle r F V I := .of_le (n := n + r) le_add_self
  have : ContMDiffVectorBundle r G W I := .of_le (n := n + r) le_add_self
  rintro A rfl
  exact ((contMDiffAt_map hΦ).comp A (contMDiffAt_proj _)).clm_bundle_apply contMDiffAt_id

/-- **The prolongation of a `C^(n+r)` bundle morphism is `C^n` on total spaces**: if `Φ` is a
`C^(n+r)` section of `Hom(V, W)`, then `JᵣΦ : JᵣV → JᵣW` is `C^n`. -/
theorem contMDiff_totalSpaceMap {n : ℕ∞ω} [IsManifold I (n + r) M]
    [ContMDiffVectorBundle (n + r) F V I] [ContMDiffVectorBundle (n + r) G W I]
    {Φ : ∀ y, V y →L[𝕜] W y}
    (hΦ : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) (n + r)
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y))) :
    haveI : IsManifold I r M := .of_le (n := n + r) le_add_self
    haveI : ContMDiffVectorBundle r F V I := .of_le (n := n + r) le_add_self
    haveI : ContMDiffVectorBundle r G W I := .of_le (n := n + r) le_add_self
    ContMDiff (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E G r)) n
      (totalSpaceMap I F G r Φ) :=
  fun A ↦ contMDiffAt_totalSpaceMap (hΦ A.proj) A rfl

/-- The prolongation of a smooth bundle morphism is smooth on total spaces. -/
theorem contMDiff_infty_totalSpaceMap [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I] {Φ : ∀ y, V y →L[𝕜] W y}
    (hΦ : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y))) :
    ContMDiff (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r)) (I.prod 𝓘(𝕜, SymmetricJet 𝕜 E G r)) ∞
      (totalSpaceMap I F G r Φ) :=
  ((contMDiff_infty_map hΦ).comp (contMDiff_proj _)).clm_bundle_apply contMDiff_id

/-! ### Bundle isomorphisms -/

section Diffeomorph

variable {m n : ℕ∞ω} [IsManifold I m M] [ContMDiffVectorBundle m F V I]
  [ContMDiffVectorBundle m G W I] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)]

variable (I F G r) in
/-- **A `C^(n+r)` bundle isomorphism induces a `C^n` diffeomorphism of the bundles of `r`-jets.**
If the fibre maps `Φ y : V y ≃L[𝕜] W y` and their inverses are `C^m` sections of `Hom(V, W)` and
`Hom(W, V)` with `n + r ≤ m`, the prolongations of `Φ` and of its inverse are mutually inverse
`C^n` maps between the total spaces of `JᵣV` and `JᵣW`. For `m = n = ∞` this is the diffeomorphism
induced by a smooth bundle isomorphism, and for `m = n = ω` it is the analytic one. -/
def totalSpaceDiffeomorph (hnm : n + r ≤ m) (Φ : ∀ y, V y ≃L[𝕜] W y)
    (hΦ : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) m
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y
        (Φ y : V y →L[𝕜] W y)))
    (hΦ' : ContMDiff I (I.prod 𝓘(𝕜, G →L[𝕜] F)) m
      (fun y ↦ TotalSpace.mk' (G →L[𝕜] F) (E := fun y ↦ W y →L[𝕜] V y) y
        ((Φ y).symm : W y →L[𝕜] V y))) :
    haveI : IsManifold I r M := .of_le (n := m) (le_add_self.trans hnm)
    haveI : ContMDiffVectorBundle r F V I := .of_le (n := m) (le_add_self.trans hnm)
    haveI : ContMDiffVectorBundle r G W I := .of_le (n := m) (le_add_self.trans hnm)
    TotalSpace (SymmetricJet 𝕜 E F r) (JetBundle I F V r)
      ≃ₘ^n⟮I.prod 𝓘(𝕜, SymmetricJet 𝕜 E F r), I.prod 𝓘(𝕜, SymmetricJet 𝕜 E G r)⟯
        TotalSpace (SymmetricJet 𝕜 E G r) (JetBundle I G W r) :=
  haveI : IsManifold I r M := .of_le (n := m) (le_add_self.trans hnm)
  haveI : ContMDiffVectorBundle r F V I := .of_le (n := m) (le_add_self.trans hnm)
  haveI : ContMDiffVectorBundle r G W I := .of_le (n := m) (le_add_self.trans hnm)
  haveI : IsManifold I (n + r) M := .of_le hnm
  haveI : ContMDiffVectorBundle (n + r) F V I := .of_le hnm
  haveI : ContMDiffVectorBundle (n + r) G W I := .of_le hnm
  { toFun := totalSpaceMap I F G r fun y ↦ (Φ y : V y →L[𝕜] W y)
    invFun := totalSpaceMap I G F r fun y ↦ ((Φ y).symm : W y →L[𝕜] V y)
    left_inv A := by
      rw [← Function.comp_apply (f := totalSpaceMap I G F r _), ← totalSpaceMap_comp
        (hΦ.of_le (le_add_self.trans hnm)) (hΦ'.of_le (le_add_self.trans hnm))]
      simp only [ContinuousLinearEquiv.coe_symm_comp_coe, totalSpaceMap_id, id_eq]
    right_inv A := by
      rw [← Function.comp_apply (f := totalSpaceMap I F G r _), ← totalSpaceMap_comp
        (hΦ'.of_le (le_add_self.trans hnm)) (hΦ.of_le (le_add_self.trans hnm))]
      simp only [ContinuousLinearEquiv.coe_comp_coe_symm, totalSpaceMap_id, id_eq]
    contMDiff_toFun := contMDiff_totalSpaceMap (hΦ.of_le hnm)
    contMDiff_invFun := contMDiff_totalSpaceMap (hΦ'.of_le hnm) }

/-- The diffeomorphism induced by a bundle isomorphism acts as its prolongation. -/
@[simp]
theorem coe_totalSpaceDiffeomorph (hnm : n + r ≤ m) (Φ : ∀ y, V y ≃L[𝕜] W y) (hΦ hΦ') :
    haveI : IsManifold I r M := .of_le (n := m) (le_add_self.trans hnm)
    haveI : ContMDiffVectorBundle r F V I := .of_le (n := m) (le_add_self.trans hnm)
    haveI : ContMDiffVectorBundle r G W I := .of_le (n := m) (le_add_self.trans hnm)
    ⇑(totalSpaceDiffeomorph I F G r hnm Φ hΦ hΦ') =
      totalSpaceMap I F G r fun y ↦ (Φ y : V y →L[𝕜] W y) :=
  (rfl)

/-- The inverse of the diffeomorphism induced by a bundle isomorphism acts as the prolongation of
the inverse isomorphism. -/
@[simp]
theorem coe_symm_totalSpaceDiffeomorph (hnm : n + r ≤ m) (Φ : ∀ y, V y ≃L[𝕜] W y) (hΦ hΦ') :
    haveI : IsManifold I r M := .of_le (n := m) (le_add_self.trans hnm)
    haveI : ContMDiffVectorBundle r F V I := .of_le (n := m) (le_add_self.trans hnm)
    haveI : ContMDiffVectorBundle r G W I := .of_le (n := m) (le_add_self.trans hnm)
    ⇑(totalSpaceDiffeomorph I F G r hnm Φ hΦ hΦ').symm =
      totalSpaceMap I G F r fun y ↦ ((Φ y).symm : W y →L[𝕜] V y) :=
  (rfl)

end Diffeomorph

end TotalSpace

/-! ### Trivial bundles -/

/-- For trivial bundles over a model space, the prolongation of `φ : E → F →L[𝕜] G` at `x` is the
transformation of symmetric jets by `φ`. For `φ` and `s : E → F` of class `C^r` at `x`, it thus
sends the `r`-jet at `x` of `s` to that of `z ↦ φ z (s z)` (`TauCeti.JetBundle.map_jet`). -/
theorem map_trivial (φ : E → F →L[𝕜] G) (x : E) :
    map 𝓘(𝕜, E) F G r (V := Bundle.Trivial E F) (W := Bundle.Trivial E G) φ x =
      symmetricJetCoordChange r id φ x := by
  rw [map, FirstJetBundle.localRep_hom_trivial, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq]

end JetBundle

end TauCeti
