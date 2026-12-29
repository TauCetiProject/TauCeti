/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Basic
public import TauCeti.Topology.VectorBundle.Coordinates

/-!
# First jets of vector bundle morphisms

A family `Φ y : V y →L[𝕜] W y` of fibre maps between two vector bundles over the same base, which
is differentiable as a section of the bundle `Hom(V, W)`, acts on first jets of sections
differentiable at `x`:

`J¹Φ (j¹s(x)) = j¹(Φ s)(x)`.

In the chart and trivializations at `x`, where the local representative of `Φ` as a section of
`Hom(V, W)` is the operator valued function `φ(z) = e^W ∘ Φ(z) ∘ (e^V)⁻¹`, the product rule gives

`J¹Φ (v, A) = (φ(z₀) v, φ(z₀) ∘ A + dφ(z₀)(·) v)`,

which is `ContinuousLinearMap.firstJetPullback` with the identity change of base coordinates. This
file defines this prolongation `TauCeti.FirstJetBundle.map` and proves that it is natural: it
sends first jets of sections to first jets of their images, it covers `Φ` on values and on the
kernel `Hom(TₓM, Vₓ)` of the value map, so it is a morphism of the first-jet exact sequences
`0 → Hom(TM, V) → J¹V → V → 0`, it is functorial, and it is a `C^n` bundle morphism when `Φ` is
`C^(n+1)`. In particular, by functoriality, a vector bundle isomorphism `Φ` that is
differentiable in both directions induces isomorphisms `J¹Vₓ ≃ J¹Wₓ` of the fibres. Acting
fibrewise, `J¹Φ` is also a map `J¹V → J¹W` of total spaces over the identity of `M`, which is `C^n`
when `Φ` is `C^(n+1)`, and a smooth bundle isomorphism induces a diffeomorphism of the total
spaces.

## Main definitions and results

* `TauCeti.FirstJetBundle.fderivWithin_localRep_apply`: the product rule for the local
  representatives of a bundle morphism and a section.
* `TauCeti.FirstJetBundle.map`: the first-jet prolongation `J¹Φ : J¹V → J¹W`.
* `TauCeti.FirstJetBundle.map_jet`: `J¹Φ (j¹s(x)) = j¹(Φ s)(x)` for sections `s` differentiable at
  `x`; by `TauCeti.FirstJetBundle.eq_map_of_forall_jet` this characterizes `J¹Φ`.
* `TauCeti.FirstJetBundle.value_map` and `TauCeti.FirstJetBundle.map_ofDeriv`: `J¹Φ` covers `Φ` on
  values and sends the jet of `L : TₓM → Vₓ` to the jet of `Φₓ ∘ L`.
* `TauCeti.FirstJetBundle.map_id` and `TauCeti.FirstJetBundle.map_comp`: functoriality.
* `TauCeti.FirstJetBundle.coordChange_map` and `TauCeti.FirstJetBundle.inCoordinates_map`: in
  every first-jet chart, `J¹Φ` is the first-jet transformation of the local representative of `Φ`
  in that chart.
* `TauCeti.FirstJetBundle.mapEquiv`: a vector bundle isomorphism induces isomorphisms of the
  fibres of the first-jet bundles.
* `TauCeti.FirstJetBundle.contMDiffAt_map`, `TauCeti.FirstJetBundle.contMDiffOn_map` and
  `TauCeti.FirstJetBundle.contMDiff_map`: the prolongation of a `C^(n+1)` bundle morphism (at a
  point, on an open set, or everywhere) is a `C^n` section of `Hom(J¹V, J¹W)` there.
* `TauCeti.FirstJetBundle.totalSpaceMap`: the prolongation `J¹Φ` as a map of total spaces, with
  functoriality `TauCeti.FirstJetBundle.totalSpaceMap_id` and
  `TauCeti.FirstJetBundle.totalSpaceMap_comp`.
* `TauCeti.FirstJetBundle.contMDiffAt_totalSpaceMap` and
  `TauCeti.FirstJetBundle.contMDiff_totalSpaceMap`: the prolongation of a `C^(n+1)` bundle
  morphism is `C^n` on total spaces.
* `TauCeti.FirstJetBundle.totalSpaceDiffeomorph`: the diffeomorphism of total spaces induced by a
  smooth bundle isomorphism.
* `TauCeti.FirstJetBundle.map_trivial`: for trivial bundles over a model space,
  `J¹φ (v, A) = (φ x v, φ x ∘ A + dφ(x)(·) v)`.

## References

* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*,
  §§12.16–12.17.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

namespace FirstJetBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  (G : Type*) [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace 𝕜 G']
  {W' : M → Type*} [TopologicalSpace (TotalSpace G' W')] [∀ x, AddCommGroup (W' x)]
  [∀ x, Module 𝕜 (W' x)] [∀ x, TopologicalSpace (W' x)] [FiberBundle G' W']
  [VectorBundle 𝕜 G' W']

variable [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]

/-! ### The local representative of a bundle morphism

A family `Φ y : V y →L[𝕜] W y` of fibre maps is a section of the bundle `Hom(V, W)`. Its local
representative `localRep I (F →L[𝕜] G) Φ i` in the chart at `i` and the trivialization of
`Hom(V, W)` at `i` is the operator valued function `z ↦ eᵢ^W ∘ Φ(φᵢ⁻¹ z) ∘ (eᵢ^V)⁻¹`
(`Bundle.hom_trivializationAt_apply`). -/

variable {I F G}

omit [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V] in
/-- The chart derivative at `extChartAt I i y` of the local representative of `s` is the
derivative `g'` of any function `g` that agrees with it at every chart coordinate whose inverse
chart image lies in an open neighbourhood `S` of `y`. -/
private theorem fderivWithin_localRep_eq {s : ∀ y, V y} {i y : M} {S : Set M}
    (hy : y ∈ (extChartAt I i).source) (hS : IsOpen S) (hyS : y ∈ S) {g : E → F}
    {g' : E →L[𝕜] F} (hg : HasFDerivWithinAt g g' (range I) (extChartAt I i y))
    (heq : ∀ z, (extChartAt I i).symm z ∈ S → localRep I F s i z = g z) :
    fderivWithin 𝕜 (localRep I F s i) (range I) (extChartAt I i y) = g' := by
  refine (hg.congr_of_eventuallyEq ?_ (heq _ (by rwa [(extChartAt I i).left_inv hy]))).fderivWithin
    (I.uniqueDiffOn _ (extChartAt_target_subset_range i ((extChartAt I i).map_source hy)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds' hy (hS.mem_nhds hyS))]
    with z hz using heq z hz

/-- A point of the first-jet chart domain of `V` at `i` where the trivialization of `W` at `i` is
defined lies in the first-jet chart domain of `Hom(V, W)` at `i`. -/
theorem mem_baseSet_hom {i y : M} (hV : y ∈ baseSet (H := H) F V i)
    (hW : y ∈ (trivializationAt G W i).baseSet) :
    y ∈ baseSet (H := H) (F →L[𝕜] G) (fun y ↦ V y →L[𝕜] W y) i :=
  have hV' := (mem_baseSet_iff _ _).1 hV
  (mem_baseSet_iff _ _).2 ⟨by rw [hom_trivializationAt_baseSet]; exact ⟨hV'.1, hW⟩, hV'.2⟩

/-- The local representative of `Φ s` is the local representative of `Φ` applied to that of `s`,
at points whose inverse chart image lies in the domains of both trivializations. -/
theorem localRep_apply_localRep (Φ : ∀ y, V y →L[𝕜] W y) (s : ∀ y, V y) {i : M} {z : E}
    (hV : (extChartAt I i).symm z ∈ (trivializationAt F V i).baseSet)
    (hW : (extChartAt I i).symm z ∈ (trivializationAt G W i).baseSet) :
    localRep I (F →L[𝕜] G) Φ i z (localRep I F s i z) = localRep I G (fun y ↦ Φ y (s y)) i z := by
  simp only [localRep_apply, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, Trivialization.symmL_apply _ hV,
    Trivialization.symm_apply_apply_mk _ hV,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hW]

/-- At the chart coordinate of a point `y` of the first-jet chart domain of `V` at `i` where the
trivialization of `W` at `i` is defined, the local representative of `Φ s` is the local
representative of `Φ` applied to that of `s`. -/
theorem localRep_apply_localRep_extChartAt (Φ : ∀ y, V y →L[𝕜] W y) (s : ∀ y, V y) {i y : M}
    (hV : y ∈ baseSet (H := H) F V i) (hW : y ∈ (trivializationAt G W i).baseSet) :
    localRep I (F →L[𝕜] G) Φ i (extChartAt I i y) (localRep I F s i (extChartAt I i y)) =
      localRep I G (fun y ↦ Φ y (s y)) i (extChartAt I i y) := by
  have hy := (extChartAt I i).left_inv (mem_extChartAt_source_of_mem_baseSet I hV)
  exact localRep_apply_localRep Φ s (by rw [hy]; exact ((mem_baseSet_iff _ _).1 hV).1)
    (by rw [hy]; exact hW)

/-- At the base point, the local representative of `Φ` is `Φ` read in the trivializations, so
on values it is `Φ` itself. -/
theorem symm_localRep_extChartAt_apply (Φ : ∀ y, V y →L[𝕜] W y) {x : M} (v : F) :
    (trivializationAt G W x).symm x (localRep I (F →L[𝕜] G) Φ x (extChartAt I x x) v) =
      Φ x ((trivializationAt F V x).symm x v) := by
  have hV := mem_baseSet_trivializationAt F V x
  have hW := mem_baseSet_trivializationAt G W x
  simp only [localRep_extChartAt I _ Φ (mem_chart_source H x), hom_trivializationAt_apply,
    ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hW,
    Trivialization.symm_apply_apply_mk _ hW, Trivialization.symmL_apply _ hV]

/-- The local representative of a composite of bundle morphisms is the composite of their local
representatives, at points in the domain of the trivialization of the middle bundle. -/
theorem localRep_comp [∀ x, IsTopologicalAddGroup (W' x)] [∀ x, ContinuousSMul 𝕜 (W' x)]
    (Φ : ∀ y, V y →L[𝕜] W y) (Ψ : ∀ y, W y →L[𝕜] W' y) {i : M} {z : E}
    (hW : (extChartAt I i).symm z ∈ (trivializationAt G W i).baseSet) :
    localRep I (F →L[𝕜] G') (fun y ↦ (Ψ y).comp (Φ y)) i z =
      (localRep I (G →L[𝕜] G') Ψ i z).comp (localRep I (F →L[𝕜] G) Φ i z) := by
  simp only [localRep_apply, hom_trivializationAt_apply]
  exact ContinuousLinearMap.inCoordinates_comp _ _ hW

section

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] [ContMDiffVectorBundle 1 G W I]

/-- **Product rule for local representatives.** In the chart and trivializations at `i`, the
chart derivative of the local representative of `Φ s` is
`φ(z₀) ∘ ds(z₀) + dφ(z₀)(·)(s(z₀))`, where `φ` and `s` are the local representatives of `Φ` and
of `s`. -/
theorem fderivWithin_localRep_apply {Φ : ∀ y, V y →L[𝕜] W y} {s : ∀ y, V y} {i y : M}
    (hΦ : MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) y)
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun x ↦ TotalSpace.mk' F x (s x)) y)
    (hV : y ∈ baseSet (H := H) F V i) (hW : y ∈ (trivializationAt G W i).baseSet) :
    fderivWithin 𝕜 (localRep I G (fun y ↦ Φ y (s y)) i) (range I) (extChartAt I i y) =
      (localRep I (F →L[𝕜] G) Φ i (extChartAt I i y)).comp
          (fderivWithin 𝕜 (localRep I F s i) (range I) (extChartAt I i y)) +
        (fderivWithin 𝕜 (localRep I (F →L[𝕜] G) Φ i) (range I) (extChartAt I i y)).flip
          (localRep I F s i (extChartAt I i y)) := by
  have hprod := (differentiableWithinAt_localRep I (F →L[𝕜] G) hΦ
    (mem_baseSet_hom hV hW)).hasFDerivWithinAt.clm_apply
    (differentiableWithinAt_localRep I F hs hV).hasFDerivWithinAt
  exact fderivWithin_localRep_eq (mem_extChartAt_source_of_mem_baseSet I hV)
    ((isOpen_baseSet F V i).inter (trivializationAt G W i).open_baseSet) ⟨hV, hW⟩ hprod
    fun z hz ↦ (localRep_apply_localRep Φ s ((mem_baseSet_iff _ _).1 hz.1).1 hz.2).symm

/-! ### The prolongation of a bundle morphism -/

variable (I F G) in
/-- The first-jet prolongation `J¹Φ : J¹Vₓ → J¹Wₓ` of a family of fibre maps
`Φ y : V y →L[𝕜] W y`. In the chart and trivializations at `x`, with `φ` the local representative
of `Φ`, it sends `(v, A)` to `(φ(z₀) v, φ(z₀) ∘ A + dφ(z₀)(·) v)`: the transformation of first
jets by the product rule. When `Φ` and `s` are differentiable at `x` it sends `j¹s(x)` to
`j¹(Φ s)(x)` (`TauCeti.FirstJetBundle.map_jet`). -/
def map (Φ : ∀ y, V y →L[𝕜] W y) (x : M) :
    FirstJetBundle I F V x →L[𝕜] FirstJetBundle I G W x :=
  ContinuousLinearMap.firstJetPullback (localRep I (F →L[𝕜] G) Φ x (extChartAt I x x))
    (fderivWithin 𝕜 (localRep I (F →L[𝕜] G) Φ x) (range I) (extChartAt I x x))
    (ContinuousLinearMap.id 𝕜 E)

/-- In the fibre at `x`, the prolongation is the first-jet transformation by the local
representative of `Φ` at `x`. -/
theorem map_apply (Φ : ∀ y, V y →L[𝕜] W y) (x : M) (j : FirstJetBundle I F V x) :
    map I F G Φ x j =
      ContinuousLinearMap.firstJetPullback (localRep I (F →L[𝕜] G) Φ x (extChartAt I x x))
        (fderivWithin 𝕜 (localRep I (F →L[𝕜] G) Φ x) (range I) (extChartAt I x x))
        (ContinuousLinearMap.id 𝕜 E) j :=
  (rfl)

/-- The value coordinate of `J¹Φ (v, A)` is `φ(z₀) v`. -/
@[simp]
theorem map_fst (Φ : ∀ y, V y →L[𝕜] W y) (x : M) (j : FirstJetBundle I F V x) :
    (map I F G Φ x j).1 = localRep I (F →L[𝕜] G) Φ x (extChartAt I x x) j.1 :=
  congrArg Prod.fst (ContinuousLinearMap.firstJetPullback_apply _ _ _ _)

/-- The derivative coordinate of `J¹Φ (v, A)` is `φ(z₀) ∘ A + dφ(z₀)(·) v`. -/
@[simp]
theorem map_snd (Φ : ∀ y, V y →L[𝕜] W y) (x : M) (j : FirstJetBundle I F V x) :
    (map I F G Φ x j).2 = (localRep I (F →L[𝕜] G) Φ x (extChartAt I x x)).comp j.2 +
      (fderivWithin 𝕜 (localRep I (F →L[𝕜] G) Φ x) (range I) (extChartAt I x x)).flip j.1 := by
  refine (congrArg Prod.snd (ContinuousLinearMap.firstJetPullback_apply _ _ _ _)).trans ?_
  rw [ContinuousLinearMap.comp_id, add_comm]

/-- **The prolongation covers `Φ` on values**: the value of `J¹Φ j` is `Φ` applied to the value
of `j`. -/
@[simp]
theorem value_map (Φ : ∀ y, V y →L[𝕜] W y) (x : M) (j : FirstJetBundle I F V x) :
    value I G x (map I F G Φ x j) = Φ x (value I F x j) := by
  rw [value_apply, value_apply, map_fst, symm_localRep_extChartAt_apply]

/-- The value map intertwines `J¹Φ` and `Φ`. -/
@[simp]
theorem value_comp_map (Φ : ∀ y, V y →L[𝕜] W y) (x : M) :
    value I G x ∘L map I F G Φ x = Φ x ∘L value I F x :=
  ContinuousLinearMap.ext (value_map Φ x)

/-- **The prolongation covers `Φ` on the kernel of the value map**: it sends the jet of a
homomorphism `L : TₓM → Vₓ` to the jet of `Φₓ ∘ L`. Together with
`TauCeti.FirstJetBundle.value_map`, this makes `J¹Φ` a morphism of the first-jet sequences
`0 → Hom(TₓM, Vₓ) → J¹Vₓ → Vₓ → 0` and `0 → Hom(TₓM, Wₓ) → J¹Wₓ → Wₓ → 0`. -/
@[simp]
theorem map_ofDeriv [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
    (Φ : ∀ y, V y →L[𝕜] W y) (x : M) (L : TangentSpace I x →L[𝕜] V x) :
    map I F G Φ x (ofDeriv I F x L) = ofDeriv I G x ((Φ x).comp L) := by
  refine Prod.ext (by rw [map_fst, ofDeriv_fst, map_zero, ofDeriv_fst]) ?_
  rw [map_snd, ofDeriv_fst, map_zero, add_zero, ofDeriv_snd, ofDeriv_snd,
    localRep_extChartAt I _ Φ (mem_chart_source H x), hom_trivializationAt_apply]
  -- Both sides are `e^W ∘ Φₓ ∘ L`, once `(e^V)⁻¹ ∘ e^V = id` is cancelled on each vector.
  refine ContinuousLinearMap.ext fun v ↦ ?_
  exact congrArg (fun w ↦ (trivializationAt G W x).continuousLinearMapAt 𝕜 x (Φ x w))
    (Trivialization.symmL_continuousLinearMapAt _ (mem_baseSet_trivializationAt F V x) (L v))

/-- **Naturality of first jets.** The prolongation of a bundle morphism `Φ` differentiable at `x`
sends the first jet at `x` of a section `s` differentiable at `x` to the first jet of `Φ s`. -/
theorem map_jet {Φ : ∀ y, V y →L[𝕜] W y} {s : ∀ y, V y} {x : M}
    (hΦ : MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) x)
    (hs : MDifferentiableAt I (I.prod 𝓘(𝕜, F)) (fun x ↦ TotalSpace.mk' F x (s x)) x) :
    map I F G Φ x (jet I F s x) = jet I G (fun y ↦ Φ y (s y)) x := by
  have hV := mem_baseSet_self (H := H) F V x
  have hW := mem_baseSet_trivializationAt G W x
  have hx := mem_chart_source H x
  refine Prod.ext ?_ ?_
  · rw [map_fst, jet_fst, jet_fst, ← localRep_extChartAt I F s hx,
      localRep_apply_localRep_extChartAt Φ s hV hW, localRep_extChartAt I G _ hx]
  · rw [map_snd, jet_snd, jet_snd, fderivWithin_localRep_apply hΦ hs hV hW, jet_fst,
      localRep_extChartAt I F s hx]

/-- **The prolongation is characterized by naturality of jet extension.** A continuous linear map
of first jets at `x` that sends the first jet of every section `C^1` at `x` to the first jet of its
image under `Φ` is the prolongation `J¹Φ`. -/
theorem eq_map_of_forall_jet {Φ : ∀ y, V y →L[𝕜] W y} {x : M}
    (hΦ : MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) x)
    (T : FirstJetBundle I F V x →L[𝕜] FirstJetBundle I G W x)
    (hT : ∀ s : ∀ y, V y,
      ContMDiffAt I (I.prod 𝓘(𝕜, F)) 1 (fun y ↦ TotalSpace.mk' F y (s y)) x →
        T (jet I F s x) = jet I G (fun y ↦ Φ y (s y)) x) :
    T = map I F G Φ x := by
  refine ContinuousLinearMap.ext fun j ↦ ?_
  obtain ⟨s, hs, rfl⟩ := exists_contMDiffAt_jet_eq (n := 1) I F x j
  rw [hT s hs, map_jet hΦ (hs.mdifferentiableAt one_ne_zero)]

/-- **Change of chart for the prolongation.** In the first-jet chart at `i`, the prolongation of
a bundle morphism `Φ` differentiable at `y` is the first-jet transformation of the local
representative `φ` of `Φ` in that chart: `(v, A) ↦ (φ(z) v, φ(z) ∘ A + dφ(z)(·) v)`. -/
theorem coordChange_map {Φ : ∀ y, V y →L[𝕜] W y} {i y : M}
    (hΦ : MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) y)
    (hV : y ∈ baseSet (H := H) F V i) (hW : y ∈ baseSet (H := H) G W i)
    (j : FirstJetBundle I F V y) :
    coordChange I G W y i y (map I F G Φ y j) =
      ContinuousLinearMap.firstJetPullback (localRep I (F →L[𝕜] G) Φ i (extChartAt I i y))
        (fderivWithin 𝕜 (localRep I (F →L[𝕜] G) Φ i) (range I) (extChartAt I i y))
        (ContinuousLinearMap.id 𝕜 E) (coordChange I F V y i y j) := by
  -- Realize `j` as the first jet of a section and compare both sides on its first jet.
  obtain ⟨s, hs, rfl⟩ := exists_contMDiffAt_jet_eq I F (n := 1) y j
  have hs' := hs.mdifferentiableAt one_ne_zero
  have hV' := (mem_baseSet_iff _ _).1 hV
  have hW' := (mem_baseSet_iff _ _).1 hW
  rw [map_jet hΦ hs', coordChange_jet I G (hΦ.clm_bundle_apply hs') hW,
    coordChange_jet I F hs' hV, ContinuousLinearMap.firstJetPullback_apply,
    ContinuousLinearMap.comp_id, fderivWithin_localRep_apply hΦ hs' hV hW'.1, add_comm,
    ← localRep_extChartAt I F s hV'.2, localRep_apply_localRep_extChartAt Φ s hV hW'.1,
    localRep_extChartAt I G _ hV'.2]

/-! ### Functoriality -/

/-- The prolongation of the identity is the identity. -/
@[simp]
theorem map_id [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] (x : M) :
    map I F F (fun y ↦ ContinuousLinearMap.id 𝕜 (V y)) x = ContinuousLinearMap.id 𝕜 _ := by
  have hx := mem_baseSet_self (H := H) F V x
  have hx' := mem_extChartAt_source_of_mem_baseSet I hx
  have hx₀ : (extChartAt I x).symm (extChartAt I x x) ∈ (trivializationAt F V x).baseSet := by
    rw [extChartAt_to_inv]; exact mem_baseSet_trivializationAt F V x
  -- Near the base point the local representative of the identity is constantly the identity.
  have hrep : ∀ z, (extChartAt I x).symm z ∈ (trivializationAt F V x).baseSet →
      localRep I (F →L[𝕜] F) (fun y ↦ ContinuousLinearMap.id 𝕜 (V y)) x z =
        ContinuousLinearMap.id 𝕜 F := fun z hz ↦ by
    simp only [localRep_apply, hom_trivializationAt_apply]
    exact ContinuousLinearMap.inCoordinates_id hz
  have hderiv : fderivWithin 𝕜 (localRep I (F →L[𝕜] F) (fun y ↦ ContinuousLinearMap.id 𝕜 (V y)) x)
      (range I) (extChartAt I x x) = 0 :=
    fderivWithin_localRep_eq hx' (trivializationAt F V x).open_baseSet
      (mem_baseSet_trivializationAt F V x) (hasFDerivWithinAt_const _ _ _) hrep
  rw [map, hderiv, hrep _ hx₀]
  exact ContinuousLinearMap.firstJetPullback_id

section Comp

variable [ContMDiffVectorBundle 1 G' W' I]
  [∀ x, IsTopologicalAddGroup (W' x)] [∀ x, ContinuousSMul 𝕜 (W' x)]

/-- **Functoriality of the prolongation**: the prolongation of a composite of differentiable
bundle morphisms is the composite of their prolongations. -/
theorem map_comp {Φ : ∀ y, V y →L[𝕜] W y} {Ψ : ∀ y, W y →L[𝕜] W' y} {x : M}
    (hΦ : MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) x)
    (hΨ : MDifferentiableAt I (I.prod 𝓘(𝕜, G →L[𝕜] G'))
      (fun y ↦ TotalSpace.mk' (G →L[𝕜] G') (E := fun y ↦ W y →L[𝕜] W' y) y (Ψ y)) x) :
    map I F G' (fun y ↦ (Ψ y).comp (Φ y)) x = (map I G G' Ψ x).comp (map I F G Φ x) := by
  have hV := mem_baseSet_self (H := H) F V x
  have hW := mem_baseSet_trivializationAt G W x
  have hW' := mem_baseSet_trivializationAt G' W' x
  have hx' := mem_extChartAt_source_of_mem_baseSet I hV
  have hWx : (extChartAt I x).symm (extChartAt I x x) ∈ (trivializationAt G W x).baseSet := by
    rw [extChartAt_to_inv]; exact hW
  -- The product rule for the composite of the local representatives.
  have hWb : x ∈ baseSet (H := H) G W x := mem_baseSet_self G W x
  have hprod := (differentiableWithinAt_localRep I (G →L[𝕜] G') hΨ
    (mem_baseSet_hom hWb hW')).hasFDerivWithinAt.clm_comp
    (differentiableWithinAt_localRep I (F →L[𝕜] G) hΦ (mem_baseSet_hom hV hW)).hasFDerivWithinAt
  have hD := fderivWithin_localRep_eq hx' (trivializationAt G W x).open_baseSet hW hprod
    fun z hz ↦ localRep_comp Φ Ψ hz
  rw [map, map, map, hD, localRep_comp Φ Ψ hWx]
  refine Eq.trans ?_ (ContinuousLinearMap.firstJetPullback_comp _ _ _ _ _ _).symm
  simp only [ContinuousLinearMap.comp_id]
  -- The two sides are now the same first-jet transformation, typed on the left as a map of the
  -- fibres `J¹Vₓ → J¹W'ₓ` and on the right as a map of their models `F × (E →L[𝕜] F)` and
  -- `G' × (E →L[𝕜] G')`; the fibres of `J¹V` and `J¹W'` are by definition these models.
  rfl

end Comp

section Equiv

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]

variable (I F G) in
/-- **Bundle isomorphisms induce isomorphisms of first jets.** If the fibre maps
`Φ y : V y ≃L[𝕜] W y` and their inverses are differentiable at `x` as sections of `Hom(V, W)` and
`Hom(W, V)`, the prolongations of `Φ` and of its inverse are mutually inverse isomorphisms
`J¹Vₓ ≃ J¹Wₓ`. -/
def mapEquiv (Φ : ∀ y, V y ≃L[𝕜] W y) (x : M)
    (hΦ : MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y
        (Φ y : V y →L[𝕜] W y)) x)
    (hΦ' : MDifferentiableAt I (I.prod 𝓘(𝕜, G →L[𝕜] F))
      (fun y ↦ TotalSpace.mk' (G →L[𝕜] F) (E := fun y ↦ W y →L[𝕜] V y) y
        ((Φ y).symm : W y →L[𝕜] V y)) x) :
    FirstJetBundle I F V x ≃L[𝕜] FirstJetBundle I G W x :=
  ContinuousLinearEquiv.ofContinuousLinearMap (map I F G (fun y ↦ (Φ y : V y →L[𝕜] W y)) x)
    (map I G F (fun y ↦ ((Φ y).symm : W y →L[𝕜] V y)) x)
    (by
      rw [← map_comp hΦ' hΦ]
      simp only [ContinuousLinearEquiv.coe_comp_coe_symm, map_id])
    (by
      rw [← map_comp hΦ hΦ']
      simp only [ContinuousLinearEquiv.coe_symm_comp_coe, map_id])

/-- The isomorphism of first jets induced by `Φ` acts as the prolongation of `Φ`. -/
@[simp]
theorem mapEquiv_apply (Φ : ∀ y, V y ≃L[𝕜] W y) (x : M) (hΦ hΦ') (j : FirstJetBundle I F V x) :
    mapEquiv I F G Φ x hΦ hΦ' j = map I F G (fun y ↦ (Φ y : V y →L[𝕜] W y)) x j :=
  congrFun (ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _) j

@[simp]
theorem coe_mapEquiv (Φ : ∀ y, V y ≃L[𝕜] W y) (x : M) (hΦ hΦ') :
    (mapEquiv I F G Φ x hΦ hΦ' : FirstJetBundle I F V x →L[𝕜] FirstJetBundle I G W x) =
      map I F G (fun y ↦ (Φ y : V y →L[𝕜] W y)) x :=
  ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap _ _ _ _

@[simp]
theorem symm_mapEquiv (Φ : ∀ y, V y ≃L[𝕜] W y) (x : M) (hΦ hΦ') :
    (mapEquiv I F G Φ x hΦ hΦ').symm =
      mapEquiv I G F (fun y ↦ (Φ y).symm) x hΦ'
        (by simpa only [ContinuousLinearEquiv.symm_symm] using hΦ) :=
  ContinuousLinearEquiv.symm_ofContinuousLinearMap _ _ _ _

end Equiv

/-! ### Smoothness of the prolongation -/

/-- **The prolongation in the first-jet charts.** Read in the preferred trivializations of `J¹V`
and `J¹W` at `x₀`, the prolongation at a point `y` of their domains, where `Φ` is differentiable,
is the first-jet transformation of the local representative `φ` of `Φ` at `x₀`:
`(v, A) ↦ (φ(z) v, φ(z) ∘ A + dφ(z)(·) v)` with `z` the chart coordinate of `y`. -/
theorem inCoordinates_map {Φ : ∀ y, V y →L[𝕜] W y} {x₀ y : M}
    (hΦ : MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) y)
    (hV : y ∈ baseSet (H := H) F V x₀) (hW : y ∈ baseSet (H := H) G W x₀) :
    ContinuousLinearMap.inCoordinates (F × (E →L[𝕜] F)) (FirstJetBundle I F V)
        (G × (E →L[𝕜] G)) (FirstJetBundle I G W) x₀ y x₀ y (map I F G Φ y) =
      ContinuousLinearMap.firstJetPullback (localRep I (F →L[𝕜] G) Φ x₀ (extChartAt I x₀ y))
        (fderivWithin 𝕜 (localRep I (F →L[𝕜] G) Φ x₀) (range I) (extChartAt I x₀ y))
        (ContinuousLinearMap.id 𝕜 E) := by
  refine ContinuousLinearMap.ext fun j ↦ ?_
  refine (congrArg (fun T ↦ T j) (VectorBundleCore.inCoordinates_eq (firstJetBundleCore I F V)
    (firstJetBundleCore I G W) (map I F G Φ y)
    (by rw [firstJetBundleCore_baseSet, firstJetBundleCore_indexAt]; exact hV)
    (by rw [firstJetBundleCore_baseSet, firstJetBundleCore_indexAt]; exact hW))).trans ?_
  simp only [firstJetBundleCore_indexAt, firstJetBundleCore_coordChange]
  -- The prolongation is the first-jet transformation of `φ` in the chart at `x₀`
  -- (`coordChange_map`), and the two first-jet coordinate changes around it cancel.
  refine (coordChange_map hΦ hV hW (coordChange I F V x₀ y y j)).trans ?_
  rw [coordChange_comp_apply hV (mem_baseSet_self F V y) hV, coordChange_self_apply hV]

end

/-- **The prolongation of a `C^(n+1)` bundle morphism is a `C^n` bundle morphism** of first-jet
bundles: if `Φ` is a `C^(n+1)` section of `Hom(V, W)` at `x₀`, then `J¹Φ` is a `C^n` section of
`Hom(J¹V, J¹W)` at `x₀`. -/
theorem contMDiffAt_map {n : ℕ∞ω} [IsManifold I (n + 1) M] [ContMDiffVectorBundle (n + 1) F V I]
    [ContMDiffVectorBundle (n + 1) G W I] {Φ : ∀ y, V y →L[𝕜] W y} {x₀ : M}
    (hΦ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] G)) (n + 1)
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) x₀) :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 G W I := .of_le (n := n + 1) le_add_self
    ContMDiffAt I (I.prod 𝓘(𝕜, (F × (E →L[𝕜] F)) →L[𝕜] G × (E →L[𝕜] G))) n
      (fun y ↦ TotalSpace.mk' ((F × (E →L[𝕜] F)) →L[𝕜] G × (E →L[𝕜] G))
        (E := fun y ↦ FirstJetBundle I F V y →L[𝕜] FirstJetBundle I G W y) y
        (map I F G Φ y)) x₀ := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
  have : ContMDiffVectorBundle 1 G W I := .of_le (n := n + 1) le_add_self
  have hV := mem_baseSet_self (H := H) F V x₀
  have hW := mem_baseSet_self (H := H) G W x₀
  have hx₀ : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  -- `Φ` is `C^1`, hence differentiable, on a neighbourhood `u` of `x₀`.
  obtain ⟨u, hu, hΦu⟩ :=
    (contMDiffAt_iff_contMDiffOn_nhds (n := 1) (by simp)).1 (hΦ.of_le le_add_self)
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_id, ?_⟩
  -- In the chart at `x₀`, the prolongation is the first-jet transformation of the local
  -- representative `φ` of `Φ` and its derivative, which depends `C^n` on the chart coordinate.
  have hφ := contDiffWithinAt_localRep I (F →L[𝕜] G) hΦ
    (mem_baseSet_hom hV ((mem_baseSet_iff _ _).1 hW).1)
  have hQ := (hφ.of_le le_self_add).firstJetPullback (hφ.fderivWithin_right I.uniqueDiffOn le_rfl
    (extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hx₀)))
    (contDiffWithinAt_const (c := ContinuousLinearMap.id 𝕜 E))
  have hQ' : ContMDiffAt I 𝓘(𝕜, (F × (E →L[𝕜] F)) →L[𝕜] G × (E →L[𝕜] G)) n
      (fun y ↦ ContinuousLinearMap.firstJetPullback
        (localRep I (F →L[𝕜] G) Φ x₀ (extChartAt I x₀ y))
        (fderivWithin 𝕜 (localRep I (F →L[𝕜] G) Φ x₀) (range I) (extChartAt I x₀ y))
        (ContinuousLinearMap.id 𝕜 E)) x₀ := by
    rw [← contMDiffWithinAt_univ]
    exact (contMDiffWithinAt_iff_contDiffWithinAt.2 hQ).comp x₀
      contMDiffAt_extChartAt.contMDiffWithinAt fun y _ ↦ by
        rw [extChartAt_coe]; exact mem_range_self _
  refine hQ'.congr_of_eventuallyEq ?_
  filter_upwards [eventually_eventually_nhds.2 hu, (isOpen_baseSet F V x₀).mem_nhds hV,
    (isOpen_baseSet G W x₀).mem_nhds hW] with y hyu hyV hyW
  exact inCoordinates_map ((hΦu.contMDiffAt hyu).mdifferentiableAt (by simp)) hyV hyW

/-- **The prolongation of a `C^(n+1)` bundle morphism is a `C^n` bundle morphism** of first-jet
bundles: if `Φ` is a `C^(n+1)` section of `Hom(V, W)` on an open set `U`, then `J¹Φ` is a `C^n`
section of `Hom(J¹V, J¹W)` on `U`. -/
theorem contMDiffOn_map {n : ℕ∞ω} [IsManifold I (n + 1) M] [ContMDiffVectorBundle (n + 1) F V I]
    [ContMDiffVectorBundle (n + 1) G W I] {Φ : ∀ y, V y →L[𝕜] W y} {U : Set M} (hU : IsOpen U)
    (hΦ : ContMDiffOn I (I.prod 𝓘(𝕜, F →L[𝕜] G)) (n + 1)
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) U) :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 G W I := .of_le (n := n + 1) le_add_self
    ContMDiffOn I (I.prod 𝓘(𝕜, (F × (E →L[𝕜] F)) →L[𝕜] G × (E →L[𝕜] G))) n
      (fun y ↦ TotalSpace.mk' ((F × (E →L[𝕜] F)) →L[𝕜] G × (E →L[𝕜] G))
        (E := fun y ↦ FirstJetBundle I F V y →L[𝕜] FirstJetBundle I G W y) y
        (map I F G Φ y)) U := fun _ hx ↦
  (contMDiffAt_map (hΦ.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

/-- **The prolongation of a `C^(n+1)` bundle morphism is a `C^n` bundle morphism** of first-jet
bundles: if `Φ` is a `C^(n+1)` section of `Hom(V, W)`, then `J¹Φ` is a `C^n` section of
`Hom(J¹V, J¹W)`. -/
theorem contMDiff_map {n : ℕ∞ω} [IsManifold I (n + 1) M] [ContMDiffVectorBundle (n + 1) F V I]
    [ContMDiffVectorBundle (n + 1) G W I] {Φ : ∀ y, V y →L[𝕜] W y}
    (hΦ : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) (n + 1)
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y))) :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 G W I := .of_le (n := n + 1) le_add_self
    ContMDiff I (I.prod 𝓘(𝕜, (F × (E →L[𝕜] F)) →L[𝕜] G × (E →L[𝕜] G))) n
      fun y ↦ TotalSpace.mk' ((F × (E →L[𝕜] F)) →L[𝕜] G × (E →L[𝕜] G))
        (E := fun y ↦ FirstJetBundle I F V y →L[𝕜] FirstJetBundle I G W y) y
        (map I F G Φ y) :=
  fun x₀ ↦ contMDiffAt_map (hΦ x₀)

/-! ### The prolongation on total spaces -/

section

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] [ContMDiffVectorBundle 1 G W I]

variable (I F G) in
-- The body is exposed so that the base point of `J¹Φ j` is `j.proj` by definition: statements such
-- as the naturality of the Cartan form (`Cartan/Map.lean`) compare a value in `W (J¹Φ j).proj`
-- with one in `W j.proj`.
/-- The first-jet prolongation `J¹Φ` of a family of fibre maps `Φ y : V y →L[𝕜] W y`, as a map of
the total spaces of the first-jet bundles: it sends a first jet `j` over `x` to `J¹Φₓ j`, again
over `x`. -/
@[expose] def totalSpaceMap (Φ : ∀ y, V y →L[𝕜] W y)
    (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) :
    TotalSpace (G × (E →L[𝕜] G)) (FirstJetBundle I G W) :=
  ⟨j.proj, map I F G Φ j.proj j.snd⟩

/-- The prolongation lies over the identity of the base. -/
@[simp]
theorem proj_totalSpaceMap (Φ : ∀ y, V y →L[𝕜] W y)
    (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) :
    (totalSpaceMap I F G Φ j).proj = j.proj :=
  (rfl)

/-- On the fibre over `x`, the prolongation is `J¹Φₓ`. -/
@[simp]
theorem snd_totalSpaceMap (Φ : ∀ y, V y →L[𝕜] W y)
    (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) :
    (totalSpaceMap I F G Φ j).snd = map I F G Φ j.proj j.snd :=
  (rfl)

/-- The prolongation sends `⟨x, j⟩` to `⟨x, J¹Φₓ j⟩`. -/
@[simp]
theorem totalSpaceMap_mk (Φ : ∀ y, V y →L[𝕜] W y) (x : M) (j : FirstJetBundle I F V x) :
    totalSpaceMap I F G Φ ⟨x, j⟩ = ⟨x, map I F G Φ x j⟩ :=
  (rfl)

/-- The prolongation of the identity is the identity. -/
@[simp]
theorem totalSpaceMap_id [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] :
    totalSpaceMap I F F (fun y ↦ ContinuousLinearMap.id 𝕜 (V y)) = id := by
  funext j
  simp only [totalSpaceMap, map_id, ContinuousLinearMap.id_apply, id_eq]

/-- **Functoriality of the prolongation on total spaces**: the prolongation of a composite of
differentiable bundle morphisms is the composite of their prolongations. -/
theorem totalSpaceMap_comp [ContMDiffVectorBundle 1 G' W' I]
    [∀ x, IsTopologicalAddGroup (W' x)] [∀ x, ContinuousSMul 𝕜 (W' x)]
    {Φ : ∀ y, V y →L[𝕜] W y} {Ψ : ∀ y, W y →L[𝕜] W' y}
    (hΦ : ∀ y, MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) y)
    (hΨ : ∀ y, MDifferentiableAt I (I.prod 𝓘(𝕜, G →L[𝕜] G'))
      (fun y ↦ TotalSpace.mk' (G →L[𝕜] G') (E := fun y ↦ W y →L[𝕜] W' y) y (Ψ y)) y) :
    totalSpaceMap I F G' (fun y ↦ (Ψ y).comp (Φ y)) =
      totalSpaceMap I G G' Ψ ∘ totalSpaceMap I F G Φ := by
  funext j
  simp only [totalSpaceMap, map_comp (hΦ j.proj) (hΨ j.proj), ContinuousLinearMap.comp_apply,
    Function.comp_apply]
  -- The base point of `J¹Φ j` is `j.proj` by definition.
  rfl

end

/-- **The prolongation of a bundle morphism that is `C^(n+1)` at a point is `C^n` over it**: if
`Φ` is a `C^(n+1)` section of `Hom(V, W)` at `x₀`, then `J¹Φ : J¹V → J¹W` is `C^n` at every first
jet over `x₀`. -/
theorem contMDiffAt_totalSpaceMap {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [ContMDiffVectorBundle (n + 1) F V I] [ContMDiffVectorBundle (n + 1) G W I]
    {Φ : ∀ y, V y →L[𝕜] W y} {x₀ : M}
    (hΦ : ContMDiffAt I (I.prod 𝓘(𝕜, F →L[𝕜] G)) (n + 1)
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) x₀) :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 G W I := .of_le (n := n + 1) le_add_self
    ∀ j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V), j.proj = x₀ →
      ContMDiffAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, G × (E →L[𝕜] G))) n
        (totalSpaceMap I F G Φ) j := by
  have : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
  have : ContMDiffVectorBundle 1 G W I := .of_le (n := n + 1) le_add_self
  rintro j rfl
  exact ((contMDiffAt_map hΦ).comp j (contMDiffAt_proj _)).clm_bundle_apply contMDiffAt_id

/-- **The prolongation of a `C^(n+1)` bundle morphism is `C^n` on total spaces**: if `Φ` is a
`C^(n+1)` section of `Hom(V, W)`, then `J¹Φ : J¹V → J¹W` is `C^n`. -/
theorem contMDiff_totalSpaceMap {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [ContMDiffVectorBundle (n + 1) F V I] [ContMDiffVectorBundle (n + 1) G W I]
    {Φ : ∀ y, V y →L[𝕜] W y}
    (hΦ : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) (n + 1)
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y))) :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 F V I := .of_le (n := n + 1) le_add_self
    haveI : ContMDiffVectorBundle 1 G W I := .of_le (n := n + 1) le_add_self
    ContMDiff (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, G × (E →L[𝕜] G))) n
      (totalSpaceMap I F G Φ) :=
  fun j ↦ contMDiffAt_totalSpaceMap (hΦ j.proj) j rfl

/-! ### Bundle isomorphisms -/

section Diffeomorph

variable [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
/-- The prolongation of a smooth bundle morphism is smooth on total spaces. -/
private theorem contMDiff_totalSpaceMap_of_smooth {Φ : ∀ y, V y →L[𝕜] W y}
    (hΦ : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y))) :
    ContMDiff (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, G × (E →L[𝕜] G))) ∞
      (totalSpaceMap I F G Φ) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : ContMDiffVectorBundle (∞ + 1) F V I := by
    simpa using (inferInstance : ContMDiffVectorBundle ∞ F V I)
  have : ContMDiffVectorBundle (∞ + 1) G W I := by
    simpa using (inferInstance : ContMDiffVectorBundle ∞ G W I)
  exact contMDiff_totalSpaceMap (n := ∞) (by simpa using hΦ)

variable (I F G) in
/-- **A smooth bundle isomorphism induces a diffeomorphism of first-jet bundles.** If the fibre
maps `Φ y : V y ≃L[𝕜] W y` and their inverses are smooth sections of `Hom(V, W)` and `Hom(W, V)`,
the prolongations of `Φ` and of its inverse are mutually inverse smooth maps between the total
spaces of `J¹V` and `J¹W`. -/
def totalSpaceDiffeomorph (Φ : ∀ y, V y ≃L[𝕜] W y)
    (hΦ : ContMDiff I (I.prod 𝓘(𝕜, F →L[𝕜] G)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y
        (Φ y : V y →L[𝕜] W y)))
    (hΦ' : ContMDiff I (I.prod 𝓘(𝕜, G →L[𝕜] F)) ∞
      (fun y ↦ TotalSpace.mk' (G →L[𝕜] F) (E := fun y ↦ W y →L[𝕜] V y) y
        ((Φ y).symm : W y →L[𝕜] V y))) :
    TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V) ≃ₘ⟮I.prod 𝓘(𝕜, F × (E →L[𝕜] F)),
      I.prod 𝓘(𝕜, G × (E →L[𝕜] G))⟯ TotalSpace (G × (E →L[𝕜] G)) (FirstJetBundle I G W) where
  toFun := totalSpaceMap I F G fun y ↦ (Φ y : V y →L[𝕜] W y)
  invFun := totalSpaceMap I G F fun y ↦ ((Φ y).symm : W y →L[𝕜] V y)
  left_inv j := by
    rw [← Function.comp_apply (f := totalSpaceMap I G F _), ← totalSpaceMap_comp
      (fun y ↦ (hΦ y).mdifferentiableAt (by simp)) (fun y ↦ (hΦ' y).mdifferentiableAt (by simp))]
    simp only [ContinuousLinearEquiv.coe_symm_comp_coe, totalSpaceMap_id, id_eq]
  right_inv j := by
    rw [← Function.comp_apply (f := totalSpaceMap I F G _), ← totalSpaceMap_comp
      (fun y ↦ (hΦ' y).mdifferentiableAt (by simp)) (fun y ↦ (hΦ y).mdifferentiableAt (by simp))]
    simp only [ContinuousLinearEquiv.coe_comp_coe_symm, totalSpaceMap_id, id_eq]
  contMDiff_toFun := contMDiff_totalSpaceMap_of_smooth hΦ
  contMDiff_invFun := contMDiff_totalSpaceMap_of_smooth hΦ'

/-- The diffeomorphism induced by a bundle isomorphism acts as its prolongation. -/
@[simp]
theorem coe_totalSpaceDiffeomorph (Φ : ∀ y, V y ≃L[𝕜] W y) (hΦ hΦ') :
    ⇑(totalSpaceDiffeomorph I F G Φ hΦ hΦ') = totalSpaceMap I F G fun y ↦ (Φ y : V y →L[𝕜] W y) :=
  (rfl)

/-- The inverse of the diffeomorphism induced by a bundle isomorphism acts as the prolongation of
the inverse isomorphism. -/
@[simp]
theorem coe_symm_totalSpaceDiffeomorph (Φ : ∀ y, V y ≃L[𝕜] W y) (hΦ hΦ') :
    ⇑(totalSpaceDiffeomorph I F G Φ hΦ hΦ').symm =
      totalSpaceMap I G F fun y ↦ ((Φ y).symm : W y →L[𝕜] V y) :=
  (rfl)

end Diffeomorph

/-! ### Trivial bundles -/

section Trivial

/-- For trivial bundles over a model space, the local representative of a family of fibre maps
`φ y : F →L[𝕜] G` is `φ` itself. -/
@[simp]
theorem localRep_hom_trivial (φ : E → F →L[𝕜] G) (x : E) :
    localRep 𝓘(𝕜, E) (F →L[𝕜] G)
      (V := fun y ↦ Bundle.Trivial E F y →L[𝕜] Bundle.Trivial E G y) φ x = φ := by
  funext z
  ext v
  simp [localRep_apply, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]

/-- For trivial bundles over a model space, the prolongation of `φ : E → F →L[𝕜] G` sends the
first jet `(v, A)` to `(φ x v, φ x ∘ A + dφ(x)(·) v)`. The second term records the derivative of
the bundle morphism: for instance multiplication by `φ y = y` on the trivial line bundle over `𝕜`
sends the jet `(1, 0)` of the constant section `1` at `x` to `(x, 1)`. -/
theorem map_trivial (φ : E → F →L[𝕜] G) (x : E)
    (j : FirstJetBundle 𝓘(𝕜, E) F (Bundle.Trivial E F) x) :
    map 𝓘(𝕜, E) F G (V := Bundle.Trivial E F) (W := Bundle.Trivial E G) φ x j =
      ((φ x j.1, (φ x).comp j.2 + (fderiv 𝕜 φ x).flip j.1) :
        FirstJetBundle 𝓘(𝕜, E) G (Bundle.Trivial E G) x) :=
  Prod.ext (by simp) (by simp [fderivWithin_univ])

end Trivial

end FirstJetBundle

end TauCeti
