/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Cartan
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Map
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Prolongations of bundle morphisms preserve the Cartan form

Let `Φ y : V y →L[𝕜] W y` be a family of fibre maps between two vector bundles over the same
manifold `M`, differentiable as a section of `Hom(V, W)`. Its first-jet prolongation
`J¹Φ` (`TauCeti.FirstJetBundle.map`) acts fibrewise on first jets, and so defines a map of total
spaces `J¹V → J¹W` over the identity of `M` (`TauCeti.FirstJetBundle.totalSpaceMap`). This file
shows that this map respects the canonical contact data of first-jet bundles: it pulls the
`W`-valued Cartan form `θ_W` of `J¹W` back to the `V`-valued Cartan form `θ_V` of `J¹V`, followed
by `Φ`,

`θ_W (dJ¹Φ v) = Φₓ (θ_V v)` for `v ∈ T_j J¹V`, `j` a first jet over `x`

(`TauCeti.FirstJetBundle.cartanForm_mfderiv_totalSpaceMap`). In the chart at `j`, with `φ` the
local representative of `Φ`, the prolongation is `(q, z, A) ↦ (q, φ(q) z, φ(q) ∘ A + dφ(q)(·) z)`,
so the value component of `dJ¹Φ (u, w, B)` is `dφ(u) z + φ w`, and

`dφ(u) z + φ w - (φ ∘ A + dφ(·) z) u = φ (w - A u)`:

the derivative of `φ` drops out by the product rule, as for the coordinate changes of `J¹V`
themselves (`TauCeti.FirstJetBundle.continuousLinearMapAt_cartanForm`).

Consequently `dJ¹Φ` maps the Cartan distribution of `J¹V` into that of `J¹W`, and when `Φₓ` is
injective the Cartan hyperplane at `j` is exactly the preimage of the Cartan hyperplane at `J¹Φ j`
(`TauCeti.FirstJetBundle.cartanDistribution_eq_comap_mfderiv_totalSpaceMap`). A smooth bundle
isomorphism `Φ : V ≃ W` therefore induces a diffeomorphism of the total spaces of the first-jet
bundles (`TauCeti.FirstJetBundle.totalSpaceDiffeomorph`) which carries the Cartan contact
structure of `J¹V` onto that of `J¹W`
(`TauCeti.FirstJetBundle.map_mfderiv_cartanDistribution_totalSpaceDiffeomorph`), and the induced
map of contact lines `T J¹V / ξ_V ≅ V → W ≅ T J¹W / ξ_W` is `Φ` itself. For a real line bundle `L`
these are the transition maps of the one-jet model `J¹L` of a neighbourhood of a Legendrian
submanifold with contact line `L`: changing the trivialization of `L` by a nowhere vanishing
function `g` acts on first jets by the prolongation of multiplication by `g`, which is a
contactomorphism of the Cartan structures, and the canonical line-valued forms correspond through
the induced line bundle map.

## Main definitions

* `TauCeti.FirstJetBundle.totalSpaceMap`: the prolongation `J¹Φ` as a map of total spaces.
* `TauCeti.FirstJetBundle.totalSpaceDiffeomorph`: the diffeomorphism of total spaces induced by a
  smooth bundle isomorphism.

## Main results

* `TauCeti.FirstJetBundle.totalSpaceMap_id`, `TauCeti.FirstJetBundle.totalSpaceMap_comp`:
  functoriality.
* `TauCeti.FirstJetBundle.contMDiffAt_totalSpaceMap`,
  `TauCeti.FirstJetBundle.contMDiff_totalSpaceMap`: the prolongation of a `C^(n+1)` bundle
  morphism is `C^n` on total spaces.
* `TauCeti.FirstJetBundle.cartanForm_mfderiv_totalSpaceMap`: `θ_W (dJ¹Φ v) = Φₓ (θ_V v)`.
* `TauCeti.FirstJetBundle.mfderiv_totalSpaceMap_mem_cartanDistribution`,
  `TauCeti.FirstJetBundle.cartanDistribution_eq_comap_mfderiv_totalSpaceMap`: the differential of
  `J¹Φ` preserves the Cartan distributions, and reflects them where `Φ` is injective.
* `TauCeti.FirstJetBundle.map_mfderiv_cartanDistribution_totalSpaceDiffeomorph`: a smooth bundle
  isomorphism induces a contactomorphism of the Cartan structures.

## References

* D. J. Saunders, *The Geometry of Jet Bundles*, London Math. Soc. Lecture Note Series 142,
  Chapter 4 (first-order jet bundles and their contact structure).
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
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul 𝕜 (W x)]

section

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I] [ContMDiffVectorBundle 1 G W I]

-- The body is exposed so that the base point of `J¹Φ j` is `j.proj` by definition: statements such
-- as `cartanForm_mfderiv_totalSpaceMap` compare a value in `W (J¹Φ j).proj` with one in `W j.proj`.
/-- The first-jet prolongation `J¹Φ` of a family of fibre maps `Φ y : V y →L[𝕜] W y`, as a map of
the total spaces of the first-jet bundles: it sends a first jet `j` over `x` to `J¹Φₓ j`, again
over `x`. -/
@[expose] def totalSpaceMap (Φ : ∀ y, V y →L[𝕜] W y)
    (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) :
    TotalSpace (G × (E →L[𝕜] G)) (FirstJetBundle I G W) :=
  ⟨j.proj, map I F G Φ j.proj j.snd⟩

variable {I F G}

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
theorem totalSpaceMap_comp {G' : Type*} [NormedAddCommGroup G'] [NormedSpace 𝕜 G']
    {W' : M → Type*} [TopologicalSpace (TotalSpace G' W')] [∀ x, AddCommGroup (W' x)]
    [∀ x, Module 𝕜 (W' x)] [∀ x, TopologicalSpace (W' x)] [FiberBundle G' W']
    [VectorBundle 𝕜 G' W'] [ContMDiffVectorBundle 1 G' W' I]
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

/-- Near a first jet `j` over `x`, the value coordinate of `J¹Φ` in the trivialization at `x` is
the local representative `φ` of `Φ` at the chart coordinate of the base point, applied to the value
coordinate in the trivialization at `x`. -/
private theorem trivializationAt_totalSpaceMap_snd_fst_eventuallyEq {Φ : ∀ y, V y →L[𝕜] W y}
    {j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)}
    (hΦ : ∀ᶠ y in 𝓝 j.proj, MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) y) :
    (fun z ↦ (trivializationAt (G × (E →L[𝕜] G)) (FirstJetBundle I G W) j.proj
        (totalSpaceMap I F G Φ z)).2.1) =ᶠ[𝓝 j]
      fun z ↦ localRep I (F →L[𝕜] G) Φ j.proj (extChartAt I j.proj z.proj)
        (trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) j.proj z).2.1 := by
  have hU : ∀ᶠ y in 𝓝 j.proj, y ∈ baseSet (H := H) F V j.proj ∧
      y ∈ baseSet (H := H) G W j.proj ∧ MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
        (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) y :=
    Filter.Eventually.and ((isOpen_baseSet F V j.proj).mem_nhds (mem_baseSet_self F V j.proj))
      (Filter.Eventually.and ((isOpen_baseSet G W j.proj).mem_nhds
        (mem_baseSet_self G W j.proj)) hΦ)
  filter_upwards [(FiberBundle.continuous_proj (F × (E →L[𝕜] F))
    (FirstJetBundle I F V)).continuousAt.eventually hU] with z hz
  -- In the chart at `j.proj`, `J¹Φ` is the first-jet transformation of `φ` (`coordChange_map`).
  rw [trivializationAt_apply_snd, trivializationAt_apply_snd]
  simpa only [snd_totalSpaceMap, proj_totalSpaceMap, ContinuousLinearMap.firstJetPullback_apply]
    using congrArg Prod.fst (coordChange_map hz.2.2 hz.1 hz.2.1 z.snd)

/-- The local representative `φ` of a bundle morphism `Φ` at `x`, composed with the chart
coordinate of the base point, has as derivative at a first jet over `x` the derivative of `φ`
within `range I` on the base component, when `Φ` is differentiable at `x`. -/
private theorem hasMFDerivAt_localRep_extChartAt_proj {Φ : ∀ y, V y →L[𝕜] W y}
    {j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)}
    (hΦ : MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) j.proj) :
    HasMFDerivAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) 𝓘(𝕜, F →L[𝕜] G)
      (fun z ↦ localRep I (F →L[𝕜] G) Φ j.proj (extChartAt I j.proj z.proj)) j
      ((fderivWithin 𝕜 (localRep I (F →L[𝕜] G) Φ j.proj) (range I)
          (extChartAt I j.proj j.proj)).comp
        (ContinuousLinearMap.fst 𝕜 E (F × (E →L[𝕜] F)))) := by
  have hx := mem_chart_source H j.proj
  have hproj : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) I
      (π (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) j :=
    mdifferentiableAt_proj _
  have hq := ((mdifferentiableAt_extChartAt hx).comp j hproj).hasMFDerivAt
  have hφ := hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 (differentiableWithinAt_localRep I
    (F →L[𝕜] G) hΦ (mem_baseSet_self _ _ j.proj)).hasFDerivWithinAt
  -- The chart coordinate maps into `range I`, and its derivative at `j` is the base component.
  refine ((hφ.comp j hq.hasMFDerivWithinAt fun _ _ ↦ mem_range_self _).hasMFDerivAt
    (s := univ) univ_mem).congr_mfderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hv₁ := Manifold.mvfderiv_extChartAt_proj_apply hx v
  rw [mvfderiv_apply_eq_mfderiv_apply, tangentCoordChange_self (mem_extChartAt_source _)] at hv₁
  exact congrArg _ hv₁

/-- The differential of a prolongation keeps the base component of a tangent vector, read in the
charts at `j` and at `J¹Φ j`. -/
theorem fst_mfderiv_totalSpaceMap {Φ : ∀ y, V y →L[𝕜] W y}
    {j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)}
    (hT : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, G × (E →L[𝕜] G)))
      (totalSpaceMap I F G Φ) j)
    (v : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j) :
    (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, G × (E →L[𝕜] G)))
        (totalSpaceMap I F G Φ) j v).1 = v.1 :=
  (congrArg (fun S ↦ S v)
    (Manifold.hasMFDerivAt_totalSpace_iff.1 hT.hasMFDerivAt).1.mfderiv).symm.trans
      (Bundle.mfderiv_proj_apply j v)

/-- **The value component of the differential of a prolongation.** Read in the chart at a first jet
`j` over `x` and in the chart at `J¹Φ j`, the value component of the differential of `J¹Φ` on a
tangent vector `(u, w, B)` is `dφ(u) z + φ w`, where `φ` is the local representative of `Φ` at `x`
and `z` the value coordinate of `j`. -/
theorem fst_snd_mfderiv_totalSpaceMap {Φ : ∀ y, V y →L[𝕜] W y}
    {j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)}
    (hΦ : ∀ᶠ y in 𝓝 j.proj, MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) y)
    (hT : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, G × (E →L[𝕜] G)))
      (totalSpaceMap I F G Φ) j)
    (v : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j) :
    (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, G × (E →L[𝕜] G)))
        (totalSpaceMap I F G Φ) j v).2.1 =
      fderivWithin 𝕜 (localRep I (F →L[𝕜] G) Φ j.proj) (range I) (extChartAt I j.proj j.proj)
          v.1 j.snd.1 +
        localRep I (F →L[𝕜] G) Φ j.proj (extChartAt I j.proj j.proj) v.2.1 := by
  set eV := trivializationAt (F × (E →L[𝕜] F)) (FirstJetBundle I F V) j.proj
  set eW := trivializationAt (G × (E →L[𝕜] G)) (FirstJetBundle I G W) j.proj
  -- The fibre component of the differential is the derivative of the fibre coordinate at `j.proj`.
  have h := Manifold.hasMFDerivAt_totalSpace_iff.1 hT.hasMFDerivAt
  have heW : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) 𝓘(𝕜, G × (E →L[𝕜] G))
      (fun z ↦ (eW (totalSpaceMap I F G Φ z)).2) j :=
    h.2.mdifferentiableAt
  have heV : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) 𝓘(𝕜, F) (fun z ↦ (eV z).2.1) j :=
    (ContinuousLinearMap.fst 𝕜 F (E →L[𝕜] F)).mdifferentiableAt.comp j
      ((Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (n := 1) j).mdifferentiableAt
        one_ne_zero)
  have hφ := hasMFDerivAt_localRep_extChartAt_proj hΦ.self_of_nhds
  have heVj : (eV j).2 = j.snd :=
    (trivializationAt_apply_snd I F j.proj j).trans
      (coordChange_self_apply (mem_baseSet_self F V j.proj) _)
  -- By the product rule for `φ (q z) (eV z).2.1`.
  have hL₂ : (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, G × (E →L[𝕜] G)))
      (totalSpaceMap I F G Φ) j v).2 = mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
        𝓘(𝕜, G × (E →L[𝕜] G)) (fun z ↦ (eW (totalSpaceMap I F G Φ z)).2) j v :=
    (congrArg (fun S ↦ S v) h.2.mfderiv).symm
  calc _ = (mvfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
          (fun z ↦ (eW (totalSpaceMap I F G Φ z)).2) j v).1 := by
        rw [hL₂, mvfderiv_apply_eq_mfderiv_apply]
    _ = mvfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F)))
          (fun z ↦ (eW (totalSpaceMap I F G Φ z)).2.1) j v :=
        (heW.mvfderiv_fst_apply v).symm
    _ = _ := by
        rw [(trivializationAt_totalSpaceMap_snd_fst_eventuallyEq hΦ).mvfderiv_eq,
          mvfderiv_clm_apply hφ.mdifferentiableAt heV, mvfderiv_apply_eq_mfderiv_apply,
          hφ.mfderiv, mvfderiv_trivializationAt_proj_snd_fst_apply, heVj]
        -- This is `ContinuousLinearMap.comp_apply` for `D ∘ fst`, which does not rewrite here
        -- because the tangent space at `j` is a type synonym of the model space.
        rfl

/-- **The Cartan form is natural under prolongations.** Let `Φ` be a family of fibre maps
`Φ y : V y →L[𝕜] W y`, differentiable as a section of `Hom(V, W)` near the base point `x` of a
first jet `j`, and suppose that its prolongation `J¹Φ` is differentiable at `j`. Then `J¹Φ` pulls
the Cartan form of `J¹W` back to `Φₓ` composed with the Cartan form of `J¹V`:
`θ_W(dJ¹Φ v) = Φₓ (θ_V v)`. -/
theorem cartanForm_mfderiv_totalSpaceMap {Φ : ∀ y, V y →L[𝕜] W y}
    {j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)}
    (hΦ : ∀ᶠ y in 𝓝 j.proj, MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) y)
    (hT : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, G × (E →L[𝕜] G)))
      (totalSpaceMap I F G Φ) j)
    (v : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j) :
    cartanForm I G W (totalSpaceMap I F G Φ j)
        (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, G × (E →L[𝕜] G)))
          (totalSpaceMap I F G Φ) j v) =
      Φ j.proj (cartanForm I F V j v) := by
  set φ := localRep I (F →L[𝕜] G) Φ j.proj (extChartAt I j.proj j.proj)
  set D := fderivWithin 𝕜 (localRep I (F →L[𝕜] G) Φ j.proj) (range I) (extChartAt I j.proj j.proj)
  -- The terms with the derivative `D` of `φ` cancel, leaving `φ` applied to `w - A u`.
  have hcancel : D v.1 j.snd.1 + φ v.2.1 - (φ.comp j.snd.2 + D.flip j.snd.1) v.1 =
      φ (v.2.1 - j.snd.2 v.1) := by
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_sub]
    abel
  -- At the base point `φ` is `Φₓ` read in the trivializations of `V` and `W`.
  rw [cartanForm_apply, cartanForm_apply, fst_mfderiv_totalSpaceMap hT,
    fst_snd_mfderiv_totalSpaceMap hΦ hT, snd_totalSpaceMap, map_snd, hcancel]
  exact (Trivialization.symmL_apply _ (mem_baseSet_trivializationAt G W j.proj) _).trans
    ((symm_localRep_extChartAt_apply Φ _).trans (congrArg (Φ j.proj)
      (Trivialization.symmL_apply _ (mem_baseSet_trivializationAt F V j.proj) _).symm))

/-- **The differential of a prolongation preserves the Cartan distributions.** Under the
hypotheses of `cartanForm_mfderiv_totalSpaceMap`, the differential of `J¹Φ` at `j` maps the Cartan
hyperplane of `J¹V` at `j` into the Cartan hyperplane of `J¹W` at `J¹Φ j`. -/
theorem mfderiv_totalSpaceMap_mem_cartanDistribution {Φ : ∀ y, V y →L[𝕜] W y}
    {j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)}
    (hΦ : ∀ᶠ y in 𝓝 j.proj, MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) y)
    (hT : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, G × (E →L[𝕜] G)))
      (totalSpaceMap I F G Φ) j)
    {v : TangentSpace (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) j} (hv : v ∈ cartanDistribution I F V j) :
    mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, G × (E →L[𝕜] G)))
        (totalSpaceMap I F G Φ) j v ∈
      cartanDistribution I G W (totalSpaceMap I F G Φ j) :=
  mem_cartanDistribution_iff_cartanForm_eq_zero.2 ((cartanForm_mfderiv_totalSpaceMap hΦ hT v).trans
    ((congrArg (Φ j.proj) (mem_cartanDistribution_iff_cartanForm_eq_zero.1 hv)).trans
      (map_zero _)))

/-- **Prolongations of injective bundle maps are contact.** If moreover `Φ` is injective on the
fibre over the base point of `j`, the Cartan hyperplane of `J¹V` at `j` is the preimage of the
Cartan hyperplane of `J¹W` at `J¹Φ j` under the differential of `J¹Φ`. For a bundle isomorphism
`Φ`, for instance a change of trivialization of a line bundle, `J¹Φ` is therefore a
contactomorphism of the Cartan contact structures. -/
theorem cartanDistribution_eq_comap_mfderiv_totalSpaceMap {Φ : ∀ y, V y →L[𝕜] W y}
    {j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)}
    (hΦ : ∀ᶠ y in 𝓝 j.proj, MDifferentiableAt I (I.prod 𝓘(𝕜, F →L[𝕜] G))
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun y ↦ V y →L[𝕜] W y) y (Φ y)) y)
    (hT : MDifferentiableAt (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, G × (E →L[𝕜] G)))
      (totalSpaceMap I F G Φ) j)
    (hinj : Function.Injective (Φ j.proj)) :
    cartanDistribution I F V j = (cartanDistribution I G W (totalSpaceMap I F G Φ j)).comap
      (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, G × (E →L[𝕜] G)))
        (totalSpaceMap I F G Φ) j).toLinearMap := by
  ext v
  rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    mem_cartanDistribution_iff_cartanForm_eq_zero, mem_cartanDistribution_iff_cartanForm_eq_zero,
    cartanForm_mfderiv_totalSpaceMap hΦ hT]
  exact (map_eq_zero_iff _ hinj).symm

end

/-! ### Smoothness -/

variable {I F G}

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

/-- **Smooth bundle isomorphisms induce contactomorphisms of first-jet bundles.** The
diffeomorphism `J¹Φ : J¹V → J¹W` induced by a smooth bundle isomorphism `Φ` carries the Cartan
hyperplane of `J¹V` at every first jet `j` onto the Cartan hyperplane of `J¹W` at `J¹Φ j`. -/
theorem map_mfderiv_cartanDistribution_totalSpaceDiffeomorph (Φ : ∀ y, V y ≃L[𝕜] W y) (hΦ hΦ')
    (j : TotalSpace (F × (E →L[𝕜] F)) (FirstJetBundle I F V)) :
    (cartanDistribution I F V j).map
        (mfderiv (I.prod 𝓘(𝕜, F × (E →L[𝕜] F))) (I.prod 𝓘(𝕜, G × (E →L[𝕜] G)))
          (totalSpaceDiffeomorph I F G Φ hΦ hΦ') j).toLinearMap =
      cartanDistribution I G W (totalSpaceDiffeomorph I F G Φ hΦ hΦ' j) := by
  have hT := ((totalSpaceDiffeomorph I F G Φ hΦ hΦ').contMDiff j).mdifferentiableAt (by simp)
  have hsurj :=
    ((totalSpaceDiffeomorph I F G Φ hΦ hΦ').isInvertible_mfderiv (x := j) (by simp)).surjective
  rw [coe_totalSpaceDiffeomorph] at hT hsurj ⊢
  rw [cartanDistribution_eq_comap_mfderiv_totalSpaceMap
    (Eventually.of_forall fun y ↦ (hΦ y).mdifferentiableAt (by simp)) hT (Φ j.proj).injective]
  exact Submodule.map_comap_eq_of_surjective hsurj _

end Diffeomorph

end FirstJetBundle

end TauCeti
