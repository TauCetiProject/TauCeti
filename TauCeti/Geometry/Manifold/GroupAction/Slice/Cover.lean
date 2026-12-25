/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sigma
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Countable families of slices of locally free actions

Let a Lie group `G` act smoothly and locally freely on a manifold `M`: every isotropy algebra
`𝔤_x = {ξ | ξ_M(x) = 0}` is trivial. Fix a model space `F` with `dim F + dim G = dim M`. This file
shows that `M` is swept out by countably many slices modelled on `F`: there are a countable set
`S` of points, open sets `U z ⊆ F` and maps `σ_z : F → M` such that, on the disjoint union
`X = Σ z : S, U z` with `σ ⟨z, u⟩ = σ_z u`, the slice map

`G × X → M`, `(g, x) ↦ g • σ x`,

is a smooth local diffeomorphism and every orbit meets the image of `σ`
(`TauCeti.exists_isLocalDiffeomorph_smul_sigma_of_isotropy_eq_bot`). These are the data of the
étale presentation of the orbit space by slices
(`CategoryTheory.InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul`, for a proper
action).

At a single locally free point `x`, the chart slice along a complement `W` of the orbit tangent
space `𝔤 · x` gives a slice map that is a local diffeomorphism at `(1, 0)`
(`TauCeti.isLocalDiffeomorphAt_smul_extChartAt_symm`). Since `𝔤_x = 0`, `W` has the dimension of
`F`, so the slice can be parametrised by `F`, and by equivariance its slice map is a local
diffeomorphism at `(g, u)` for every `g` and every `u` in a neighbourhood `U` of `0`
(`TauCeti.exists_isOpen_forall_isLocalDiffeomorphAt_smul_of_isotropy_eq_bot`). The images of the
tubes `G × U` are open and cover `M`, so countably many of them do when `M` is second countable.
No properness and no freeness of the action is used.

Conversely, the action is locally free at every point swept out by slices
(`TauCeti.isotropy_eq_bot_of_isLocalDiffeomorph_smul`): the slice map is a local diffeomorphism at
`(1, y)`, which forces `𝔤_{σ y} = 0`, and isotropy algebras along an orbit are conjugate.

## Main results

* `TauCeti.exists_isOpen_forall_isLocalDiffeomorphAt_smul_of_isotropy_eq_bot`: a slice through a
  locally free point, modelled on `F`, whose slice map is a local diffeomorphism on a tube.
* `TauCeti.exists_isLocalDiffeomorph_smul_sigma_of_isotropy_eq_bot`: a countable family of such
  slices sweeping out `M`.
* `TauCeti.isotropy_eq_bot_of_isLocalDiffeomorph_smul`: conversely, an action is locally free at
  the points swept out by slices.

## References

* E. Meinrenken, *Group actions on manifolds*, lecture notes, University of Toronto, 2003,
  Section 1.6 (locally free actions and orbifold charts).
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2.
-/

public section

open Set Filter Function TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [BoundarylessManifold I G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A slice through a locally free point, modelled on `F`.** If the isotropy algebra of `x` is
trivial and `dim F + dim G = dim M`, there are a map `σ : F → M` and an open set `U ⊆ F` such that
`x` lies in the image of the tube `G × U` under the slice map `(g, u) ↦ g • σ u`, which is a smooth
local diffeomorphism at every point of the tube. The slice is the chart slice along a complement
of the orbit tangent space `𝔤 · x`, parametrised by `F`. -/
theorem exists_isOpen_forall_isLocalDiffeomorphAt_smul_of_isotropy_eq_bot {x : M}
    (hx : (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥)
    (hF : Module.finrank ℝ F + Module.finrank ℝ E = Module.finrank ℝ E') :
    ∃ (σ : F → M) (U : Set F), IsOpen U ∧
      x ∈ (fun p : G × F ↦ p.1 • σ p.2) '' (univ ×ˢ U) ∧
      ∀ u ∈ U, ∀ g : G,
        IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, F)) I' ∞ (fun p : G × F ↦ p.1 • σ p.2) (g, u) := by
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ E',
      IsCompl ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) W :=
    Submodule.exists_isCompl _
  -- Since `𝔤_x = 0`, the orbit tangent space has the dimension of `G`, so `W` that of `F`.
  have hdim : Module.finrank ℝ F = Module.finrank ℝ W := by
    have h₁ : Module.finrank ℝ ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) =
        Module.finrank ℝ E :=
      (InfinitesimalAction.fundamental I G I' M).finrank_orbitTangent_of_isotropy_eq_bot x hx
    have h₂ : Module.finrank ℝ ((InfinitesimalAction.fundamental I G I' M).orbitTangent x) +
        Module.finrank ℝ W = Module.finrank ℝ E' :=
      Submodule.finrank_add_eq_of_isCompl hW
    omega
  set L : F ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq hdim
  set σ : F → M := fun u ↦ (extChartAt I' x).symm (extChartAt I' x x + (L u : E'))
  -- Precomposing the chart slice along `W` with `id × L` gives the slice along `F`.
  have hT : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, W)) ∞
      (Prod.map (Diffeomorph.refl I G ∞) L.toDiffeomorph) ((1 : G), (0 : F)) :=
    ((Diffeomorph.refl I G ∞).isLocalDiffeomorph 1).prodMap (L.toDiffeomorph.isLocalDiffeomorph 0)
  have hW1 : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, W)) I' ∞
      (fun p : G × W ↦ p.1 • (extChartAt I' x).symm (extChartAt I' x x + p.2))
      (Prod.map (Diffeomorph.refl I G ∞) L.toDiffeomorph ((1 : G), (0 : F))) := by
    simpa using isLocalDiffeomorphAt_smul_extChartAt_symm (G := G) hx hW
  have h1 : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, F)) I' ∞ (fun p : G × F ↦ p.1 • σ p.2)
      ((1 : G), (0 : F)) :=
    -- The composite is `fun p ↦ p.1 • σ p.2` by definition: the coercions of `Diffeomorph.refl`
    -- and `L.toDiffeomorph` unfold to `id` and `L`, and `σ` is a `set` abbreviation.
    IsLocalDiffeomorphAt.comp (hf := hT) (hg := hW1)
  obtain ⟨U, hUg, hU, h0U⟩ := eventually_nhds_iff.1 h1.eventually_forall_smul_slice
  refine ⟨σ, U, hU, ⟨((1 : G), (0 : F)), ⟨mem_univ _, h0U⟩, ?_⟩, hUg⟩
  simp [σ]

/-- **Countably many slices sweep out a locally free action.** If every isotropy algebra of a
smooth action of `G` on a second countable manifold `M` is trivial, and `dim F + dim G = dim M`,
there are a countable set `S ⊆ M`, open sets `U z ⊆ F` for `z ∈ S` and a map `σ` from the disjoint
union `Σ z : S, U z` to `M` such that the slice map `(g, x) ↦ g • σ x` is a smooth local
diffeomorphism `G × (Σ z : S, U z) → M` and every point of `M` is `g • σ x` for some `g` and `x`. -/
theorem exists_isLocalDiffeomorph_smul_sigma_of_isotropy_eq_bot [SecondCountableTopology M]
    (hfree : ∀ x : M, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥)
    (hF : Module.finrank ℝ F + Module.finrank ℝ E = Module.finrank ℝ E') :
    ∃ (S : Set M) (_ : S.Countable) (U : S → Opens F) (σ : (Σ z : S, U z) → M),
      IsLocalDiffeomorph (I.prod 𝓘(ℝ, F)) I' ∞ (fun p : G × (Σ z : S, U z) ↦ p.1 • σ p.2) ∧
      ∀ y : M, ∃ g : G, ∃ x, g • σ x = y := by
  choose σ U hU hxU hloc using fun x : M ↦
    exists_isOpen_forall_isLocalDiffeomorphAt_smul_of_isotropy_eq_bot (G := G) (hfree x) hF
  -- The tubes have open images, which cover `M`; countably many of them suffice.
  have hopen (x : M) : IsOpen ((fun p : G × F ↦ p.1 • σ x p.2) '' (univ ×ˢ U x)) := by
    have hl : IsLocalHomeomorphOn (fun p : G × F ↦ p.1 • σ x p.2) (univ ×ˢ U x) :=
      IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := I.prod 𝓘(ℝ, F)) (J := I') (n := ∞)
        fun p ↦ hloc x p.val.2 p.property.2 p.val.1
    exact hl.isOpen_image (isOpen_univ.prod (hU x))
  obtain ⟨S, hS, hSU⟩ := isOpen_iUnion_countable _ hopen
  set V : S → Opens F := fun z ↦ ⟨U z, hU z⟩
  refine ⟨S, hS, V, fun q ↦ σ q.1 q.2, ?_, fun y ↦ ?_⟩
  · -- On the copy of `G × U z`, the slice map is the slice map of `z`.
    rintro ⟨g, ⟨z, u⟩⟩
    have hG := (Diffeomorph.refl I G ∞).isLocalDiffeomorph g
    have hs : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (Sigma.mk (β := fun z : S ↦ V z) z) :=
      isLocalDiffeomorph_sigmaMk z
    have hj : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (Prod.map id (Sigma.mk (β := fun z : S ↦ V z) z)) (g, u) :=
      hG.prodMap (hs u)
    have hcomp : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, F)) I' ∞
        ((fun p : G × (Σ z : S, V z) ↦ p.1 • σ p.2.1 p.2.2) ∘
          Prod.map id (Sigma.mk (β := fun z : S ↦ V z) z)) (g, u) :=
      -- Both sides send `(g, u)` to `g • σ z u` by definition: the coercion of `Diffeomorph.refl`
      -- unfolds to `id`, and the `Sigma` and `Subtype` projections reduce on constructors.
      IsLocalDiffeomorphAt.comp (hf := hG.prodMap (isLocalDiffeomorph_subtype_val u))
        (hg := hloc z u u.property g)
    exact hcomp.of_comp_right hj
  · have hy : y ∈ ⋃ x ∈ S, (fun p : G × F ↦ p.1 • σ x p.2) '' (univ ×ˢ U x) := by
      rw [hSU]
      exact mem_iUnion.2 ⟨y, hxU y⟩
    obtain ⟨z, hz, ⟨g, u⟩, ⟨-, hu⟩, rfl⟩ := by simpa only [mem_iUnion] using hy
    exact ⟨g, ⟨⟨z, hz⟩, ⟨u, hu⟩⟩, rfl⟩

omit [I'.Boundaryless] in
/-- **An action is locally free at the points swept out by slices.** If the slice map
`(g, y) ↦ g • σ y` of a map `σ : Y → M` is a smooth local diffeomorphism `G × Y → M`, then the
isotropy algebra of every point whose orbit meets the image of `σ` is trivial. If every orbit meets
the image of `σ`, this is the converse of
`TauCeti.exists_isLocalDiffeomorph_smul_sigma_of_isotropy_eq_bot`. -/
theorem isotropy_eq_bot_of_isLocalDiffeomorph_smul {K : Type*} [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} [J.Boundaryless] {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace K Y] [IsManifold J ∞ Y] {σ : Y → M}
    (hσ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × Y ↦ p.1 • σ p.2)
    {x : M} (hx : ∃ g : G, ∃ y, g • σ y = x) :
    (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ := by
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨g, y, rfl⟩ := hx
  have h1 := ((isLocalDiffeomorphAt_smul_slice_iff (I := I)
    (contMDiff_of_contMDiff_smul_slice hσ.contMDiff).contMDiffOn isOpen_univ (mem_univ y)).1
      (hσ (1, y))).1
  rw [isotropy_fundamental_smul, h1]
  refine (LieSubalgebra.eq_bot_iff _).2 fun _ hξ ↦ ?_
  obtain ⟨η, hη, rfl⟩ := (LieSubalgebra.mem_map _ _ _).1 hξ
  rw [(LieSubalgebra.mem_bot η).1 hη, map_zero]

end TauCeti
