/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Global
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Glue
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Interior
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull

/-!
# Delzant uniqueness for toric surfaces

Let a torus `G` act smoothly and effectively on two compact connected symplectic manifolds
`(M₁, σ₁)` and `(M₂, σ₂)` without boundary, preserving the forms, with moment maps `μ₁` and `μ₂`,
and with `dim M₁ = dim M₂ = 2 dim G`: two symplectic toric manifolds for the same torus. The
uniqueness half of Delzant's classification says that if `μ₁` and `μ₂` have the same image, then
there is a `G`-equivariant symplectomorphism `Φ : M₁ → M₂` with `μ₂ ∘ Φ = μ₁`. This file proves it
when `G` is one-dimensional, a circle, so that `M₁` and `M₂` are surfaces
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_diffeomorph_of_range_eq_of_finrank_eq_one`).

**Local isomorphisms over full preimages.** On a symplectic toric manifold the fibres of the
moment map are orbits (`TauCeti.SmoothTwoForm.HamiltonianTorusData.preimage_singleton_eq_orbit`),
and the moment map is closed, so a `G`-invariant open set containing a point contains the full
preimage of a neighbourhood of its moment image
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_isOpen_preimage_subset_of_smul_mem`). Applied to
the source and the target of an equivariant partial diffeomorphism intertwining the moment maps,
such as the local models at a vertex
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_partialDiffeomorph_of_convexHull_range_eventuallyEq`)
and over the interior of the polytope (`exists_partialDiffeomorph_of_mem_interior_convexHull_range`
in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`), this shows that its source and
target contain the preimages in `M₁` and in `M₂` of one open set `W` of `𝔤*`
(`exists_isOpen_preimage_subset_source_target`). This step does not depend on the dimension.

**Gluing along the segment.** For a circle, `𝔤*` is a line, read through the coordinate
`c ↦ c ξ₀` for a nonzero `ξ₀ ∈ 𝔤`, and the common image of `μ₁` and `μ₂` is a segment `[α, β]`
whose endpoints are the images of fixed points. Let `T` be the supremum of the `t` for which there
is a local isomorphism `Θ : M₁ → M₂` over the half-line `{c < t}`: a map which near every point
over it is smooth, symplectic, equivariant and intertwines the moment maps. If `T ≤ β`, the local
model at a point over `T` is defined over an interval `(T - r, T + r)`. If `T - r < α`, it is
already a local isomorphism over `{c < T + r / 2}`. Otherwise the overlap of a half-line
`{c < t}` with `t > T - r` and this interval, cut down to stay above `T - r`, is an interval in the
interior `(α, β)` of the segment. There the gluing theorem
(`exists_gluing_of_inter_subset_interior_convexHull_range`) joins the two maps into a local
isomorphism over `{c < T + r / 2}`. Either way `T` is not the supremum, so there is a local
isomorphism over a half-line containing the whole segment, that is a
smooth symplectic equivariant map `Θ : M₁ → M₂` with `μ₂ ∘ Θ = μ₁`. Such a map is a diffeomorphism
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_diffeomorph_coe_eq_of_isSymplecticMap`).

For a torus of higher dimension the boundary of the polytope is connected and the overlaps of the
local models meet it, where the gluing theorem does not apply: comparing two local isomorphisms
over a face needs the smooth invariant functions of the local model at the face.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.HamiltonianTorusData`.

* `exists_isOpen_preimage_subset_of_smul_mem`: on a symplectic toric manifold, a `G`-invariant
  open set contains the preimage of a neighbourhood of the moment image of each of its points.
* `exists_isOpen_preimage_subset_source_target`: an equivariant partial diffeomorphism of symplectic
  toric manifolds intertwining the moment maps is defined over a neighbourhood of the moment image
  of each point of its source.
* `exists_diffeomorph_of_range_eq_of_finrank_eq_one`: **Delzant uniqueness for toric surfaces.**
  Two symplectic toric manifolds for a one-dimensional torus whose moment maps have the same image
  are equivariantly symplectomorphic, by a map intertwining the moment maps.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (uniqueness by gluing local models
  over the faces of the polytope).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 28–29.
-/

public section

noncomputable section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.HamiltonianTorusData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]

/-! ### Invariant open sets contain full preimages -/

section Preimage

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [CompactSpace G] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [FaithfulSMul G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Invariant open sets of a symplectic toric manifold contain full preimages.** Let a compact
commutative Lie group `G` act smoothly and effectively on a compact connected symplectic manifold
`(M, σ)` without boundary, preserving `σ`, with moment map `μ` and `dim M = 2 dim G`. If `S` is a
`G`-invariant open set containing `x`, then `S` contains the full preimage `μ⁻¹(W)` of an open
neighbourhood `W` of `μ(x)`. -/
theorem exists_isOpen_preimage_subset_of_smul_mem (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) {S : Set M} (hS : IsOpen S)
    (hSg : ∀ g : G, ∀ x ∈ S, g • x ∈ S) {x : M} (hx : x ∈ S) :
    ∃ W : Set (StrongDual ℝ E), IsOpen W ∧
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ W ∧
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' W ⊆ S := by
  set p : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  have hpc : Continuous p := h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous
  -- `p` is a closed map, and its fibre through `x` is the orbit of `x`, contained in `S`.
  obtain ⟨W, hWS, hW, hxW⟩ := eventually_nhds_iff.1 <|
    hpc.isClosedMap.eventually_nhds_fiber (p x) fun z (hz : p z = p x) ↦ hS.mem_nhds <| by
      obtain ⟨g, rfl⟩ := (h.apply_eq_apply_iff_exists_smul_eq hσ hdim x z).1
        (LinearMap.toContinuousLinearMap.injective hz).symm
      exact hSg g x hx
  exact ⟨W, hW, hxW, fun z hz ↦ hWS _ hz z rfl⟩

end Preimage

/-! ### Local isomorphisms over full preimages -/

variable [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℝ, E₁) ∞ M₁] [T2Space M₁]
  [CompactSpace M₁] [PreconnectedSpace M₁] [MulAction G M₁] [ContMDiffSMul I 𝓘(ℝ, E₁) ∞ G M₁]
  [FaithfulSMul G M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℝ, E₂) ∞ M₂] [T2Space M₂]
  [CompactSpace M₂] [PreconnectedSpace M₂] [MulAction G M₂] [ContMDiffSMul I 𝓘(ℝ, E₂) ∞ G M₂]
  [FaithfulSMul G M₂]
  {σ₁ : SmoothTwoForm 𝓘(ℝ, E₁) M₁} {μ₁ : M₁ → Module.Dual ℝ (GroupLieAlgebra I G)}
  {σ₂ : SmoothTwoForm 𝓘(ℝ, E₂) M₂} {μ₂ : M₂ → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [T2Space G] [IsTopologicalGroup G] [PreconnectedSpace G] in
/-- **Local models of symplectic toric manifolds are defined over full preimages.** Let a torus `G`
act smoothly and effectively on two compact connected symplectic manifolds `(M₁, σ₁)` and
`(M₂, σ₂)` without boundary, preserving the forms, with moment maps `μ₁` and `μ₂`, and with
`dim M₁ = dim M₂ = 2 dim G`. Let `Ψ` be a partial diffeomorphism from `M₁` to `M₂` which is
`G`-equivariant and intertwines the moment maps on its source. Then for every `x` in the source of
`Ψ` there is an open neighbourhood `W` of `μ₁(x)` whose preimages `μ₁⁻¹(W)` and `μ₂⁻¹(W)` lie in
the source and in the target of `Ψ`. -/
theorem exists_isOpen_preimage_subset_source_target (h₁ : σ₁.HamiltonianTorusData μ₁)
    (hσ₁ : σ₁.IsSymplectic) (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hσ₂ : σ₂.IsSymplectic)
    (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) (Ψ : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) M₁ M₂ ∞)
    (hΨg : ∀ g : G, ∀ x ∈ Ψ.source, g • x ∈ Ψ.source ∧ Ψ (g • x) = g • Ψ x)
    (hμΨ : ∀ x ∈ Ψ.source, μ₂ (Ψ x) = μ₁ x) {x : M₁} (hx : x ∈ Ψ.source) :
    ∃ W : Set (StrongDual ℝ E), IsOpen W ∧
      (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ W ∧
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ E)) ⁻¹' W ⊆ Ψ.source ∧
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ E)) ⁻¹' W ⊆ Ψ.target := by
  obtain ⟨W₁, hW₁, hxW₁, hW₁s⟩ := h₁.exists_isOpen_preimage_subset_of_smul_mem hσ₁ hdim₁
    Ψ.open_source (fun g x hx ↦ (hΨg g x hx).1) hx
  -- The target is invariant, since `Ψ` is equivariant on its source.
  have htg (g : G) (y : M₂) (hy : y ∈ Ψ.target) : g • y ∈ Ψ.target := by
    obtain ⟨hgs, hgΨ⟩ := hΨg g _ (Ψ.map_target hy)
    rw [Ψ.right_inv hy] at hgΨ
    exact hgΨ ▸ Ψ.map_source hgs
  obtain ⟨W₂, hW₂, hxW₂, hW₂t⟩ := h₂.exists_isOpen_preimage_subset_of_smul_mem hσ₂ hdim₂
    Ψ.open_target htg (Ψ.map_source hx)
  rw [hμΨ x hx] at hxW₂
  exact ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hxW₁, hxW₂⟩, fun y hy ↦ hW₁s hy.1, fun y hy ↦ hW₂t hy.2⟩

/-! ### Local models over full preimages at vertices and over the interior -/

omit [T2Space G] [IsTopologicalGroup G] [PreconnectedSpace G] in
/-- An equivariant partial diffeomorphism intertwining the moment maps, with `x₁` in its source,
is defined over a neighbourhood `W` of the image of any point `w₁` over the same moment value. -/
private theorem exists_isOpen_preimage_subset_of_apply_eq (h₁ : σ₁.HamiltonianTorusData μ₁)
    (hσ₁ : σ₁.IsSymplectic) (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hσ₂ : σ₂.IsSymplectic)
    (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) (Ψ : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) M₁ M₂ ∞)
    (hΨg : ∀ g : G, ∀ x ∈ Ψ.source, g • x ∈ Ψ.source ∧ Ψ (g • x) = g • Ψ x)
    (hΨσ : ∀ x ∈ Ψ.source, ∀ v w : TangentSpace 𝓘(ℝ, E₁) x,
      σ₂.eval₂ (Ψ x) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Ψ x v) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) Ψ x w) =
        σ₁.eval₂ x v w)
    (hμΨ : ∀ x ∈ Ψ.source, μ₂ (Ψ x) = μ₁ x) {x₁ w₁ : M₁} (hw₁ : w₁ ∈ Ψ.source)
    (hμw : μ₁ w₁ = μ₁ x₁) :
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) M₁ M₂ ∞,
      (∀ g : G, ∀ x ∈ Ψ.source, g • x ∈ Ψ.source ∧ Ψ (g • x) = g • Ψ x) ∧
      σ₁.IsSymplecticMapOn σ₂ Ψ Ψ.source ∧ (∀ x ∈ Ψ.source, μ₂ (Ψ x) = μ₁ x) ∧
      ∃ W : Set (StrongDual ℝ E), IsOpen W ∧
        (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ E) ∈ W ∧
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' W ⊆ Ψ.source ∧
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ E)) ⁻¹' W ⊆ Ψ.target := by
  obtain ⟨W, hW, hwW, hs, ht⟩ :=
    exists_isOpen_preimage_subset_source_target h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂ Ψ hΨg hμΨ hw₁
  rw [hμw] at hwW
  exact ⟨Ψ, hΨg, isSymplecticMapOn_iff.2 hΨσ, hμΨ, W, hW, hwW, hs, ht⟩

/-- **Local models over full preimages.** Let `M₁` and `M₂` be symplectic toric manifolds for the
same torus whose moment maps have the same image. A point `x₁ ∈ M₁` whose moment image lies in the
interior of the moment polytope, or is the moment image of fixed points of both manifolds, lies over
an equivariant partial diffeomorphism `Ψ` intertwining the moment maps whose source and target
contain the preimages in `M₁` and in `M₂` of an open neighbourhood `W` of `μ₁(x₁)`. -/
private theorem exists_partialDiffeomorph_preimage_subset (h₁ : σ₁.HamiltonianTorusData μ₁)
    (hσ₁ : σ₁.IsSymplectic) (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hσ₂ : σ₂.IsSymplectic)
    (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) (hμ : range μ₁ = range μ₂) {x₁ : M₁}
    (hx₁ : (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ E) ∈ interior (convexHull ℝ
        (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E))) ∨
      ∃ y₁ ∈ MulAction.fixedPoints G M₁, ∃ y₂ ∈ MulAction.fixedPoints G M₂,
        μ₁ y₁ = μ₁ x₁ ∧ μ₂ y₂ = μ₁ x₁) :
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) M₁ M₂ ∞,
      (∀ g : G, ∀ x ∈ Ψ.source, g • x ∈ Ψ.source ∧ Ψ (g • x) = g • Ψ x) ∧
      σ₁.IsSymplecticMapOn σ₂ Ψ Ψ.source ∧ (∀ x ∈ Ψ.source, μ₂ (Ψ x) = μ₁ x) ∧
      ∃ W : Set (StrongDual ℝ E), IsOpen W ∧
        (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ E) ∈ W ∧
        (fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' W ⊆ Ψ.source ∧
        (fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ E)) ⁻¹' W ⊆ Ψ.target := by
  have hrange : (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) =
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ E) := by
    -- Both ranges are images under `LinearMap.toContinuousLinearMap`, which `range_comp` needs
    -- written as composites.
    change range (LinearMap.toContinuousLinearMap ∘ μ₁) =
      range (LinearMap.toContinuousLinearMap ∘ μ₂)
    rw [range_comp, range_comp, hμ]
  rcases hx₁ with hint | ⟨y₁, hy₁, y₂, hy₂, hy₁x, hy₂x⟩
  · -- Over the interior, compare `x₁` with a point `x₂` of `M₂` over the same value.
    obtain ⟨x₂, hx₂⟩ : μ₁ x₁ ∈ range μ₂ := hμ ▸ mem_range_self x₁
    have hx₂' : (LinearMap.toContinuousLinearMap (μ₂ x₂) : StrongDual ℝ E) ∈ interior (convexHull ℝ
        (range fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ E))) := by
      rwa [← hrange, hx₂]
    obtain ⟨Ψ, hxΨ, -, hg, hσ, hμΨ⟩ := exists_partialDiffeomorph_of_mem_interior_convexHull_range
      h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂ hint hx₂' hx₂.symm
    exact exists_isOpen_preimage_subset_of_apply_eq h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂ Ψ hg hσ hμΨ hxΨ rfl
  · -- Over a vertex, compare the fixed points `y₁` and `y₂`, whose polytopes agree.
    obtain ⟨Ψ, hyΨ, -, hg, hσ, hμΨ⟩ :=
      h₁.toIsMomentMap.exists_partialDiffeomorph_of_convexHull_range_eventuallyEq hσ₁
        h₁.mpullback_smul hdim₁ h₂.toIsMomentMap hσ₂ h₂.mpullback_smul hdim₂ hy₁ hy₂
        (hy₁x.trans hy₂x.symm) (by rw [hrange])
    exact exists_isOpen_preimage_subset_of_apply_eq h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂ Ψ hg hσ hμΨ hyΨ hy₁x

/-! ### Gluing along a line -/

omit [T2Space M₂] [CompactSpace M₂] [PreconnectedSpace M₂] [ContMDiffSMul I 𝓘(ℝ, E₂) ∞ G M₂]
  [FaithfulSMul G M₂] [FiniteDimensional ℝ E₂] in
/-- **The gluing step along a line of `𝔤*`.** Read `𝔤*` through a surjective linear coordinate
`f`, and let `α ≤ T - r < t ≤ T ≤ β` with `r > 0`, where every covector with coordinate in
`(α, β)` lies in the interior of the moment polytope of `M₁`. A local isomorphism `Θ : M₁ → M₂`
over `{f < t}` and an equivariant partial diffeomorphism `Ψ` intertwining the moment maps, defined
over `{T - r < f < T + r}` in `M₁` and in `M₂`, glue to a local isomorphism over
`{f < T + r / 2}`. -/
private theorem exists_glue_lt (h₁ : σ₁.HamiltonianTorusData μ₁) (hσ₁ : σ₁.IsSymplectic)
    (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E) {f : StrongDual ℝ E →L[ℝ] ℝ} (hf : Surjective f)
    {α β T r t : ℝ}
    (hint : ∀ c, α < f c → f c < β → c ∈ interior (convexHull ℝ
      (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E))))
    (hr : 0 < r) (hαT : α ≤ T - r) (hTt : T - r < t) (htT : t ≤ T) (hTβ : T ≤ β) {Θ : M₁ → M₂}
    (hΘ : ∀ x, f (LinearMap.toContinuousLinearMap (μ₁ x)) < t →
      ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Θ x ∧ (∀ g : G, Θ (g • x) = g • Θ x) ∧ μ₂ (Θ x) = μ₁ x)
    (hΘσ : σ₁.IsSymplecticMapOn σ₂ Θ {x | f (LinearMap.toContinuousLinearMap (μ₁ x)) < t})
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) M₁ M₂ ∞)
    (hΨg : ∀ g : G, ∀ x ∈ Ψ.source, g • x ∈ Ψ.source ∧ Ψ (g • x) = g • Ψ x)
    (hΨσ : σ₁.IsSymplecticMapOn σ₂ Ψ Ψ.source) (hμΨ : ∀ x ∈ Ψ.source, μ₂ (Ψ x) = μ₁ x)
    (hΨs : ∀ x, f (LinearMap.toContinuousLinearMap (μ₁ x)) ∈ Ioo (T - r) (T + r) → x ∈ Ψ.source)
    (hΨt : ∀ y, f (LinearMap.toContinuousLinearMap (μ₂ y)) ∈ Ioo (T - r) (T + r) →
      y ∈ Ψ.target) :
    ∃ Θ' : M₁ → M₂, (∀ x, f (LinearMap.toContinuousLinearMap (μ₁ x)) < T + r / 2 →
      ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Θ' x ∧ (∀ g : G, Θ' (g • x) = g • Θ' x) ∧
        μ₂ (Θ' x) = μ₁ x) ∧
      σ₁.IsSymplecticMapOn σ₂ Θ' {x | f (LinearMap.toContinuousLinearMap (μ₁ x)) < T + r / 2} := by
  -- The overlap `(lo, t)` of `{f < t}` and `(lo, T + r)` lies over the interior `(α, β)`.
  set lo := (T - r + t) / 2 with hlo
  set m := (lo + t) / 2 with hm
  obtain ⟨c₀, hc₀⟩ := hf m
  have hstar : StarConvex ℝ c₀ (f ⁻¹' Iio t ∩ f ⁻¹' Ioo lo (T + r)) :=
    (((convex_Iio t).linear_preimage f.toLinearMap).inter
      ((convex_Ioo lo (T + r)).linear_preimage f.toLinearMap)).starConvex
      ⟨show f c₀ < t by linarith, show lo < f c₀ by linarith, show f c₀ < T + r by linarith⟩
  -- Glue `Θ` near `{f ≤ m}` to `Ψ` near `{m ≤ f ≤ T + r / 2}`.
  obtain ⟨Θ', O, -, -, -, hABO, -, -, -, -, hΘ', hΘ'σ, hΘ'g, hμΘ', -, -⟩ :=
    h₁.exists_gluing_of_inter_subset_interior_convexHull_range hσ₁ hdim₁
      (isOpen_Iio.preimage f.continuous) (isOpen_Ioo.preimage f.continuous) hstar
      (fun c ⟨(h1 : f c < t), (h2 : lo < f c), _⟩ ↦ hint c (by linarith) (by linarith))
      (fun x hx ↦ (hΘ x hx).1) hΘσ (fun x hx ↦ (hΘ x hx).2.1) (fun x hx ↦ (hΘ x hx).2.2) Ψ
      (fun x ⟨(h1 : lo < f _), (h2 : f _ < T + r)⟩ ↦ hΨs x ⟨by linarith, h2⟩)
      (fun y ⟨(h1 : f _ < t), (h2 : lo < f _), _⟩ ↦ hΨt y ⟨by linarith, by linarith⟩)
      hΨg hΨσ hμΨ (A := f ⁻¹' Iic m) (B := f ⁻¹' Icc m (T + r / 2))
      (isClosed_Iic.preimage f.continuous) (isClosed_Icc.preimage f.continuous)
      (fun c (hc : f c ≤ m) ↦ show f c < t by linarith)
      (fun c ⟨(h1 : m ≤ f c), (h2 : f c ≤ T + r / 2)⟩ ↦
        show lo < f c ∧ f c < T + r from ⟨by linarith, by linarith⟩)
  have hxO (x : M₁) (hx : f (LinearMap.toContinuousLinearMap (μ₁ x)) < T + r / 2) :
      (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ O :=
    hABO (by
      rcases le_or_gt (f (LinearMap.toContinuousLinearMap (μ₁ x))) m with h | h
      exacts [Or.inl h, Or.inr ⟨h.le, hx.le⟩])
  exact ⟨Θ', fun x hx ↦ ⟨hΘ' x (hxO x hx), hΘ'g x (hxO x hx), hμΘ' x (hxO x hx)⟩,
    hΘ'σ.mono fun x hx ↦ hxO x hx⟩

/-! ### Toric surfaces -/

omit [I.Boundaryless] [FaithfulSMul G M₁] [PreconnectedSpace M₂] [FaithfulSMul G M₂] in
/-- **The moment image of a toric surface is a segment.** Read the line `𝔤*` through the injective
coordinate `f c = c ξ₀`. The coordinates of the moment images of `M₁` fill a segment `[α, β]`,
whose open interior consists of interior points of the moment polytope, and whose endpoints are the
images of fixed points of both `M₁` and `M₂`, when the moment maps have the same image. -/
private theorem exists_segment (h₁ : σ₁.HamiltonianTorusData μ₁) (hσ₁ : σ₁.IsSymplectic)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hσ₂ : σ₂.IsSymplectic) (hμ : range μ₁ = range μ₂)
    [Nonempty M₁] [Nonempty M₂] {ξ₀ : E} {f : StrongDual ℝ E →L[ℝ] ℝ} (hf : ∀ c, f c = c ξ₀)
    (hfinj : Injective f)
    (hdual : ∀ ν ν' : Module.Dual ℝ (GroupLieAlgebra I G), ν ξ₀ = ν' ξ₀ → ν = ν') :
    ∃ α β : ℝ, (∀ x, α ≤ f (LinearMap.toContinuousLinearMap (μ₁ x)) ∧
        f (LinearMap.toContinuousLinearMap (μ₁ x)) ≤ β) ∧
      Icc α β ⊆ (range fun x ↦ f (LinearMap.toContinuousLinearMap (μ₁ x))) ∧
      (∀ c, α < f c → f c < β → c ∈ interior (convexHull ℝ
        (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)))) ∧
      ∀ x₁, f (LinearMap.toContinuousLinearMap (μ₁ x₁)) = α ∨
          f (LinearMap.toContinuousLinearMap (μ₁ x₁)) = β →
        ∃ y₁ ∈ MulAction.fixedPoints G M₁, ∃ y₂ ∈ MulAction.fixedPoints G M₂,
          μ₁ y₁ = μ₁ x₁ ∧ μ₂ y₂ = μ₁ x₁ := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  -- The fixed points `y₁, y₂` minimize and `z₁, z₂` maximize the coordinate.
  obtain ⟨y₁, hy₁, hy₁le⟩ :=
    h₁.toIsMomentMap.exists_mem_fixedPoints_forall_le hσ₁.isNondegenerate ξ₀
  obtain ⟨z₁, hz₁, hz₁ge⟩ :=
    h₁.toIsMomentMap.exists_mem_fixedPoints_forall_ge hσ₁.isNondegenerate ξ₀
  obtain ⟨y₂, hy₂, hy₂le⟩ :=
    h₂.toIsMomentMap.exists_mem_fixedPoints_forall_le hσ₂.isNondegenerate ξ₀
  obtain ⟨z₂, hz₂, hz₂ge⟩ :=
    h₂.toIsMomentMap.exists_mem_fixedPoints_forall_ge hσ₂.isNondegenerate ξ₀
  have hmin : μ₂ y₂ = μ₁ y₁ := by
    obtain ⟨x₂, hx₂⟩ : μ₁ y₁ ∈ range μ₂ := hμ ▸ mem_range_self y₁
    obtain ⟨x₁, hx₁⟩ : μ₂ y₂ ∈ range μ₁ := hμ.symm ▸ mem_range_self y₂
    exact hdual _ _ (le_antisymm (hx₂ ▸ hy₂le x₂) (hx₁ ▸ hy₁le x₁))
  have hmax : μ₂ z₂ = μ₁ z₁ := by
    obtain ⟨x₂, hx₂⟩ : μ₁ z₁ ∈ range μ₂ := hμ ▸ mem_range_self z₁
    obtain ⟨x₁, hx₁⟩ : μ₂ z₂ ∈ range μ₁ := hμ.symm ▸ mem_range_self z₂
    exact hdual _ _ (le_antisymm (hx₁ ▸ hz₁ge x₁) (hx₂ ▸ hz₂ge x₂))
  set p₁ : M₁ → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ₁ x)
  -- `f (p₁ x)` is `μ₁ x ξ₀`, the coordinate the fixed points are extremal for.
  refine ⟨f (p₁ y₁), f (p₁ z₁),
    fun x ↦ ⟨by rw [hf, hf]; exact hy₁le x, by rw [hf, hf]; exact hz₁ge x⟩,
    (isPreconnected_range (f.continuous.comp
      h₁.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous)).Icc_subset ⟨y₁, rfl⟩
      ⟨z₁, rfl⟩, fun c hαc hcβ ↦ ?_, fun x₁ hx₁ ↦ ?_⟩
  · -- The open coordinate interval lies in the segment from `μ₁(y₁)` to `μ₁(z₁)`, so in the
    -- polytope, and it is open.
    refine interior_maximal (t := f ⁻¹' Ioo (f (p₁ y₁)) (f (p₁ z₁))) (fun c hc ↦ ?_)
      (isOpen_Ioo.preimage f.continuous) ⟨hαc, hcβ⟩
    rw [mem_preimage, mem_Ioo] at hc
    have hαβ : 0 < f (p₁ z₁) - f (p₁ y₁) := sub_pos.2 (hc.1.trans hc.2)
    refine segment_subset_convexHull (mem_range_self y₁) (mem_range_self z₁)
      ⟨1 - (f c - f (p₁ y₁)) / (f (p₁ z₁) - f (p₁ y₁)), (f c - f (p₁ y₁)) / (f (p₁ z₁) - f (p₁ y₁)),
        ?_, div_nonneg (sub_nonneg.2 hc.1.le) hαβ.le, by ring, hfinj ?_⟩
    · rw [sub_nonneg, div_le_one hαβ]
      linarith [hc.2]
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
  · rcases hx₁ with h | h
    · rw [hf, hf] at h
      have h' : μ₁ y₁ = μ₁ x₁ := hdual _ _ h.symm
      exact ⟨y₁, hy₁, y₂, hy₂, h', hmin.trans h'⟩
    · rw [hf, hf] at h
      have h' : μ₁ z₁ = μ₁ x₁ := hdual _ _ h.symm
      exact ⟨z₁, hz₁, z₂, hz₂, h', hmax.trans h'⟩

/-- **Continuity induction along the segment.** Read the line `𝔤*` through a surjective
coordinate `f` such that every open set contains the covectors with coordinate near that of each
of its points. Suppose the coordinates of the moment images of `M₁` fill a segment `[α, β]` whose
open interior lies over the interior of the moment polytope and whose endpoints are images of fixed
points of both manifolds, and that the moment maps have the same image. Then there is a smooth
equivariant symplectic map `Θ : M₁ → M₂` with `μ₂ ∘ Θ = μ₁`. -/
private theorem exists_isSymplecticMap_of_segment (h₁ : σ₁.HamiltonianTorusData μ₁)
    (hσ₁ : σ₁.IsSymplectic) (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hσ₂ : σ₂.IsSymplectic)
    (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) (hμ : range μ₁ = range μ₂) [Nonempty M₂]
    {f : StrongDual ℝ E →L[ℝ] ℝ} (hfsurj : Surjective f)
    (hball : ∀ c (W : Set (StrongDual ℝ E)), IsOpen W → c ∈ W →
      ∃ r > 0, ∀ c', f c' ∈ Ioo (f c - r) (f c + r) → c' ∈ W) {α β : ℝ}
    (hαβ : ∀ x, α ≤ f (LinearMap.toContinuousLinearMap (μ₁ x)) ∧
      f (LinearMap.toContinuousLinearMap (μ₁ x)) ≤ β)
    (hIcc : Icc α β ⊆ range fun x ↦ f (LinearMap.toContinuousLinearMap (μ₁ x)))
    (hint : ∀ c, α < f c → f c < β → c ∈ interior (convexHull ℝ
      (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E))))
    (hvert : ∀ x₁, f (LinearMap.toContinuousLinearMap (μ₁ x₁)) = α ∨
        f (LinearMap.toContinuousLinearMap (μ₁ x₁)) = β →
      ∃ y₁ ∈ MulAction.fixedPoints G M₁, ∃ y₂ ∈ MulAction.fixedPoints G M₂,
        μ₁ y₁ = μ₁ x₁ ∧ μ₂ y₂ = μ₁ x₁) :
    ∃ Θ : M₁ → M₂, ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Θ ∧ σ₁.IsSymplecticMap σ₂ Θ ∧
      (∀ (g : G) (x : M₁), Θ (g • x) = g • Θ x) ∧ ∀ x, μ₂ (Θ x) = μ₁ x := by
  set p₁ : M₁ → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ₁ x)
  /- Let `T` be the supremum of the `t` with a local isomorphism over `{f < t}`. If `T ≤ β`, the
  local model over a point with coordinate `T`, alone or glued, reaches beyond `T`. -/
  obtain ⟨t, hβt, Θ, hΘ, hΘσ⟩ : ∃ t, β < t ∧ ∃ Θ : M₁ → M₂,
      (∀ x, f (p₁ x) < t → ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Θ x ∧
        (∀ g : G, Θ (g • x) = g • Θ x) ∧ μ₂ (Θ x) = μ₁ x) ∧
      σ₁.IsSymplecticMapOn σ₂ Θ {x | f (p₁ x) < t} := by
    by_contra! hcon
    set S := {t | ∃ Θ : M₁ → M₂, (∀ x, f (p₁ x) < t → ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Θ x ∧
        (∀ g : G, Θ (g • x) = g • Θ x) ∧ μ₂ (Θ x) = μ₁ x) ∧
      σ₁.IsSymplecticMapOn σ₂ Θ {x | f (p₁ x) < t}}
    have hαS : α ∈ S := ⟨fun _ ↦ Classical.arbitrary M₂, fun x hx ↦ absurd hx (hαβ x).1.not_gt,
      isSymplecticMapOn_iff.2 fun x (hx : f (p₁ x) < α) ↦ absurd hx (hαβ x).1.not_gt⟩
    have hSβ (t : ℝ) (ht : t ∈ S) : t ≤ β := by
      obtain ⟨Θ, hΘ, hΘσ⟩ := ht
      exact not_lt.1 fun h ↦ hcon t h Θ hΘ hΘσ
    have hbdd : BddAbove S := ⟨β, hSβ⟩
    set T := sSup S
    have hαT : α ≤ T := le_csSup hbdd hαS
    have hTβ : T ≤ β := csSup_le ⟨α, hαS⟩ hSβ
    obtain ⟨x₁, hx₁ : f (p₁ x₁) = T⟩ := hIcc (show T ∈ Icc α β from ⟨hαT, hTβ⟩)
    obtain ⟨Ψ, hg, hσ, hμΨ, W, hW, hxW, hs, ht⟩ := exists_partialDiffeomorph_preimage_subset h₁ hσ₁
      hdim₁ h₂ hσ₂ hdim₂ hμ (by
        rcases (hαβ x₁).1.eq_or_lt with h | h
        · exact .inr (hvert x₁ (.inl h.symm))
        rcases (hαβ x₁).2.eq_or_lt with h' | h'
        · exact .inr (hvert x₁ (.inr h'))
        exact .inl (hint _ h h'))
    obtain ⟨r, hr, hrW⟩ := hball _ W hW hxW
    rw [hx₁] at hrW
    obtain ⟨t, ⟨Φ, hΦ, hΦσ⟩, hTt⟩ := exists_lt_of_lt_csSup ⟨α, hαS⟩ (sub_lt_self T hr)
    refine (lt_add_of_pos_right T (half_pos hr)).not_ge (le_csSup hbdd ?_)
    rcases lt_or_ge (T - r) α with hTα | hαT'
    · -- The local model alone is a local isomorphism over `{f < T + r / 2}`.
      have hsrc (x : M₁) (hx : f (p₁ x) < T + r / 2) : x ∈ Ψ.source :=
        hs (hrW _ ⟨by linarith [(hαβ x).1], by linarith⟩)
      exact ⟨Ψ, fun x hx ↦ ⟨Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds (hsrc x hx)),
        fun g ↦ (hg g x (hsrc x hx)).2, hμΨ x (hsrc x hx)⟩, hσ.mono fun x hx ↦ hsrc x hx⟩
    · exact exists_glue_lt h₁ hσ₁ hdim₁ hfsurj hint hr hαT' hTt (le_csSup hbdd ⟨Φ, hΦ, hΦσ⟩) hTβ
        hΦ hΦσ Ψ hg hσ hμΨ (fun x hx ↦ hs (hrW _ hx)) fun y hy ↦ ht (hrW _ hy)
  -- The half-line `{f < t}` contains the whole segment.
  have hall (x : M₁) : f (p₁ x) < t := (hαβ x).2.trans_lt hβt
  exact ⟨Θ, fun x ↦ (hΘ x (hall x)).1, isSymplecticMapOn_univ.1 (hΘσ.mono fun x _ ↦ hall x),
    fun g x ↦ (hΘ x (hall x)).2.1 g, fun x ↦ (hΘ x (hall x)).2.2⟩

/-- **Delzant uniqueness for toric surfaces.** Let a one-dimensional torus `G`, a circle, act
smoothly and effectively on two nonempty compact connected symplectic manifolds `(M₁, σ₁)` and
`(M₂, σ₂)` without boundary, preserving the forms, with moment maps `μ₁` and `μ₂`, and with
`dim M₁ = dim M₂ = 2 dim G`. If `μ₁` and `μ₂` have the same image, then there is a `G`-equivariant
symplectomorphism `Φ : M₁ → M₂` with `μ₂ ∘ Φ = μ₁`. -/
theorem exists_diffeomorph_of_range_eq_of_finrank_eq_one [Nonempty M₁]
    (h₁ : σ₁.HamiltonianTorusData μ₁) (hσ₁ : σ₁.IsSymplectic)
    (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E) (h₂ : σ₂.HamiltonianTorusData μ₂)
    (hσ₂ : σ₂.IsSymplectic) (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) (hE : finrank ℝ E = 1)
    (hμ : range μ₁ = range μ₂) :
    ∃ Φ : M₁ ≃ₘ⟮𝓘(ℝ, E₁), 𝓘(ℝ, E₂)⟯ M₂, σ₁.IsSymplectomorphism σ₂ Φ ∧
      (∀ (g : G) (x : M₁), Φ (g • x) = g • Φ x) ∧ ∀ x, μ₂ (Φ x) = μ₁ x := by
  have : Nonempty M₂ := by
    obtain ⟨y, -⟩ : μ₁ (Classical.arbitrary M₁) ∈ range μ₂ := hμ ▸ mem_range_self _
    exact ⟨y⟩
  /- The line `𝔤*` is read through the coordinate `f c = c ξ₀` for a nonzero `ξ₀`. It is
  injective, onto since `f c₁ = 1`, and small coordinate intervals lie in any neighbourhood. -/
  obtain ⟨ξ₀, hξ₀⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := E)).1 (by omega)
  have hspan : ∀ ξ : E, ∃ a : ℝ, a • ξ₀ = ξ := (finrank_eq_one_iff_of_ne_zero' ξ₀ hξ₀).1 hE
  set f : StrongDual ℝ E →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ξ₀
  have hf (c : StrongDual ℝ E) : f c = c ξ₀ := rfl
  have hfinj : Injective f := fun c c' hcc' ↦ ContinuousLinearMap.ext fun ξ ↦ by
    obtain ⟨a, rfl⟩ := hspan ξ
    rw [map_smul, map_smul, ← hf, ← hf, hcc']
  have hdual (ν ν' : Module.Dual ℝ (GroupLieAlgebra I G)) (h : ν ξ₀ = ν' ξ₀) : ν = ν' :=
    LinearMap.ext fun ξ ↦ by
      obtain ⟨a, rfl⟩ : ∃ a : ℝ, a • (ξ₀ : GroupLieAlgebra I G) = ξ := hspan ξ
      have h₁ := ν.map_smul a ξ₀
      have h₂ := ν'.map_smul a ξ₀
      rw [h] at h₁
      exact h₁.trans h₂.symm
  obtain ⟨c₁', -, hc₁'⟩ := exists_dual_vector ℝ ξ₀ (norm_ne_zero_iff.2 hξ₀)
  set c₁ : StrongDual ℝ E := ‖ξ₀‖⁻¹ • c₁'
  have hfc₁ : f c₁ = 1 := by
    simp [c₁, hf, hc₁', hξ₀]
  have hfL (c : StrongDual ℝ E) (s : ℝ) : f (c + (s - f c) • c₁) = s := by
    rw [map_add, map_smul, hfc₁, smul_eq_mul, mul_one, add_sub_cancel]
  have hball (c : StrongDual ℝ E) (W : Set (StrongDual ℝ E)) (hW : IsOpen W) (hcW : c ∈ W) :
      ∃ r > 0, ∀ c', f c' ∈ Ioo (f c - r) (f c + r) → c' ∈ W := by
    have hL : Continuous fun s : ℝ ↦ c + (s - f c) • c₁ := by fun_prop
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 (hW.preimage hL) (f c)
      (by simpa only [mem_preimage, sub_self, zero_smul, add_zero] using hcW)
    refine ⟨r, hr, fun c' hc' ↦ ?_⟩
    rw [← hfinj (hfL c (f c'))]
    exact hrW (by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hc'.1, hc'.2])
  -- The image is a segment, along which the local models glue to a map, a diffeomorphism.
  obtain ⟨α, β, hαβ, hIcc, hint, hvert⟩ := exists_segment h₁ hσ₁ h₂ hσ₂ hμ hf hfinj hdual
  obtain ⟨Θ, hΘ, hΘσ, hΘg, hμΘ⟩ := exists_isSymplecticMap_of_segment h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂ hμ
    (fun s ↦ ⟨s • c₁, by rw [map_smul, hfc₁, smul_eq_mul, mul_one]⟩) hball hαβ hIcc hint hvert
  obtain ⟨Φ, hΦ, hΦσ, -, -⟩ :=
    h₁.exists_diffeomorph_coe_eq_of_isSymplecticMap hσ₁ hdim₁ h₂ hσ₂ hdim₂.le hΘ hΘσ hΘg hμΘ
  exact ⟨Φ, hΦσ, fun g x ↦ by rw [hΦ, hΘg], fun x ↦ by rw [hΦ, hμΘ]⟩

end TauCeti.SmoothTwoForm.HamiltonianTorusData
