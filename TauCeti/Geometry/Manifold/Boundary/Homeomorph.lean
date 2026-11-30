/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Invariance

/-!
# Invariance of interior and boundary under homeomorphisms

By topological invariance of interior and boundary points under partial homeomorphisms
(`OpenPartialHomeomorph.isInteriorPoint_iff` and `OpenPartialHomeomorph.isBoundaryPoint_iff`)
together with invariance of dimension (`Topology.IsOpenEmbedding.finrank_eq`), any global
homeomorphism `e : M ≃ₜ N` between charted spaces modelled with corners on finite-dimensional
normed spaces forces the model spaces to have the same dimension whenever `M` is nonempty and
the base field is `ℝ` or `ℂ`, preserves the manifold interior and boundary, and restricts to
homeomorphisms between their interiors and between their boundaries.

## Main declarations

* `Homeomorph.finrank_eq_of_chartedSpace`: invariance of model dimension under homeomorphism.
* `Homeomorph.isInteriorPoint_iff` and `Homeomorph.isBoundaryPoint_iff`: pointwise
  preservation of interior and boundary points.
* `Homeomorph.preimage_manifoldInterior`, `Homeomorph.image_manifoldInterior`,
  `Homeomorph.preimage_boundary`, and `Homeomorph.image_boundary`: set-level invariance of the
  interior and boundary.
* `Homeomorph.boundarylessManifold` and `Homeomorph.boundarylessManifold_iff`: being a
  boundaryless manifold is invariant under homeomorphism.
* `Homeomorph.manifoldInteriorHomeomorph` and `Homeomorph.boundaryHomeomorph`: the restricted
  homeomorphisms between the interiors and between the boundaries.
-/

public section

open Module Set Topology

open scoped Manifold

namespace Homeomorph

section Helpers

private theorem isOpen_extChartAt_image_of_subset {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    [TopologicalSpace M] [ChartedSpace H M] {x : M} {W : Set M} (hW : IsOpen W)
    (hWU : W ⊆ (extChartAt I x).source ∩ extChartAt I x ⁻¹' interior (range I)) :
    IsOpen (extChartAt I x '' W) := by
  let c := extChartAt I x
  let O : Set E := I.symm ⁻¹' (chartAt H x).target ∩ interior (range I)
  have hO : IsOpen O := ((chartAt H x).open_target.preimage I.continuous_symm).inter
    isOpen_interior
  have him : c '' W = O ∩ c.symm ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyt : c y ∈ I.symm ⁻¹' (chartAt H x).target ∩ range I := by
        rw [← extChartAt_target I x]
        exact c.map_source (hWU hy).1
      refine ⟨⟨hyt.1, (hWU hy).2⟩, ?_⟩
      simpa [c.left_inv (hWU hy).1] using hy
    · rintro ⟨⟨hzO, hzI⟩, hzW⟩
      have hzt : z ∈ c.target := by
        rw [extChartAt_target I x]
        exact ⟨hzO, interior_subset hzI⟩
      exact ⟨c.symm z, hzW, c.right_inv hzt⟩
  rw [him]
  exact ((continuousOn_extChartAt_symm x).mono fun z hz => by
    rw [extChartAt_target I x]
    exact ⟨hz.1, interior_subset hz.2⟩).isOpen_inter_preimage hO hW

private theorem isOpenEmbedding_extChartAt_restrict {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
    [TopologicalSpace M] [ChartedSpace H M] {x : M} {U : Set M} (hU : IsOpen U)
    (hUU : U ⊆ (extChartAt I x).source ∩ extChartAt I x ⁻¹' interior (range I)) :
    IsOpenEmbedding (fun z : U => extChartAt I x z) := by
  refine .of_continuous_injective_isOpenMap
    (((continuousOn_extChartAt x).mono (hUU.trans inter_subset_left)).comp_continuous
      continuous_subtypeVal fun z => z.property)
    (fun z w hzw => Subtype.ext ((extChartAt I x).injOn (hUU z.property).1 (hUU w.property).1 hzw))
    fun s hs => ?_
  have him : (fun z : U => extChartAt I x z) '' s = extChartAt I x '' (Subtype.val '' s) := by
    ext z; simp
  rw [him]
  refine isOpen_extChartAt_image_of_subset I (hU.isOpenMap_subtypeVal s hs) ?_
  rintro y ⟨z, -, rfl⟩
  exact hUU z.property

private theorem exists_mem_open_inter_extChartAt_interior {𝕜 E H M : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) [TopologicalSpace M] [ChartedSpace H M] {x y : M}
    (hy : y ∈ (extChartAt I x).source) {A : Set M} (hA : IsOpen A) (hyA : y ∈ A) :
    (A ∩ extChartAt I x ⁻¹' interior (range I)).Nonempty := by
  have hnhds : (extChartAt I x).symm ⁻¹' A ∈ 𝓝 (extChartAt I x y) :=
    (continuousAt_extChartAt_symm' hy).preimage_mem_nhds
      (((extChartAt I x).left_inv hy).symm ▸ hA.mem_nhds hyA)
  have hcl : extChartAt I x y ∈ closure (interior (extChartAt I x).target) :=
    extChartAt_target_subset_closure_interior ((extChartAt I x).map_source hy)
  obtain ⟨w, hwA, hwI⟩ := mem_closure_iff_nhds.1 hcl _ hnhds
  exact ⟨(extChartAt I x).symm w, hwA, by
    change (extChartAt I x) ((extChartAt I x).symm w) ∈ interior (range I)
    rw [(extChartAt I x).right_inv (interior_subset hwI)]
    exact interior_mono (extChartAt_target_subset_range x) hwI⟩

end Helpers

/-- **Invariance of dimension for charted spaces.** If a nonempty charted space `M` modelled with
corners on a finite-dimensional normed space `E` over `ℝ` or `ℂ` is homeomorphic to a charted
space `N` modelled on `E'`, then `finrank 𝕜 E = finrank 𝕜 E'`. -/
theorem finrank_eq_of_chartedSpace {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H') {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E'] [Nonempty M] (e : M ≃ₜ N) :
    finrank 𝕜 E = finrank 𝕜 E' := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let _ : NormedSpace ℝ E' := NormedSpace.restrictScalars ℝ 𝕜 E'
  have _ : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E' := .restrictScalars ℝ 𝕜 E'
  have _ : FiniteDimensional ℝ E := .trans ℝ 𝕜 E
  have _ : FiniteDimensional ℝ E' := .trans ℝ 𝕜 E'
  suffices hR : finrank ℝ E = finrank ℝ E' by
    rw [← Module.finrank_mul_finrank ℝ 𝕜 E, ← Module.finrank_mul_finrank ℝ 𝕜 E'] at hR
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hR
  obtain ⟨x⟩ := ‹Nonempty M›
  let c := extChartAt I x
  let d := extChartAt I' (e x)
  have hU₁ : IsOpen (c.source ∩ c ⁻¹' interior (range I)) :=
    isOpen_extChartAt_preimage' x isOpen_interior
  have hU : IsOpen ((c.source ∩ c ⁻¹' interior (range I)) ∩
      e ⁻¹' (d.source ∩ d ⁻¹' interior (range I'))) :=
    hU₁.inter ((isOpen_extChartAt_preimage' (e x) isOpen_interior).preimage e.continuous)
  obtain ⟨x₁, hx₁V, hx₁I⟩ := exists_mem_open_inter_extChartAt_interior I
    (mem_extChartAt_source (I := I) x)
    ((isOpen_extChartAt_source (I := I) x).inter
      ((isOpen_extChartAt_source (I := I') (e x)).preimage e.continuous))
    ⟨mem_extChartAt_source (I := I) x, mem_extChartAt_source (I := I') (e x)⟩
  obtain ⟨y₂, hy₂B, hy₂I⟩ := exists_mem_open_inter_extChartAt_interior I' hx₁V.2
    ((isOpen_extChartAt_source (I := I') (e x)).inter (e.isOpenMap _ hU₁))
    ⟨hx₁V.2, ⟨x₁, ⟨hx₁V.1, hx₁I⟩, rfl⟩⟩
  obtain ⟨x₂, hx₂U₁, rfl⟩ := hy₂B.2
  have : Nonempty ↥((c.source ∩ c ⁻¹' interior (range I)) ∩
      e ⁻¹' (d.source ∩ d ⁻¹' interior (range I'))) := ⟨⟨x₂, hx₂U₁, hy₂B.1, hy₂I⟩⟩
  have hf : IsOpenEmbedding (fun z : ↥((c.source ∩ c ⁻¹' interior (range I)) ∩
      e ⁻¹' (d.source ∩ d ⁻¹' interior (range I'))) => c z) :=
    isOpenEmbedding_extChartAt_restrict I hU inter_subset_left
  have hg₀ : IsOpenEmbedding (fun w : ↥(e '' ((c.source ∩ c ⁻¹' interior (range I)) ∩
      e ⁻¹' (d.source ∩ d ⁻¹' interior (range I'))) ) => d w) :=
    isOpenEmbedding_extChartAt_restrict I' (e.isOpenMap _ hU) fun _ ⟨_, hz, hzw⟩ => hzw ▸ hz.2
  exact hf.finrank_eq (hg₀.comp (e.image _).isOpenEmbedding)

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H E' H' : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H') {M N : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E']

/-- **Topological invariance of interior points under homeomorphisms.** A homeomorphism between
charted spaces modelled with corners on finite-dimensional normed spaces preserves interior
points. -/
theorem isInteriorPoint_iff (e : M ≃ₜ N) (x : M) :
    I.IsInteriorPoint x ↔ I'.IsInteriorPoint (e x) := by
  by_cases h𝕜 : IsRCLikeNormedField 𝕜
  · have : Nonempty M := ⟨x⟩
    exact e.toOpenPartialHomeomorph.isInteriorPoint_iff I I'
      (e.finrank_eq_of_chartedSpace I I') (mem_univ x)
  · simp [ModelWithCorners.IsInteriorPoint, I.range_eq_univ_of_not_isRCLikeNormedField h𝕜,
      I'.range_eq_univ_of_not_isRCLikeNormedField h𝕜]

/-- **Topological invariance of boundary points under homeomorphisms.** A homeomorphism between
charted spaces modelled with corners on finite-dimensional normed spaces preserves boundary
points. -/
theorem isBoundaryPoint_iff (e : M ≃ₜ N) (x : M) :
    I.IsBoundaryPoint x ↔ I'.IsBoundaryPoint (e x) := by
  rw [I.isBoundaryPoint_iff_not_isInteriorPoint, I'.isBoundaryPoint_iff_not_isInteriorPoint,
    e.isInteriorPoint_iff I I' x]

/-- The preimage of the manifold interior under a homeomorphism is the manifold interior of the
domain. -/
theorem preimage_manifoldInterior (e : M ≃ₜ N) :
    e ⁻¹' I'.interior N = I.interior M := by
  ext x
  exact (e.isInteriorPoint_iff I I' x).symm

/-- The image of the manifold interior under a homeomorphism is the manifold interior of the
codomain. -/
theorem image_manifoldInterior (e : M ≃ₜ N) :
    e '' I.interior M = I'.interior N :=
  (e.eq_preimage_iff_image_eq _ _).1 (e.preimage_manifoldInterior I I').symm

/-- The preimage of the manifold boundary under a homeomorphism is the manifold boundary of the
domain. -/
theorem preimage_boundary (e : M ≃ₜ N) :
    e ⁻¹' I'.boundary N = I.boundary M := by
  ext x
  exact (e.isBoundaryPoint_iff I I' x).symm

/-- The image of the manifold boundary under a homeomorphism is the manifold boundary of the
codomain. -/
theorem image_boundary (e : M ≃ₜ N) :
    e '' I.boundary M = I'.boundary N :=
  (e.eq_preimage_iff_image_eq _ _).1 (e.preimage_boundary I I').symm

/-- A homeomorphism maps the manifold boundary of its domain into the manifold boundary of its
codomain. -/
theorem mapsTo_boundary (e : M ≃ₜ N) :
    MapsTo e (I.boundary M) (I'.boundary N) := by
  rw [← e.image_boundary I I']
  exact mapsTo_image e (I.boundary M)

/-- A homeomorphism between charted spaces modelled on finite-dimensional normed spaces has
empty boundary in the domain if and only if it has empty boundary in the codomain. -/
theorem boundary_eq_empty_iff (e : M ≃ₜ N) :
    I.boundary M = ∅ ↔ I'.boundary N = ∅ := by
  rw [← e.image_boundary I I', image_eq_empty]

/-- If the domain of a homeomorphism is boundaryless, so is its codomain. -/
theorem boundarylessManifold (e : M ≃ₜ N)
    [BoundarylessManifold I M] : BoundarylessManifold I' N := by
  rw [← ModelWithCorners.Boundaryless.iff_boundary_eq_empty,
    ← e.boundary_eq_empty_iff I I', ModelWithCorners.Boundaryless.boundary_eq_empty]

/-- Being a boundaryless manifold is invariant under homeomorphism between finite-dimensional
models. -/
theorem boundarylessManifold_iff (e : M ≃ₜ N) :
    BoundarylessManifold I M ↔ BoundarylessManifold I' N :=
  ⟨fun _ => e.boundarylessManifold I I',
    fun _ => e.symm.boundarylessManifold I' I⟩

/-- The restriction of a homeomorphism to the manifold interiors of its domain and codomain. -/
def manifoldInteriorHomeomorph (e : M ≃ₜ N) :
    I.interior M ≃ₜ I'.interior N :=
  e.subtype (e.isInteriorPoint_iff I I')

/-- The underlying map of `Homeomorph.manifoldInteriorHomeomorph` agrees with `e`. -/
@[simp]
theorem coe_manifoldInteriorHomeomorph_apply (e : M ≃ₜ N)
    (x : I.interior M) : (e.manifoldInteriorHomeomorph I I' x : N) = e x :=
  (rfl)

/-- The inverse of `Homeomorph.manifoldInteriorHomeomorph` agrees with `e.symm`. -/
@[simp]
theorem coe_manifoldInteriorHomeomorph_symm_apply (e : M ≃ₜ N)
    (y : I'.interior N) : ((e.manifoldInteriorHomeomorph I I').symm y : M) = e.symm y :=
  (rfl)

/-- The restriction of a homeomorphism to the manifold boundaries of its domain and codomain. -/
def boundaryHomeomorph (e : M ≃ₜ N) :
    I.boundary M ≃ₜ I'.boundary N :=
  e.subtype (e.isBoundaryPoint_iff I I')

/-- The underlying map of `Homeomorph.boundaryHomeomorph` agrees with `e`. -/
@[simp]
theorem coe_boundaryHomeomorph_apply (e : M ≃ₜ N)
    (x : I.boundary M) : (e.boundaryHomeomorph I I' x : N) = e x :=
  (rfl)

/-- The inverse of `Homeomorph.boundaryHomeomorph` agrees with `e.symm`. -/
@[simp]
theorem coe_boundaryHomeomorph_symm_apply (e : M ≃ₜ N)
    (y : I'.boundary N) : ((e.boundaryHomeomorph I I').symm y : M) = e.symm y :=
  (rfl)

end Homeomorph
