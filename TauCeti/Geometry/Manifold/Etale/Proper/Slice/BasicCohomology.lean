/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.InvariantForm
public import TauCeti.Geometry.Manifold.GroupAction.BasicCohomology

/-!
# Basic cohomology is the de Rham cohomology of the slice presentation

Let a Lie group `G` act smoothly on a manifold `M`, and let `σ : X → M` be a family of slices whose
slice map `(h, x) ↦ h • σ x` is a local diffeomorphism `G × X → M` and which meets every orbit. The
pullback of the action groupoid `G ⋉ M` along `σ` is an étale groupoid with the points of `X` as
objects and the elements `g` with `g • σ x = σ y` as arrows from `x` to `y`. For a proper and
locally free action it presents the orbifold `M ⧸ G`, and the de Rham complex of this orbifold is
the complex of invariant forms on `X`, those with equal pullbacks along the source and the target
(`TauCeti.Quiver.invariantSubcomplex`).

Restriction to the slices is a bijection from the basic forms on `M` onto the invariant forms on `X`
(`IsLocalDiffeomorph.bijOn_mpullback_basicForms_invariantForms`), because `M` and `X` are the two
bases of the principal bundle `X × G` of the presentation. So it induces an isomorphism from the
basic cohomology of `M` onto the cohomology of the complex of invariant forms
(`IsLocalDiffeomorph.basicCohomologyEquivInvariantCohomology`). In particular the latter does not
depend on the choice of the slices.

## Main declarations

* `IsLocalDiffeomorph.bijOn_mpullback_basicForms_invariantForms`: restriction to the slices is a
  bijection from basic forms onto invariant forms.
* `IsLocalDiffeomorph.basicCohomologyEquivInvariantCohomology`: the induced isomorphism on
  cohomology.
* `IsLocalDiffeomorph.mpullback_mem_closedForms_invariantSubcomplex`: closed basic forms restrict
  to closed invariant forms.
* `IsLocalDiffeomorph.basicCohomologyEquivInvariantCohomology_map_symm_mk`: the isomorphism is
  natural for equivariant maps `e`, for the slices `σ` and `e ∘ σ`.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and stringy topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Chapter 2 (the de Rham cohomology of a
  presenting groupoid and its Morita invariance).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.InducedCategory Set TauCeti
open scoped ContDiff Manifold

namespace IsLocalDiffeomorph

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {G M X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [ContinuousInv G] [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] {σ : X → M}

/-- **Restriction to the slices identifies basic forms with invariant forms.** Let the slice map
`(h, x) ↦ h • σ x` be a smooth local diffeomorphism `G × X → M` whose image meets every orbit. Then
pullback along `σ` is a bijection from the basic forms on `M` onto the invariant forms of the slice
presentation, the pullback of `G ⋉ M` along `σ`. -/
theorem bijOn_mpullback_basicForms_invariantForms
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hcov : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    BijOn (SmoothForm.mpullback (F := V) (k := k) σ
        (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff))
      (basicForms I G I' M V k)
      (SetLike.coe (TauCeti.Quiver.invariantForms J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) V k)) := by
  refine ⟨fun α hα ↦ ?_, fun α hα β hβ h ↦ ?_, fun φ hφ ↦ ?_⟩
  · have hα := mem_basicForms.1 hα
    exact mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul hΦ hα.1 hα.2
  · have hα := mem_basicForms.1 hα
    have hβ := mem_basicForms.1 hβ
    exact hΦ.smoothForm_eq_of_mpullback_eq_of_isLocalDiffeomorph_smul hcov hα.1 hα.2 hβ.1 hβ.2 h
  · obtain ⟨α, hα, hαφ⟩ :=
      hΦ.exists_mpullback_eq_of_mem_invariantForms_of_isLocalDiffeomorph_smul hcov hφ
    exact ⟨α, mem_basicForms.2 hα, hαφ⟩

/-- **Basic cohomology is the de Rham cohomology of the slice presentation.** Let the slice map
`(h, x) ↦ h • σ x` be a smooth local diffeomorphism `G × X → M` whose image meets every orbit. Then
restriction to the slices is an isomorphism from the basic cohomology of `M` onto the cohomology of
the complex of invariant forms of the slice presentation, the pullback of `G ⋉ M` along `σ`. -/
def basicCohomologyEquivInvariantCohomology
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hcov : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) (k : ℕ) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    basicCohomology I G I' M k ≃ₗ[ℝ]
      (TauCeti.Quiver.invariantSubcomplex J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ)).cohomology k :=
  letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
    (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
  DeRhamSubcomplex.equivOfBijOn σ (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff)
    (fun k ↦ by
      simpa only [basicSubcomplex_forms, Quiver.invariantSubcomplex_forms] using
        hΦ.bijOn_mpullback_basicForms_invariantForms hcov ℝ k) k

/-- **Closed basic forms restrict to closed invariant forms.** If `α` is a closed basic form on `M`,
its restriction `σ^* α` to the slices is a closed form of the complex of invariant forms of the
slice presentation, whether or not the slices meet every orbit. -/
theorem mpullback_mem_closedForms_invariantSubcomplex
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2) {k : ℕ}
    {α : SmoothForm I' M ℝ k} (hα : α ∈ basicForms I G I' M ℝ k) (hdα : mextDerivₗ I' k α = 0) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    SmoothForm.mpullback σ (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff) α ∈
      (TauCeti.Quiver.invariantSubcomplex J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ)).closedForms k := by
  have hα := mem_basicForms.1 hα
  refine DeRhamSubcomplex.mem_closedForms.2 ⟨?_, ?_⟩
  · simpa only [Quiver.invariantSubcomplex_forms] using
      mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul hΦ hα.1 hα.2
  · rw [SmoothForm.mextDerivₗ_mpullback, hdα, map_zero]

/-- A form `φ` on the slices with `σ^* α = φ` for a closed basic form `α` on `M` is a closed form of
the complex of invariant forms of the slice presentation. -/
theorem mem_closedForms_invariantSubcomplex_of_mpullback_eq
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2) {k : ℕ}
    {α : SmoothForm I' M ℝ k} (hα : α ∈ basicForms I G I' M ℝ k) (hdα : mextDerivₗ I' k α = 0)
    {φ : SmoothForm J X ℝ k}
    (hαφ : SmoothForm.mpullback σ (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff) α = φ) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    φ ∈ (TauCeti.Quiver.invariantSubcomplex J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ)).closedForms k := by
  subst hαφ
  exact hΦ.mpullback_mem_closedForms_invariantSubcomplex hα hdα

/-- The isomorphism from basic cohomology to the cohomology of the slice presentation sends the
class of a closed basic form `α` to the class of its restriction `σ^* α` to the slices. -/
@[simp]
theorem basicCohomologyEquivInvariantCohomology_mk
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hcov : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) {k : ℕ} (α : SmoothForm I' M ℝ k)
    (hα : α ∈ basicForms I G I' M ℝ k) (hdα : mextDerivₗ I' k α = 0) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    hΦ.basicCohomologyEquivInvariantCohomology hcov k (basicCohomology.mk I G α hα hdα) =
      DeRhamSubcomplex.cohomology.mk (TauCeti.Quiver.invariantSubcomplex J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ)) k
        ⟨SmoothForm.mpullback σ (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff) α,
          hΦ.mpullback_mem_closedForms_invariantSubcomplex hα hdα⟩ := by
  rw [basicCohomology.mk_def]
  exact (DeRhamSubcomplex.equivOfBijOn_apply _ _ _ _ _).trans <|
    (DeRhamSubcomplex.map_mk _ _ _ _ _).trans <|
      congrArg _ (Subtype.ext (DeRhamSubcomplex.coe_closedFormsPullback _ _ _ _ _))

/-- The isomorphism from basic cohomology to the cohomology of the slice presentation sends the
class of a closed basic form `α` to the class of `φ` whenever `σ^* α = φ`. -/
theorem basicCohomologyEquivInvariantCohomology_mk_of_mpullback_eq
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hcov : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) {k : ℕ} {α : SmoothForm I' M ℝ k}
    (hα : α ∈ basicForms I G I' M ℝ k) (hdα : mextDerivₗ I' k α = 0) {φ : SmoothForm J X ℝ k}
    (hαφ : SmoothForm.mpullback σ (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff) α = φ) :
    hΦ.basicCohomologyEquivInvariantCohomology hcov k (basicCohomology.mk I G α hα hdα) =
      DeRhamSubcomplex.cohomology.mk _ k
        ⟨φ, hΦ.mem_closedForms_invariantSubcomplex_of_mpullback_eq hα hdα hαφ⟩ := by
  subst hαφ
  exact hΦ.basicCohomologyEquivInvariantCohomology_mk hcov α hα hdα

/-! ### Naturality -/

variable {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [CompleteSpace E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {G₂ N : Type*} [Group G₂] [TopologicalSpace G₂] [ChartedSpace H₂ G₂] [LieGroup I₂ ∞ G₂]
  [ContinuousInv G₂] [TopologicalSpace N] [ChartedSpace H'' N] [IsManifold I'' ∞ N]
  [MulAction G₂ N] [ContMDiffSMul I₂ I'' ∞ G₂ N]

/-- **Restriction to the slices is natural for equivariant maps.** Let `e : M → N` be smooth and
equivariant along a smooth map `ρ : G → G₂`, `e (g • y) = ρ g • e y`, and let `σ : X → M` and
`τ = e ∘ σ : X → N` be covering families of slices. If a form `φ` on `X` is closed and invariant for
both slice presentations, the map induced by `e` on basic cohomology sends the class on `N` that
restricts to `[φ]` along `τ` to the class on `M` that restricts to `[φ]` along `σ`. -/
theorem basicCohomologyEquivInvariantCohomology_map_symm_mk {ρ : G → G₂} (hρ : ContMDiff I I₂ ∞ ρ)
    {e : M → N} (he : ContMDiff I' I'' ∞ e) (heρ : ∀ (g : G) y, e (g • y) = ρ g • e y)
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hcov : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) {τ : X → N} (hτ : ∀ x, τ x = e (σ x))
    (hΨ : IsLocalDiffeomorph (I₂.prod J) I'' ∞ fun p : G₂ × X ↦ p.1 • τ p.2)
    (hcovτ : ∀ y : N, ∃ g : G₂, ∃ x : X, g • τ x = y) {k : ℕ} {φ : SmoothForm J X ℝ k} :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΨ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G₂ N)
        fun x : X ↦ ActionCategory.objEquiv G₂ N (τ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΨ.isLocalHomeomorph).isManifold_chartedSpaceComap
    ∀ (hφN : φ ∈ (TauCeti.Quiver.invariantSubcomplex J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΨ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΨ)).closedForms k)
      (hφM : φ ∈ (TauCeti.Quiver.invariantSubcomplex J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ)).closedForms k),
      hΦ.basicCohomologyEquivInvariantCohomology hcov k (basicCohomology.map hρ e he heρ k
          ((hΨ.basicCohomologyEquivInvariantCohomology hcovτ k).symm
            (DeRhamSubcomplex.cohomology.mk _ k ⟨φ, hφN⟩))) =
        DeRhamSubcomplex.cohomology.mk _ k ⟨φ, hφM⟩ := by
  intro hφN hφM
  -- `φ` is the restriction `τ^* β` of a closed basic form `β` on `N`.
  obtain ⟨β, hβ, hβφ⟩ := DeRhamSubcomplex.exists_mem_closedForms_mpullback_eq
    (T := basicSubcomplex I₂ G₂ I'' N) τ (contMDiff_of_contMDiff_smul_slice hΨ.contMDiff)
    (by
      simpa only [basicSubcomplex_forms, Quiver.invariantSubcomplex_forms] using
        (hΨ.bijOn_mpullback_basicForms_invariantForms hcovτ ℝ k).surjOn)
    (by
      simpa only [basicSubcomplex_forms] using
        (hΨ.bijOn_mpullback_basicForms_invariantForms hcovτ ℝ (k + 1)).injOn) hφN
  obtain ⟨hβ, hdβ⟩ := DeRhamSubcomplex.mem_closedForms.1 hβ
  rw [basicSubcomplex_forms] at hβ
  rw [← hΨ.basicCohomologyEquivInvariantCohomology_mk_of_mpullback_eq hcovτ hβ hdβ hβφ,
    LinearEquiv.symm_apply_apply, basicCohomology.map_mk]
  -- `σ^* e^* β = τ^* β = φ`.
  exact hΦ.basicCohomologyEquivInvariantCohomology_mk_of_mpullback_eq hcov _ _
    ((SmoothForm.mpullback_mpullback _ _ _ _ β).trans
      ((SmoothForm.mpullback_congr _ _ (funext fun x ↦ (hτ x).symm) β).trans hβφ))

end IsLocalDiffeomorph
