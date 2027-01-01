/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.BasicCohomology
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.Connection
public import TauCeti.Geometry.Manifold.GroupAction.Slice.Refinement
public import TauCeti.Topology.CategoryTheory.ActionGroupoid.Slice.Refinement

/-!
# Slice refinements of the principal bundle of a slice presentation

Let a Lie group `G` act on `M` and let `σ : X → M` be a family of slices, a map whose slice map
`(h, x) ↦ h • σ x` is a local diffeomorphism `G × X → M`. The pullback of the action groupoid
`G ⋉ M` along `σ` presents the open subset `G • σ(X) / G` of the orbit space, and the bundle
`X × G` with its map `π_σ(x, t) = t⁻¹ • σ x` to `M` presents the projection from `M` over it.
Another choice of slices gives another presentation. This file compares the bundles, their
connections and the invariant forms of two presentations related by a *refinement*: a map
`φ : Y → X` and labels `b : Y → G` with

`b y • σ (φ y) = τ y`.

Such a `φ` between two families of slices is a local diffeomorphism as soon as `φ` and `b` are
continuous (`TauCeti.isLocalDiffeomorph_of_smul_eq`, in
`TauCeti.Geometry.Manifold.GroupAction.Slice.Refinement`), and conversely moving and reindexing a
family of slices by a local diffeomorphism `φ` and smooth labels `b` gives a family of slices
(`IsLocalDiffeomorph.smul_slice_refine`).

The bundle map of the refinement is

`Y × G → X × G`, `(y, t) ↦ (φ y, (b y)⁻¹ * t)`

(`TauCeti.sliceBundleRefine`). The factor `(b y)⁻¹` is forced by `π_σ (φ y, s) = π_τ (y, t)`. The
bundle map lies over `φ` and over `M`, commutes with the right action of `G` and with the action of
the arrows, and is bijective on fibres, so it identifies `Y × G` with the pullback of `X × G`. Since
the slice connection of a one-form `A` on `M` is its pullback to the bundle, the slice connection of
`σ` pulls back to that of `τ` exactly
(`TauCeti.mpullback_sliceBundleRefine_sliceConnectionForm`). When `A` is a connection form,
`(a • ·)^* A = Ad(a) ∘ A` and `A(ξ_M) = -ξ`, the forms `φ^* σ^* A` and `τ^* A` on the objects
differ by the change of gauge `b`, but for a basic form `α` on `M` one has `φ^* σ^* α = τ^* α`
(`TauCeti.SmoothForm.mpullback_mpullback_eq_of_smul_eq`, in
`TauCeti.Geometry.Manifold.GroupAction.BasicCohomology`). This applies to the components of the
curvature along coadjoint-invariant `ν ∈ 𝔤*`, all of them for a torus
(`TauCeti.SmoothForm.mpullback_mapCoeff_mextDerivₗ_mpullback_of_smul_eq`), and to the form on a
level of a moment map which descends to the reduced symplectic form.

Finally, `φ` pulls invariant forms back to invariant forms, bijectively when `τ` meets every orbit,
and the induced map on cohomology is compatible with the isomorphisms from the basic cohomology
of `M`. Any two families of slices have a common refinement, the fibre product of the slice map
of one with the other (`TauCeti.isLocalDiffeomorph_pullback_snd_of_isLocalDiffeomorph_smul` and
`TauCeti.isLocalDiffeomorph_snd_pullback_fst_of_isLocalDiffeomorph_smul`, in
`TauCeti.Geometry.Manifold.GroupAction.Slice.Refinement`), so these comparisons relate any two
slice presentations.

## Main definitions

* `TauCeti.sliceBundleRefine`: the bundle map `(y, t) ↦ (φ y, (b y)⁻¹ * t)` of a refinement.

## Main results

* `TauCeti.sliceBundleRefine_fst`, `TauCeti.sliceBundleMap_sliceBundleRefine`,
  `TauCeti.sliceBundleRefine_mk_mul`, `TauCeti.sliceBundleRefine_act`: it lies over `φ` and over
  `M`, and is equivariant for `G` and for the arrows.
* `TauCeti.sliceBundleRefine_id_one`, `TauCeti.sliceBundleRefine_comp_sliceBundleRefine`: it is
  functorial in the refinement.
* `TauCeti.existsUnique_sliceBundleRefine_eq`: it is bijective on fibres.
* `TauCeti.isLocalDiffeomorph_sliceBundleRefine`: it is a local diffeomorphism.
* `TauCeti.mpullback_sliceBundleRefine_sliceConnectionForm`: the slice connection of `σ` pulls back
  to that of `τ`.
* `CategoryTheory.InducedCategory.contMDiff_mapTotal_actionCategoryRefine`: the functor of a
  refinement is smooth.
* `CategoryTheory.InducedCategory.bijOn_mpullback_invariantForms_of_smul_eq`,
  `CategoryTheory.InducedCategory.map_basicCohomologyEquivInvariantCohomology_of_smul_eq`: the
  comparison of invariant forms and of their cohomology.

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Sections 5.3 and 5.4.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and stringy topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Chapter 2.
-/

public section

open CategoryTheory Function
open scoped Manifold ContDiff

namespace TauCeti

variable {G M X Y Z : Type*}

/-! ### The bundle map of a refinement -/

section Algebra

variable [Group G]

/-- The **bundle map of a refinement**. For `φ : Y → X` and `b : Y → G`, the map
`(y, t) ↦ (φ y, (b y)⁻¹ * t)` from the bundle `Y × G` of the slices `y ↦ b y • σ (φ y)` to the
bundle `X × G` of the slices `σ`. -/
def sliceBundleRefine (φ : Y → X) (b : Y → G) (q : Y × G) : X × G :=
  (φ q.1, (b q.1)⁻¹ * q.2)

variable {φ : Y → X} {b : Y → G}

theorem sliceBundleRefine_apply (q : Y × G) :
    sliceBundleRefine φ b q = (φ q.1, (b q.1)⁻¹ * q.2) :=
  (rfl)

@[simp]
theorem sliceBundleRefine_mk (y : Y) (t : G) :
    sliceBundleRefine φ b (y, t) = (φ y, (b y)⁻¹ * t) :=
  (rfl)

/-- The bundle map of a refinement lies over `φ`. -/
@[simp]
theorem sliceBundleRefine_fst (q : Y × G) : (sliceBundleRefine φ b q).1 = φ q.1 :=
  (rfl)

/-- The bundle map of a refinement multiplies the group coordinate on the left by `(b y)⁻¹`. -/
@[simp]
theorem sliceBundleRefine_snd (q : Y × G) : (sliceBundleRefine φ b q).2 = (b q.1)⁻¹ * q.2 :=
  (rfl)

/-- The bundle map of a refinement intertwines the right actions `(y, t) · k = (y, t k)`. -/
theorem sliceBundleRefine_mk_mul (y : Y) (t k : G) :
    sliceBundleRefine φ b (y, t * k) =
      ((sliceBundleRefine φ b (y, t)).1, (sliceBundleRefine φ b (y, t)).2 * k) := by
  simp [mul_assoc]

/-- The bundle map of the identity refinement, with all labels `1`, is the identity. -/
@[simp]
theorem sliceBundleRefine_id_one : sliceBundleRefine id (fun _ : X ↦ (1 : G)) = id :=
  funext fun q ↦ by simp [sliceBundleRefine_apply]

/-- **Composite refinements.** The bundle map of `(φ, b)` after that of `(ψ, c)` is the bundle map
of the refinement along `φ ∘ ψ` with labels `c z * b (ψ z)`. -/
theorem sliceBundleRefine_comp_sliceBundleRefine (ψ : Z → Y) (c : Z → G) :
    sliceBundleRefine φ b ∘ sliceBundleRefine ψ c =
      sliceBundleRefine (φ ∘ ψ) fun z ↦ c z * b (ψ z) :=
  funext fun q ↦ by simp [sliceBundleRefine_apply, mul_assoc]

/-- **The bundle of the refined slices is the pullback bundle.** The bundle map of a refinement is a
bijection from the fibre of `Y × G` over `y` to the fibre of `X × G` over `φ y`. -/
theorem existsUnique_sliceBundleRefine_eq {y : Y} {q : X × G} (hq : q.1 = φ y) :
    ∃! t : G, sliceBundleRefine φ b (y, t) = q :=
  ⟨b y * q.2, Prod.ext hq.symm (by simp), fun t ht ↦ by simp [← ht]⟩

variable [MulAction G M] {σ : X → M} {τ : Y → M}

/-- **The bundle map of a refinement lies over `M`.** If `b y • σ (φ y) = τ y`, then
`((b y)⁻¹ * t)⁻¹ • σ (φ y) = t⁻¹ • τ y`. -/
theorem sliceBundleMap_sliceBundleRefine (h : ∀ y, b y • σ (φ y) = τ y) (q : Y × G) :
    sliceBundleMap σ (sliceBundleRefine φ b q) = sliceBundleMap τ q := by
  rw [sliceBundleRefine_apply, sliceBundleMap_mk, sliceBundleMap_apply, ← h, mul_inv_rev, inv_inv,
    mul_smul]

/-- **The bundle map of a refinement is equivariant for the arrows.** It intertwines the action of
an arrow of the presentation by `τ` on `Y × G` with the action of its image under the functor of the
refinement on `X × G`. -/
theorem sliceBundleRefine_act (h : ∀ y, b y • σ (φ y) = τ y)
    (a : Quiver.Total (InducedCategory (ActionCategory G M)
      fun y : Y ↦ ActionCategory.objEquiv G M (τ y))) (q : Y × G) (hq : a.left = q.1) :
    sliceBundleRefine φ b (GroupoidAction.act (p := sliceBundleProj G τ) a q hq) =
      GroupoidAction.act (p := sliceBundleProj G σ)
        ((InducedCategory.actionCategoryRefine h).toPrefunctor.mapTotal a)
        (sliceBundleRefine φ b q)
        ((InducedCategory.actionCategoryRefine_obj h a.left).trans
          (congrArg φ hq |>.trans (sliceBundleRefine_fst q).symm)) := by
  obtain ⟨y, t⟩ := q
  obtain rfl : a.left = y := hq
  rw [GroupoidAction.act_inducedActionCategoryProd, sliceBundleRefine_mk]
  refine Eq.trans (Prod.ext (InducedCategory.actionCategoryRefine_obj h a.right).symm ?_)
    (GroupoidAction.act_inducedActionCategoryProd _ _ _).symm
  -- The image of `a` is labelled `(b a.right)⁻¹ * g * b a.left`, for `g` the label of `a`.
  exact Eq.trans (by simp [mul_assoc]) (congrArg (fun g : G ↦ g * ((b a.left)⁻¹ * t))
    (InducedCategory.actionCategoryRefine_map_hom_hom h a.hom)).symm

end Algebra

/-! ### Smoothness -/

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {F' K' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace K']
  {J' : ModelWithCorners ℝ F' K'} {n : ℕ∞ω}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I n G]
  [TopologicalSpace X] [ChartedSpace K X] [TopologicalSpace Y] [ChartedSpace K' Y]
  {φ : Y → X} {b : Y → G}

/-- The bundle map of a `C^n` refinement is `C^n`. -/
theorem contMDiff_sliceBundleRefine (hφ : ContMDiff J' J n φ) (hb : ContMDiff J' I n b) :
    ContMDiff (J'.prod I) (J.prod I) n (sliceBundleRefine φ b) :=
  (hφ.comp contMDiff_fst).prodMk
    (((contMDiff_inv I n).comp (hb.comp contMDiff_fst)).mul contMDiff_snd)

variable [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M] {σ : X → M} {τ : Y → M}

/-- **The bundle map of a refinement is a local diffeomorphism.** If the slice maps of `σ` and `τ`
are `C^n` local diffeomorphisms, `φ` and `b` are continuous and `b y • σ (φ y) = τ y`, then the
bundle map `(y, t) ↦ (φ y, (b y)⁻¹ * t)` is a `C^n` local diffeomorphism `Y × G → X × G`. -/
theorem isLocalDiffeomorph_sliceBundleRefine
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2)
    (hΨ : IsLocalDiffeomorph (I.prod J') I' n fun p : G × Y ↦ p.1 • τ p.2)
    (hφ : Continuous φ) (hb : Continuous b) (h : ∀ y, b y • σ (φ y) = τ y) :
    IsLocalDiffeomorph (J'.prod I) (J.prod I) n (sliceBundleRefine φ b) := by
  have : ContinuousMul G := ⟨(contMDiff_mul I n).continuous⟩
  have : ContinuousInv G := ⟨(contMDiff_inv I n).continuous⟩
  have hc : Continuous (sliceBundleRefine φ b) :=
    (hφ.comp continuous_fst).prodMk ((hb.comp continuous_fst).inv.mul continuous_snd)
  refine fun q ↦ .of_comp_left ?_ (isLocalDiffeomorph_sliceBundleMap hΦ _) hc.continuousAt
  rw [show sliceBundleMap σ ∘ sliceBundleRefine φ b = sliceBundleMap τ from
    funext (sliceBundleMap_sliceBundleRefine h)]
  exact isLocalDiffeomorph_sliceBundleMap hΨ q


end Smooth

/-! ### The connection -/

section Connection

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {F' K' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace K']
  {J' : ModelWithCorners ℝ F' K'}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X]
  [TopologicalSpace Y] [ChartedSpace K' Y] [IsManifold J' ∞ Y]
  {σ : X → M} {τ : Y → M} {φ : Y → X} {b : Y → G}

/-- **The slice connection of the refined slices is the pullback of the slice connection.** For a
smooth refinement `b y • σ (φ y) = τ y` and any `𝔤`-valued one-form `A` on `M`, the pullback of the
slice connection of `σ` along the bundle map `Y × G → X × G` is the slice connection of `τ`. -/
theorem mpullback_sliceBundleRefine_sliceConnectionForm (hσ : ContMDiff J I' ∞ σ)
    (hτ : ContMDiff J' I' ∞ τ) (hφ : ContMDiff J' J ∞ φ) (hb : ContMDiff J' I ∞ b)
    (h : ∀ y, b y • σ (φ y) = τ y) (A : SmoothForm I' M E 1) :
    SmoothForm.mpullback (sliceBundleRefine φ b) (contMDiff_sliceBundleRefine hφ hb)
        (sliceConnectionForm I G σ hσ A) = sliceConnectionForm I G τ hτ A := by
  rw [sliceConnectionForm_def, sliceConnectionForm_def, SmoothForm.mpullback_mpullback]
  exact SmoothForm.mpullback_congr _ _ (funext (sliceBundleMap_sliceBundleRefine h)) A


end Connection

end TauCeti

/-! ### Invariant forms and cohomology -/

open TauCeti

namespace CategoryTheory.InducedCategory

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {F' K' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace K']
  {J' : ModelWithCorners ℝ F' K'} {n : ℕ∞ω}
  {G M X Y : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [IsTopologicalGroup G]
  [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
  [TopologicalSpace X] [ChartedSpace K X] [TopologicalSpace Y] [ChartedSpace K' Y]
  {σ : X → M} {τ : Y → M} {φ : Y → X} {b : Y → G}

/-- **The functor of a refinement is smooth.** If the slice maps of `σ` and `τ` are `C^n` local
diffeomorphisms, `φ` and `b` are continuous and `b y • σ (φ y) = τ y`, then the functor of the
refinement is `C^n` on total arrows, for the charts pulled back along the source. -/
theorem contMDiff_mapTotal_actionCategoryRefine
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2)
    (hΨ : IsLocalDiffeomorph (I.prod J') I' n fun p : G × Y ↦ p.1 • τ p.2)
    (hφ : Continuous φ) (hb : Continuous b) (h : ∀ y, b y • σ (φ y) = τ y) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΨ.isLocalHomeomorph).chartedSpaceComap (H := K')
    ContMDiff J' J n (actionCategoryRefine h).toPrefunctor.mapTotal := by
  set hsσ := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦ.isLocalHomeomorph
  set hsτ := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΨ.isLocalHomeomorph
  let := hsσ.chartedSpaceComap (H := K)
  let := hsτ.chartedSpaceComap (H := K')
  have hφ' := contMDiff_of_smul_eq hΦ (contMDiff_of_contMDiff_smul_slice hΨ.contMDiff) hφ hb h
  refine hsσ.contMDiff_chartedSpaceComap_iff.2
    ⟨continuous_mapTotal_actionCategoryRefine h
      (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff).continuous hφ hb, ?_⟩
  exact (hφ'.comp hsτ.contMDiff_chartedSpaceComap).congr fun a ↦ actionCategoryRefine_obj h a.left

end Smooth

section InvariantForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {F' K' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace K']
  {J' : ModelWithCorners ℝ F' K'}
  {G M X Y : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [IsTopologicalGroup G]
  [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X]
  [TopologicalSpace Y] [ChartedSpace K' Y] [IsManifold J' ∞ Y]
  {σ : X → M} {τ : Y → M} {φ : Y → X} {b : Y → G}

/-- **A refinement pulls invariant forms back to invariant forms.** If the slice maps of `σ` and `τ`
are smooth local diffeomorphisms, `φ` is smooth, `b` is continuous and `b y • σ (φ y) = τ y`, then
`φ^*` sends the invariant forms of the presentation by `σ` to invariant forms of the presentation
by `τ`. -/
theorem mapsTo_mpullback_invariantForms_of_smul_eq
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hΨ : IsLocalDiffeomorph (I.prod J') I' ∞ fun p : G × Y ↦ p.1 • τ p.2)
    (hφ : ContMDiff J' J ∞ φ) (hb : Continuous b) (h : ∀ y, b y • σ (φ y) = τ y)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΨ.isLocalHomeomorph).chartedSpaceComap (H := K')
    letI : IsManifold J' ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun y : Y ↦ ActionCategory.objEquiv G M (τ y))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΨ.isLocalHomeomorph).isManifold_chartedSpaceComap
    Set.MapsTo (SmoothForm.mpullback (F := V) (k := k) φ hφ)
      (SetLike.coe (TauCeti.Quiver.invariantForms J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) V k))
      (SetLike.coe (TauCeti.Quiver.invariantForms J' J'
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΨ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΨ) V k)) := by
  set hsσ := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦ.isLocalHomeomorph
  set hsτ := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΨ.isLocalHomeomorph
  let := hsσ.chartedSpaceComap (H := K)
  let : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x))) := hsσ.isManifold_chartedSpaceComap
  let := hsτ.chartedSpaceComap (H := K')
  let : IsManifold J' ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
      fun y : Y ↦ ActionCategory.objEquiv G M (τ y))) := hsτ.isManifold_chartedSpaceComap
  intro η hη
  have hobj : (actionCategoryRefine h).toPrefunctor.obj = φ := actionCategoryRefine_obj_eq h
  have := (actionCategoryRefine h).toPrefunctor.mpullback_mem_invariantForms
    (hs := hsτ.contMDiff_chartedSpaceComap)
    (ht := contMDiff_target_of_isLocalDiffeomorph_smul hΨ)
    (hobj.symm ▸ hφ)
    (contMDiff_mapTotal_actionCategoryRefine hΦ hΨ hφ.continuous hb h) hη
  rwa [SmoothForm.mpullback_congr _ hφ hobj] at this

variable [CompleteSpace E] [CompleteSpace E'] [LieGroup I ∞ G] [IsManifold I' ∞ M]
  [ContMDiffSMul I I' ∞ G M]

/-- **A covering refinement identifies the invariant forms.** Let the slice maps of `σ` and `τ` be
smooth local diffeomorphisms, let `φ` be smooth and `b` continuous with `b y • σ (φ y) = τ y`. If
`τ` meets every orbit, then `φ^*` is a bijection from the invariant forms of the presentation by `σ`
onto those of the presentation by `τ`. -/
theorem bijOn_mpullback_invariantForms_of_smul_eq
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hΨ : IsLocalDiffeomorph (I.prod J') I' ∞ fun p : G × Y ↦ p.1 • τ p.2)
    (hφ : ContMDiff J' J ∞ φ) (hb : Continuous b) (h : ∀ y, b y • σ (φ y) = τ y)
    (hcov : ∀ m : M, ∃ g : G, ∃ y : Y, g • τ y = m)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΨ.isLocalHomeomorph).chartedSpaceComap (H := K')
    letI : IsManifold J' ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun y : Y ↦ ActionCategory.objEquiv G M (τ y))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΨ.isLocalHomeomorph).isManifold_chartedSpaceComap
    Set.BijOn (SmoothForm.mpullback (F := V) (k := k) φ hφ)
      (SetLike.coe (TauCeti.Quiver.invariantForms J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) V k))
      (SetLike.coe (TauCeti.Quiver.invariantForms J' J'
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΨ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΨ) V k)) := by
  have hcovσ (m : M) : ∃ g : G, ∃ x : X, g • σ x = m := by
    obtain ⟨g, y, hy⟩ := hcov m
    exact ⟨g * b y, φ y, by rw [mul_smul, h, hy]⟩
  have hBσ := hΦ.bijOn_mpullback_basicForms_invariantForms hcovσ V k
  have hBτ := hΨ.bijOn_mpullback_basicForms_invariantForms hcov V k
  have hτ := contMDiff_of_contMDiff_smul_slice hΨ.contMDiff
  have hb' := contMDiff_label_of_smul_eq hΦ hτ hφ.continuous hb h
  -- On basic forms, restricting to `σ` and then along `φ` is restricting to `τ`.
  have hcomp {α : SmoothForm I' M V k} (hα : α ∈ basicForms I G I' M V k) :=
    SmoothForm.mpullback_mpullback_eq_of_smul_eq (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff)
      hτ hφ hb' h hα
  refine ⟨mapsTo_mpullback_invariantForms_of_smul_eq hΦ hΨ hφ hb h V k,
    fun η hη η' hη' hηη' ↦ ?_, fun η hη ↦ ?_⟩
  · obtain ⟨α, hα, rfl⟩ := hBσ.surjOn hη
    obtain ⟨α', hα', rfl⟩ := hBσ.surjOn hη'
    rw [hcomp hα, hcomp hα'] at hηη'
    rw [hBτ.injOn hα hα' hηη']
  · obtain ⟨α, hα, rfl⟩ := hBτ.surjOn hη
    exact ⟨_, hBσ.mapsTo hα, hcomp hα⟩

/-- **The comparisons with basic cohomology are compatible with refinements.** The map `φ^*` from
the cohomology of the invariant forms of the presentation by `σ` to that of the presentation by `τ`
carries the isomorphism with the basic cohomology of `M` given by `σ` to the one given by `τ`. -/
theorem map_basicCohomologyEquivInvariantCohomology_of_smul_eq
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hΨ : IsLocalDiffeomorph (I.prod J') I' ∞ fun p : G × Y ↦ p.1 • τ p.2)
    (hφ : ContMDiff J' J ∞ φ) (hb : Continuous b) (h : ∀ y, b y • σ (φ y) = τ y)
    (hcovσ : ∀ m : M, ∃ g : G, ∃ x : X, g • σ x = m)
    (hcov : ∀ m : M, ∃ g : G, ∃ y : Y, g • τ y = m) {k : ℕ} (c : basicCohomology I G I' M k) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΨ.isLocalHomeomorph).chartedSpaceComap (H := K')
    letI : IsManifold J' ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun y : Y ↦ ActionCategory.objEquiv G M (τ y))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΨ.isLocalHomeomorph).isManifold_chartedSpaceComap
    DeRhamSubcomplex.map φ hφ (fun k ↦ by
        simpa only [Quiver.invariantSubcomplex_forms] using
          mapsTo_mpullback_invariantForms_of_smul_eq hΦ hΨ hφ hb h ℝ k) k
        (hΦ.basicCohomologyEquivInvariantCohomology hcovσ k c) =
      hΨ.basicCohomologyEquivInvariantCohomology hcov k c := by
  obtain ⟨α, hα, hdα, rfl⟩ := basicCohomology.exists_mk_eq c
  rw [hΦ.basicCohomologyEquivInvariantCohomology_mk, hΨ.basicCohomologyEquivInvariantCohomology_mk,
    DeRhamSubcomplex.map_mk]
  refine congrArg _ (Subtype.ext ?_)
  rw [DeRhamSubcomplex.coe_closedFormsPullback]
  exact SmoothForm.mpullback_mpullback_eq_of_smul_eq _ _ hφ (contMDiff_label_of_smul_eq hΦ
    (contMDiff_of_contMDiff_smul_slice hΨ.contMDiff) hφ.continuous hb h) h hα

end InvariantForm

end CategoryTheory.InducedCategory
