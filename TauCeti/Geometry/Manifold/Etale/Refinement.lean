/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Basic
import TauCeti.Topology.SeparatedMap

/-!
# Smooth local lifts along étale refinements

For a functor `Φ : C ⥤ D` between smooth categories with locally diffeomorphic object map into a
smooth category whose source and target are local diffeomorphisms, a *smooth local lift* of `Φ` at
`y₀ : D` (`CategoryTheory.Functor.IsLocalLiftAt`) consists of a smooth object lift `ℓ : D → C` near
`y₀` together with a continuous arrow family `τ : D → Quiver.Total D` tracking `Φ ∘ ℓ` at its
source and `id` at its target.

Composing local inverses of `D`'s target and `Φ.obj` produces canonical smooth local lifts on open
neighbourhoods (`CategoryTheory.Functor.arrowLocalLift`,
`CategoryTheory.Functor.isLocalLiftAt_arrowLocalLift`,
`CategoryTheory.Functor.isLocalLiftAt_canonical`). When `Φ` is full with smooth total-arrow map
and `D` is a topological groupoid, any two smooth local lifts of `Φ` at the same point are joined
locally by a smooth family of arrows in `C`
(`CategoryTheory.Functor.exists_smooth_connecting_arrow`), and local lifts pull back cleanly across
target local inverses (`CategoryTheory.Functor.isLocalLiftAt_comp_target_localInverse`).

## References

* A. Adem, J. Leida and Y. Ruan, *Orbifolds and stringy topology*, Chapter 2.
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Sections 2–3.
-/

public noncomputable section

open CategoryTheory Filter Set Topology
open scoped Manifold ContDiff

section RefinementFile

open TauCeti

variable {E H A K E' H' A' K' C D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace K]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [TopologicalSpace K']
  [Category C] [Category D] [TopologicalSpace C] [TopologicalSpace D]
  [TopologicalSpace (Quiver.Total D)]
  [ChartedSpace H C] [ChartedSpace H' D] [ChartedSpace K' (Quiver.Total D)]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ A K}
  {I' : ModelWithCorners ℝ E' H'} {J' : ModelWithCorners ℝ A' K'}

namespace CategoryTheory.Functor

section LocalLifts

/-- A smooth local lift of `Φ : C ⥤ D` at `y₀ : D`: a smooth object map `ℓ : D → C` near `y₀`
paired with a continuous arrow family `τ : D → Quiver.Total D` whose source tracks `Φ ∘ ℓ` and whose
target tracks the identity near `y₀`. -/
structure IsLocalLiftAt (Φ : C ⥤ D) (y₀ : D) (ℓ : D → C) (τ : D → Quiver.Total D) : Prop where
  /-- The object lift `ℓ` is smooth at `y₀`. -/
  contMDiffAt : ContMDiffAt I' I ∞ ℓ y₀
  /-- The connecting arrow family `τ` is continuous at `y₀`. -/
  continuousAt : ContinuousAt τ y₀
  /-- Near `y₀`, the source of `τ z` equals `Φ.obj (ℓ z)`. -/
  eventually_left : ∀ᶠ z in 𝓝 y₀, (τ z).left = Φ.obj (ℓ z)
  /-- Near `y₀`, the target of `τ z` equals `z`. -/
  eventually_right : ∀ᶠ z in 𝓝 y₀, (τ z).right = z

variable (Φ : C ⥤ D)
  (ht' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.right : Quiver.Total D → D))
  (hΦ : IsLocalDiffeomorph I I' ∞ Φ.obj) (x : C) (a : Quiver.Total D)

/-- Smooth local lift of `Φ` near `a.right` built by following a local inverse of
`Quiver.Total.right` at `a` with `Quiver.Total.left` and a local inverse of `Φ.obj` at `x`. -/
def arrowLocalLift : D → C :=
  (hΦ x).localInverse ∘ Quiver.Total.left ∘ (ht' a).localInverse

/-- Evaluation formula for `arrowLocalLift`. -/
theorem arrowLocalLift_apply (y : D) :
    arrowLocalLift Φ ht' hΦ x a y =
      (hΦ x).localInverse (Quiver.Total.left ((ht' a).localInverse y)) := (rfl)

/-- Open domain on which `arrowLocalLift Φ ht' hΦ x a` is a smooth local lift of `Φ`. -/
def arrowLocalLiftOpen : Set D :=
  (ht' a).localInverse.source ∩
    (Quiver.Total.left ∘ (ht' a).localInverse) ⁻¹' (hΦ x).localInverse.source

/-- Definitional characterization of `arrowLocalLiftOpen`. -/
theorem arrowLocalLiftOpen_def :
    arrowLocalLiftOpen Φ ht' hΦ x a =
      (ht' a).localInverse.source ∩
        (Quiver.Total.left ∘ (ht' a).localInverse) ⁻¹' (hΦ x).localInverse.source := (rfl)

/-- The domain `arrowLocalLiftOpen` is open whenever the source map of `D` is a local
diffeomorphism. -/
theorem isOpen_arrowLocalLiftOpen
    (hs' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.left : Quiver.Total D → D)) :
    IsOpen (arrowLocalLiftOpen Φ ht' hΦ x a) :=
  (hs'.contMDiff.continuous.comp_continuousOn
    (ht' a).contMDiffOn_localInverse.continuousOn).isOpen_inter_preimage
    (ht' a).localInverse_open_source (hΦ x).localInverse_open_source

/-- When `a.left = Φ.obj x`, the target `a.right` belongs to `arrowLocalLiftOpen`. -/
theorem mem_arrowLocalLiftOpen (ha : a.left = Φ.obj x) :
    a.right ∈ arrowLocalLiftOpen Φ ht' hΦ x a := by
  refine ⟨(ht' a).localInverse_mem_source, ?_⟩
  simp only [mem_preimage, Function.comp_apply]
  rw [(ht' a).localInverse_left_inv (ht' a).localInverse_mem_target, ha]
  exact (hΦ x).localInverse_mem_source

/-- At every point of `arrowLocalLiftOpen`, `arrowLocalLift` paired with the target local inverse
is a smooth local lift of `Φ`. -/
theorem isLocalLiftAt_arrowLocalLift
    (hs' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.left : Quiver.Total D → D))
    {y : D} (hy : y ∈ arrowLocalLiftOpen Φ ht' hΦ x a) :
    IsLocalLiftAt (I := I) (I' := I') Φ y (arrowLocalLift Φ ht' hΦ x a) (ht' a).localInverse := by
  have hopen := isOpen_arrowLocalLiftOpen Φ ht' hΦ x a hs'
  have hτ : ContMDiffAt I' J' ∞ (ht' a).localInverse y :=
    (ht' a).contMDiffOn_localInverse.contMDiffAt ((ht' a).localInverse_open_source.mem_nhds hy.1)
  have hℓ : ContMDiffAt I' I ∞ (arrowLocalLift Φ ht' hΦ x a) y :=
    ((hΦ x).contMDiffOn_localInverse.contMDiffAt
      ((hΦ x).localInverse_open_source.mem_nhds hy.2)).comp y (hs'.contMDiff.contMDiffAt.comp y hτ)
  exact ⟨hℓ, hτ.continuousAt,
    eventually_of_mem (hopen.mem_nhds hy) fun _ hz ↦ ((hΦ x).localInverse_right_inv hz.2).symm,
    eventually_of_mem (hopen.mem_nhds hy) fun _ hz ↦ (ht' a).localInverse_right_inv hz.1⟩

/-- Canonical smooth local lift of an essentially surjective functor `Φ` at `y : D`, constructed
using `Φ.objObjPreimageIso y`. -/
theorem isLocalLiftAt_canonical [Φ.EssSurj]
    (hs' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.left : Quiver.Total D → D)) (y : D) :
    IsLocalLiftAt (I := I) (I' := I') Φ y
      (arrowLocalLift Φ ht' hΦ (Φ.objPreimage y)
        ⟨Φ.obj (Φ.objPreimage y), y, (Φ.objObjPreimageIso y).hom⟩)
      (ht' ⟨Φ.obj (Φ.objPreimage y), y, (Φ.objObjPreimageIso y).hom⟩).localInverse :=
  isLocalLiftAt_arrowLocalLift Φ ht' hΦ (Φ.objPreimage y)
    ⟨Φ.obj (Φ.objPreimage y), y, (Φ.objObjPreimageIso y).hom⟩ hs'
    (mem_arrowLocalLiftOpen Φ ht' hΦ (Φ.objPreimage y) _ rfl)

end LocalLifts

section ConnectingArrows

variable [IsGroupoid D] [TauCeti.IsTopologicalGroupoid D]

/-- In a topological groupoid `D` with locally diffeomorphic source and target, precomposing an
`arrowLocalLift` at `a₁` with `Quiver.Total.left ∘ (ht' a).localInverse` yields a smooth local lift
of `Φ` at `a.right` whenever `a₁.right = a.left`. -/
theorem isLocalLiftAt_comp_target_localInverse (Φ : C ⥤ D)
    (hs' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.left : Quiver.Total D → D))
    (ht' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.right : Quiver.Total D → D))
    (hΦ : IsLocalDiffeomorph I I' ∞ Φ.obj) (x₁ : C) (a₁ a : Quiver.Total D)
    (ha₁ : a₁.left = Φ.obj x₁) (ha₁r : a₁.right = a.left) :
    ∃ τ₂ : D → Quiver.Total D, IsLocalLiftAt (I := I) (I' := I') Φ a.right
      (arrowLocalLift Φ ht' hΦ x₁ a₁ ∘ Quiver.Total.left ∘ (ht' a).localInverse) τ₂ := by
  have hmem₁ : a.left ∈ arrowLocalLiftOpen Φ ht' hΦ x₁ a₁ :=
    ha₁r ▸ mem_arrowLocalLiftOpen Φ ht' hΦ x₁ a₁ ha₁
  have hlift₁ := isLocalLiftAt_arrowLocalLift (I := I) (I' := I') Φ ht' hΦ x₁ a₁ hs' hmem₁
  have hta_eq : (Quiver.Total.left ∘ (ht' a).localInverse) a.right = a.left := by
    simp only [Function.comp_apply]
    rw [(ht' a).localInverse_left_inv (ht' a).localInverse_mem_target]
  have hsub : ContMDiffAt I' I' ∞ (Quiver.Total.left ∘ (ht' a).localInverse) a.right :=
    hs'.contMDiff.contMDiffAt.comp a.right (ht' a).contMDiffAt_localInverse
  have hmatch : ∀ᶠ z in 𝓝 a.right,
      ((ht' a₁).localInverse ((ht' a).localInverse z).left).right = ((ht' a).localInverse z).left :=
    hsub.continuousAt.tendsto.eventually (hta_eq.symm ▸ hlift₁.eventually_right)
  have hleft₁ : ∀ᶠ z in 𝓝 a.right,
      ((ht' a₁).localInverse ((ht' a).localInverse z).left).left =
        Φ.obj ((arrowLocalLift Φ ht' hΦ x₁ a₁ ∘ Quiver.Total.left ∘ (ht' a).localInverse) z) :=
    hsub.continuousAt.tendsto.eventually (hta_eq.symm ▸ hlift₁.eventually_left)
  obtain ⟨τ₂, hτ₂_cont, hτ₂_eq⟩ := TauCeti.exists_continuousAt_comp
    IsTopologicalGroupoid.continuous_comp
    ((hta_eq.symm ▸ hlift₁.continuousAt).comp hsub.continuousAt)
    (ht' a).contMDiffAt_localInverse.continuousAt hmatch
  refine ⟨τ₂, (hta_eq.symm ▸ hlift₁.contMDiffAt).comp a.right hsub, hτ₂_cont, ?_, ?_⟩
  · filter_upwards [hτ₂_eq, hmatch, hleft₁] with z hz hm hl
    rw [hz hm, Quiver.Total.comp_left]; exact hl
  · filter_upwards [hτ₂_eq, hmatch, (ht' a).localInverse_eventuallyEq_right] with z hz hm hr
    rw [hz hm, Quiver.Total.comp_right]; exact hr

/-- Given two smooth local lifts `(ℓ₁, τ₁)` and `(ℓ₂, τ₂)` of a full functor `Φ : C ⥤ D` at `y₀`,
there exists a smooth arrow family `σ : D → Quiver.Total C` near `y₀` connecting `ℓ₁` to `ℓ₂`. -/
theorem exists_smooth_connecting_arrow [TopologicalSpace (Quiver.Total C)]
    [ChartedSpace K (Quiver.Total C)] (Φ : C ⥤ D) [Φ.Full]
    (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
    (ht : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C))
    (hs' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.left : Quiver.Total D → D))
    (hΦ : IsLocalDiffeomorph I I' ∞ Φ.obj) (hΦ₁ : ContMDiff J J' ∞ Φ.toPrefunctor.mapTotal)
    {y₀ : D} {ℓ₁ ℓ₂ : D → C} {τ₁ τ₂ : D → Quiver.Total D}
    (h₁ : IsLocalLiftAt (I := I) (I' := I') Φ y₀ ℓ₁ τ₁)
    (h₂ : IsLocalLiftAt (I := I) (I' := I') Φ y₀ ℓ₂ τ₂) :
    ∃ σ : D → Quiver.Total C, ContMDiffAt I' J ∞ σ y₀ ∧
      (Quiver.Total.left ∘ σ =ᶠ[𝓝 y₀] ℓ₁) ∧ (Quiver.Total.right ∘ σ =ᶠ[𝓝 y₀] ℓ₂) := by
  -- Step 1: Compose `τ₁` with `τ₂⁻¹` in `D` to connect `Φ (ℓ₁ z)` to `Φ (ℓ₂ z)` near `y₀`.
  have hmatch : ∀ᶠ z in 𝓝 y₀,
      (τ₁ z).right = (IsTopologicalGroupoid.inverseHomeomorph D (τ₂ z)).left := by
    filter_upwards [h₁.eventually_right, h₂.eventually_right] with z h1 h2
    simpa only [IsTopologicalGroupoid.inverseHomeomorph_apply] using h1.trans h2.symm
  obtain ⟨δ, hδ_cont, hδ_eq⟩ := TauCeti.exists_continuousAt_comp
    IsTopologicalGroupoid.continuous_comp h₁.continuousAt
    ((IsTopologicalGroupoid.inverseHomeomorph D).continuous.continuousAt.comp h₂.continuousAt)
    hmatch
  have hδ_left : ∀ᶠ z in 𝓝 y₀, (δ z).left = Φ.obj (ℓ₁ z) := by
    filter_upwards [hδ_eq, hmatch, h₁.eventually_left] with z hz hm hl
    rw [hz hm, Quiver.Total.comp_left, hl]
  have hδ_right : ∀ᶠ z in 𝓝 y₀, (δ z).right = Φ.obj (ℓ₂ z) := by
    filter_upwards [hδ_eq, hmatch, h₂.eventually_left] with z hz hm hl
    rw [hz hm, Quiver.Total.comp_right, Function.comp_apply,
      IsTopologicalGroupoid.inverseHomeomorph_apply]
    exact hl
  -- Step 2: Lift `δ y₀` by fullness and extend it smoothly via a local section of `C`'s source.
  let b₀ : Quiver.Total C := ⟨ℓ₁ y₀, ℓ₂ y₀,
    Φ.preimage (Quiver.homOfEq (δ y₀).hom hδ_left.self_of_nhds hδ_right.self_of_nhds)⟩
  let σ : D → Quiver.Total C := (hs b₀).localInverse ∘ ℓ₁
  have hσ : ContMDiffAt I' J ∞ σ y₀ := (hs b₀).contMDiffAt_localInverse.comp y₀ h₁.contMDiffAt
  have hσ_left : Quiver.Total.left ∘ σ =ᶠ[𝓝 y₀] ℓ₁ :=
    h₁.contMDiffAt.continuousAt.tendsto.eventually (hs b₀).localInverse_eventuallyEq_right
  have hσ0 : σ y₀ = b₀ := (hs b₀).localInverse_left_inv (hs b₀).localInverse_mem_target
  have hmap0 : Φ.toPrefunctor.mapTotal (σ y₀) = δ y₀ := by
    rw [hσ0, Prefunctor.mapTotal_mk, Functor.toPrefunctor_map, Φ.map_preimage,
      Quiver.Total.mk_homOfEq]
  -- Step 3: Compare `Φ (σ z)` with `δ z` via local injectivity of `D`'s source, then cancel `Φ`.
  have hmap : Φ.toPrefunctor.mapTotal ∘ σ =ᶠ[𝓝 y₀] δ :=
    hs'.isLocalHomeomorph.isLocallyInjective.eventuallyEq_of_comp
      (hΦ₁.contMDiffAt.comp y₀ hσ).continuousAt hδ_cont hmap0 (by
        filter_upwards [hσ_left, hδ_left] with z hz hδz
        simp only [Function.comp_apply, Prefunctor.mapTotal_left, Functor.toPrefunctor_obj]
        rw [← Function.comp_apply (f := Quiver.Total.left) (g := σ), hz, hδz])
  have hΦright : ∀ᶠ z in 𝓝 y₀, Φ.obj (σ z).right = Φ.obj (ℓ₂ z) := by
    filter_upwards [hmap, hδ_right] with z hz hδz
    simpa only [Function.comp_apply, Prefunctor.mapTotal_right, Functor.toPrefunctor_obj] using
      (congrArg Quiver.Total.right hz).trans hδz
  exact ⟨σ, hσ, hσ_left, hΦ.isLocalHomeomorph.isLocallyInjective.eventuallyEq_of_comp
    (ht.contMDiffAt.comp y₀ hσ).continuousAt h₂.contMDiffAt.continuousAt
    (congrArg Quiver.Total.right hσ0) hΦright⟩

end ConnectingArrows

end CategoryTheory.Functor

end RefinementFile
