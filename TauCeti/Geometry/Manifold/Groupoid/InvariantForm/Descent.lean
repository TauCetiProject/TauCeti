/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.InvariantForm
public import TauCeti.Geometry.Manifold.Etale.Basic
import TauCeti.Geometry.Manifold.Etale.Refinement

/-!
# Descent of invariant forms along full, essentially surjective functors

Pullback along any full, essentially surjective smooth functor `Φ : C ⥤ D` with locally
diffeomorphic object map and smooth total-arrow map into a topological smooth groupoid `D` with
locally diffeomorphic source and smooth target (from a smooth presentation `C` with locally
diffeomorphic source and smooth target) is a degreewise linear equivalence on invariant
differential forms (`CategoryTheory.Functor.invariantFormsEquiv`). This equivalence commutes with
exterior differentiation (`CategoryTheory.Functor.invariantFormsEquiv_symm_mextDerivₗ`) and wedge
products (`CategoryTheory.Functor.invariantFormsEquiv_symm_wedgeWith`), is functorial in identity
and composition, and depends only on the smooth natural-transformation class of `Φ`
(`CategoryTheory.NatTrans.invariantFormsEquiv_eq`).

These hypotheses do not require `Φ` to reflect isomorphisms or preserve isotropy—in particular,
they admit functors that collapse ineffective isotropy, so equivalence of invariant forms holds
more broadly than equivalence of presentations. As an important special case, étale refinements
(equivalences of presentations linking étale Lie groupoids representing the same orbifold) induce
these degreewise differential graded algebra equivalences, supplying the descent foundation for
orbifold de Rham cohomology and coarse-support descent.

Injectivity alone requires even less: pullback of invariant forms is already injective for any
smooth prefunctor (`Prefunctor.invariantFormsPullback_injective` in
`TauCeti.Geometry.Manifold.Category.InvariantForm`) such that every object of `D` receives an arrow
from some `Φ.obj x` with `Φ.obj` at `x` and the codomain target map at that arrow having surjective
differentials, and in particular for any essentially surjective smooth functor
(`CategoryTheory.Functor.invariantFormsPullback_injective`) whose object map and codomain target map
have pointwise surjective differentials, requiring neither fullness of `Φ` nor invertibility of
arrows.

## References

* A. Adem, J. Leida and Y. Ruan, *Orbifolds and stringy topology*, Chapter 2.
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Sections 2–3.
-/

public noncomputable section

open Bundle CategoryTheory Filter Set Topology
open scoped Manifold ContDiff

section DescentFile

open TauCeti
open TauCeti.Quiver (invariantForms mem_invariantForms_iff wedgeWith_mem_invariantForms)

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

section Descent

variable [IsGroupoid D] [TopologicalSpace (Quiver.Total C)] [TauCeti.IsTopologicalGroupoid D]
  [ChartedSpace K (Quiver.Total C)]

namespace CategoryTheory.Functor

variable [IsManifold I ∞ C] [IsManifold J ∞ (Quiver.Total C)]

section PrivateDescent

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
  {Φ : C ⥤ D} (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
  {ht : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C)}
  {hs' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.left : Quiver.Total D → D)}
  {ht' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.right : Quiver.Total D → D)}
  {hΦ : IsLocalDiffeomorph I I' ∞ Φ.obj} {hΦ₁ : ContMDiff J J' ∞ Φ.toPrefunctor.mapTotal}

include hs' hΦ hΦ₁ in
private theorem mpullback_apply_eq_of_isLocalLiftAt [Φ.Full]
    {α : SmoothForm I C V k} (hα : α ∈ invariantForms I J hs.contMDiff ht V k)
    {y₀ : D} {ℓ₁ ℓ₂ : D → C} {τ₁ τ₂ : D → Quiver.Total D}
    (h₁ : IsLocalLiftAt (I := I) (I' := I') Φ y₀ ℓ₁ τ₁)
    (h₂ : IsLocalLiftAt (I := I) (I' := I') Φ y₀ ℓ₂ τ₂) :
    mpullback (F := V) (k := k) I' I ℓ₁ α.val y₀ =
      mpullback (F := V) (k := k) I' I ℓ₂ α.val y₀ := by
  obtain ⟨σ, hσ, hleft, hright⟩ := exists_smooth_connecting_arrow Φ hs ht hs' hΦ hΦ₁ h₁ h₂
  have hσd : MDifferentiableAt I' J σ y₀ := hσ.mdifferentiableAt (by simp)
  have hinv := congrArg (fun η : SmoothForm J (Quiver.Total C) V k ↦
    mpullback (F := V) (k := k) I' J σ η.val y₀) (mem_invariantForms_iff.mp hα)
  simp only [SmoothForm.coe_mpullback] at hinv
  rw [← hleft.mpullback_eq, mpullback_comp_at hσd (hs.mdifferentiable (by simp) (σ y₀)), hinv,
    ← mpullback_comp_at hσd (ht.contMDiffAt.mdifferentiableAt (by simp)), hright.mpullback_eq]

private def descendedRoughForm (Φ : C ⥤ D) [Φ.EssSurj]
    (ht' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.right : Quiver.Total D → D))
    (hΦ : IsLocalDiffeomorph I I' ∞ Φ.obj) (α : RoughForm I C V k) : RoughForm I' D V k :=
  fun y ↦ mpullback (F := V) (k := k) I' I
    (arrowLocalLift Φ ht' hΦ (Φ.objPreimage y)
      ⟨Φ.obj (Φ.objPreimage y), y, (Φ.objObjPreimageIso y).hom⟩) α y

include hs' hΦ₁

private theorem eventually_descendedRoughForm_eq [Φ.Full] [Φ.EssSurj]
    {α : SmoothForm I C V k} (hα : α ∈ invariantForms I J hs.contMDiff ht V k)
    (x : C) (a : Quiver.Total D) (ha : a.left = Φ.obj x) :
    ∀ᶠ z in 𝓝 a.right, descendedRoughForm Φ ht' hΦ α.val z =
      mpullback (F := V) (k := k) I' I (arrowLocalLift Φ ht' hΦ x a) α.val z :=
  eventually_of_mem ((isOpen_arrowLocalLiftOpen Φ ht' hΦ x a hs').mem_nhds
    (mem_arrowLocalLiftOpen Φ ht' hΦ x a ha)) fun y hy ↦
    mpullback_apply_eq_of_isLocalLiftAt (hs' := hs') (hΦ := hΦ) (hΦ₁ := hΦ₁) hs hα
      (isLocalLiftAt_canonical (hs' := hs') Φ ht' hΦ y)
      (isLocalLiftAt_arrowLocalLift Φ ht' hΦ x a hs' hy)

private theorem isSmoothForm_descendedRoughForm [IsManifold I' ∞ D] [Φ.Full] [Φ.EssSurj]
    {α : SmoothForm I C V k} (hα : α ∈ invariantForms I J hs.contMDiff ht V k) :
    IsSmoothForm I' ∞ (descendedRoughForm Φ ht' hΦ α.val) := by
  rw [isSmoothForm_def]; intro y
  let x := Φ.objPreimage y
  let a : Quiver.Total D := ⟨Φ.obj x, y, (Φ.objObjPreimageIso y).hom⟩
  have hℓ := (isLocalLiftAt_canonical (hs' := hs') Φ ht' hΦ y).contMDiffAt
  exact ((α.contMDiff (arrowLocalLift Φ ht' hΦ x a y)).mpullback_form hℓ
    (by simp)).congr_of_eventuallyEq
    ((eventually_descendedRoughForm_eq (hs' := hs') (ht' := ht') (hΦ := hΦ) (hΦ₁ := hΦ₁)
      hs hα x a rfl).mono fun z hz ↦ by dsimp only; rw [hz])

private theorem mpullback_descendedRoughForm [Φ.Full] [Φ.EssSurj]
    {α : SmoothForm I C V k} (hα : α ∈ invariantForms I J hs.contMDiff ht V k) :
    mpullback (F := V) (k := k) I I' Φ.obj (descendedRoughForm Φ ht' hΦ α.val) = α.val := by
  funext x
  have hpt : descendedRoughForm Φ ht' hΦ α.val (Φ.obj x) =
      mpullback (F := V) (k := k) I' I (hΦ x).localInverse α.val (Φ.obj x) :=
    mpullback_apply_eq_of_isLocalLiftAt (hs' := hs') (hΦ := hΦ) (hΦ₁ := hΦ₁) hs hα
      (isLocalLiftAt_canonical (hs' := hs') Φ ht' hΦ (Φ.obj x))
      ⟨(hΦ x).contMDiffAt_localInverse, IsTopologicalGroupoid.continuous_unit.continuousAt,
        (hΦ x).localInverse_eventuallyEq_right.symm, Eventually.of_forall fun _ ↦ rfl⟩
  have heq : mpullback (F := V) (k := k) I I' Φ.obj (descendedRoughForm Φ ht' hΦ α.val) x =
      mpullback (F := V) (k := k) I I' Φ.obj
        (mpullback (F := V) (k := k) I' I (hΦ x).localInverse α.val) x :=
    mpullback_apply_congr hpt
  rw [heq, ← mpullback_comp_at (hΦ.mdifferentiable (by simp) x)
      ((hΦ x).mdifferentiableAt_localInverse (by simp)),
    (hΦ x).localInverse_eventuallyEq_left.mpullback_eq, mpullback_id]

private theorem mpullback_left_eq_right_descendedRoughForm [Φ.Full] [Φ.EssSurj]
    {α : SmoothForm I C V k} (hα : α ∈ invariantForms I J hs.contMDiff ht V k) :
    mpullback (F := V) (k := k) J' I' Quiver.Total.left (descendedRoughForm Φ ht' hΦ α.val) =
      mpullback (F := V) (k := k) J' I' Quiver.Total.right (descendedRoughForm Φ ht' hΦ α.val) := by
  funext a
  let x₁ := Φ.objPreimage a.left
  let a₁ : Quiver.Total D := ⟨Φ.obj x₁, a.left, (Φ.objObjPreimageIso a.left).hom⟩
  have hl : mpullback (F := V) (k := k) J' I' Quiver.Total.left
        (descendedRoughForm Φ ht' hΦ α.val) a =
      mpullback (F := V) (k := k) J' I
        (arrowLocalLift Φ ht' hΦ x₁ a₁ ∘ Quiver.Total.left) α.val a := by
    have hpt_l : mpullback (F := V) (k := k) J' I' Quiver.Total.left
          (descendedRoughForm Φ ht' hΦ α.val) a =
        mpullback (F := V) (k := k) J' I' Quiver.Total.left
          (mpullback (F := V) (k := k) I' I (arrowLocalLift Φ ht' hΦ x₁ a₁) α.val) a :=
      mpullback_apply_congr rfl
    rw [hpt_l, ← mpullback_comp_at (hs'.mdifferentiable (by simp) a)
      ((isLocalLiftAt_canonical (hs' := hs') Φ ht' hΦ a.left).contMDiffAt.mdifferentiableAt
        (by simp))]
  obtain ⟨τ₂, hlift₂⟩ := isLocalLiftAt_comp_target_localInverse (I := I) (I' := I')
    Φ hs' ht' hΦ x₁ a₁ a rfl rfl
  have hcomp_eq : descendedRoughForm Φ ht' hΦ α.val a.right =
      mpullback (F := V) (k := k) I' I
        (arrowLocalLift Φ ht' hΦ x₁ a₁ ∘ Quiver.Total.left ∘ (ht' a).localInverse) α.val a.right :=
    mpullback_apply_eq_of_isLocalLiftAt (hs' := hs') (hΦ := hΦ) (hΦ₁ := hΦ₁) hs hα
      (isLocalLiftAt_canonical (hs' := hs') Φ ht' hΦ a.right) hlift₂
  have hr : mpullback (F := V) (k := k) J' I' Quiver.Total.right
        (descendedRoughForm Φ ht' hΦ α.val) a =
      mpullback (F := V) (k := k) J' I' Quiver.Total.right
        (mpullback (F := V) (k := k) I' I
          (arrowLocalLift Φ ht' hΦ x₁ a₁ ∘ Quiver.Total.left ∘ (ht' a).localInverse) α.val) a :=
    mpullback_apply_congr hcomp_eq
  have hev_a : (arrowLocalLift Φ ht' hΦ x₁ a₁ ∘ Quiver.Total.left ∘ (ht' a).localInverse) ∘
      Quiver.Total.right =ᶠ[𝓝 a] arrowLocalLift Φ ht' hΦ x₁ a₁ ∘ Quiver.Total.left :=
    (ht' a).localInverse_eventuallyEq_left.fun_comp
      (arrowLocalLift Φ ht' hΦ x₁ a₁ ∘ Quiver.Total.left)
  rw [hl, hr, ← mpullback_comp_at (ht'.mdifferentiable (by simp) a)
    (hlift₂.contMDiffAt.mdifferentiableAt (by simp)), hev_a.mpullback_eq]

end PrivateDescent

variable [IsManifold I' ∞ D] [IsManifold J' ∞ (Quiver.Total D)]

section EquivAPI

variable (Φ : C ⥤ D) [Φ.Full] [Φ.EssSurj]
  (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
  (ht : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C))
  (hs' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.left : Quiver.Total D → D))
  (ht' : ContMDiff J' I' ∞ (Quiver.Total.right : Quiver.Total D → D))
  (hΦ : IsLocalDiffeomorph I I' ∞ Φ.obj) (hΦ₁ : ContMDiff J J' ∞ Φ.toPrefunctor.mapTotal)

section SingleCoeff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- Pullback of invariant forms along a full, essentially surjective functor with locally
diffeomorphic object map and smooth total-arrow map into a topological smooth groupoid with
locally diffeomorphic source and smooth target (from a smooth presentation with locally
diffeomorphic source and smooth target) is surjective. -/
theorem invariantFormsPullback_surjective :
    Function.Surjective (Φ.toPrefunctor.invariantFormsPullback (hs := hs.contMDiff) (ht := ht)
      (hs' := hs'.contMDiff) (ht' := ht') (V := V) (k := k) hΦ.contMDiff hΦ₁) := by
  let ht'_ld := IsTopologicalGroupoid.isLocalDiffeomorph_target hs' ht'
  intro α
  refine ⟨⟨⟨descendedRoughForm Φ ht'_ld hΦ α.val.val,
    (isSmoothForm_descendedRoughForm (hs' := hs') (ht' := ht'_ld) (hΦ := hΦ) (hΦ₁ := hΦ₁)
      hs α.property).mem_smoothBundleForms⟩, ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
  · rw [mem_invariantForms_iff]; apply Subtype.ext
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
    exact mpullback_left_eq_right_descendedRoughForm (hs' := hs') (ht' := ht'_ld)
      (hΦ := hΦ) (hΦ₁ := hΦ₁) hs α.property
  · rw [Prefunctor.coe_invariantFormsPullback, SmoothForm.coe_mpullback]
    exact mpullback_descendedRoughForm (hs' := hs') (ht' := ht'_ld)
      (hΦ := hΦ) (hΦ₁ := hΦ₁) hs α.property

/-- **Descent of invariant forms.** Pullback along any full, essentially surjective functor with
locally diffeomorphic object map and smooth total-arrow map, between smooth presentations where the
source of `C` and the source of the topological groupoid `D` are smooth local diffeomorphisms and
both targets are smooth, is a linear equivalence on invariant forms. This requires neither
isomorphism reflection nor isotropy preservation, and specializes in particular to étale
refinements. -/
def invariantFormsEquiv :
    invariantForms I' J' hs'.contMDiff ht' V k ≃ₗ[ℝ]
      invariantForms I J hs.contMDiff ht V k :=
  LinearEquiv.ofBijective (Φ.toPrefunctor.invariantFormsPullback hΦ.contMDiff hΦ₁)
    ⟨Φ.invariantFormsPullback_injective hΦ.contMDiff hΦ₁
        (fun x ↦ (hΦ.isInvertible_mfderiv (by simp) x).surjective)
        (fun a ↦ ((IsTopologicalGroupoid.isLocalDiffeomorph_target hs' ht').isInvertible_mfderiv
          (by simp) a).surjective),
      Φ.invariantFormsPullback_surjective hs ht hs' ht' hΦ hΦ₁⟩

/-- Applying the invariant-form descent equivalence computes pullback along `Φ`. -/
@[simp]
theorem invariantFormsEquiv_apply
    (φ : invariantForms I' J' hs'.contMDiff ht' V k) :
    Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁ φ =
      Φ.toPrefunctor.invariantFormsPullback hΦ.contMDiff hΦ₁ φ := (rfl)

/-- Pulling the descended invariant form back along `Φ` recovers the original invariant form. -/
@[simp]
theorem mpullback_invariantFormsEquiv_symm (α : invariantForms I J hs.contMDiff ht V k) :
    SmoothForm.mpullback Φ.obj hΦ.contMDiff
      ((Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).symm α).val = α.val := by
  have h := congrArg Subtype.val ((Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).apply_symm_apply α)
  simpa only [invariantFormsEquiv_apply, Prefunctor.coe_invariantFormsPullback,
    funext (Functor.toPrefunctor_obj Φ)] using h

/-- Invariant-form descent commutes with exterior differentiation. -/
theorem invariantFormsEquiv_symm_mextDerivₗ (α : invariantForms I J hs.contMDiff ht V k) :
    (Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).symm
        (invariantForms.mextDerivₗ I J hs.contMDiff ht V k α) =
      invariantForms.mextDerivₗ I' J' hs'.contMDiff ht' V k
        ((Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).symm α) := by
  rw [LinearEquiv.symm_apply_eq, invariantFormsEquiv_apply,
    ← Φ.toPrefunctor.mextDerivₗ_invariantFormsPullback hΦ.contMDiff hΦ₁,
    ← Φ.invariantFormsEquiv_apply hs ht hs' ht' hΦ hΦ₁, LinearEquiv.apply_symm_apply]

end SingleCoeff

/-- Invariant-form descent commutes with paired wedge products. -/
theorem invariantFormsEquiv_symm_wedgeWith {V₁ V₂ V₃ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] {k l : ℕ} (μ : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    (α : invariantForms I J hs.contMDiff ht V₁ k) (β : invariantForms I J hs.contMDiff ht V₂ l) :
    (((Φ.invariantFormsEquiv (V := V₃) (k := k + l) hs ht hs' ht' hΦ hΦ₁).symm
        ⟨SmoothForm.wedgeWith μ α.val β.val,
          wedgeWith_mem_invariantForms μ α.property β.property⟩).val :
        SmoothForm I' D V₃ (k + l)) =
      SmoothForm.wedgeWith μ ((Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).symm α).val
        ((Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).symm β).val := by
  let e₁ := (Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).symm α
  let e₂ := (Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁).symm β
  have heq : (Φ.invariantFormsEquiv (V := V₃) (k := k + l) hs ht hs' ht' hΦ hΦ₁).symm
      ⟨SmoothForm.wedgeWith μ α.val β.val,
        wedgeWith_mem_invariantForms μ α.property β.property⟩ =
      ⟨SmoothForm.wedgeWith μ e₁.val e₂.val,
        wedgeWith_mem_invariantForms μ e₁.property e₂.property⟩ := by
    rw [LinearEquiv.symm_apply_eq]; apply Subtype.ext
    rw [invariantFormsEquiv_apply, Prefunctor.coe_invariantFormsPullback,
      SmoothForm.mpullback_wedgeWith]
    exact congrArg₂ (fun x y ↦ SmoothForm.wedgeWith μ x y)
      (Φ.mpullback_invariantFormsEquiv_symm hs ht hs' ht' hΦ hΦ₁ α).symm
      (Φ.mpullback_invariantFormsEquiv_symm hs ht hs' ht' hΦ hΦ₁ β).symm
  exact congrArg Subtype.val heq

end EquivAPI

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The identity functor induces the identity equivalence on invariant forms. -/
@[simp]
theorem invariantFormsEquiv_id [IsGroupoid C] [TauCeti.IsTopologicalGroupoid C]
    (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
    (ht : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C))
    (h : IsLocalDiffeomorph I I ∞ (𝟭 C).obj)
    (h₁ : ContMDiff J J ∞ (𝟭 C).toPrefunctor.mapTotal) :
    (𝟭 C).invariantFormsEquiv (V := V) (k := k) hs ht hs ht h h₁ =
      LinearEquiv.refl ℝ _ :=
  LinearEquiv.toLinearMap_injective Prefunctor.invariantFormsPullback_id

/-- Composing full, essentially surjective smooth functors (in particular étale refinements)
reverses composition of their invariant-form equivalences. -/
theorem invariantFormsEquiv_comp {E'' H'' A'' K'' B : Type*}
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    [NormedAddCommGroup A''] [NormedSpace ℝ A''] [TopologicalSpace K'']
    [Category B] [IsGroupoid B] [TopologicalSpace B] [TopologicalSpace (Quiver.Total B)]
    [TauCeti.IsTopologicalGroupoid B] [ChartedSpace H'' B] [ChartedSpace K'' (Quiver.Total B)]
    {I'' : ModelWithCorners ℝ E'' H''} {J'' : ModelWithCorners ℝ A'' K''}
    [IsManifold I'' ∞ B] [IsManifold J'' ∞ (Quiver.Total B)]
    (Φ : C ⥤ D) (Ψ : D ⥤ B) [Φ.Full] [Φ.EssSurj] [Ψ.Full] [Ψ.EssSurj]
    (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
    (ht : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C))
    (hs' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.left : Quiver.Total D → D))
    (ht' : ContMDiff J' I' ∞ (Quiver.Total.right : Quiver.Total D → D))
    (hs'' : IsLocalDiffeomorph J'' I'' ∞ (Quiver.Total.left : Quiver.Total B → B))
    (ht'' : ContMDiff J'' I'' ∞ (Quiver.Total.right : Quiver.Total B → B))
    (hΦ : IsLocalDiffeomorph I I' ∞ Φ.obj) (hΦ₁ : ContMDiff J J' ∞ Φ.toPrefunctor.mapTotal)
    (hΨ : IsLocalDiffeomorph I' I'' ∞ Ψ.obj) (hΨ₁ : ContMDiff J' J'' ∞ Ψ.toPrefunctor.mapTotal) :
    (Φ ⋙ Ψ).invariantFormsEquiv (V := V) (k := k) hs ht hs'' ht''
        (fun x ↦ (hΦ x).comp I'' B (hΨ (Φ.obj x)))
        (Prefunctor.mapTotal_comp Φ.toPrefunctor Ψ.toPrefunctor ▸ hΨ₁.comp hΦ₁) =
      (Ψ.invariantFormsEquiv hs' ht' hs'' ht'' hΨ hΨ₁).trans
        (Φ.invariantFormsEquiv hs ht hs' ht' hΦ hΦ₁) :=
  LinearEquiv.toLinearMap_injective
    (Prefunctor.invariantFormsPullback_comp Φ.toPrefunctor Ψ.toPrefunctor
      hΦ.contMDiff hΦ₁ hΨ.contMDiff hΨ₁)

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable [IsManifold I ∞ C] [IsManifold J ∞ (Quiver.Total C)]
  [IsManifold I' ∞ D] [IsManifold J' ∞ (Quiver.Total D)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- Smoothly naturally related full, essentially surjective functors (in particular étale
refinements) induce the same equivalence on invariant forms. -/
theorem invariantFormsEquiv_eq {Φ Ψ : C ⥤ D} [Φ.Full] [Φ.EssSurj] [Ψ.Full] [Ψ.EssSurj] (η : Φ ⟶ Ψ)
    (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
    (ht : ContMDiff J I ∞ (Quiver.Total.right : Quiver.Total C → C))
    (hs' : IsLocalDiffeomorph J' I' ∞ (Quiver.Total.left : Quiver.Total D → D))
    (ht' : ContMDiff J' I' ∞ (Quiver.Total.right : Quiver.Total D → D))
    (hΦ : IsLocalDiffeomorph I I' ∞ Φ.obj) (hΨ : IsLocalDiffeomorph I I' ∞ Ψ.obj)
    (hΦ₁ : ContMDiff J J' ∞ Φ.toPrefunctor.mapTotal)
    (hΨ₁ : ContMDiff J J' ∞ Ψ.toPrefunctor.mapTotal)
    (hη : ContMDiff I J' ∞ fun x ↦ (⟨Φ.obj x, Ψ.obj x, η.app x⟩ : Quiver.Total D)) :
    Φ.invariantFormsEquiv (V := V) (k := k) hs ht hs' ht' hΦ hΦ₁ =
      Ψ.invariantFormsEquiv hs ht hs' ht' hΨ hΨ₁ :=
  LinearEquiv.toLinearMap_injective
    (η.invariantFormsPullback_eq hΦ.contMDiff hΨ.contMDiff hΦ₁ hΨ₁ hη)

end CategoryTheory.NatTrans

end Descent

end DescentFile
