/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Regularity

/-!
# The harmonic projection on a compact Riemannian manifold

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, of dimension
`m = k + 2 + l`, so that `k + 1` is an intermediate degree. By Weyl's lemma
(`TauCeti.L2Form.mem_harmonicSpace_iff_exists_mem_harmonicForms`), the `L²` harmonic space
`ℋᵏ⁺¹` of weakly closed and weakly coclosed square-integrable forms consists of the classes of the
smooth harmonic forms; this file records it as a linear equivalence
(`TauCeti.harmonicFormsEquivHarmonicSpace`). The harmonic space is closed, so it has an orthogonal
projection, and pulling it back to smooth forms gives the **harmonic projection**
`H : Ωᵏ⁺¹(M) → ℋᵏ⁺¹(M)` (`TauCeti.harmonicProjection`): `H φ` is the unique harmonic form with
`φ - H φ` orthogonal to all harmonic forms for the pairing `∫_M ⟨α, β⟩ dvol`
(`TauCeti.harmonicProjection_eq_iff`).

The harmonic projection is the identity on harmonic forms, symmetric for the pairing, and kills
the exact and the coexact forms (`TauCeti.harmonicProjection_mextDerivₗ`,
`TauCeti.harmonicProjection_codifferential`); in particular cohomologous closed forms have the same
harmonic projection. By the Hodge–Kodaira decomposition of `L²` forms, the
remainder `φ - H φ` of a smooth form lies in the `L²` closure of the exact plus coexact forms, and
in the closure of the exact forms when `φ` is closed
(`TauCeti.toL2Form_sub_harmonicProjection_mem_topologicalClosure_range_mextDerivₗ`). That a
closed form is in fact its harmonic projection plus an exact form, the remaining analytic content
of the Hodge theorem in these degrees, is proved through the Poisson equation `Δβ = φ - H φ` in
`TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem`.

## Main definitions

* `TauCeti.harmonicFormsEquivHarmonicSpace`: the smooth harmonic forms are the `L²` harmonic
  space.
* `TauCeti.harmonicProjection`: the harmonic projection of smooth forms.

## Main results

* `TauCeti.toL2Form_harmonicProjection`: the harmonic projection is the orthogonal projection onto
  the `L²` harmonic space.
* `TauCeti.harmonicProjection_coe`: it is the identity on harmonic forms.
* `TauCeti.integral_alternatingFormInner_sub_harmonicProjection_eq_zero`,
  `TauCeti.harmonicProjection_eq_iff`: `H φ` is the harmonic form with `φ - H φ` orthogonal to the
  harmonic forms.
* `TauCeti.harmonicProjection_eq_harmonicProjection_iff`: two forms have the same harmonic
  projection exactly when they have the same pairing with every harmonic form.
* `TauCeti.integral_alternatingFormInner_harmonicProjection_left_eq_right`: it is symmetric.
* `TauCeti.harmonicProjection_mextDerivₗ`, `TauCeti.harmonicProjection_codifferential`,
  `TauCeti.harmonicProjection_hodgeLaplacian`: it kills exact and coexact forms, and so the image
  of the Hodge Laplacian.
* `TauCeti.toL2Form_sub_harmonicProjection_mem_sup`,
  `TauCeti.toL2Form_sub_harmonicProjection_mem_topologicalClosure_range_mextDerivₗ`: the
  remainder `φ - H φ` is a limit of exact plus coexact forms, of exact forms if `φ` is closed.
* `TauCeti.toL2Form_mem_orthogonal_ker_weakCodifferential_of_mem_exactForms`: in every degree, the
  `L²` class of an exact form is orthogonal to the weakly coclosed forms.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.8–6.11.
* K. Kodaira, *Harmonic fields in Riemannian manifolds (generalized potential theory)*, Ann. of
  Math. 50 (1949), 587–665.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] [CompactSpace M]
  {m k l l' : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (hkl : k + 1 + 1 + l = m) (hkl' : k + 1 + l' = m)

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceHarmonicProjection :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

open compactlySupportedForms

/-! ### Smooth harmonic forms and the `L²` harmonic space -/

/-- **The `L²` harmonic space consists of the smooth harmonic forms.** On a compact oriented
Riemannian manifold without boundary, taking `L²` classes is a linear equivalence from the
harmonic `(k + 1)`-forms onto the space of weakly closed and weakly coclosed `L²` forms. -/
def harmonicFormsEquivHarmonicSpace :
    harmonicForms o hkl' ≃ₗ[ℝ] L2Form.harmonicSpace o hkl :=
  LinearEquiv.ofBijective
    ((toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) ∘ₗ
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)).toLinearMap ∘ₗ
          (harmonicForms o hkl').subtype).codRestrict _
      fun α ↦ (L2Form.toL2Form_mem_harmonicSpace_iff_mem_harmonicForms o hkl hkl'
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) α)).2 (by simp))
    ⟨fun _ _ h ↦ Subtype.ext <| (ofCompactSpace _ M _).injective <|
        toL2Form_injective (congrArg Subtype.val h),
      fun u ↦ by
        obtain ⟨α, hα, hαu⟩ :=
          (L2Form.mem_harmonicSpace_iff_exists_mem_harmonicForms o hkl hkl').1 u.property
        exact ⟨⟨α, hα⟩, Subtype.ext <|
          (LinearMap.codRestrict_apply _ _ _).trans (by simpa using hαu)⟩⟩

/-- The equivalence sends a harmonic form to its `L²` class. -/
@[simp]
theorem coe_harmonicFormsEquivHarmonicSpace_apply (α : harmonicForms o hkl') :
    (harmonicFormsEquivHarmonicSpace o hkl hkl' α : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)) =
      toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) α) :=
  (rfl)

/-- The inverse of the equivalence sends an `L²` harmonic form to the harmonic form whose `L²` class
it is. -/
@[simp]
theorem toL2Form_ofCompactSpace_harmonicFormsEquivHarmonicSpace_symm_apply
    (u : L2Form.harmonicSpace o hkl) :
    toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
      ((harmonicFormsEquivHarmonicSpace o hkl hkl').symm u)) = u := by
  rw [← coe_harmonicFormsEquivHarmonicSpace_apply, LinearEquiv.apply_symm_apply]

/-! ### The harmonic projection of smooth forms -/

/-- **The harmonic projection** of smooth `(k + 1)`-forms on a compact oriented Riemannian manifold
without boundary: the harmonic form whose `L²` class is the orthogonal projection of the class of
`φ` onto the `L²` harmonic space. -/
def harmonicProjection :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ] harmonicForms o hkl' :=
  (harmonicFormsEquivHarmonicSpace o hkl hkl').symm.toLinearMap ∘ₗ
    (L2Form.harmonicSpace o hkl).orthogonalProjectionOnto.toLinearMap ∘ₗ
      toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) ∘ₗ
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)).toLinearMap

/-- The harmonic projection, read in the `L²` harmonic space, is the orthogonal projection of the
`L²` class. -/
theorem harmonicFormsEquivHarmonicSpace_harmonicProjection
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicFormsEquivHarmonicSpace o hkl hkl' (harmonicProjection o hkl hkl' φ) =
      (L2Form.harmonicSpace o hkl).orthogonalProjectionOnto
        (toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ)) := by
  simp [harmonicProjection]

/-- **The harmonic projection is the orthogonal projection onto the `L²` harmonic space**: the
`L²` class of `H φ` is the orthogonal projection of the class of `φ`. -/
theorem toL2Form_harmonicProjection (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) (harmonicProjection o hkl hkl' φ)) =
      (L2Form.harmonicSpace o hkl).starProjection
        (toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ)) := by
  rw [← coe_harmonicFormsEquivHarmonicSpace_apply o hkl hkl',
    harmonicFormsEquivHarmonicSpace_harmonicProjection, Submodule.starProjection_apply]

/-- **The harmonic projection is the identity on harmonic forms.** -/
@[simp]
theorem harmonicProjection_coe (α : harmonicForms o hkl') :
    harmonicProjection o hkl hkl' α = α := by
  apply (harmonicFormsEquivHarmonicSpace o hkl hkl').injective
  rw [harmonicFormsEquivHarmonicSpace_harmonicProjection,
    ← coe_harmonicFormsEquivHarmonicSpace_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- **The harmonic projection fixes harmonic forms**: `H φ = φ` for harmonic `φ`, read as smooth
forms. -/
theorem coe_harmonicProjection_of_mem {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hφ : φ ∈ harmonicForms o hkl') :
    (harmonicProjection o hkl hkl' φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) = φ :=
  congrArg Subtype.val (harmonicProjection_coe o hkl hkl' ⟨φ, hφ⟩)

/-- **Harmonic projections are harmonic**: `Δ (H φ) = 0`. -/
@[simp]
theorem hodgeLaplacian_harmonicProjection (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    SmoothForm.hodgeLaplacian o hkl' (harmonicProjection o hkl hkl' φ) = 0 :=
  (mem_harmonicForms o hkl' _).1 (Submodule.coe_mem _)

/-- The harmonic projection is onto the harmonic forms. -/
theorem harmonicProjection_surjective : Function.Surjective (harmonicProjection o hkl hkl') :=
  fun α ↦ ⟨α, harmonicProjection_coe o hkl hkl' α⟩

/-- **`φ - H φ` is orthogonal to the harmonic forms**: for every smooth `(k + 1)`-form `φ` and
harmonic `(k + 1)`-form `η`, `∫_M ⟨φ - H φ, η⟩ dvol = 0`. -/
theorem integral_alternatingFormInner_sub_harmonicProjection_eq_zero
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) (η : harmonicForms o hkl') :
    ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) (k + 1)
        ((φ - harmonicProjection o hkl hkl' φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)).val
          x) ((η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)).val x)
        ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M = 0 := by
  rw [← inner_toL2Form_ofCompactSpace, toL2Form_ofCompactSpace_sub,
    toL2Form_harmonicProjection, ← coe_harmonicFormsEquivHarmonicSpace_apply o hkl hkl']
  exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.coe_mem _)

/-- **The harmonic projection is characterized by orthogonality**: `H φ` is the harmonic form `η`
such that `∫_M ⟨φ - η, θ⟩ dvol = 0` for every harmonic form `θ`. -/
theorem harmonicProjection_eq_iff {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    {η : harmonicForms o hkl'} :
    harmonicProjection o hkl hkl' φ = η ↔
      ∀ θ ∈ harmonicForms o hkl',
        ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) (k + 1)
          ((φ - η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)).val x) (θ.val x)
          ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M = 0 := by
  refine ⟨fun h θ hθ ↦ h ▸ integral_alternatingFormInner_sub_harmonicProjection_eq_zero o hkl hkl'
    φ ⟨θ, hθ⟩, fun h ↦ (harmonicFormsEquivHarmonicSpace o hkl hkl').injective <| Subtype.ext ?_⟩
  -- The class of `η` satisfies the characterization of the orthogonal projection of that of `φ`.
  rw [harmonicFormsEquivHarmonicSpace_harmonicProjection, ← Submodule.starProjection_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.coe_mem _) fun w hw ↦ ?_
  obtain ⟨u, rfl⟩ : ∃ u : L2Form.harmonicSpace o hkl, (u : L2Form _ M (k + 1)) = w := ⟨⟨w, hw⟩, rfl⟩
  rw [← toL2Form_ofCompactSpace_harmonicFormsEquivHarmonicSpace_symm_apply o hkl hkl' u,
    coe_harmonicFormsEquivHarmonicSpace_apply, ← toL2Form_ofCompactSpace_sub,
    inner_toL2Form_ofCompactSpace]
  exact h _ (Submodule.coe_mem _)

/-- The harmonic projection of `φ` vanishes exactly when `φ` is orthogonal to every harmonic
form. -/
theorem harmonicProjection_eq_zero_iff {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    harmonicProjection o hkl hkl' φ = 0 ↔
      ∀ θ ∈ harmonicForms o hkl',
        ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) (k + 1) (φ.val x)
          (θ.val x) ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M = 0 := by
  simpa using harmonicProjection_eq_iff o hkl hkl' (φ := φ) (η := 0)

/-- Two smooth forms have the same harmonic projection exactly when they have the same pairing
`∫_M ⟨·, θ⟩ dvol` with every harmonic form `θ`. -/
theorem harmonicProjection_eq_harmonicProjection_iff
    {φ ψ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    harmonicProjection o hkl hkl' φ = harmonicProjection o hkl hkl' ψ ↔
      ∀ θ ∈ harmonicForms o hkl',
        ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) (k + 1) (φ.val x)
            (θ.val x) ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M =
          ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) (k + 1) (ψ.val x)
            (θ.val x) ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M := by
  rw [← sub_eq_zero, ← map_sub, harmonicProjection_eq_zero_iff]
  refine forall₂_congr fun θ _ ↦ ?_
  rw [← inner_toL2Form_ofCompactSpace, ← inner_toL2Form_ofCompactSpace,
    ← inner_toL2Form_ofCompactSpace, toL2Form_ofCompactSpace_sub, inner_sub_left, sub_eq_zero]

/-- **The harmonic projection is symmetric**: `∫_M ⟨H φ, η⟩ dvol = ∫_M ⟨φ, H η⟩ dvol`. -/
theorem integral_alternatingFormInner_harmonicProjection_left_eq_right
    (φ η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) (k + 1)
        ((harmonicProjection o hkl hkl' φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)).val x)
        (η.val x) ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M =
      ∫ x, alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) (k + 1) (φ.val x)
        ((harmonicProjection o hkl hkl' η : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)).val x)
        ∂riemannianVolume 𝓘(ℝ, CoordinateSpace n) M := by
  rw [← inner_toL2Form_ofCompactSpace, ← inner_toL2Form_ofCompactSpace,
    toL2Form_harmonicProjection, toL2Form_harmonicProjection,
    Submodule.inner_starProjection_left_eq_right]

/-- The `L²` class of a smooth form is orthogonal to the `L²` harmonic space exactly when its
harmonic projection vanishes. -/
private theorem harmonicProjection_eq_zero_iff_mem_orthogonal
    {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)} :
    harmonicProjection o hkl hkl' φ = 0 ↔
      toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ) ∈ (L2Form.harmonicSpace o hkl)ᗮ := by
  rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff,
    ← harmonicFormsEquivHarmonicSpace_harmonicProjection o hkl hkl',
    LinearEquiv.map_eq_zero_iff]

/-- **Exact forms have zero harmonic projection.** -/
@[simp]
theorem harmonicProjection_mextDerivₗ (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
    harmonicProjection o hkl hkl' (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k α) = 0 := by
  rw [harmonicProjection_eq_zero_iff_mem_orthogonal, L2Form.harmonicSpace_eq_orthogonal]
  refine Submodule.le_orthogonal_orthogonal _ <|
    Submodule.mem_sup_left ⟨ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k α, ?_⟩
  rw [LinearMap.comp_apply, mextDerivₗ_ofCompactSpace]

/-- **Coexact forms have zero harmonic projection.** -/
@[simp]
theorem harmonicProjection_codifferential (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1 + 1)) :
    harmonicProjection o hkl hkl' (SmoothForm.codifferential o hkl β) = 0 := by
  rw [harmonicProjection_eq_zero_iff_mem_orthogonal, L2Form.harmonicSpace_eq_orthogonal]
  refine Submodule.le_orthogonal_orthogonal _ <|
    Submodule.mem_sup_right ⟨ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1 + 1) β, ?_⟩
  rw [LinearMap.comp_apply, codifferential_ofCompactSpace]

/-- **Hodge Laplacians have zero harmonic projection**: `H (Δ β) = 0`. -/
@[simp]
theorem harmonicProjection_hodgeLaplacian (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicProjection o hkl hkl' (SmoothForm.hodgeLaplacian o hkl' β) = 0 := by
  obtain rfl : l' = l + 1 := by omega
  rw [SmoothForm.hodgeLaplacian_add_one_add_one o hkl' hkl, map_add,
    harmonicProjection_codifferential, harmonicProjection_mextDerivₗ, add_zero]

/-- The remainder `β - H β` has zero harmonic projection. -/
@[simp]
theorem harmonicProjection_sub_harmonicProjection
    (β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicProjection o hkl hkl' (β - harmonicProjection o hkl hkl' β) = 0 := by
  rw [LinearMap.map_sub, harmonicProjection_coe, sub_self]

/-- **A form with zero harmonic projection and zero Hodge Laplacian vanishes**: such a form is
harmonic, hence equal to its harmonic projection. -/
theorem eq_zero_of_hodgeLaplacian_eq_zero_of_harmonicProjection_eq_zero
    {β : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hΔ : SmoothForm.hodgeLaplacian o hkl' β = 0) (hH : harmonicProjection o hkl hkl' β = 0) :
    β = 0 := by
  rw [← coe_harmonicProjection_of_mem o hkl hkl' ((mem_harmonicForms o hkl' β).2 hΔ), hH,
    Submodule.coe_zero]

/-! ### The remainder `φ - H φ` -/

/-- If the `L²` class `u` of `φ` is the sum of an element of a subspace `X` orthogonal to the
harmonic space and of a harmonic `L²` form, then the class of `φ - H φ` lies in `X`. -/
private theorem toL2Form_sub_harmonicProjection_mem_of_mem_sup
    {X : Submodule ℝ (L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1))}
    (hX : X ⟂ L2Form.harmonicSpace o hkl) {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hφ : toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
      (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ) ∈ X ⊔ L2Form.harmonicSpace o hkl) :
    toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
      (φ - harmonicProjection o hkl hkl' φ)) ∈ X := by
  obtain ⟨a, ha, h, hh, hah⟩ := Submodule.mem_sup.1 hφ
  -- The harmonic part `h` is the orthogonal projection, since `a` is orthogonal to `ℋ`.
  have hP : (L2Form.harmonicSpace o hkl).starProjection
      (toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ)) = h :=
    Submodule.eq_starProjection_of_mem_orthogonal hh <| by
      rw [← hah, add_sub_cancel_right]
      exact Submodule.isOrtho_iff_le.1 hX ha
  rw [toL2Form_ofCompactSpace_sub, toL2Form_harmonicProjection, hP,
    ← hah, add_sub_cancel_right]
  exact ha

/-- **The remainder `φ - H φ` is a limit of exact plus coexact forms**: the `L²` class of
`φ - H φ` lies in the sum of the closures of the exterior derivatives and of the codifferentials of
smooth forms. -/
theorem toL2Form_sub_harmonicProjection_mem_sup
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (φ - harmonicProjection o hkl hkl' φ)) ∈
      (LinearMap.range (toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) ∘ₗ
          compactlySupportedForms.mextDerivₗ 𝓘(ℝ, CoordinateSpace n) M k)).topologicalClosure ⊔
        (LinearMap.range (toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) ∘ₗ
          compactlySupportedForms.codifferential o hkl)).topologicalClosure := by
  refine toL2Form_sub_harmonicProjection_mem_of_mem_sup o hkl hkl' ?_ ?_
  · exact Submodule.isOrtho_sup_left.2
      ⟨L2Form.isOrtho_topologicalClosure_range_mextDerivₗ_harmonicSpace o hkl,
        Submodule.IsOrtho.symm
          (L2Form.isOrtho_harmonicSpace_topologicalClosure_range_codifferential o hkl)⟩
  · rw [sup_right_comm,
      L2Form.topologicalClosure_range_sup_harmonicSpace_sup_topologicalClosure_range]
    exact Submodule.mem_top

/-- **The remainder of a closed form is a limit of exact forms**: if `φ` is closed, the `L²` class
of `φ - H φ` lies in the closure of the exterior derivatives of smooth forms. -/
theorem toL2Form_sub_harmonicProjection_mem_topologicalClosure_range_mextDerivₗ
    {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hφ : mextDerivₗ 𝓘(ℝ, CoordinateSpace n) (k + 1) φ = 0) :
    toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (φ - harmonicProjection o hkl hkl' φ)) ∈
      (LinearMap.range (toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) ∘ₗ
        compactlySupportedForms.mextDerivₗ 𝓘(ℝ, CoordinateSpace n) M k)).topologicalClosure := by
  refine toL2Form_sub_harmonicProjection_mem_of_mem_sup o hkl hkl'
    (L2Form.isOrtho_topologicalClosure_range_mextDerivₗ_harmonicSpace o hkl) ?_
  rw [L2Form.topologicalClosure_range_mextDerivₗ_sup_harmonicSpace,
    L2Form.toL2Form_mem_ker_weakExtDeriv_iff o (l := l)]
  ext1
  simpa [compactlySupportedForms.coe_mextDerivₗ] using hφ

/-- **The `L²` class of an exact form is orthogonal to the weakly coclosed forms.** -/
theorem toL2Form_mem_orthogonal_ker_weakCodifferential_of_mem_exactForms
    {φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)}
    (hφ : φ ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M (k + 1)) :
    toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ) ∈
      (L2Form.weakCodifferential 𝓘(ℝ, CoordinateSpace n) M k).kerᗮ := by
  obtain ⟨α, rfl⟩ := (exactForms_succ _ k).le hφ
  have h : ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)
      (mextDerivₗ 𝓘(ℝ, CoordinateSpace n) k α) = compactlySupportedForms.mextDerivₗ _ M k
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k α) :=
    Subtype.ext (by simp)
  rw [h]
  exact L2Form.toL2Form_mextDerivₗ_mem_orthogonal_ker_weakCodifferential _

end TauCeti
