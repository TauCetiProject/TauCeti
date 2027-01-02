/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
public import TauCeti.Topology.VectorBundle.FiberCast

/-!
# Transport of smooth sections along a bundle isomorphism

Let `E → M` and `E' → N` be vector bundles over manifolds, `φ : M ≃ₜ N` a homeomorphism with `C^n`
inverse, and `Φ` a `C^n` map of total spaces covering `φ` which restricts to continuous linear
equivalences `A x : E x ≃L[R] E' (φ x)` of the fibres. A `C^n` section `s` of `E` is carried to the
`C^n` section `y ↦ A (φ⁻¹ y) (s (φ⁻¹ y))` of `E'` (`ContMDiffSection.mapBundleIso`), where the
fibres over `φ (φ⁻¹ y)` and `y` are identified by `TauCeti.fiberCast`. Its closed support is the
image under `φ` of that of `s`, so compactly supported sections are carried to compactly supported
sections.

The manifolds and the model fibres are over a nontrivially normed field `𝕜`, which is `ℝ` for smooth
sections and `ℂ` for holomorphic ones. The scalars `R` of the fibre maps are independent of `𝕜`:
for instance, `Φ` may be a smooth complex-linear isomorphism of complex bundles over a real
manifold.

## Main definitions

* `ContMDiffSection.mapBundleIso`: the transported section.
* `ContMDiffSection.mapBundleIsoLinearMap`: transport as a linear map, for vector bundles.

## Main results

* `ContMDiffSection.eq_mapBundleIso_iff`: the transport of `s` is the only section with the values
  `A x (s x)` at the points `φ x`.
* `ContMDiffSection.mapBundleIso_add`, `ContMDiffSection.mapBundleIso_smul`: transport is linear.
* `ContMDiffSection.mapBundleIso_refl`, `ContMDiffSection.mapBundleIso_trans`,
  `ContMDiffSection.mapBundleIso_symm_mapBundleIso`: compatibility with identities, composition and
  inverses.
* `ContMDiffSection.mapBundleIso_apply_apply`: the transported section has the value `A x (s x)` at
  `φ x`.
* `ContMDiffSection.tsupport_mapBundleIso`: the closed support of the transported section.
* `ContMDiffSection.mapBundleIso_mem_compactlySupported`: transport preserves compact support.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace ContMDiffSection

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [Semiring R]
  {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [TopologicalSpace HM]
  {I : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace 𝕜 EN] [TopologicalSpace HN]
  {J : ModelWithCorners 𝕜 EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)] [FiberBundle F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E' : N → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ y, TopologicalSpace (E' y)]
  [∀ y, AddCommGroup (E' y)] [∀ y, Module R (E' y)] [FiberBundle F' E'] {n : ℕ∞ω}
  {φ : M ≃ₜ N} {A : ∀ x, E x ≃L[R] E' (φ x)} {Φ : TotalSpace F E → TotalSpace F' E'}

/-- The transport `y ↦ A (φ⁻¹ y) (s (φ⁻¹ y))` of a `C^n` section `s` along a `C^n` bundle map `Φ`
which covers a homeomorphism `φ` with `C^n` inverse and restricts to the continuous linear
equivalences `A x` of the fibres. -/
def mapBundleIso (hφ : ContMDiff J I n φ.symm)
    (hΦn : ContMDiff (I.prod 𝓘(𝕜, F)) (J.prod 𝓘(𝕜, F')) n Φ)
    (hΦ : ∀ x v, Φ ⟨x, v⟩ = ⟨φ x, A x v⟩) (s : Cₛ^n⟮I; F, E⟯) : Cₛ^n⟮J; F', E'⟯ :=
  ⟨fun y ↦ fiberCast (R := R) (φ.apply_symm_apply y) (A (φ.symm y) (s (φ.symm y))),
    (hΦn.comp (s.contMDiff.comp hφ)).congr fun y ↦
      (mk_fiberCast (R := R) (F := F') (φ.apply_symm_apply y) _).trans
        (hΦ (φ.symm y) (s (φ.symm y))).symm⟩

variable (hφ : ContMDiff J I n φ.symm) (hΦn : ContMDiff (I.prod 𝓘(𝕜, F)) (J.prod 𝓘(𝕜, F')) n Φ)
  (hΦ : ∀ x v, Φ ⟨x, v⟩ = ⟨φ x, A x v⟩) (s : Cₛ^n⟮I; F, E⟯)

/-- The value of the transported section at `y`, in terms of the identification of the fibres over
`φ (φ⁻¹ y)` and `y`. -/
theorem mapBundleIso_apply (y : N) :
    mapBundleIso hφ hΦn hΦ s y =
      fiberCast (R := R) (φ.apply_symm_apply y) (A (φ.symm y) (s (φ.symm y))) :=
  (rfl)

/-- The value of the transported section at `φ x` is `A x (s x)`. -/
@[simp]
theorem mapBundleIso_apply_apply (x : M) : mapBundleIso hφ hΦn hΦ s (φ x) = A x (s x) :=
  (mapBundleIso_apply hφ hΦn hΦ s (φ x)).trans
    (fiberCast_apply_section_comp (R := R) (E := E') (f := φ) (φ.symm_apply_apply x) _
      fun x ↦ A x (s x))

/-- The closed support of the transported section is the image of the closed support. -/
@[simp]
theorem tsupport_mapBundleIso : (mapBundleIso hφ hΦn hΦ s).tsupport = φ '' s.tsupport := by
  have h (y : N) : mapBundleIso hφ hΦn hΦ s y = 0 ↔ s (φ.symm y) = 0 := by
    rw [mapBundleIso_apply, ContinuousLinearEquiv.map_eq_zero_iff,
      ContinuousLinearEquiv.map_eq_zero_iff]
  rw [tsupport_def, tsupport_def, φ.image_closure, φ.image_eq_preimage_symm]
  exact congrArg closure (Set.ext fun y ↦ not_congr (h y))

/-- As points of the total space, the values of the transported section are the images under `Φ` of
those of `s`. -/
theorem totalSpaceMk_mapBundleIso (y : N) :
    TotalSpace.mk' F' y (mapBundleIso hφ hΦn hΦ s y) = Φ ⟨φ.symm y, s (φ.symm y)⟩ := by
  obtain ⟨x, rfl⟩ := φ.surjective y
  rw [mapBundleIso_apply_apply, φ.symm_apply_apply, hΦ]

/-- The transport of `s` is the only section with the values `A x (s x)` at the points `φ x`. -/
theorem eq_mapBundleIso_iff {t : Cₛ^n⟮J; F', E'⟯} :
    t = mapBundleIso hφ hΦn hΦ s ↔ ∀ x, t (φ x) = A x (s x) := by
  refine ⟨fun h x ↦ by rw [h, mapBundleIso_apply_apply], fun h ↦ ContMDiffSection.ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := φ.surjective y
  rw [h, mapBundleIso_apply_apply]

/-! ### Identity, composition and inverses -/

/-- Transport along the identity of a bundle is the identity. -/
@[simp]
theorem mapBundleIso_refl :
    mapBundleIso (φ := Homeomorph.refl M) (A := fun x ↦ ContinuousLinearEquiv.refl R (E x))
      (Φ := id) contMDiff_id contMDiff_id (fun _ _ ↦ rfl) s = s :=
  ((eq_mapBundleIso_iff (φ := Homeomorph.refl M)
    (A := fun x ↦ ContinuousLinearEquiv.refl R (E x)) _ _ _ s).2 fun _ ↦ rfl).symm

/-- Transport along `Φ` covering `φ` followed by transport along `Φ₂` covering `φ₂` is transport
along `Φ₂ ∘ Φ`, which covers `φ₂ ∘ φ`. -/
theorem mapBundleIso_trans {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
    [TopologicalSpace HP] {K : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace 𝕜 F''] {E'' : P → Type*}
    [TopologicalSpace (TotalSpace F'' E'')] [∀ z, TopologicalSpace (E'' z)]
    [∀ z, AddCommGroup (E'' z)] [∀ z, Module R (E'' z)] [FiberBundle F'' E'']
    {φ₂ : N ≃ₜ P} {A₂ : ∀ y, E' y ≃L[R] E'' (φ₂ y)} {Φ₂ : TotalSpace F' E' → TotalSpace F'' E''}
    (hφ₂ : ContMDiff K J n φ₂.symm)
    (hΦ₂n : ContMDiff (J.prod 𝓘(𝕜, F')) (K.prod 𝓘(𝕜, F'')) n Φ₂)
    (hΦ₂ : ∀ y v, Φ₂ ⟨y, v⟩ = ⟨φ₂ y, A₂ y v⟩) :
    mapBundleIso (φ := φ.trans φ₂) (A := fun x ↦ (A x).trans (A₂ (φ x))) (Φ := Φ₂ ∘ Φ)
        (hφ.comp hφ₂) (hΦ₂n.comp hΦn) (fun x v ↦ (congrArg Φ₂ (hΦ x v)).trans (hΦ₂ (φ x) (A x v)))
        s =
      mapBundleIso hφ₂ hΦ₂n hΦ₂ (mapBundleIso hφ hΦn hΦ s) :=
  ((eq_mapBundleIso_iff (φ := φ.trans φ₂) (A := fun x ↦ (A x).trans (A₂ (φ x))) _ _ _ s).2
    fun x ↦ (mapBundleIso_apply_apply hφ₂ hΦ₂n hΦ₂ _ (φ x)).trans
      (congrArg (A₂ (φ x)) (mapBundleIso_apply_apply hφ hΦn hΦ s x))).symm

/-- **Inverses.** If `φ` is `C^n`, and `Ψ` is a `C^n` left inverse of `Φ` which covers `φ⁻¹` and
restricts to the continuous linear equivalences `B y` of the fibres, then transport along `Ψ` undoes
transport along `Φ`. -/
theorem mapBundleIso_symm_mapBundleIso {B : ∀ y, E' y ≃L[R] E (φ.symm y)}
    {Ψ : TotalSpace F' E' → TotalSpace F E} (hφ' : ContMDiff I J n φ)
    (hΨn : ContMDiff (J.prod 𝓘(𝕜, F')) (I.prod 𝓘(𝕜, F)) n Ψ)
    (hΨ : ∀ y w, Ψ ⟨y, w⟩ = ⟨φ.symm y, B y w⟩) (hΨΦ : Function.LeftInverse Ψ Φ) :
    mapBundleIso (φ := φ.symm) hφ' hΨn hΨ (mapBundleIso hφ hΦn hΦ s) = s := by
  refine ContMDiffSection.ext fun x ↦ TotalSpace.mk_injective (F := F) x ?_
  refine (totalSpaceMk_mapBundleIso (φ := φ.symm) hφ' hΨn hΨ _ x).trans ?_
  rw [Homeomorph.symm_symm]
  refine (congrArg Ψ (totalSpaceMk_mapBundleIso hφ hΦn hΦ s (φ x))).trans ?_
  rw [hΨΦ, φ.symm_apply_apply]

/-! ### Linearity -/

section Linear

variable [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] [∀ y, Module 𝕜 (E' y)] [VectorBundle 𝕜 F' E']

/-- Transport along a bundle isomorphism is additive. -/
@[simp]
theorem mapBundleIso_add (t : Cₛ^n⟮I; F, E⟯) :
    mapBundleIso hφ hΦn hΦ (s + t) = mapBundleIso hφ hΦn hΦ s + mapBundleIso hφ hΦn hΦ t :=
  ((eq_mapBundleIso_iff hφ hΦn hΦ (s + t)).2 fun x ↦ by
    simp only [coe_add, Pi.add_apply, mapBundleIso_apply_apply, map_add]).symm

variable [∀ x, LinearMap.CompatibleSMul (E x) (E' (φ x)) 𝕜 R]

/-- Transport along a bundle isomorphism commutes with scalars of the base field, if the fibre maps
do. -/
@[simp]
theorem mapBundleIso_smul (c : 𝕜) :
    mapBundleIso hφ hΦn hΦ (c • s) = c • mapBundleIso hφ hΦn hΦ s :=
  ((eq_mapBundleIso_iff hφ hΦn hΦ (c • s)).2 fun x ↦ by
    simp only [coe_smul, Pi.smul_apply, mapBundleIso_apply_apply]
    exact ((A x).toLinearEquiv.toLinearMap.map_smul_of_tower c (s x)).symm).symm

/-- Transport along a bundle isomorphism, as a linear map over the base field. -/
def mapBundleIsoLinearMap : Cₛ^n⟮I; F, E⟯ →ₗ[𝕜] Cₛ^n⟮J; F', E'⟯ where
  toFun := mapBundleIso hφ hΦn hΦ
  map_add' s := mapBundleIso_add hφ hΦn hΦ s
  map_smul' c s := mapBundleIso_smul hφ hΦn hΦ s c

/-- As a function, linear transport is transport. -/
@[simp]
theorem coe_mapBundleIsoLinearMap :
    ⇑(mapBundleIsoLinearMap hφ hΦn hΦ) = mapBundleIso hφ hΦn hΦ :=
  (rfl)

end Linear

/-- Transport along a bundle isomorphism preserves compact support. -/
theorem mapBundleIso_mem_compactlySupported {s : Cₛ^n⟮I; F, E⟯} [∀ x, Module 𝕜 (E x)]
    [∀ y, Module 𝕜 (E' y)] [VectorBundle 𝕜 F E] [VectorBundle 𝕜 F' E']
    (hs : s ∈ compactlySupported I F n E) :
    mapBundleIso hφ hΦn hΦ s ∈ compactlySupported J F' n E' := by
  rw [mem_compactlySupported, tsupport_mapBundleIso, φ.isCompact_image]
  exact mem_compactlySupported.1 hs

end ContMDiffSection
