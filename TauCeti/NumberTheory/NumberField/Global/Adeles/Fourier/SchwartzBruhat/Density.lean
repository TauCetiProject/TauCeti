/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Places
import TauCeti.Analysis.Distribution.SchwartzSpace.LinearEquiv
import TauCeti.Analysis.Distribution.SchwartzSpace.TensorDensity
import TauCeti.Topology.Algebra.Module.Span

/-!
# Density of products over the infinite places in `S(𝔸_K^ι)`

Let `K` be a number field and `ι` a finite type. A point of `K_∞^ι`, read in the mixed space as
`x : ι → ℝ^{r₁} × ℂ^{r₂}`, has a component `x_w = (i ↦ (x i)_w)` in `ℝ^ι` at each real place `w`
and in `ℂ^ι` at each complex place `w`. The products over the infinite places

`x ↦ ∏_{w real} f_w (x_w) * ∏_{w complex} g_w (x_w)`

of Schwartz functions `f_w` on `ℝ^ι` and `g_w` on `ℂ^ι` (`mixedPiPlaceProd`) span a dense subspace
of `𝓢((ℝ^{r₁} × ℂ^{r₂})^ι, ℂ)` (`dense_span_mixedPiPlaceProd`).

For the inductive limit topology on `S(𝔸_K^ι)` over the finite levels, which is not constructed
here, a linear map `T` is continuous exactly when `φ ↦ T (φ ⊗ g)` is continuous on `𝓢(K_∞^ι)` for
each test function `g` on `𝔸_f^ι`. A linear map with this property is determined by its values on
the tensors `φ ⊗ g` with `φ` a product over the infinite places and `g = ∏ᵢ gᵢ` a product in the
coordinates (`adelePiSchwartzBruhat_linearMap_ext`). This is the density of the finite
combinations of these tensors in that topology. It is enough to know `T` on the tensors over all the
places `φ ⊗ ∏ᶠ v, f_v`, with `f_v` the indicator of a compact open box `∏ᵢ (yᵢ,v + tᵢ,v O_v)` in
`K_v^ι` (`adelePiSchwartzBruhat_linearMap_ext_finprod`), since these span `S(𝔸_K^ι)`
(`adelePiSchwartzBruhat_eq_span_finprod`).

## Main declarations

* `TauCeti.GlobalNumberFields.mixedPiPlaceProd`: the product over the infinite places.
* `TauCeti.GlobalNumberFields.dense_span_mixedPiPlaceProd`: such products span a dense subspace
  of the Schwartz space of `K_∞^ι`.
* `TauCeti.GlobalNumberFields.adelePiSchwartzBruhat_linearMap_tensor_eq`: two linear maps on
  `S(𝔸_K^ι)` which are continuous in the archimedean factor at a fixed finite level `g` and agree on
  the tensors `φ ⊗ g` with `φ` a product over the infinite places agree on all tensors `φ ⊗ g`.
* `TauCeti.GlobalNumberFields.adelePiSchwartzBruhat_linearMap_ext`: a linear map on `S(𝔸_K^ι)`
  which is continuous in the archimedean factor at each finite level is determined by its values
  on these products.
* `TauCeti.GlobalNumberFields.adelePiSchwartzBruhat_linearMap_ext_finprod`: such a linear map is
  determined by its values on the tensors `⊗_v f_v` over all the places.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding SchwartzMap Set Function
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing (𝓞 K) K

open scoped Classical in
variable (K ι) in
/-- `(ℝ^{r₁} × ℂ^{r₂})^ι` regrouped by places, as `(ℝ^ι)^{r₁} × (ℂ^ι)^{r₂}`. -/
private def mixedPiEquiv :
    (ι → mixedSpace K) ≃L[ℝ] ({w : InfinitePlace K // IsReal w} → ι → ℝ) ×
      ({w : InfinitePlace K // IsComplex w} → ι → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun x := (fun w i ↦ (x i).1 w, fun w i ↦ (x i).2 w)
      invFun y i := (fun w ↦ y.1 w i, fun w ↦ y.2 w i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }

open scoped Classical in
/-- The product `x ↦ ∏_{w real} f w (x_w) * ∏_{w complex} g w (x_w)` over the infinite places, a
Schwartz function on `(ℝ^{r₁} × ℂ^{r₂})^ι`, for Schwartz functions `f w` on `ℝ^ι` at the real
places and `g w` on `ℂ^ι` at the complex places. Here `x_w` is the function `i ↦ (x i)_w`. -/
def mixedPiPlaceProd (f : {w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ))
    (g : {w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)) : 𝓢(ι → mixedSpace K, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ (mixedPiEquiv K ι) (prodSMul (piProd f) (piProd g))

open scoped Classical in
@[simp]
theorem mixedPiPlaceProd_apply (f : {w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ))
    (g : {w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)) (x : ι → mixedSpace K) :
    mixedPiPlaceProd f g x =
      (∏ w, f w fun i ↦ (x i).1 w) * ∏ w, g w fun i ↦ (x i).2 w := by
  simp [mixedPiPlaceProd, mixedPiEquiv]

open scoped Classical in
variable (K ι) in
/-- **Products over the infinite places are dense.** The products
`x ↦ ∏_{w real} f w (x_w) * ∏_{w complex} g w (x_w)` of Schwartz functions span a dense subspace
of the Schwartz space of `(ℝ^{r₁} × ℂ^{r₂})^ι`. -/
theorem dense_span_mixedPiPlaceProd :
    Dense (Submodule.span ℂ (range fun p : ({w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ)) ×
      ({w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)) ↦ mixedPiPlaceProd p.1 p.2) :
        Set 𝓢(ι → mixedSpace K, ℂ)) := by
  have hv := dense_span_image2_prodSMul
    (dense_span_range_piProd (ι → ℝ) {w : InfinitePlace K // IsReal w})
    (dense_span_range_piProd (ι → ℂ) {w : InfinitePlace K // IsComplex w})
  rw [image2_range] at hv
  refine ((compCLMOfContinuousLinearEquiv_surjective ℂ (mixedPiEquiv K ι) (F := ℂ)).denseRange
    |>.dense_span_range_comp (ContinuousLinearMap.continuous _) hv).mono (Submodule.span_mono ?_)
  -- Each generator is `mixedPiPlaceProd p.1 p.2`, by the definition of `mixedPiPlaceProd`.
  rintro _ ⟨p, rfl⟩
  exact ⟨p, by simp [mixedPiPlaceProd]⟩

open scoped Classical in
/-- The tensor `φ ⊗ g` with a fixed function `g` on `𝔸_f^ι`, as a linear map of `φ`. -/
private def adelePiTensorLinearMap (g : (ι → 𝔸f) → ℂ) :
    𝓢(ι → mixedSpace K, ℂ) →ₗ[ℂ] (ι → 𝔸[K]) → ℂ where
  toFun φ := adelePiTensor K φ g
  map_add' φ ψ := adelePiTensor_add φ ψ g
  map_smul' c φ := adelePiTensor_smul c φ g

open scoped Classical in
/-- **Uniqueness at a fixed finite level.** Let `T₁` and `T₂` be linear maps on `S(𝔸_K^ι)` with
values in a Hausdorff space, and `g` a function on `𝔸_f^ι` with `φ ⊗ g ∈ S(𝔸_K^ι)` for every
Schwartz function `φ` on `K_∞^ι`. If `φ ↦ Tⱼ (φ ⊗ g)` is continuous and `T₁` and `T₂` agree on
`φ ⊗ g` whenever `φ` is a product `mixedPiPlaceProd f g'` over the infinite places, then they agree
on `φ ⊗ g` for every `φ`. -/
theorem adelePiSchwartzBruhat_linearMap_tensor_eq {G : Type*} [AddCommMonoid G] [Module ℂ G]
    [TopologicalSpace G] [T2Space G] {T₁ T₂ : adelePiSchwartzBruhat K ι →ₗ[ℂ] G}
    {g : (ι → 𝔸f) → ℂ} (hg : ∀ φ, adelePiTensor K φ g ∈ adelePiSchwartzBruhat K ι)
    (hT₁ : Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦ T₁ ⟨_, hg φ⟩)
    (hT₂ : Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦ T₂ ⟨_, hg φ⟩)
    (h : ∀ (f : {w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ))
      (g' : {w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)),
        T₁ ⟨_, hg (mixedPiPlaceProd f g')⟩ = T₂ ⟨_, hg (mixedPiPlaceProd f g')⟩)
    (φ : 𝓢(ι → mixedSpace K, ℂ)) : T₁ ⟨_, hg φ⟩ = T₂ ⟨_, hg φ⟩ := by
  -- Both sides are continuous linear in `φ`.
  let Φ : 𝓢(ι → mixedSpace K, ℂ) →ₗ[ℂ] adelePiSchwartzBruhat K ι :=
    LinearMap.codRestrict _ (adelePiTensorLinearMap g) hg
  have hΦ := Continuous.ext_on (dense_span_mixedPiPlaceProd K ι) hT₁ hT₂
    (f := T₁ ∘ₗ Φ) (g := T₂ ∘ₗ Φ) (LinearMap.eqOn_span' ?_)
  · exact congr($hΦ φ)
  · rintro _ ⟨p, rfl⟩
    exact h p.1 p.2

open scoped Classical in
/-- **Uniqueness on products over the places.** Let `T₁` and `T₂` be linear maps on `S(𝔸_K^ι)`
with values in a Hausdorff space, such that for every family `g` of locally constant compactly
supported functions on `𝔸_f`, `φ ↦ Tⱼ (φ ⊗ ∏ᵢ gᵢ)` is continuous on the Schwartz space of
`K_∞^ι`. If `T₁` and `T₂` agree on the tensors `φ ⊗ ∏ᵢ gᵢ` whose archimedean factor `φ` is a
product `mixedPiPlaceProd f g'` over the infinite places, then `T₁ = T₂`. -/
theorem adelePiSchwartzBruhat_linearMap_ext {G : Type*} [AddCommMonoid G] [Module ℂ G]
    [TopologicalSpace G] [T2Space G] {T₁ T₂ : adelePiSchwartzBruhat K ι →ₗ[ℂ] G}
    (hT₁ : ∀ (g : ι → 𝔸f → ℂ) (hg : ∀ i, IsLocallyConstant (g i))
      (hgc : ∀ i, HasCompactSupport (g i)), Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦
        T₁ ⟨_, adelePiTensor_prod_mem_adelePiSchwartzBruhat φ hg hgc⟩)
    (hT₂ : ∀ (g : ι → 𝔸f → ℂ) (hg : ∀ i, IsLocallyConstant (g i))
      (hgc : ∀ i, HasCompactSupport (g i)), Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦
        T₂ ⟨_, adelePiTensor_prod_mem_adelePiSchwartzBruhat φ hg hgc⟩)
    (h : ∀ (f : {w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ))
      (g' : {w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)) (g : ι → 𝔸f → ℂ)
      (hg : ∀ i, IsLocallyConstant (g i)) (hgc : ∀ i, HasCompactSupport (g i)),
        T₁ ⟨_, adelePiTensor_prod_mem_adelePiSchwartzBruhat (mixedPiPlaceProd f g') hg hgc⟩ =
          T₂ ⟨_, adelePiTensor_prod_mem_adelePiSchwartzBruhat (mixedPiPlaceProd f g') hg hgc⟩) :
    T₁ = T₂ := by
  ext ⟨F, hF⟩
  induction hF using adelePiSchwartzBruhat_induction with
  | tensor φ g hg hgc =>
    exact adelePiSchwartzBruhat_linearMap_tensor_eq
      (fun φ ↦ adelePiTensor_prod_mem_adelePiSchwartzBruhat φ hg hgc) (hT₁ g hg hgc)
      (hT₂ g hg hgc) (fun f g' ↦ h f g' g hg hgc) φ
  | zero =>
    rw [(Submodule.mk_eq_zero _ _).2 rfl, map_zero, map_zero]
  | add F₁ F₂ hF₁ hF₂ h₁ h₂ =>
    have hadd : (⟨F₁ + F₂, add_mem hF₁ hF₂⟩ : adelePiSchwartzBruhat K ι) =
        ⟨F₁, hF₁⟩ + ⟨F₂, hF₂⟩ :=
      Subtype.ext (Submodule.coe_add (⟨F₁, hF₁⟩ : adelePiSchwartzBruhat K ι) ⟨F₂, hF₂⟩).symm
    rw [hadd, map_add, map_add, h₁, h₂]
  | smul c F hF h' =>
    have hsmul : (⟨c • F, Submodule.smul_mem _ c hF⟩ : adelePiSchwartzBruhat K ι) =
        c • ⟨F, hF⟩ :=
      Subtype.ext (Submodule.coe_smul c (⟨F, hF⟩ : adelePiSchwartzBruhat K ι)).symm
    rw [hsmul, map_smul, map_smul, h']


open scoped Classical in
open IsDedekindDomain.FiniteAdeleRing in
/-- **Uniqueness on tensors over the places.** Let `T₁` and `T₂` be linear maps on `S(𝔸_K^ι)`
with values in a Hausdorff space, such that for all finite ideles `tᵢ` and finite adeles `yᵢ`,
`φ ↦ Tⱼ (φ ⊗ ∏ᶠ v, f_v)` is continuous on the Schwartz space of `K_∞^ι`, where `f_v` is the
indicator of the box `∏ᵢ (yᵢ,v + tᵢ,v O_v)` in `K_v^ι`. If `T₁` and `T₂` agree on these tensors
whenever `φ` is a product `mixedPiPlaceProd f g` over the infinite places, then `T₁ = T₂`. -/
theorem adelePiSchwartzBruhat_linearMap_ext_finprod {G : Type*} [AddCommMonoid G] [Module ℂ G]
    [TopologicalSpace G] [T2Space G] {T₁ T₂ : adelePiSchwartzBruhat K ι →ₗ[ℂ] G}
    (hT₁ : ∀ (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f), Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦
      T₁ ⟨_, adelePiTensor_localCoset_mem_adelePiSchwartzBruhat φ t y⟩)
    (hT₂ : ∀ (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f), Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦
      T₂ ⟨_, adelePiTensor_localCoset_mem_adelePiSchwartzBruhat φ t y⟩)
    (h : ∀ (f : {w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ))
      (g : {w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)) (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f),
        T₁ ⟨_, adelePiTensor_localCoset_mem_adelePiSchwartzBruhat (mixedPiPlaceProd f g) t y⟩ =
          T₂ ⟨_, adelePiTensor_localCoset_mem_adelePiSchwartzBruhat (mixedPiPlaceProd f g) t y⟩) :
    T₁ = T₂ := by
  refine LinearMap.ext_on (s := (↑) ⁻¹' {F | ∃ (φ : 𝓢(ι → mixedSpace K, ℂ)) (t : ι → (𝔸f)ˣ)
    (y : ι → 𝔸f), F = adelePiTensor K φ fun b ↦ ∏ᶠ v,
      ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ b i v}) ?_ ?_
  · rw [adelePiSchwartzBruhat_eq_span_finprod K ι]
    exact Submodule.span_span_coe_preimage
  · rintro ⟨_, -⟩ ⟨φ, t, y, rfl⟩
    exact adelePiSchwartzBruhat_linearMap_tensor_eq
      (fun φ ↦ adelePiTensor_localCoset_mem_adelePiSchwartzBruhat φ t y)
      (hT₁ t y) (hT₂ t y) (fun f g ↦ h f g t y) φ

end TauCeti.GlobalNumberFields
