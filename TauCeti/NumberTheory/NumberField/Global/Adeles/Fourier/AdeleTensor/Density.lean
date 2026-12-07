/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Density

/-!
# Tensors over the places in `S(V_𝔸)`

Let `K` be a number field and `V` a finite-dimensional `K`-vector space with `V_𝔸 = 𝔸 ⊗[K] V`.
For a basis `b` of `V`, write `x ↦ (xᵢ)ᵢ` for the coordinates `(b.baseChange 𝔸).equivFun` on
`V_𝔸`. Reading functions in these coordinates is a linear isomorphism
`S(V_𝔸) ≃ S(𝔸_K^ι)` (`adeleTensorSchwartzBruhatEquivPi`), so the results on `S(𝔸_K^ι)` in
`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Density` carry over.

A tensor over the places in the coordinates of `b` is a function
`x ↦ φ (x_∞) ∏ᶠ v, f_v (x_v)`, with `φ` Schwartz on `K_∞^ι` and `f_v` the indicator of a compact
open box `∏ᵢ (yᵢ,v + tᵢ,v O_v)` in `K_v^ι`; here `f_v` is the indicator of `O_v^ι` for all but
finitely many `v`. These tensors span `S(V_𝔸)` (`adeleTensorSchwartzBruhat_eq_span_finprod`).

For the inductive limit topology on `S(V_𝔸)`, which is not constructed here, a linear map `T` is
continuous exactly when `φ ↦ T (φ ⊗ ∏ᶠ v, f_v)` is continuous on `𝓢(K_∞^ι)` for each such family
of boxes. Two linear maps with this property which agree on the tensors whose archimedean factor
is a product `∏_{w real} f_w (x_w) * ∏_{w complex} g_w (x_w)` over the infinite places
(`mixedPiPlaceProd`) are equal (`adeleTensorSchwartzBruhat_linearMap_ext`): the finite combinations
of tensors `⊗_v f_v` over all the places are dense in `S(V_𝔸)`. This is
`adelePiSchwartzBruhat_linearMap_ext_finprod` on `S(𝔸_K^ι)`, transported along
`adeleTensorSchwartzBruhatEquivPi`.

## Main declarations

* `TauCeti.GlobalNumberFields.adeleTensorSchwartzBruhat_eq_span_finprod`: `S(V_𝔸)` is spanned by
  the tensors over the places in the coordinates of any basis.
* `TauCeti.GlobalNumberFields.adeleTensorSchwartzBruhat_linearMap_ext`: a linear map on `S(V_𝔸)`
  which is continuous in the archimedean factor at each finite level is determined by its values on
  the tensors `⊗_v f_v` over all the places.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §§3.2, 4.1.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Module NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set Function
open scoped NumberField.AdeleRing TensorProduct SchwartzMap

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {ι : Type*} [Fintype ι]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

open scoped Classical in
/-- **`S(V_𝔸)` is spanned by tensors over the places.** For a basis `b` of `V`, the
Schwartz–Bruhat space `S(V_𝔸)` is the `ℂ`-span of the functions `F ∘ (b.baseChange 𝔸).equivFun`
with `F (x) = φ (x_∞) ∏ᶠ v, f_v (x_v)` on `𝔸_K^ι`, `φ` Schwartz on `K_∞^ι` and `f_v` the indicator
of the box `∏ᵢ (yᵢ,v + tᵢ,v O_v)` in `K_v^ι`, for finite ideles `tᵢ` and finite adeles `yᵢ`. -/
theorem adeleTensorSchwartzBruhat_eq_span_finprod (b : Basis ι K V) :
    adeleTensorSchwartzBruhat K V = Submodule.span ℂ {f | ∃ (φ : 𝓢(ι → mixedSpace K, ℂ))
      (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f), f = (adelePiTensor K φ fun x ↦ ∏ᶠ v,
        ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ x i v) ∘
          (b.baseChange 𝔸[K]).equivFun} := by
  rw [adeleTensorSchwartzBruhat_eq_map b, adelePiSchwartzBruhat_eq_span_finprod K ι,
    Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨_, ⟨φ, t, y, rfl⟩, rfl⟩
    exact ⟨φ, t, y, funext fun x ↦ LinearMap.funLeft_apply _ _ _ _ x⟩
  · rintro ⟨φ, t, y, rfl⟩
    exact ⟨_, ⟨φ, t, y, rfl⟩, funext fun x ↦ LinearMap.funLeft_apply _ _ _ _ x⟩

open scoped Classical in
/-- **Uniqueness on tensors over the places in `S(V_𝔸)`.** Let `b` be a basis of `V` and let `T₁`
and `T₂` be linear maps on `S(V_𝔸)` with values in a Hausdorff space, such that for all finite
ideles `tᵢ` and finite adeles `yᵢ`, `φ ↦ Tⱼ ((φ ⊗ ∏ᶠ v, f_v) ∘ (b.baseChange 𝔸).equivFun)` is
continuous on the Schwartz space of `K_∞^ι`, where `f_v` is the indicator of the box
`∏ᵢ (yᵢ,v + tᵢ,v O_v)` in `K_v^ι`. If `T₁` and `T₂` agree on these functions whenever `φ` is a
product `mixedPiPlaceProd f g` over the infinite places, then `T₁ = T₂`. -/
theorem adeleTensorSchwartzBruhat_linearMap_ext (b : Basis ι K V) {G : Type*} [AddCommMonoid G]
    [Module ℂ G] [TopologicalSpace G] [T2Space G]
    {T₁ T₂ : adeleTensorSchwartzBruhat K V →ₗ[ℂ] G}
    (hT₁ : ∀ (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f), Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦
      T₁ ⟨(adelePiTensor K φ fun x ↦ ∏ᶠ v,
        ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ x i v) ∘
          (b.baseChange 𝔸[K]).equivFun,
        comp_baseChange_equivFun_mem_adeleTensorSchwartzBruhat b
          (adelePiTensor_localCoset_mem_adelePiSchwartzBruhat φ t y)⟩)
    (hT₂ : ∀ (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f), Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦
      T₂ ⟨(adelePiTensor K φ fun x ↦ ∏ᶠ v,
        ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ x i v) ∘
          (b.baseChange 𝔸[K]).equivFun,
        comp_baseChange_equivFun_mem_adeleTensorSchwartzBruhat b
          (adelePiTensor_localCoset_mem_adelePiSchwartzBruhat φ t y)⟩)
    (h : ∀ (f : {w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ))
      (g : {w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)) (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f),
        T₁ ⟨(adelePiTensor K (mixedPiPlaceProd f g) fun x ↦ ∏ᶠ v,
          ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ x i v) ∘
            (b.baseChange 𝔸[K]).equivFun,
          comp_baseChange_equivFun_mem_adeleTensorSchwartzBruhat b
            (adelePiTensor_localCoset_mem_adelePiSchwartzBruhat _ t y)⟩ =
        T₂ ⟨(adelePiTensor K (mixedPiPlaceProd f g) fun x ↦ ∏ᶠ v,
          ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ x i v) ∘
            (b.baseChange 𝔸[K]).equivFun,
          comp_baseChange_equivFun_mem_adeleTensorSchwartzBruhat b
            (adelePiTensor_localCoset_mem_adelePiSchwartzBruhat _ t y)⟩) :
    T₁ = T₂ := by
  set E := adeleTensorSchwartzBruhatEquivPi V b
  -- `E.symm` sends `F ∈ S(𝔸_K^ι)` to `F ∘ (b.baseChange 𝔸).equivFun`, so the hypotheses on `Tⱼ`
  -- are those of the result on `S(𝔸_K^ι)` for `Tⱼ ∘ E.symm`.
  have hEs (F : (ι → 𝔸[K]) → ℂ) (hF : F ∈ adelePiSchwartzBruhat K ι) : E.symm ⟨F, hF⟩ =
      ⟨F ∘ (b.baseChange 𝔸[K]).equivFun,
        comp_baseChange_equivFun_mem_adeleTensorSchwartzBruhat b hF⟩ :=
    Subtype.ext (coe_adeleTensorSchwartzBruhatEquivPi_symm_apply b _)
  have hE : T₁ ∘ₗ E.symm.toLinearMap = T₂ ∘ₗ E.symm.toLinearMap := by
    refine adelePiSchwartzBruhat_linearMap_ext_finprod ?_ ?_ ?_ <;>
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hEs]
  ext f
  simpa using congr($hE (E f))

end TauCeti.GlobalNumberFields
