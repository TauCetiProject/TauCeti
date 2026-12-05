/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor.SchwartzBruhat
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Density
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Places

/-!
# Tensors over the places in `S(V_𝔸)`

Let `K` be a number field and `V` a finite-dimensional `K`-vector space with `V_𝔸 = 𝔸 ⊗[K] V`.
For a basis `b` of `V`, write `x ↦ (xᵢ)ᵢ` for the coordinates `(b.baseChange 𝔸).equivFun` on
`V_𝔸`. Reading functions in these coordinates is a linear isomorphism
`S(V_𝔸) ≃ S(𝔸_K^ι)` (`adeleTensorSchwartzBruhatEquivPi`), so the results on `S(𝔸_K^ι)` carry over.

A tensor over the places in the coordinates of `b` is a function
`x ↦ φ (x_∞) ∏ᶠ v, f_v (x_v)`, with `φ` Schwartz on `K_∞^ι` and `f_v` the indicator of a compact
open box `∏ᵢ (yᵢ,v + tᵢ,v O_v)` in `K_v^ι`; here `f_v` is the indicator of `O_v^ι` for all but
finitely many `v`. These tensors span `S(V_𝔸)` (`adeleTensorSchwartzBruhat_eq_span_finprod`).

For the inductive limit topology on `S(V_𝔸)`, which is not constructed here, a linear map `T` is
continuous exactly when `φ ↦ T (φ ⊗ ∏ᶠ v, f_v)` is continuous on `𝓢(K_∞^ι)` for each such family
of boxes. Two linear maps with this property which agree on the tensors whose archimedean factor
is a product `∏_{w real} f_w (x_w) * ∏_{w complex} g_w (x_w)` over the infinite places
(`mixedPiPlaceProd`) are equal (`adeleTensorSchwartzBruhat_linearMap_ext`): the finite combinations
of tensors `⊗_v f_v` over all the places are dense in `S(V_𝔸)`. The same holds on `S(𝔸_K^ι)`
(`adelePiSchwartzBruhat_linearMap_ext_finprod`).

## Main declarations

* `TauCeti.GlobalNumberFields.adeleTensorSchwartzBruhatEquivPi`: `S(V_𝔸) ≃ S(𝔸_K^ι)` in the
  coordinates of a basis of `V`.
* `TauCeti.GlobalNumberFields.adeleTensorSchwartzBruhat_eq_span_finprod`: `S(V_𝔸)` is spanned by
  the tensors over the places in the coordinates of any basis.
* `TauCeti.GlobalNumberFields.adelePiSchwartzBruhat_linearMap_ext_finprod`,
  `TauCeti.GlobalNumberFields.adeleTensorSchwartzBruhat_linearMap_ext`: a linear map on
  `S(𝔸_K^ι)` or `S(V_𝔸)` which is continuous in the archimedean factor at each finite level is
  determined by its values on the tensors `⊗_v f_v` over all the places.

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

/-! ### Products over all the places in `S(𝔸_K^ι)` -/

open scoped Classical in
/-- **Uniqueness on tensors over the places.** Let `T₁` and `T₂` be linear maps on `S(𝔸_K^ι)`
with values in a Hausdorff space, such that for all finite ideles `tᵢ` and finite adeles `yᵢ`,
`φ ↦ Tⱼ (φ ⊗ ∏ᶠ v, f_v)` is continuous on the Schwartz space of `K_∞^ι`, where `f_v` is the
indicator of the box `∏ᵢ (yᵢ,v + tᵢ,v O_v)` in `K_v^ι`. If `T₁` and `T₂` agree on these tensors
whenever `φ` is a product `mixedPiPlaceProd f g` over the infinite places, then `T₁ = T₂`. -/
theorem adelePiSchwartzBruhat_linearMap_ext_finprod {G : Type*} [AddCommMonoid G] [Module ℂ G]
    [TopologicalSpace G] [T2Space G] {T₁ T₂ : adelePiSchwartzBruhat K ι →ₗ[ℂ] G}
    (hT₁ : ∀ (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f), Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦
      T₁ ⟨adelePiTensor K φ fun b ↦ ∏ᶠ v,
        ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ b i v,
        adelePiSchwartzBruhat_eq_span_finprod K ι ▸ Submodule.subset_span ⟨φ, t, y, rfl⟩⟩)
    (hT₂ : ∀ (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f), Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦
      T₂ ⟨adelePiTensor K φ fun b ↦ ∏ᶠ v,
        ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ b i v,
        adelePiSchwartzBruhat_eq_span_finprod K ι ▸ Submodule.subset_span ⟨φ, t, y, rfl⟩⟩)
    (h : ∀ (f : {w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ))
      (g : {w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)) (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f),
        T₁ ⟨adelePiTensor K (mixedPiPlaceProd f g) fun b ↦ ∏ᶠ v,
          ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ b i v,
          adelePiSchwartzBruhat_eq_span_finprod K ι ▸ Submodule.subset_span ⟨_, t, y, rfl⟩⟩ =
        T₂ ⟨adelePiTensor K (mixedPiPlaceProd f g) fun b ↦ ∏ᶠ v,
          ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ b i v,
          adelePiSchwartzBruhat_eq_span_finprod K ι ▸ Submodule.subset_span ⟨_, t, y, rfl⟩⟩) :
    T₁ = T₂ := by
  refine LinearMap.ext_on (s := (↑) ⁻¹' {F | ∃ (φ : 𝓢(ι → mixedSpace K, ℂ)) (t : ι → (𝔸f)ˣ)
    (y : ι → 𝔸f), F = adelePiTensor K φ fun b ↦ ∏ᶠ v,
      ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ b i v}) ?_ ?_
  · rw [adelePiSchwartzBruhat_eq_span_finprod K ι]
    exact Submodule.span_span_coe_preimage
  · rintro ⟨_, -⟩ ⟨φ, t, y, rfl⟩
    exact adelePiSchwartzBruhat_linearMap_tensor_eq
      (fun φ ↦ adelePiSchwartzBruhat_eq_span_finprod K ι ▸ Submodule.subset_span ⟨φ, t, y, rfl⟩)
      (hT₁ t y) (hT₂ t y) (fun f g ↦ h f g t y) φ

/-! ### Transport to `S(V_𝔸)` -/

/-- A Schwartz–Bruhat function on `𝔸_K^ι` read in the coordinates of a basis `b` of `V`, that is
composed with `(b.baseChange 𝔸).equivFun`, lies in `S(V_𝔸)`. -/
theorem comp_baseChange_equivFun_mem_adeleTensorSchwartzBruhat (b : Basis ι K V)
    {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι) :
    f ∘ (b.baseChange 𝔸[K]).equivFun ∈ adeleTensorSchwartzBruhat K V := by
  rw [mem_adeleTensorSchwartzBruhat_iff b]
  convert hf using 1
  funext x
  simp only [comp_apply, LinearEquiv.apply_symm_apply]

variable (V) in
/-- **`S(V_𝔸) ≃ S(𝔸_K^ι)` in coordinates**: for a basis `b` of `V`, reading functions in the
coordinates of `b.baseChange 𝔸`, `f ↦ f ∘ (b.baseChange 𝔸).equivFun.symm`, is a linear isomorphism
from `S(V_𝔸)` onto `S(𝔸_K^ι)`. -/
def adeleTensorSchwartzBruhatEquivPi (b : Basis ι K V) :
    adeleTensorSchwartzBruhat K V ≃ₗ[ℂ] adelePiSchwartzBruhat K ι where
  toFun f := ⟨f ∘ (b.baseChange 𝔸[K]).equivFun.symm,
    (mem_adeleTensorSchwartzBruhat_iff b).1 f.property⟩
  invFun f := ⟨f ∘ (b.baseChange 𝔸[K]).equivFun,
    comp_baseChange_equivFun_mem_adeleTensorSchwartzBruhat b f.property⟩
  -- Sums and scalar multiples of functions are computed pointwise.
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext <| funext fun x ↦ by
    simp only [comp_apply, LinearEquiv.symm_apply_apply]
  right_inv f := Subtype.ext <| funext fun x ↦ by
    simp only [comp_apply, LinearEquiv.apply_symm_apply]

@[simp]
theorem coe_adeleTensorSchwartzBruhatEquivPi_apply (b : Basis ι K V)
    (f : adeleTensorSchwartzBruhat K V) :
    (adeleTensorSchwartzBruhatEquivPi V b f : (ι → 𝔸[K]) → ℂ) =
      f ∘ (b.baseChange 𝔸[K]).equivFun.symm :=
  (rfl)

@[simp]
theorem coe_adeleTensorSchwartzBruhatEquivPi_symm_apply (b : Basis ι K V)
    (f : adelePiSchwartzBruhat K ι) :
    ((adeleTensorSchwartzBruhatEquivPi V b).symm f : 𝔸[K] ⊗[K] V → ℂ) =
      f ∘ (b.baseChange 𝔸[K]).equivFun :=
  (rfl)

/-- **`S(V_𝔸)` in coordinates**: for a basis `b` of `V`, `S(V_𝔸)` is the image of `S(𝔸_K^ι)`
under `f ↦ f ∘ (b.baseChange 𝔸).equivFun`. -/
theorem adeleTensorSchwartzBruhat_eq_map (b : Basis ι K V) :
    adeleTensorSchwartzBruhat K V = (adelePiSchwartzBruhat K ι).map
      (LinearMap.funLeft ℂ ℂ (b.baseChange 𝔸[K]).equivFun) := by
  refine Submodule.ext fun f ↦ ⟨fun hf ↦ ⟨f ∘ (b.baseChange 𝔸[K]).equivFun.symm,
    (mem_adeleTensorSchwartzBruhat_iff b).1 hf, funext fun x ↦ ?_⟩, ?_⟩
  · simp only [LinearMap.funLeft_apply, comp_apply, LinearEquiv.symm_apply_apply]
  · rintro ⟨F, hF, rfl⟩
    convert comp_baseChange_equivFun_mem_adeleTensorSchwartzBruhat b hF using 1
    funext x
    simp only [LinearMap.funLeft_apply, comp_apply]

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
        adeleTensorSchwartzBruhat_eq_span_finprod b ▸ Submodule.subset_span ⟨φ, t, y, rfl⟩⟩)
    (hT₂ : ∀ (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f), Continuous fun φ : 𝓢(ι → mixedSpace K, ℂ) ↦
      T₂ ⟨(adelePiTensor K φ fun x ↦ ∏ᶠ v,
        ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ x i v) ∘
          (b.baseChange 𝔸[K]).equivFun,
        adeleTensorSchwartzBruhat_eq_span_finprod b ▸ Submodule.subset_span ⟨φ, t, y, rfl⟩⟩)
    (h : ∀ (f : {w : InfinitePlace K // IsReal w} → 𝓢(ι → ℝ, ℂ))
      (g : {w : InfinitePlace K // IsComplex w} → 𝓢(ι → ℂ, ℂ)) (t : ι → (𝔸f)ˣ) (y : ι → 𝔸f),
        T₁ ⟨(adelePiTensor K (mixedPiPlaceProd f g) fun x ↦ ∏ᶠ v,
          ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ x i v) ∘
            (b.baseChange 𝔸[K]).equivFun,
          adeleTensorSchwartzBruhat_eq_span_finprod b ▸ Submodule.subset_span ⟨_, t, y, rfl⟩⟩ =
        T₂ ⟨(adelePiTensor K (mixedPiPlaceProd f g) fun x ↦ ∏ᶠ v,
          ((univ : Set ι).pi fun i ↦ localCoset (t i) (y i) v).indicator 1 fun i ↦ x i v) ∘
            (b.baseChange 𝔸[K]).equivFun,
          adeleTensorSchwartzBruhat_eq_span_finprod b ▸ Submodule.subset_span ⟨_, t, y, rfl⟩⟩) :
    T₁ = T₂ := by
  set E := adeleTensorSchwartzBruhatEquivPi V b
  -- `E.symm` sends `F ∈ S(𝔸_K^ι)` to `F ∘ (b.baseChange 𝔸).equivFun` by definition, so the
  -- hypotheses on `Tⱼ` are those of the result on `S(𝔸_K^ι)` for `Tⱼ ∘ E.symm`.
  have hE : T₁ ∘ₗ E.symm.toLinearMap = T₂ ∘ₗ E.symm.toLinearMap :=
    adelePiSchwartzBruhat_linearMap_ext_finprod hT₁ hT₂ h
  ext f
  simpa using congr($hE (E f))

end TauCeti.GlobalNumberFields
