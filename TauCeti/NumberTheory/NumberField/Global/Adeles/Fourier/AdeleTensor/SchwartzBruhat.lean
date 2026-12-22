/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Dual.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Tower
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Haar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Pi

/-!
# Schwartz–Bruhat functions on an adelic vector space and Fourier inversion

Let `K` be a number field with adele ring `𝔸` and standard character `ψ` (`adeleAddChar K`), and
let `V` be a finite-dimensional `K`-vector space with `V_𝔸 = 𝔸 ⊗[K] V`. This file defines the
**Schwartz–Bruhat space** `S(V_𝔸)` (`adeleTensorSchwartzBruhat K V`) as the functions on `V_𝔸`
whose reading in the coordinates of `Module.finBasis K V` lies in `S(𝔸^n)`
(`adelePiSchwartzBruhat`). Since `S(𝔸^n)` is stable under `𝔸`-linear isomorphisms
(`comp_linearEquiv_mem_adelePiSchwartzBruhat`), the coordinates of any basis can be used instead
(`mem_adeleTensorSchwartzBruhat_iff`): the space does not depend on the basis, reading functions
in the coordinates of a basis is a linear isomorphism `S(V_𝔸) ≃ S(𝔸^ι)`
(`adeleTensorSchwartzBruhatEquivPi`), and composing with an `𝔸`-linear isomorphism `V_𝔸 ≃ W_𝔸`
carries `S(W_𝔸)` onto `S(V_𝔸)` (`comp_linearEquiv_mem_adeleTensorSchwartzBruhat_iff`). More
generally `S(V_𝔸)` pulls back into `S(W_𝔸)` along every `𝔸`-linear map `W_𝔸 → V_𝔸` with an
`𝔸`-linear left inverse (`comp_linearMap_mem_adeleTensorSchwartzBruhat`, from
`comp_linearMap_mem_adelePiSchwartzBruhat`), for instance along the base change of an injective
`K`-linear map `W → V` (`comp_baseChange_mem_adeleTensorSchwartzBruhat`). In particular the
restriction of `f ∈ S(V_𝔸)` to `W_𝔸` for a subspace `W ⊆ V` lies in `S(W_𝔸)`
(`comp_baseChange_subtype_mem_adeleTensorSchwartzBruhat`).

For a nondegenerate bilinear form `B` on `V`, the transform for the pairing `ψ (B_𝔸 (·, ·))` and the
self-dual measure `dx = adeleTensorSelfDualHaar K V` is Mathlib's

`f̂ (y) = VectorFourier.fourierIntegral ψ dx B_𝔸 f y = ∫ ψ (-B_𝔸 x y) f x dx`.

For a basis `b` and its `B`-dual basis `c`, `B_𝔸 x y = ∑ᵢ xᵢ yᵢ` with `xᵢ` the coordinates of `x`
in `c` and `yᵢ` those of `y` in `b`, and `dx` is the product of the self-dual measures in the
coordinates of `c`. So `f̂` read in the coordinates of `b` is the transform `adelePiFourier` of `f`
read in the coordinates of `c` (`fourierIntegral_baseChange_eq_adelePiFourier`). Hence `f̂` lies in
`S(V_𝔸)` (`fourierIntegral_mem_adeleTensorSchwartzBruhat`). Every basis `c` is the `B`-dual basis of
its `B.flip`-dual basis `b`, and `b` is the `B`-dual basis of its `B.flip`-dual basis `b'`; applying
this twice and the inversion formula `adelePiFourier_adelePiFourier` on `S(𝔸^n)` gives
`f̂̂ (x) = f (-τ x)` on all of `S(V_𝔸)`, where `B (τ x) y = B y x`
(`fourierIntegral_fourierIntegral_baseChange_of_transpose`).

Products `x ↦ ∏ᵢ gᵢ (xᵢ)` of functions `gᵢ ∈ S(𝔸)` in the coordinates of a basis lie in `S(V_𝔸)`
(`prod_baseChange_mem_adeleTensorSchwartzBruhat`, from `prod_mem_adelePiSchwartzBruhat`), so
inversion holds for them (`fourierIntegral_fourierIntegral_prod_baseChange_of_transpose`).

## Main definitions

* `TauCeti.GlobalNumberFields.adeleTensorSchwartzBruhat`: the Schwartz–Bruhat space `S(V_𝔸)`.

## Main results

* `TauCeti.GlobalNumberFields.mem_adeleTensorSchwartzBruhat_iff`: membership in `S(V_𝔸)` in the
  coordinates of any basis of `V`.
* `TauCeti.GlobalNumberFields.prod_baseChange_mem_adeleTensorSchwartzBruhat`: for `gᵢ ∈ S(𝔸)` and
  a basis of `V`, the product `x ↦ ∏ᵢ gᵢ (xᵢ)` in its coordinates lies in `S(V_𝔸)`.
* `TauCeti.GlobalNumberFields.adeleTensorSchwartzBruhatEquivPi`,
  `TauCeti.GlobalNumberFields.adeleTensorSchwartzBruhat_eq_map`: `S(V_𝔸) ≃ S(𝔸^ι)` in the
  coordinates of a basis of `V`, and `S(V_𝔸)` as the image of `S(𝔸^ι)`.
* `TauCeti.GlobalNumberFields.comp_linearEquiv_mem_adeleTensorSchwartzBruhat_iff`: `S(V_𝔸)` is
  carried to `S(W_𝔸)` by `𝔸`-linear isomorphisms `V_𝔸 ≃ W_𝔸`.
* `TauCeti.GlobalNumberFields.comp_linearMap_mem_adeleTensorSchwartzBruhat`,
  `TauCeti.GlobalNumberFields.comp_baseChange_mem_adeleTensorSchwartzBruhat`: `S(V_𝔸)` pulls back
  into `S(W_𝔸)` along `𝔸`-linear split injections `W_𝔸 → V_𝔸` and along base changes of injective
  `K`-linear maps `W → V`.
* `TauCeti.GlobalNumberFields.comp_baseChange_subtype_mem_adeleTensorSchwartzBruhat`: restriction
  to `W_𝔸` for a subspace `W ⊆ V` preserves the Schwartz–Bruhat class.
* `TauCeti.GlobalNumberFields.continuous_of_mem_adeleTensorSchwartzBruhat`,
  `TauCeti.GlobalNumberFields.integrable_of_mem_adeleTensorSchwartzBruhat`: functions in `S(V_𝔸)`
  are continuous and integrable for the self-dual measure.
* `TauCeti.GlobalNumberFields.integrable_comp_equivFun_symm_iff`: integrability for the self-dual
  measure in the coordinates of any basis of `V`.
* `TauCeti.GlobalNumberFields.fourierIntegral_baseChange_eq_adelePiFourier`: the transform in the
  coordinates of a basis and its `B`-dual basis.
* `TauCeti.GlobalNumberFields.fourierIntegral_mem_adeleTensorSchwartzBruhat`: the transform
  preserves `S(V_𝔸)`.
* `TauCeti.GlobalNumberFields.fourierIntegral_fourierIntegral_baseChange_of_transpose`:
  `f̂̂ (x) = f (-τ x)` on `S(V_𝔸)`, with the symmetric and alternating cases `..._of_isSymm` and
  `..._of_isAlt`.
* `TauCeti.GlobalNumberFields.fourierIntegral_fourierIntegral_prod_baseChange_of_transpose`:
  `f̂̂ (x) = f (-τ x)` for a product `f` of adelic Schwartz–Bruhat functions in the coordinates of
  any basis, with the symmetric and alternating cases `..._of_isSymm` and `..._of_isAlt`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

noncomputable section

open Function Module MeasureTheory Measure NumberField
open scoped NumberField.AdeleRing TensorProduct

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {ι : Type*} [Fintype ι]

variable (K V) in
/-- **The Schwartz–Bruhat space `S(V_𝔸)`** of `V_𝔸 = 𝔸 ⊗[K] V`: the functions whose reading in the
coordinates of `Module.finBasis K V` lies in `S(𝔸^n)`. The coordinates of any other basis give the
same space (`mem_adeleTensorSchwartzBruhat_iff`). -/
def adeleTensorSchwartzBruhat : Submodule ℂ (𝔸[K] ⊗[K] V → ℂ) :=
  (adelePiSchwartzBruhat K (Fin (finrank K V))).comap
    (LinearMap.funLeft ℂ ℂ ((Module.finBasis K V).baseChange 𝔸[K]).equivFun.symm)

/-- **`S(V_𝔸)` does not depend on the basis**: `f ∈ S(V_𝔸)` exactly when `f` read in the coordinates
of the basis `b.baseChange 𝔸[K]`, with vectors `1 ⊗ b i`, lies in `S(𝔸^ι)`. -/
theorem mem_adeleTensorSchwartzBruhat_iff (b : Basis ι K V) {f : 𝔸[K] ⊗[K] V → ℂ} :
    f ∈ adeleTensorSchwartzBruhat K V ↔
      f ∘ (b.baseChange 𝔸[K]).equivFun.symm ∈ adelePiSchwartzBruhat K ι := by
  rw [adeleTensorSchwartzBruhat, Submodule.mem_comap]
  set e := ((Module.finBasis K V).baseChange 𝔸[K]).equivFun
  set T := (b.baseChange 𝔸[K]).equivFun.symm.trans e
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert comp_linearEquiv_mem_adelePiSchwartzBruhat T h using 1
    funext x
    simp [T]
  · convert comp_linearEquiv_mem_adelePiSchwartzBruhat T.symm h using 1
    funext x
    simp only [LinearMap.funLeft_apply, comp_apply, T, LinearEquiv.symm_trans_apply,
      LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]

/-- **Coordinate products are Schwartz–Bruhat**: for a basis `c` of `V` and `gᵢ ∈ S(𝔸)`, the
function `x ↦ ∏ᵢ gᵢ (xᵢ)`, with `xᵢ` the coordinates of `x` in `c.baseChange 𝔸[K]`, lies in
`S(V_𝔸)`. -/
theorem prod_baseChange_mem_adeleTensorSchwartzBruhat (c : Basis ι K V) {g : ι → 𝔸[K] → ℂ}
    (hg : ∀ i, g i ∈ adeleSchwartzBruhat K) :
    (fun x ↦ ∏ i, g i ((c.baseChange 𝔸[K]).equivFun x i)) ∈ adeleTensorSchwartzBruhat K V := by
  rw [mem_adeleTensorSchwartzBruhat_iff c]
  convert prod_mem_adelePiSchwartzBruhat hg using 1
  funext x
  simp

section Coordinates

/-- **`S(V_𝔸)` as a pullback in coordinates**: for a basis `b` of `V`, `S(V_𝔸)` is the preimage of
`S(𝔸_K^ι)` under `f ↦ f ∘ (b.baseChange 𝔸).equivFun.symm`. -/
private theorem adeleTensorSchwartzBruhat_eq_comap (b : Basis ι K V) :
    adeleTensorSchwartzBruhat K V = (adelePiSchwartzBruhat K ι).comap
      (LinearEquiv.funCongrLeft ℂ ℂ (b.baseChange 𝔸[K]).equivFun.symm.toEquiv : _ →ₗ[ℂ] _) :=
  Submodule.ext fun f ↦ by
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply]
    -- `LinearMap.funLeft ℂ ℂ e f` is `f ∘ e` by definition.
    exact mem_adeleTensorSchwartzBruhat_iff b

/-- A Schwartz–Bruhat function on `𝔸_K^ι` read in the coordinates of a basis `b` of `V`, that is
composed with `(b.baseChange 𝔸).equivFun`, lies in `S(V_𝔸)`. -/
theorem comp_baseChange_equivFun_mem_adeleTensorSchwartzBruhat (b : Basis ι K V)
    {f : (ι → 𝔸[K]) → ℂ} (hf : f ∈ adelePiSchwartzBruhat K ι) :
    f ∘ (b.baseChange 𝔸[K]).equivFun ∈ adeleTensorSchwartzBruhat K V := by
  rw [mem_adeleTensorSchwartzBruhat_iff b]
  convert hf using 1
  funext x
  simp only [comp_apply, LinearEquiv.apply_symm_apply]

/-- **`S(V_𝔸)` in coordinates**: for a basis `b` of `V`, `S(V_𝔸)` is the image of `S(𝔸_K^ι)`
under `f ↦ f ∘ (b.baseChange 𝔸).equivFun`. -/
theorem adeleTensorSchwartzBruhat_eq_map (b : Basis ι K V) :
    adeleTensorSchwartzBruhat K V = (adelePiSchwartzBruhat K ι).map
      (LinearMap.funLeft ℂ ℂ (b.baseChange 𝔸[K]).equivFun) := by
  rw [adeleTensorSchwartzBruhat_eq_comap b, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.funCongrLeft_symm]
  -- `funCongrLeft ℂ ℂ e` is `funLeft ℂ ℂ e` as a linear map, and `e.symm.toEquiv.symm` is `e`,
  -- both by definition.
  rfl

variable (V) in
/-- **`S(V_𝔸) ≃ S(𝔸_K^ι)` in coordinates**: for a basis `b` of `V`, reading functions in the
coordinates of `b.baseChange 𝔸`, `f ↦ f ∘ (b.baseChange 𝔸).equivFun.symm`, is a linear isomorphism
from `S(V_𝔸)` onto `S(𝔸_K^ι)`. -/
def adeleTensorSchwartzBruhatEquivPi (b : Basis ι K V) :
    adeleTensorSchwartzBruhat K V ≃ₗ[ℂ] adelePiSchwartzBruhat K ι :=
  (LinearEquiv.funCongrLeft ℂ ℂ (b.baseChange 𝔸[K]).equivFun.symm.toEquiv).ofSubmodules _ _ <| by
    rw [adeleTensorSchwartzBruhat_eq_comap b]
    exact Submodule.map_comap_eq_of_surjective (LinearEquiv.surjective _) _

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

end Coordinates

section Pullback

variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- **`S(V_𝔸)` pulls back along split injections**: for `𝔸`-linear maps `g : W_𝔸 → V_𝔸` and
`l : V_𝔸 → W_𝔸` with `l ∘ g = id` and `f ∈ S(V_𝔸)`, `f ∘ g ∈ S(W_𝔸)`. -/
theorem comp_linearMap_mem_adeleTensorSchwartzBruhat
    (g : (𝔸[K] ⊗[K] W) →ₗ[𝔸[K]] (𝔸[K] ⊗[K] V)) (l : (𝔸[K] ⊗[K] V) →ₗ[𝔸[K]] (𝔸[K] ⊗[K] W))
    (hlg : LeftInverse l g) {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    f ∘ g ∈ adeleTensorSchwartzBruhat K W := by
  rw [mem_adeleTensorSchwartzBruhat_iff (Module.finBasis K V)] at hf
  rw [mem_adeleTensorSchwartzBruhat_iff (Module.finBasis K W)]
  set e := ((Module.finBasis K V).baseChange 𝔸[K]).equivFun
  set e' := ((Module.finBasis K W).baseChange 𝔸[K]).equivFun
  convert comp_linearMap_mem_adelePiSchwartzBruhat (e.toLinearMap ∘ₗ g ∘ₗ e'.symm.toLinearMap)
    (e'.toLinearMap ∘ₗ l ∘ₗ e.symm.toLinearMap) (fun x ↦ by simp [hlg _]) hf using 1
  funext x
  simp

/-- **`S(V_𝔸)` is stable under `𝔸`-linear isomorphisms**: for `g : V_𝔸 ≃ W_𝔸`, `f ∘ g ∈ S(V_𝔸)`
exactly when `f ∈ S(W_𝔸)`. In particular `S(V_𝔸)` is stable under every `𝔸`-linear automorphism
of `V_𝔸`. -/
theorem comp_linearEquiv_mem_adeleTensorSchwartzBruhat_iff
    (g : (𝔸[K] ⊗[K] V) ≃ₗ[𝔸[K]] (𝔸[K] ⊗[K] W)) {f : 𝔸[K] ⊗[K] W → ℂ} :
    f ∘ g ∈ adeleTensorSchwartzBruhat K V ↔ f ∈ adeleTensorSchwartzBruhat K W := by
  refine ⟨fun h ↦ ?_, comp_linearMap_mem_adeleTensorSchwartzBruhat g.toLinearMap
    g.symm.toLinearMap g.symm_apply_apply⟩
  convert comp_linearMap_mem_adeleTensorSchwartzBruhat g.symm.toLinearMap g.toLinearMap
    g.apply_symm_apply h using 1
  funext x
  simp

/-- **Pullback of `S(V_𝔸)` along an injective `K`-linear map**: for `u : W → V` injective and
`f ∈ S(V_𝔸)`, `f ∘ u_𝔸 ∈ S(W_𝔸)`, where `u_𝔸 = u.baseChange 𝔸`. -/
theorem comp_baseChange_mem_adeleTensorSchwartzBruhat {u : W →ₗ[K] V} (hu : Injective u)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    f ∘ u.baseChange 𝔸[K] ∈ adeleTensorSchwartzBruhat K W := by
  obtain ⟨r, hr⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hu)
  exact comp_linearMap_mem_adeleTensorSchwartzBruhat _ _ (LinearMap.baseChange_leftInverse hr) hf

end Pullback

/-- **Restriction to a subspace**: for a subspace `W` of `V` and `f ∈ S(V_𝔸)`, the restriction of
`f` to `W_𝔸`, that is `f` composed with the base change `W_𝔸 → V_𝔸` of the inclusion, lies in
`S(W_𝔸)`. -/
theorem comp_baseChange_subtype_mem_adeleTensorSchwartzBruhat (W : Submodule K V)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    f ∘ W.subtype.baseChange 𝔸[K] ∈ adeleTensorSchwartzBruhat K W :=
  comp_baseChange_mem_adeleTensorSchwartzBruhat W.injective_subtype hf

variable [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]

/-- Schwartz–Bruhat functions on `V_𝔸` are continuous. -/
theorem continuous_of_mem_adeleTensorSchwartzBruhat {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) : Continuous f := by
  set b := Module.finBasis K V
  have h := continuous_of_mem_adelePiSchwartzBruhat ((mem_adeleTensorSchwartzBruhat_iff b).1 hf)
  convert h.comp (TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])).continuous
    using 1
  funext x
  simp only [comp_apply, TauCeti.ModuleTopology.equivFunHomeomorph_apply,
    LinearEquiv.symm_apply_apply]

variable [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)] {B : LinearMap.BilinForm K V}

/-- **Integrability in coordinates**: for a basis `b` of `V`, a function on `V_𝔸` is integrable for
the self-dual measure exactly when its reading in the coordinates of `b.baseChange 𝔸[K]` is
integrable for the product of the self-dual measures on `𝔸`. -/
theorem integrable_comp_equivFun_symm_iff (b : Basis ι K V) {f : 𝔸[K] ⊗[K] V → ℂ} :
    Integrable (f ∘ (b.baseChange 𝔸[K]).equivFun.symm) (Measure.pi fun _ ↦ adeleSelfDualHaar K) ↔
      Integrable f (adeleTensorSelfDualHaar K V) := by
  have he : ⇑(TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])).symm =
      (b.baseChange 𝔸[K]).equivFun.symm :=
    funext (TauCeti.ModuleTopology.equivFunHomeomorph_symm_apply _)
  rw [← (measurePreserving_equivFunHomeomorph_baseChange b).symm.integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _), Homeomorph.toMeasurableEquiv_symm_coe, he]

/-- Schwartz–Bruhat functions on `V_𝔸` are integrable for the self-dual measure. -/
theorem integrable_of_mem_adeleTensorSchwartzBruhat {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) : Integrable f (adeleTensorSelfDualHaar K V) :=
  (integrable_comp_equivFun_symm_iff (Module.finBasis K V)).1 <|
    integrable_of_mem_adelePiSchwartzBruhat ((mem_adeleTensorSchwartzBruhat_iff _).1 hf)

/-- **The transform on `V_𝔸` in coordinates**: for a basis `b` of `V` and its `B`-dual basis `c`,
the transform of `f` for `ψ (B_𝔸 (·, ·))` and the self-dual measure, read in the coordinates of
`b.baseChange 𝔸[K]`, is the transform `adelePiFourier` of `f` read in the coordinates of
`c.baseChange 𝔸[K]`. No integrability hypothesis is needed. -/
theorem fourierIntegral_baseChange_eq_adelePiFourier [DecidableEq ι] (hB : B.Nondegenerate)
    (b : Basis ι K V) (f : 𝔸[K] ⊗[K] V → ℂ) (y : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K]) f y =
      adelePiFourier K ι (f ∘ ((B.dualBasis hB b).baseChange 𝔸[K]).equivFun.symm)
        ((b.baseChange 𝔸[K]).equivFun y) := by
  rw [VectorFourier.fourierIntegral, adelePiFourier_apply,
    ← (measurePreserving_equivFunHomeomorph_baseChange (B.dualBasis hB b)).integral_comp']
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Homeomorph.toMeasurableEquiv_coe, TauCeti.ModuleTopology.equivFunHomeomorph_apply,
    comp_apply, LinearEquiv.symm_apply_apply, LinearMap.BilinForm.baseChange_eq_sum_dualBasis hB b]

/-- **The transform preserves `S(V_𝔸)`**: for a nondegenerate `B` and `f ∈ S(V_𝔸)`, the transform
of `f` for `ψ (B_𝔸 (·, ·))` and the self-dual measure lies in `S(V_𝔸)`. -/
theorem fourierIntegral_mem_adeleTensorSchwartzBruhat (hB : B.Nondegenerate)
    {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
      (B.baseChange 𝔸[K]) f ∈ adeleTensorSchwartzBruhat K V := by
  classical
  set b := Module.finBasis K V
  rw [mem_adeleTensorSchwartzBruhat_iff b]
  convert adelePiFourier_mem_adelePiSchwartzBruhat
    ((mem_adeleTensorSchwartzBruhat_iff (B.dualBasis hB b)).1 hf) using 1
  funext t
  rw [comp_apply, fourierIntegral_baseChange_eq_adelePiFourier hB b, LinearEquiv.apply_symm_apply]

/-- **Fourier inversion on `S(V_𝔸)`**: for a nondegenerate form `B` on `V`, a `K`-linear `τ` with
`B (τ x) y = B y x` and `f ∈ S(V_𝔸)`, the transform for `ψ (B_𝔸 (·, ·))` and the self-dual measure
satisfies `f̂̂ (x) = f (-τ x)`. -/
theorem fourierIntegral_fourierIntegral_baseChange_of_transpose (hB : B.Nondegenerate)
    {τ : V →ₗ[K] V} (hτ : ∀ x y, B (τ x) y = B y x) {f : 𝔸[K] ⊗[K] V → ℂ}
    (hf : f ∈ adeleTensorSchwartzBruhat K V) (z : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        (VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) f) z =
      f (-τ.baseChange 𝔸[K] z) := by
  classical
  set c := Module.finBasis K V
  set b := B.flip.dualBasis hB.flip c
  have hc : B.dualBasis hB b = c := LinearMap.BilinForm.dualBasis_dualBasis_flip hB c
  have h1 : VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
      (B.baseChange 𝔸[K]) f = fun y ↦ adelePiFourier K _
        (f ∘ (c.baseChange 𝔸[K]).equivFun.symm) ((b.baseChange 𝔸[K]).equivFun y) := by
    funext y
    rw [fourierIntegral_baseChange_eq_adelePiFourier hB b, hc]
  have h2 : (fun y ↦ adelePiFourier K _ (f ∘ (c.baseChange 𝔸[K]).equivFun.symm)
      ((b.baseChange 𝔸[K]).equivFun y)) ∘ (b.baseChange 𝔸[K]).equivFun.symm =
      adelePiFourier K _ (f ∘ (c.baseChange 𝔸[K]).equivFun.symm) :=
    funext fun t ↦ by rw [comp_apply, LinearEquiv.apply_symm_apply]
  rw [h1, fourierIntegral_baseChange_eq_adelePiFourier hB (B.flip.dualBasis hB.flip b),
    LinearMap.BilinForm.dualBasis_dualBasis_flip hB b, h2,
    adelePiFourier_adelePiFourier ((mem_adeleTensorSchwartzBruhat_iff c).1 hf), comp_apply,
    ← LinearMap.BilinForm.equivFun_baseChange_apply_of_transpose hB hτ b, hc, ← map_neg,
    LinearEquiv.symm_apply_apply]

/-- **Fourier inversion on `S(V_𝔸)` for a symmetric form**: `f̂̂ (x) = f (-x)`. -/
theorem fourierIntegral_fourierIntegral_baseChange_of_isSymm (hB : B.Nondegenerate)
    (hsymm : B.IsSymm) {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    (z : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        (VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) f) z =
      f (-z) := by
  simpa using fourierIntegral_fourierIntegral_baseChange_of_transpose hB (τ := LinearMap.id)
    (fun x y ↦ hsymm.eq x y) hf z

/-- **Fourier inversion on `S(V_𝔸)` for an alternating form**: `f̂̂ = f`. -/
theorem fourierIntegral_fourierIntegral_baseChange_of_isAlt (hB : B.Nondegenerate)
    (halt : B.IsAlt) {f : 𝔸[K] ⊗[K] V → ℂ} (hf : f ∈ adeleTensorSchwartzBruhat K V)
    (z : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        (VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) f) z =
      f z := by
  simpa [LinearMap.baseChange_neg] using
    fourierIntegral_fourierIntegral_baseChange_of_transpose hB (τ := -LinearMap.id)
      (fun x y ↦ by rw [LinearMap.neg_apply, LinearMap.id_apply, LinearMap.map_neg₂,
        halt.neg_eq]) hf z

/-- **Fourier inversion on `V_𝔸`**: for a nondegenerate form `B` on `V`, a `K`-linear `τ` with
`B (τ x) y = B y x` and a product `f (x) = ∏ᵢ gᵢ (xᵢ)` of adelic Schwartz–Bruhat functions in the
coordinates `xᵢ` of `x` in `c.baseChange 𝔸[K]` for a basis `c` of `V`, the transform for
`ψ (B_𝔸 (·, ·))` and the self-dual measure satisfies `f̂̂ (x) = f (-τ x)`. -/
theorem fourierIntegral_fourierIntegral_prod_baseChange_of_transpose
    (hB : B.Nondegenerate) {τ : V →ₗ[K] V} (hτ : ∀ x y, B (τ x) y = B y x) (c : Basis ι K V)
    {g : ι → 𝔸[K] → ℂ} (hg : ∀ i, g i ∈ adeleSchwartzBruhat K) (z : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        (VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) fun x ↦ ∏ i, g i ((c.baseChange 𝔸[K]).equivFun x i)) z =
      ∏ i, g i ((c.baseChange 𝔸[K]).equivFun (-τ.baseChange 𝔸[K] z) i) :=
  fourierIntegral_fourierIntegral_baseChange_of_transpose hB hτ
    (prod_baseChange_mem_adeleTensorSchwartzBruhat c hg) z

/-- **Fourier inversion on `V_𝔸` for a symmetric form**: `f̂̂ (x) = f (-x)` for a product `f` of
adelic Schwartz–Bruhat functions in the coordinates of a basis. -/
theorem fourierIntegral_fourierIntegral_prod_baseChange_of_isSymm
    (hB : B.Nondegenerate) (hsymm : B.IsSymm) (c : Basis ι K V)
    {g : ι → 𝔸[K] → ℂ} (hg : ∀ i, g i ∈ adeleSchwartzBruhat K) (z : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        (VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) fun x ↦ ∏ i, g i ((c.baseChange 𝔸[K]).equivFun x i)) z =
      ∏ i, g i ((c.baseChange 𝔸[K]).equivFun (-z) i) := by
  simpa using fourierIntegral_fourierIntegral_prod_baseChange_of_transpose hB
    (τ := LinearMap.id) (fun x y ↦ hsymm.eq x y) c hg z

/-- **Fourier inversion on `V_𝔸` for an alternating form**: `f̂̂ = f` for a product `f` of adelic
Schwartz–Bruhat functions in the coordinates of a basis. -/
theorem fourierIntegral_fourierIntegral_prod_baseChange_of_isAlt
    (hB : B.Nondegenerate) (halt : B.IsAlt) (c : Basis ι K V)
    {g : ι → 𝔸[K] → ℂ} (hg : ∀ i, g i ∈ adeleSchwartzBruhat K) (z : 𝔸[K] ⊗[K] V) :
    VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
        (B.baseChange 𝔸[K])
        (VectorFourier.fourierIntegral (adeleAddChar K) (adeleTensorSelfDualHaar K V)
          (B.baseChange 𝔸[K]) fun x ↦ ∏ i, g i ((c.baseChange 𝔸[K]).equivFun x i)) z =
      ∏ i, g i ((c.baseChange 𝔸[K]).equivFun z i) := by
  simpa [LinearMap.baseChange_neg] using
    fourierIntegral_fourierIntegral_prod_baseChange_of_transpose hB (τ := -LinearMap.id)
      (fun x y ↦ by rw [LinearMap.neg_apply, LinearMap.id_apply, LinearMap.map_neg₂,
        halt.neg_eq]) c hg z

end TauCeti.GlobalNumberFields
