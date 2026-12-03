/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Pairing.PartialFourier
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Pi

import TauCeti.Analysis.Distribution.SchwartzSpace.Slice

/-!
# Partial Fourier transforms on `𝔸_K^ι × 𝔸_K^κ`

Let `K` be a number field and `ι`, `κ` finite types. Read `𝔸_K^(ι ⊕ κ)` as `𝔸_K^ι × 𝔸_K^κ`,
writing `Sum.elim a z` for the point with coordinates `a` on `ι` and `z` on `κ`. The partial
Fourier transform in the second variable is

`𝓕_κ f (a, y) = ∫ ψ (-∑ₖ zₖ yₖ) f (a, z) dz` (`adelePiPartialFourier`),

the self-dual transform `adelePiFourier K κ` of the fibre `f (a, ·)`, for the standard character
`ψ` and the product `dz` of the self-dual measures. This is the partial transform of
AnalyticNumberTheoryPartII §5.3h for the decomposition `𝔸_K^ι ⊕ 𝔸_K^κ`, which is orthogonal for
the dot product.

On a tensor `φ ⊗ ∏ⱼ gⱼ` the partial transform is the tensor of the partial transform of `φ` on
`(ℝ^{r₁} × ℂ^{r₂})^ι × (ℝ^{r₁} × ℂ^{r₂})^κ` for the trace pairing (`mixedPiPartialFourier`,
main's `LinearMap.BilinForm.schwartzPartialFourierSnd` read through
`ContinuousLinearEquiv.sumPiEquivProdPi`) with the `gⱼ` for `j ∈ ι` and the finite transforms
`|d_K|^(-1/2) 𝓕_f gⱼ` for `j ∈ κ` (`adelePiPartialFourier_adelePiTensor_prod`): the fibre of the
tensor is a tensor on `𝔸_K^κ`, and the transform on `𝔸_K^κ` acts factorwise
(`adelePiFourier_adelePiTensor_prod`). Hence:

* the fibres `z ↦ f (a, z)` of `f ∈ S(𝔸_K^(ι ⊕ κ))` lie in `S(𝔸_K^κ)`
  (`comp_sumElim_mem_adelePiSchwartzBruhat`);
* `𝓕_κ` preserves `S(𝔸_K^(ι ⊕ κ))` (`adelePiPartialFourier_mem_adelePiSchwartzBruhat`) and
  `𝓕_κ (𝓕_κ f) (a, y) = f (a, -y)` there (`adelePiPartialFourier_adelePiPartialFourier`);
* integration along `𝔸_K^κ` maps `S(𝔸_K^(ι ⊕ κ))` to `S(𝔸_K^ι)`
  (`integral_comp_sumElim_mem_adelePiSchwartzBruhat`), since `∫ f (a, z) dz = 𝓕_κ f (a, 0)` and
  `a ↦ (a, 0)` has the linear left inverse `x ↦ x|_ι` (`comp_linearMap_mem_adelePiSchwartzBruhat`).

By Fubini's theorem the transform on `𝔸_K^(ι ⊕ κ)` is the transform on `𝔸_K^ι` of the partial
transform (`adelePiFourier_sumElim`). Together with partial inversion this gives the coordinate
case of the restriction formula of §5.3h: for `W = K^ι ⊆ K^(ι ⊕ κ)` with the dot product,
`W^⊥ = K^κ`, and the transform of the restriction `a ↦ f (a, 0)` is `y ↦ ∫ f̂ (y, z) dz`
(`adelePiFourier_comp_sumElim_zero`).

## Main definitions

* `TauCeti.GlobalNumberFields.adelePiPartialFourier`: the partial transform `𝓕_κ` on
  `𝔸_K^(ι ⊕ κ)`.
* `TauCeti.GlobalNumberFields.mixedPiPartialFourier`: its archimedean part, the partial transform
  of Schwartz functions on `(ℝ^{r₁} × ℂ^{r₂})^(ι ⊕ κ)` for the trace pairing.

## Main results

* `TauCeti.GlobalNumberFields.comp_sumElim_mem_adelePiSchwartzBruhat`: fibres of Schwartz–Bruhat
  functions are Schwartz–Bruhat.
* `TauCeti.GlobalNumberFields.adelePiPartialFourier_adelePiTensor_prod`: `𝓕_κ` acts factorwise.
* `TauCeti.GlobalNumberFields.adelePiPartialFourier_mem_adelePiSchwartzBruhat`,
  `TauCeti.GlobalNumberFields.adelePiPartialFourier_adelePiPartialFourier`: `𝓕_κ` preserves
  `S(𝔸_K^(ι ⊕ κ))` and is inverted by itself up to `y ↦ -y`.
* `TauCeti.GlobalNumberFields.integral_comp_sumElim_mem_adelePiSchwartzBruhat`: integration along
  `𝔸_K^κ` preserves the Schwartz–Bruhat class.
* `TauCeti.GlobalNumberFields.adelePiFourier_sumElim`: `𝓕 = 𝓕_ι ∘ 𝓕_κ` (Fubini).
* `TauCeti.GlobalNumberFields.adelePiFourier_comp_sumElim_zero`: the transform of `f (·, 0)` is
  `y ↦ ∫ f̂ (y, z) dz`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section
noncomputable section

open IsDedekindDomain MeasureTheory NumberField NumberField.mixedEmbedding SchwartzMap Function
  TauCeti.NumberField.mixedEmbedding
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

/-! ### The definition -/

variable (K ι κ) in
/-- **The partial Fourier transform in the second variable on `𝔸_K^ι × 𝔸_K^κ`**:
`𝓕_κ f (a, y) = ∫ ψ (-∑ₖ zₖ yₖ) f (a, z) dz`, the self-dual transform `adelePiFourier K κ` of the
fibre `z ↦ f (a, z)`. Here `𝔸_K^ι × 𝔸_K^κ` is `𝔸_K^(ι ⊕ κ)`, with `(a, z)` written
`Sum.elim a z`. -/
def adelePiPartialFourier (f : (ι ⊕ κ → 𝔸[K]) → ℂ) (x : ι ⊕ κ → 𝔸[K]) : ℂ :=
  adelePiFourier K κ (fun z ↦ f (Sum.elim (fun i ↦ x (.inl i)) z)) fun k ↦ x (.inr k)

omit [Fintype ι] in
/-- The partial transform at `(a, y)` is the transform on `𝔸_K^κ` of the fibre through `a` at
`y`. -/
theorem adelePiPartialFourier_sumElim (f : (ι ⊕ κ → 𝔸[K]) → ℂ) (a : ι → 𝔸[K]) (y : κ → 𝔸[K]) :
    adelePiPartialFourier K ι κ f (Sum.elim a y) =
      adelePiFourier K κ (fun z ↦ f (Sum.elim a z)) y :=
  (rfl)

omit [Fintype ι] in
/-- The partial transform at `(a, 0)` is the integral of `f` along `a + 𝔸_K^κ`. -/
theorem adelePiPartialFourier_sumElim_zero (f : (ι ⊕ κ → 𝔸[K]) → ℂ) (a : ι → 𝔸[K]) :
    adelePiPartialFourier K ι κ f (Sum.elim a 0) =
      ∫ z, f (Sum.elim a z) ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K := by
  simp [adelePiPartialFourier_sumElim, adelePiFourier_apply]

omit [Fintype ι] in
/-- The partial transform is `ℂ`-homogeneous. -/
theorem adelePiPartialFourier_smul (c : ℂ) (f : (ι ⊕ κ → 𝔸[K]) → ℂ) :
    adelePiPartialFourier K ι κ (c • f) = c • adelePiPartialFourier K ι κ f := by
  funext x
  exact congrFun (adelePiFourier_smul (K := K) (ι := κ) c _) _

omit [Fintype ι] in
/-- The partial transform of zero is zero. -/
@[simp]
theorem adelePiPartialFourier_zero : adelePiPartialFourier K ι κ 0 = 0 := by
  simpa using adelePiPartialFourier_smul (K := K) (ι := ι) (κ := κ) 0 0

/-! ### Tensors -/

open scoped Classical in
/-- A Schwartz function on `(ℝ^{r₁} × ℂ^{r₂})^(ι ⊕ κ)` read on
`(ℝ^{r₁} × ℂ^{r₂})^ι × (ℝ^{r₁} × ℂ^{r₂})^κ`. -/
private def sumSchwartz (φ : 𝓢(ι ⊕ κ → mixedSpace K, ℂ)) :
    𝓢((ι → mixedSpace K) × (κ → mixedSpace K), ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι κ fun _ ↦ mixedSpace K).symm φ

open scoped Classical in
private theorem sumSchwartz_apply (φ : 𝓢(ι ⊕ κ → mixedSpace K, ℂ))
    (p : (ι → mixedSpace K) × (κ → mixedSpace K)) :
    sumSchwartz φ p = φ (Sum.elim p.1 p.2) :=
  (rfl)

open scoped Classical in
variable (K ι κ) in
/-- **The archimedean partial transform in the `κ` coordinates**: main's
`LinearMap.BilinForm.schwartzPartialFourierSnd` for the trace pairing `mixedPiTraceForm K κ`, read
on `(ℝ^{r₁} × ℂ^{r₂})^(ι ⊕ κ)` through `ContinuousLinearEquiv.sumPiEquivProdPi`. At `(u, v)` it is
the transform `mixedPiFourier K κ` of the fibre `w ↦ φ (u, w)` at `v`
(`mixedPiPartialFourier_sumElim`). -/
def mixedPiPartialFourier : 𝓢(ι ⊕ κ → mixedSpace K, ℂ) →L[ℂ] 𝓢(ι ⊕ κ → mixedSpace K, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι κ
      fun _ ↦ mixedSpace K) ∘L
    (mixedPiTraceForm K κ).schwartzPartialFourierSnd ∘L
    compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι κ
      fun _ ↦ mixedSpace K).symm

open scoped Classical in
/-- **`mixedPiPartialFourier` as an integral**: at `(u, v)` it is
`∫ 𝐞 (∑ₖ ⟪wₖ, T vₖ⟫) φ (u, w) dw` for `T = traceToEuclidean K` and `dw` the product of the images
of the measures `μ_∞` on the mixed space, as `mixedPiFourier_apply` is for `mixedPiFourier`. -/
theorem mixedPiPartialFourier_sumElim (φ : 𝓢(ι ⊕ κ → mixedSpace K, ℂ))
    (u : ι → mixedSpace K) (v : κ → mixedSpace K) :
    mixedPiPartialFourier K ι κ φ (Sum.elim u v) =
      ∫ w, Real.fourierChar (∑ k, mixedInner K (w k) (traceToEuclidean K (v k))) •
        φ (Sum.elim u w) ∂Measure.pi fun _ : κ ↦ (infiniteAdeleHaar K).map eMixed := by
  rw [mixedPiPartialFourier, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    compCLMOfContinuousLinearEquiv_apply, comp_apply,
    LinearMap.BilinForm.coe_schwartzPartialFourierSnd, LinearMap.BilinForm.partialFourierSnd_apply,
    ← pi_map_infiniteAdeleHaar_eq_selfDualMeasure]
  simp only [VectorFourier.fourierIntegral, mixedPiTraceForm_apply, neg_neg,
    compCLMOfContinuousLinearEquiv_apply, comp_apply]
  rfl

open scoped Classical in
/-- The fibres of the archimedean partial transform are the transforms `mixedPiFourier` of the
fibres. -/
private theorem mixedPiPartialFourier_sumElim_eq (φ : 𝓢(ι ⊕ κ → mixedSpace K, ℂ))
    (u : ι → mixedSpace K) (v : κ → mixedSpace K) :
    mixedPiPartialFourier K ι κ φ (Sum.elim u v) =
      mixedPiFourier K κ (sliceRightCLM ℂ u (sumSchwartz φ)) v := by
  simp only [mixedPiFourier_apply, mixedPiPartialFourier_sumElim, sliceRightCLM_apply,
    sumSchwartz_apply]

open scoped Classical in
/-- The fibre of a tensor `φ ⊗ ∏ⱼ gⱼ` on `𝔸_K^(ι ⊕ κ)` through `a` is a tensor on `𝔸_K^κ`. -/
private theorem adelePiTensor_prod_sumElim (φ : 𝓢(ι ⊕ κ → mixedSpace K, ℂ))
    (g : ι ⊕ κ → 𝔸f → ℂ) (a : ι → 𝔸[K]) :
    (fun z ↦ adelePiTensor K φ (fun b ↦ ∏ j, g j (b j)) (Sum.elim a z)) =
      (∏ i, g (.inl i) (a i).2) • adelePiTensor K
        (sliceRightCLM ℂ (fun i ↦ eMixed (a i).1) (sumSchwartz φ))
        fun b ↦ ∏ k, g (.inr k) (b k) := by
  funext z
  have h : (fun j ↦ eMixed (Sum.elim a z j).1) =
      Sum.elim (fun i ↦ eMixed (a i).1) fun k ↦ eMixed (z k).1 := by
    funext j
    cases j <;> rfl
  simp only [adelePiTensor_apply, Pi.smul_apply, smul_eq_mul, sliceRightCLM_apply,
    sumSchwartz_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, h]
  ring

open scoped Classical in
/-- **The partial transform acts factorwise**: the partial transform of `φ ⊗ ∏ⱼ gⱼ` is the
tensor of the archimedean partial transform of `φ` with `gⱼ` for `j ∈ ι` and
`|d_K|^(-1/2) 𝓕_f gⱼ` for `j ∈ κ`. No hypothesis on the `gⱼ` is needed. -/
theorem adelePiPartialFourier_adelePiTensor_prod (φ : 𝓢(ι ⊕ κ → mixedSpace K, ℂ))
    (g : ι ⊕ κ → 𝔸f → ℂ) :
    adelePiPartialFourier K ι κ (adelePiTensor K φ fun b ↦ ∏ j, g j (b j)) =
      adelePiTensor K (mixedPiPartialFourier K ι κ φ) fun b ↦ ∏ j, Sum.elim (fun i ↦ g (.inl i))
        (fun k z ↦ (((√|(discr K : ℝ)|)⁻¹ : ℝ) : ℂ) * finiteAdeleFourier K (g (.inr k)) z) j
          (b j) := by
  funext x
  rw [← Sum.elim_comp_inl_inr x, comp_def, comp_def, adelePiPartialFourier_sumElim,
    adelePiTensor_prod_sumElim, adelePiFourier_smul, adelePiFourier_adelePiTensor_prod]
  have h : (fun j ↦ eMixed (Sum.elim (fun i ↦ x (.inl i)) (fun k ↦ x (.inr k)) j).1) =
      Sum.elim (fun i ↦ eMixed (x (.inl i)).1) fun k ↦ eMixed (x (.inr k)).1 := by
    funext j
    cases j <;> rfl
  simp only [Pi.smul_apply, smul_eq_mul, adelePiTensor_apply, h, mixedPiPartialFourier_sumElim_eq,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

/-! ### Fibres, preservation and inversion -/

/-- **Fibres of Schwartz–Bruhat functions**: for `f ∈ S(𝔸_K^(ι ⊕ κ))` and `a ∈ 𝔸_K^ι`, the fibre
`z ↦ f (a, z)` lies in `S(𝔸_K^κ)`. -/
theorem comp_sumElim_mem_adelePiSchwartzBruhat {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) (a : ι → 𝔸[K]) :
    (fun z ↦ f (Sum.elim a z)) ∈ adelePiSchwartzBruhat K κ := by
  induction hf using adelePiSchwartzBruhat_induction with
  | tensor φ g hg hgc =>
    rw [adelePiTensor_prod_sumElim]
    exact Submodule.smul_mem _ _
      (adelePiTensor_prod_mem_adelePiSchwartzBruhat _ (fun _ ↦ hg _) fun _ ↦ hgc _)
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

/-- The partial transform is additive on `S(𝔸_K^(ι ⊕ κ))`. -/
theorem adelePiPartialFourier_add {f g : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) (hg : g ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) :
    adelePiPartialFourier K ι κ (f + g) =
      adelePiPartialFourier K ι κ f + adelePiPartialFourier K ι κ g := by
  funext x
  exact congrFun (adelePiFourier_add
    (integrable_of_mem_adelePiSchwartzBruhat (comp_sumElim_mem_adelePiSchwartzBruhat hf _))
    (integrable_of_mem_adelePiSchwartzBruhat (comp_sumElim_mem_adelePiSchwartzBruhat hg _))) _

/-- **The partial transform preserves `S(𝔸_K^(ι ⊕ κ))`.** -/
theorem adelePiPartialFourier_mem_adelePiSchwartzBruhat {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) :
    adelePiPartialFourier K ι κ f ∈ adelePiSchwartzBruhat K (ι ⊕ κ) := by
  induction hf using adelePiSchwartzBruhat_induction with
  | tensor φ g hg hgc =>
    rw [adelePiPartialFourier_adelePiTensor_prod]
    refine adelePiTensor_prod_mem_adelePiSchwartzBruhat _ (fun j ↦ ?_) fun j ↦ ?_
    · cases j
      exacts [hg _, (IsLocallyConstant.const _).mul (isLocallyConstant_finiteAdeleFourier (hgc _))]
    · cases j
      exacts [hgc _, (hasCompactSupport_finiteAdeleFourier (hg _) (hgc _)).mul_left]
  | zero => simp
  | add f g hf hg hFf hFg =>
    rw [adelePiPartialFourier_add hf hg]
    exact add_mem hFf hFg
  | smul c f _ hFf =>
    rw [adelePiPartialFourier_smul]
    exact Submodule.smul_mem _ c hFf

/-- **Partial Fourier inversion on `S(𝔸_K^(ι ⊕ κ))`**: `𝓕_κ (𝓕_κ f) (a, y) = f (a, -y)`. -/
theorem adelePiPartialFourier_adelePiPartialFourier {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) (a : ι → 𝔸[K]) (y : κ → 𝔸[K]) :
    adelePiPartialFourier K ι κ (adelePiPartialFourier K ι κ f) (Sum.elim a y) =
      f (Sum.elim a (-y)) := by
  simp only [adelePiPartialFourier_sumElim]
  exact adelePiFourier_adelePiFourier (comp_sumElim_mem_adelePiSchwartzBruhat hf a) y

/-! ### Integration along `𝔸_K^κ` -/

/-- **Integration along `𝔸_K^κ` preserves the Schwartz–Bruhat class**: for
`f ∈ S(𝔸_K^(ι ⊕ κ))`, `a ↦ ∫ f (a, z) dz` lies in `S(𝔸_K^ι)`. It is `a ↦ 𝓕_κ f (a, 0)`, the
pullback of `𝓕_κ f` along `a ↦ (a, 0)`, which has the left inverse `x ↦ x|_ι`. -/
theorem integral_comp_sumElim_mem_adelePiSchwartzBruhat {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) :
    (fun a : ι → 𝔸[K] ↦ ∫ z, f (Sum.elim a z) ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K) ∈
      adelePiSchwartzBruhat K ι := by
  let e := LinearEquiv.sumArrowLequivProdArrow ι κ 𝔸[K] 𝔸[K]
  have hT (a : ι → 𝔸[K]) : e.symm (a, 0) = Sum.elim a 0 := by
    funext j
    cases j <;> rfl
  convert comp_linearMap_mem_adelePiSchwartzBruhat (e.symm.toLinearMap ∘ₗ LinearMap.inl _ _ _)
    (LinearMap.fst _ _ _ ∘ₗ e.toLinearMap) (fun a ↦ by simp)
    (adelePiPartialFourier_mem_adelePiSchwartzBruhat hf) using 1
  funext a
  simp [hT, adelePiPartialFourier_sumElim_zero]

/-! ### Fubini and the transform of the restriction -/

/-- Integrability of `x ↦ ψ (-∑ⱼ xⱼ wⱼ) F x` on `𝔸_K^n` for integrable `F`. -/
private theorem integrable_adeleAddChar_smul {n : Type*} [Fintype n] {F : (n → 𝔸[K]) → ℂ}
    (hF : Integrable F (Measure.pi fun _ : n ↦ adeleSelfDualHaar K)) (w : n → 𝔸[K]) :
    Integrable (fun x ↦ adeleAddChar K (-∑ j, x j * w j) • F x)
      (Measure.pi fun _ : n ↦ adeleSelfDualHaar K) := by
  have h := (VectorFourier.fourierIntegral_convergent_iff (μ := Measure.pi fun _ : n ↦
    adeleSelfDualHaar K) continuous_adeleAddChar (L := dotProductBilin 𝔸[K] 𝔸[K]) ?_ w).2 hF
  · simpa only [dotProductBilin_apply_apply, dotProduct] using h
  · simp only [dotProductBilin_apply_apply, dotProduct]
    fun_prop

/-- Reading `𝔸_K^(ι ⊕ κ)` as `𝔸_K^ι × 𝔸_K^κ` preserves the products of the self-dual
measures. -/
private theorem measurePreserving_sumElim :
    MeasurePreserving (fun p : (ι → 𝔸[K]) × (κ → 𝔸[K]) ↦ Sum.elim p.1 p.2)
      ((Measure.pi fun _ : ι ↦ adeleSelfDualHaar K).prod
        (Measure.pi fun _ : κ ↦ adeleSelfDualHaar K))
      (Measure.pi fun _ : ι ⊕ κ ↦ adeleSelfDualHaar K) :=
  measurePreserving_sumPiEquivProdPi_symm (X := fun _ : ι ⊕ κ ↦ 𝔸[K]) fun _ ↦ adeleSelfDualHaar K

omit [Fintype ι] [Fintype κ] in
private theorem measurableEmbedding_sumElim :
    MeasurableEmbedding fun p : (ι → 𝔸[K]) × (κ → 𝔸[K]) ↦ Sum.elim p.1 p.2 :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ κ ↦ 𝔸[K]).symm.measurableEmbedding

/-- The character `ψ (-∑ⱼ xⱼ wⱼ)` of `𝔸_K^(ι ⊕ κ)` at `x = (b, z)`, `w = (a, y)` splits. -/
private theorem adeleAddChar_neg_sum_sumElim (b a : ι → 𝔸[K]) (z y : κ → 𝔸[K]) :
    (adeleAddChar K (-∑ j, Sum.elim b z j * Sum.elim a y j) : ℂ) =
      adeleAddChar K (-∑ i, b i * a i) * adeleAddChar K (-∑ k, z k * y k) := by
  rw [Fintype.sum_sum_type, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  rfl

/-- **Fubini for the partial transform**: for integrable `f` on `𝔸_K^(ι ⊕ κ)`, the transform
`𝓕 f (a, y)` is the transform on `𝔸_K^ι` of `b ↦ 𝓕_κ f (b, y)` at `a`. -/
theorem adelePiFourier_sumElim {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : Integrable f (Measure.pi fun _ : ι ⊕ κ ↦ adeleSelfDualHaar K)) (a : ι → 𝔸[K])
    (y : κ → 𝔸[K]) :
    adelePiFourier K (ι ⊕ κ) f (Sum.elim a y) =
      adelePiFourier K ι (fun b ↦ adelePiPartialFourier K ι κ f (Sum.elim b y)) a := by
  have hI : Integrable (fun p : (ι → 𝔸[K]) × (κ → 𝔸[K]) ↦
      adeleAddChar K (-∑ j, Sum.elim p.1 p.2 j * Sum.elim a y j) • f (Sum.elim p.1 p.2))
      ((Measure.pi fun _ : ι ↦ adeleSelfDualHaar K).prod
        (Measure.pi fun _ : κ ↦ adeleSelfDualHaar K)) :=
    (measurePreserving_sumElim.integrable_comp_emb measurableEmbedding_sumElim).2
      (integrable_adeleAddChar_smul hf (Sum.elim a y))
  rw [adelePiFourier_apply, ← measurePreserving_sumElim.integral_comp measurableEmbedding_sumElim,
    integral_prod _ hI, adelePiFourier_apply]
  refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
  simp only [adelePiPartialFourier_sumElim, adelePiFourier_apply, Circle.smul_def,
    smul_eq_mul, adeleAddChar_neg_sum_sumElim, mul_assoc, integral_const_mul]

/-- **The transform of a restriction** (the coordinate case of AnalyticNumberTheoryPartII §5.3h,
`W = 𝔸_K^ι`, `W^⊥ = 𝔸_K^κ`): for `f ∈ S(𝔸_K^(ι ⊕ κ))`, the transform on `𝔸_K^ι` of
`a ↦ f (a, 0)` is `y ↦ ∫ f̂ (y, z) dz`. -/
theorem adelePiFourier_comp_sumElim_zero {f : (ι ⊕ κ → 𝔸[K]) → ℂ}
    (hf : f ∈ adelePiSchwartzBruhat K (ι ⊕ κ)) (y : ι → 𝔸[K]) :
    adelePiFourier K ι (fun a ↦ f (Sum.elim a 0)) y =
      ∫ z, adelePiFourier K (ι ⊕ κ) f (Sum.elim y z)
        ∂Measure.pi fun _ : κ ↦ adeleSelfDualHaar K := by
  have hP := adelePiPartialFourier_mem_adelePiSchwartzBruhat (κ := κ) hf
  have hI : Integrable (uncurry fun (b : ι → 𝔸[K]) (z : κ → 𝔸[K]) ↦
      adeleAddChar K (-∑ i, b i * y i) • adelePiPartialFourier K ι κ f (Sum.elim b z))
      ((Measure.pi fun _ : ι ↦ adeleSelfDualHaar K).prod
        (Measure.pi fun _ : κ ↦ adeleSelfDualHaar K)) := by
    refine ((measurePreserving_sumElim.integrable_comp_emb measurableEmbedding_sumElim).2
      (integrable_adeleAddChar_smul (integrable_of_mem_adelePiSchwartzBruhat hP)
        (Sum.elim y 0))).congr (ae_of_all _ fun ⟨b, z⟩ ↦ ?_)
    simp only [comp_apply, uncurry_apply_pair, Circle.smul_def, smul_eq_mul,
      adeleAddChar_neg_sum_sumElim, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero,
      AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
  simp_rw [adelePiFourier_sumElim (integrable_of_mem_adelePiSchwartzBruhat hf),
    adelePiFourier_apply]
  rw [← integral_integral_swap hI]
  refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul, integral_const_mul,
    ← adelePiPartialFourier_sumElim_zero, adelePiPartialFourier_adelePiPartialFourier hf, neg_zero]

end TauCeti.GlobalNumberFields
