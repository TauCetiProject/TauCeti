/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.Topology.Algebra.Ring.OpenAddSubgroup

/-!
# Dilating adelic Schwartz–Bruhat functions by ideles

Let `K` be a number field and `a ∈ 𝔸_K^×` an idele. This file shows that the adelic
Schwartz–Bruhat space `S(𝔸_K)` is stable under the dilation `f ↦ f (a ·)` and computes the
Fourier transform of a dilated function:

`𝓕 (f (a ·)) (y) = ‖a‖⁻¹ • 𝓕 f (a⁻¹ y)`,

where `‖a‖` is the idele norm. This is the change of variables `x ↦ a x`, which scales the
normalized Haar measure on `𝔸_K` by `‖a‖` (`map_adeleHaar_mul`), so it holds for every function,
without integrability hypotheses. For a principal idele `γ ∈ K^×` the product formula `‖γ‖ = 1`
removes the factor.

On a generator `φ ⊗ 1_{b + L}` of `S(𝔸_K)` the dilation by `a = (a_∞, a_f)` is
`φ (u ·) ⊗ 1_{a_f⁻¹ b + a_f⁻¹ L}`, where `u = IdeleGroup.toMixedUnits (𝓞 K) K a` is `a_∞` read in
the mixed space `ℝ^{r₁} × ℂ^{r₂}`: multiplication by `u` is an `ℝ`-linear automorphism of the
mixed space (`mixedSpaceMulIdele`), so `φ (u ·)` is again Schwartz, and
`a_f⁻¹ L = L.comapMulLeft a_f` is again a compact open subgroup of `𝔸_{K,f}`.

The dilations form a representation of the ideles on `S(𝔸_K)` (`adeleSchwartzBruhatDilation`),
and the Fourier transform intertwines `r(a)` with `‖a‖⁻¹ r(a⁻¹)`
(`adeleSchwartzBruhatFourier_dilation`).

## Main definitions

* `TauCeti.GlobalNumberFields.adeleSchwartzBruhatDilation`: the representation
  `a ↦ (f ↦ f (a ·))` of the ideles on `S(𝔸_K)`, with inverse
  `adeleSchwartzBruhatDilation K a⁻¹` (`adeleSchwartzBruhatDilation_symm`).

## Main results

* `TauCeti.GlobalNumberFields.comp_mul_mem_adeleSchwartzBruhat`: `S(𝔸_K)` is stable under
  dilation by an idele.
* `TauCeti.GlobalNumberFields.integral_comp_mul_idele`: `∫ f (a x) dx = ‖a‖⁻¹ ∫ f (x) dx`.
* `TauCeti.GlobalNumberFields.adeleFourier_comp_mul`: the Fourier transform of `f (a ·)` is
  `‖a‖⁻¹ • 𝓕 f (a⁻¹ ·)`.
* `TauCeti.GlobalNumberFields.adeleFourier_comp_algebraMap_mul`: for `γ ∈ K^×` the factor is
  `1`.
* `TauCeti.GlobalNumberFields.adeleSchwartzBruhatFourier_dilation`: the same identity on
  `S(𝔸_K)`, as an identity of Schwartz–Bruhat functions.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
* The Fourier dilation formula follows `adeleSchwartzFourier_dilation` (Theorem 2.2.3.2 of the
  formalised text) in the Riemann–Masullo formalisation,
  https://github.com/mccorvie/riemann-masullo, `Ch02_AdelicTheta/Sec2a.lean`, which works on
  Bruhat's intrinsic Schwartz–Bruhat space; the stability of the tensor-product model of
  `S(𝔸_K)` under dilation is new here.
-/

public section
noncomputable section

open IsDedekindDomain MeasureTheory NumberField NumberField.mixedEmbedding SchwartzMap Set
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

/-! ### Stability of `S(𝔸_K)` under dilation -/

open scoped Classical in
/-- On a generator, dilation by an idele `a = (a_∞, a_f)` sends `φ ⊗ 1_{b + L}` to
`φ (u ·) ⊗ 1_{a_f⁻¹ b + a_f⁻¹ L}`. -/
private theorem adeleTensor_indicator_comp_mul (a : IdeleGroup (𝓞 K) K) (φ : 𝓢(mixedSpace K, ℂ))
    (L : OpenAddSubgroup 𝔸f) (b : 𝔸f) :
    (fun x ↦ adeleTensor K φ (fun y ↦ (L : Set 𝔸f).indicator 1 (y - b)) ((a : 𝔸[K]) * x)) =
      adeleTensor K (compCLMOfContinuousLinearEquiv ℂ (mixedSpaceMulIdele K a) φ)
        (fun y ↦ (L.comapMulLeft (IdeleGroup.toFiniteIdele (𝓞 K) K a : 𝔸f) :
          Set 𝔸f).indicator 1 (y - ((IdeleGroup.toFiniteIdele (𝓞 K) K a)⁻¹ : 𝔸fˣ) * b)) := by
  ext x
  have hmem : (a : 𝔸[K]).2 * x.2 - b ∈ L ↔
      x.2 - (((IdeleGroup.toFiniteIdele (𝓞 K) K a)⁻¹ : 𝔸fˣ) : 𝔸f) * b ∈
        L.comapMulLeft (IdeleGroup.toFiniteIdele (𝓞 K) K a : 𝔸f) := by
    rw [OpenAddSubgroup.mem_comapMulLeft, mul_sub, ← mul_assoc, Units.mul_inv, one_mul,
      IdeleGroup.coe_toFiniteIdele]
  simp only [adeleTensor_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    mixedSpaceMulIdele_apply, AdeleRing.fst_mul, AdeleRing.snd_mul,
    continuousAddEquivMixedSpace_mul, Set.indicator_apply, SetLike.mem_coe, hmem, Pi.one_apply]

open scoped Classical in
/-- **`S(𝔸_K)` is stable under dilation by an idele**: if `f` is Schwartz–Bruhat, so is
`x ↦ f (a x)` for every idele `a`. -/
theorem comp_mul_mem_adeleSchwartzBruhat (a : IdeleGroup (𝓞 K) K) {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    (fun x ↦ f ((a : 𝔸[K]) * x)) ∈ adeleSchwartzBruhat K := by
  induction hf using adeleSchwartzBruhat_induction with
  | tensor φ L b hL =>
    rw [adeleTensor_indicator_comp_mul]
    exact adeleTensor_indicator_mem_adeleSchwartzBruhat _
      (OpenAddSubgroup.isCompact_comapMulLeft _ hL) _
  | zero => exact (adeleSchwartzBruhat K).zero_mem
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

variable (K) in
/-- **The idele representation on `S(𝔸_K)`**: an idele `a` acts by the dilation
`r(a) f = f (a ·)`. Since the ideles are commutative, `r(a b) = r(a) ∘ r(b)`. -/
def adeleSchwartzBruhatDilation :
    IdeleGroup (𝓞 K) K →* (adeleSchwartzBruhat K ≃ₗ[ℂ] adeleSchwartzBruhat K) where
  toFun a :=
    { toFun f := ⟨fun x ↦ (f : 𝔸[K] → ℂ) ((a : 𝔸[K]) * x),
        comp_mul_mem_adeleSchwartzBruhat a f.property⟩
      invFun f := ⟨fun x ↦ (f : 𝔸[K] → ℂ) ((↑a⁻¹ : 𝔸[K]) * x),
        comp_mul_mem_adeleSchwartzBruhat a⁻¹ f.property⟩
      map_add' f g := rfl
      map_smul' c f := rfl
      left_inv f := by
        ext x
        simp [← mul_assoc]
      right_inv f := by
        ext x
        simp [← mul_assoc] }
  map_one' := by
    ext f x
    simp
  map_mul' a b := by
    ext f x
    simp [mul_assoc, mul_left_comm (a : 𝔸[K])]

@[simp]
theorem coe_adeleSchwartzBruhatDilation (a : IdeleGroup (𝓞 K) K) (f : adeleSchwartzBruhat K) :
    (adeleSchwartzBruhatDilation K a f : 𝔸[K] → ℂ) = fun x ↦ (f : 𝔸[K] → ℂ) ((a : 𝔸[K]) * x) :=
  (rfl)

theorem adeleSchwartzBruhatDilation_apply (a : IdeleGroup (𝓞 K) K) (f : adeleSchwartzBruhat K)
    (x : 𝔸[K]) :
    (adeleSchwartzBruhatDilation K a f : 𝔸[K] → ℂ) x = (f : 𝔸[K] → ℂ) ((a : 𝔸[K]) * x) :=
  (rfl)

/-- The inverse of the dilation by `a` is the dilation by `a⁻¹`. -/
@[simp]
theorem adeleSchwartzBruhatDilation_symm (a : IdeleGroup (𝓞 K) K) :
    (adeleSchwartzBruhatDilation K a).symm = adeleSchwartzBruhatDilation K a⁻¹ :=
  (rfl)

/-! ### Change of variables and the Fourier transform -/

/-- **Change of variables by an idele**: `∫ f (a x) dμ_𝔸 (x) = ‖a‖⁻¹ ∫ f (x) dμ_𝔸 (x)`, where
`‖a‖` is the idele norm. No integrability hypothesis is needed. -/
theorem integral_comp_mul_idele {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : IdeleGroup (𝓞 K) K) (f : 𝔸[K] → E) :
    ∫ x, f ((a : 𝔸[K]) * x) ∂adeleHaar K = ((ideleNorm a : ℝ≥0) : ℝ)⁻¹ • ∫ x, f x ∂adeleHaar K := by
  have h := integral_comp_smul_eq_inv_distribHaarChar_smul (adeleHaar K) f a
  simpa only [Units.smul_def, smul_eq_mul, distribHaarChar_adeleRing] using h

/-- **The Fourier transform of a dilation by an idele**:
`𝓕 (f (a ·)) (y) = ‖a‖⁻¹ • 𝓕 f (a⁻¹ y)`, where `‖a‖` is the idele norm. No integrability
hypothesis is needed. -/
theorem adeleFourier_comp_mul (a : IdeleGroup (𝓞 K) K) (f : 𝔸[K] → ℂ) (y : 𝔸[K]) :
    adeleFourier K (fun x ↦ f ((a : 𝔸[K]) * x)) y =
      ((ideleNorm a : ℝ≥0) : ℝ)⁻¹ • adeleFourier K f ((↑a⁻¹ : 𝔸[K]) * y) := by
  have h (x : 𝔸[K]) : (a : 𝔸[K]) * x * ((↑a⁻¹ : 𝔸[K]) * y) = x * y := by
    rw [mul_mul_mul_comm, Units.mul_inv, one_mul]
  rw [adeleFourier_apply, adeleFourier_apply, ← integral_comp_mul_idele a]
  simp only [h]

/-- **The Fourier transform of a dilation by `γ ∈ K^×`**: `𝓕 (f (γ ·)) (y) = 𝓕 f (γ⁻¹ y)`. -/
theorem adeleFourier_comp_algebraMap_mul (γ : Kˣ) (f : 𝔸[K] → ℂ) (y : 𝔸[K]) :
    adeleFourier K (fun x ↦ f (algebraMap K 𝔸[K] γ * x)) y =
      adeleFourier K f (algebraMap K 𝔸[K] (γ⁻¹ : Kˣ) * y) := by
  have h := adeleFourier_comp_mul (IdeleGroup.unitEmbedding (𝓞 K) K γ) f y
  rw [ideleNorm_unitEmbedding, Units.val_one, NNReal.coe_one, inv_one, one_smul, ← map_inv,
    IdeleGroup.val_unitEmbedding_apply, IdeleGroup.val_unitEmbedding_apply] at h
  exact h

/-- **The Fourier transform intertwines the idele representation on `S(𝔸_K)`**:
`𝓕 (r(a) f) = ‖a‖⁻¹ • r(a⁻¹) (𝓕 f)`. -/
theorem adeleSchwartzBruhatFourier_dilation (a : IdeleGroup (𝓞 K) K)
    (f : adeleSchwartzBruhat K) :
    adeleSchwartzBruhatFourier K (adeleSchwartzBruhatDilation K a f) =
      (((ideleNorm a : ℝ≥0) : ℝ)⁻¹ : ℂ) •
        adeleSchwartzBruhatDilation K a⁻¹ (adeleSchwartzBruhatFourier K f) := by
  ext y
  simp only [coe_adeleSchwartzBruhatFourier, SetLike.val_smul, Pi.smul_apply,
    adeleSchwartzBruhatDilation_apply]
  rw [coe_adeleSchwartzBruhatDilation, adeleFourier_comp_mul, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_inv]

end TauCeti.GlobalNumberFields
