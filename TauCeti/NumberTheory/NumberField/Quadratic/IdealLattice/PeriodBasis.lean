/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.NumberTheory.NumberField.Quadratic.IdealLattice
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# The area of a fractional ideal in period coordinates

If `σ(I) = c (ℤ + ℤ τ)` for `τ` in the upper half-plane and `c ≠ 0`, then the period basis
identifies `I` with the lattice of `τ` and forces the number field to be imaginary quadratic.
Comparing the resulting area with the ideal covolume gives `N(I) √|d_K| = 2 |c|² Im τ`.
-/

public noncomputable section

open Complex Module NumberField NumberField.InfinitePlace UpperHalfPlane
open scoped nonZeroDivisors Pointwise Real

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]
variable (σ : K →+* ℂ) {I : FractionalIdeal (𝓞 K)⁰ K} {c : ℂ} {τ : ℍ}

/-- The `ℤ`-linear map `y ↦ σ y / c` on a fractional ideal. -/
private def divEmbedding (I : FractionalIdeal (𝓞 K)⁰ K) (c : ℂ) :
    (I : Submodule (𝓞 K) K) →ₗ[ℤ] ℂ :=
  LinearMap.mulLeft ℤ c⁻¹ ∘ₗ σ.toAddMonoidHom.toIntLinearMap ∘ₗ
    (I : Submodule (𝓞 K) K).subtype.restrictScalars ℤ

omit [NumberField K] in
private theorem divEmbedding_apply (y : (I : Submodule (𝓞 K) K)) :
    divEmbedding σ I c y = c⁻¹ * σ y := (rfl)

omit [NumberField K] in
private theorem divEmbedding_injective (hc : c ≠ 0) : Function.Injective (divEmbedding σ I c) :=
  fun _ _ h ↦ Subtype.ext <| σ.injective <| mul_left_cancel₀ (inv_ne_zero hc) h

omit [NumberField K] in
private theorem range_divEmbedding (hc : c ≠ 0)
    (hI : σ '' (I : Set K) = (c * ·) '' (Submodule.span ℤ {(1 : ℂ), (τ : ℂ)} : Set ℂ)) :
    LinearMap.range (divEmbedding σ I c) = τ.periodPair.lattice := by
  ext z
  rw [LinearMap.mem_range, PeriodPair.lattice, periodPair_ω₁, periodPair_ω₂, Set.pair_comm]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨l, hl, hly⟩ : σ y ∈ (c * ·) '' (Submodule.span ℤ {(1 : ℂ), (τ : ℂ)} : Set ℂ) :=
      hI ▸ Set.mem_image_of_mem σ y.property
    rwa [divEmbedding_apply, ← hly, inv_mul_cancel_left₀ hc]
  · intro hz
    obtain ⟨y, hy, hyz⟩ : c * z ∈ σ '' (I : Set K) := hI ▸ Set.mem_image_of_mem _ hz
    exact ⟨⟨y, hy⟩, by rw [divEmbedding_apply, hyz, inv_mul_cancel_left₀ hc]⟩

/-- If `σ(I) = c (ℤ + ℤ τ)`, the map `y ↦ σ y / c` identifies `I` with the lattice `ℤ τ + ℤ`. -/
def idealEquivLattice (hc : c ≠ 0)
    (hI : σ '' (I : Set K) = (c * ·) '' (Submodule.span ℤ {(1 : ℂ), (τ : ℂ)} : Set ℂ)) :
    (I : Submodule (𝓞 K) K) ≃ₗ[ℤ] τ.periodPair.lattice :=
  (LinearEquiv.ofInjective (divEmbedding σ I c) (divEmbedding_injective σ hc)).trans
    (LinearEquiv.ofEq _ _ (range_divEmbedding σ hc hI))

omit [NumberField K] in
/-- The inverse period-lattice identification sends `l` to the element of `I` with image `c * l`. -/
theorem apply_idealEquivLattice_symm (hc : c ≠ 0)
    (hI : σ '' (I : Set K) = (c * ·) '' (Submodule.span ℤ {(1 : ℂ), (τ : ℂ)} : Set ℂ))
    (l : τ.periodPair.lattice) :
    σ ((idealEquivLattice σ hc hI).symm l) = c * l := by
  set y := (idealEquivLattice σ hc hI).symm l
  have h : (idealEquivLattice σ hc hI y : ℂ) = c⁻¹ * σ y := by
    simp only [idealEquivLattice, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
      LinearEquiv.ofInjective_apply, divEmbedding_apply]
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, mul_inv_cancel_left₀ hc]

omit [NumberField K] in
private theorem ne_zero_of_image_eq (hc : c ≠ 0)
    (hI : σ '' (I : Set K) = (c * ·) '' (Submodule.span ℤ {(1 : ℂ), (τ : ℂ)} : Set ℂ)) :
    I ≠ 0 := by
  intro hzero
  have hx : c * 1 ∈ σ '' (I : Set K) := hI ▸ ⟨1, Submodule.subset_span (by simp), rfl⟩
  exact hc (by simpa [hzero, eq_comm] using hx)

/-- A number field with a fractional ideal whose image under `σ` is `c (ℤ + ℤ τ)` for `c ≠ 0`
is imaginary quadratic: the ideal has rank two and `σ` is not a real embedding. -/
theorem finrank_eq_two_and_isTotallyComplex_of_image_eq (hc : c ≠ 0)
    (hI : σ '' (I : Set K) = (c * ·) '' (Submodule.span ℤ {(1 : ℂ), (τ : ℂ)} : Set ℂ)) :
    finrank ℚ K = 2 ∧ IsTotallyComplex K := by
  classical
  let J := Units.mk0 I (ne_zero_of_image_eq σ hc hI)
  have hK : finrank ℚ K = 2 := by
    rw [← RingOfIntegers.rank, ← fractionalIdeal_rank K J]
    -- Unpack `J` to recover the underlying fractional ideal `I`.
    change finrank ℤ (I : Submodule (𝓞 K) K) = 2
    rw [(idealEquivLattice σ hc hI).finrank_eq, PeriodPair.finrank_lattice]
  obtain ⟨y₀, -, hy₀⟩ : c * τ ∈ σ '' (I : Set K) :=
    hI ▸ ⟨τ, Submodule.subset_span (by simp), rfl⟩
  obtain ⟨y₁, -, hy₁⟩ : c * 1 ∈ σ '' (I : Set K) :=
    hI ▸ ⟨1, Submodule.subset_span (by simp), rfl⟩
  have hσ : ¬ ComplexEmbedding.IsReal σ := fun h ↦ by
    have h' := congr($(ComplexEmbedding.isReal_iff.mp h) (y₀ / y₁))
    rw [ComplexEmbedding.conjugate_coe_eq, map_div₀, hy₀, hy₁, mul_one,
      mul_div_cancel_left₀ _ hc, conj_eq_iff_im] at h'
    exact τ.im_pos.ne' h'
  have h1 : 0 < nrComplexPlaces K :=
    Fintype.card_pos_iff.mpr ⟨⟨mk σ, isComplex_mk_iff.mpr hσ⟩⟩
  exact ⟨hK, .of_finrank_le_two_mul_nrComplexPlaces (by omega)⟩

/-- If the image of a fractional ideal `I` under `σ` is `c (ℤ + ℤ τ)`, then
`N(I) √|d_K| = 2 |c|² Im τ`. When `c ≠ 0` both sides are twice the area of `ℂ / σ(I)`.
When `c = 0`, the image equality forces `I = 0` and the identity reduces to `0 = 0`. -/
theorem absNorm_mul_sqrt_abs_discr_of_image_eq
    (hI : σ '' (I : Set K) = (c * ·) '' (Submodule.span ℤ {(1 : ℂ), (τ : ℂ)} : Set ℂ)) :
    (FractionalIdeal.absNorm I : ℝ) * √|(discr K : ℝ)| = 2 * ‖c‖ ^ 2 * τ.im := by
  classical
  by_cases hc : c = 0
  · have hzero : I = 0 := FractionalIdeal.eq_zero_iff.mpr fun x hx ↦ by
      have hx' : σ x ∈ σ '' (I : Set K) := Set.mem_image_of_mem σ hx
      rw [hI] at hx'
      obtain ⟨y, -, hy⟩ := hx'
      exact σ.injective (by simpa [hc, eq_comm] using hy)
    simp [hc, hzero]
  let J := Units.mk0 I (ne_zero_of_image_eq σ hc hI)
  obtain ⟨hK, hcomplex⟩ := finrank_eq_two_and_isTotallyComplex_of_image_eq σ hc hI
  have hL : ((J : Submodule (𝓞 K) K).restrictScalars ℤ).map σ.toAddMonoidHom.toIntLinearMap =
      c • τ.periodPair.lattice := by
    ext z
    simp only [Submodule.pointwise_smul_def, Submodule.mem_map, DistribSMul.toLinearMap_apply,
      smul_eq_mul, Submodule.restrictScalars_mem, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_ofClass, J, Units.val_mk0,
      FractionalIdeal.mem_coeToSubmodule]
    have hz := Set.ext_iff.mp hI z
    simpa only [Set.mem_image, SetLike.mem_coe, PeriodPair.lattice, periodPair_ω₁, periodPair_ω₂,
      Set.pair_comm (1 : ℂ)] using hz
  have harea : ZLattice.covolume τ.periodPair.lattice = τ.im := by
    rw [ZLattice.covolume_eq_abs_im _ τ.periodPair.latticeBasis]
    simp [abs_of_pos τ.im_pos]
  have : NeZero c := ⟨hc⟩
  have hcov := mixedEmbedding.covolume_smul_map_fractionalIdeal hK σ J 1
  rw [hL, Units.val_one, one_smul, ZLattice.covolume_complex_smul, harea] at hcov
  simp only [J, Units.val_mk0, norm_one, one_pow, one_mul] at hcov
  linear_combination -2 * hcov

end TauCeti.NumberField
