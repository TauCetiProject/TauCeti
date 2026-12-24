/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.HermitianLine.Basic
public import TauCeti.NumberTheory.NumberField.CMField.SkewCMLine
import TauCeti.RingTheory.FractionalIdeal.LinearEquiv
import TauCeti.RingTheory.FractionalIdeal.Projective
import TauCeti.RingTheory.PicardGroup.ClassGroup
import TauCeti.RingTheory.PicardGroup.Contraction

/-!
# Skew-hermitian lines over a CM field as fractional ideals

Let `K` be a CM field with inverse different `𝔡⁻¹`. A skew CM line `(B, δ)`
(`TauCeti.NumberField.IsCMField.IsSkewCMLine`) is a fractional ideal `B` with a scalar `δ` such that
the pairing `b x y = δ * x * conj y` on `B` is skew-hermitian and perfect with values in `𝔡⁻¹`. It
gives an object of the groupoid `TauCeti.NumberField.IsCMField.SkewHermitianCMLine K` of
skew-hermitian lines, of the same CM type, and every object of the groupoid is isometric to one
obtained in this way. Statements about skew CM lines, which involve only ideals and scalars, are
thus statements about all skew-hermitian lines.

## Main definitions

* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.ofIsSkewCMLine`: the skew-hermitian line given
  by a skew CM line.

## Main results

* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.exists_nonempty_iso_ofIsSkewCMLine`: every
  skew-hermitian line is isometric to one given by a skew CM line.
* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.cmType_ofIsSkewCMLine`: the CM type of the
  skew-hermitian line given by a skew CM line.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), §4.2, Definitions 4.3 and 4.4.
-/

public section

open CategoryTheory FractionalIdeal Module NumberField
open scoped nonZeroDivisors

universe u

namespace TauCeti.NumberField.IsCMField

open _root_.NumberField.IsCMField

variable {K : Type u} [Field K] [NumberField K] [IsCMField K]

/-- The pairing `b x y = δ * x * conj y` on a fractional ideal `B` of a CM field, when its values
lie in the inverse different. -/
noncomputable def skewIdealForm (B : FractionalIdeal (𝓞 K)⁰ K) (δ : K)
    (h : ∀ x ∈ B, ∀ y ∈ B, δ * x * complexConj K y ∈ inverseDifferent K) :
    (B : Submodule (𝓞 K) K) →ₗ[𝓞 K] (B : Submodule (𝓞 K) K) →ₗ⋆[𝓞 K] inverseDifferent K :=
  LinearMap.mk₂'ₛₗ _ _ (fun x y ↦ ⟨δ * x * complexConj K y, h x x.property y y.property⟩)
    (fun _ _ _ ↦ by ext; simp; ring) (fun _ _ _ ↦ by ext; simp [Algebra.smul_def]; ring)
    (fun _ _ _ ↦ by ext; simp; ring)
    (fun _ _ _ ↦ by ext; simp [Algebra.smul_def, starRingEnd_apply]; ring)

@[simp]
theorem coe_skewIdealForm_apply (B : FractionalIdeal (𝓞 K)⁰ K) (δ : K)
    (h : ∀ x ∈ B, ∀ y ∈ B, δ * x * complexConj K y ∈ inverseDifferent K)
    (x y : (B : Submodule (𝓞 K) K)) : (skewIdealForm B δ h x y : K) = δ * x * complexConj K y :=
  (rfl)

/-- Every semilinear map from a fractional ideal `B` of a CM field to the inverse different is
`y ↦ a * conj y` for some `a : K`. -/
private theorem exists_eq_mul_complexConj {B : FractionalIdeal (𝓞 K)⁰ K}
    (f : (B : Submodule (𝓞 K) K) →ₗ⋆[𝓞 K] inverseDifferent K) :
    ∃ a : K, ∀ y, (f y : K) = a * complexConj K y := by
  obtain ⟨a, ha⟩ := LinearMap.exists_coe_apply_eq_mul ((conjInverseDifferent K).comp f)
  refine ⟨complexConj K a, fun y ↦ ?_⟩
  rw [← map_mul, ← ha, LinearMap.comp_apply, coe_conjInverseDifferent_apply,
    complexConj_apply_apply]

/-- The sign of the imaginary part of `τ δ` does not change on multiplying `δ` by a nonzero norm
`x * conj x`. -/
private theorem im_pos_iff (τ : K →+* ℂ) {δ x : K} (hx : x ≠ 0) :
    0 < (τ (δ * x * complexConj K x)).im ↔ 0 < (τ δ).im := by
  rw [mul_assoc, map_mul, map_mul, complexEmbedding_complexConj, Complex.mul_conj, mul_comm,
    Complex.im_ofReal_mul]
  exact mul_pos_iff_of_pos_left (Complex.normSq_pos.2 ((map_ne_zero τ).2 hx))

namespace SkewHermitianCMLine

/-- The skew-hermitian line given by a skew CM line `(B, δ)`: the module is the fractional ideal
`B`, with the pairing `b x y = δ * x * conj y`. -/
noncomputable abbrev ofIsSkewCMLine {Φ : Set (K →+* ℂ)}
    {B : FractionalIdeal (𝓞 K)⁰ K} {δ : K} (h : IsSkewCMLine Φ B δ) : SkewHermitianCMLine K where
  carrier := (B : Submodule (𝓞 K) K)
  invertible := by exact invertible_units (Units.mk0 B h.ne_zero)
  form := skewIdealForm B δ fun x hx y hy ↦ (h.mem_iff x).1 hx y hy
  form_swap x y := by
    ext
    simp [h.complexConj_eq_neg]
    ring
  bijective_form := by
    obtain ⟨r, hr, hrB⟩ := exists_ne_zero_mem_isInteger h.ne_zero
    have hr' : complexConj K (algebraMap (𝓞 K) K r) ≠ 0 :=
      (_root_.map_ne_zero _).2 (RingOfIntegers.coe_ne_zero_iff.2 hr)
    -- Evaluate at the nonzero vector `r` of `B`.
    have hcancel {a b : K} (hab : δ * a * complexConj K (algebraMap (𝓞 K) K r) =
        δ * b * complexConj K (algebraMap (𝓞 K) K r)) : a = b :=
      mul_left_cancel₀ h.scalar_ne_zero (mul_right_cancel₀ hr' hab)
    refine ⟨fun x x' hx ↦ Subtype.ext <| hcancel ?_, fun f ↦ ?_⟩
    · exact congr((($hx ⟨_, hrB⟩ : inverseDifferent K) : K))
    · obtain ⟨a, ha⟩ := exists_eq_mul_complexConj f
      have haδ : δ * (a / δ) = a := mul_div_cancel₀ a h.scalar_ne_zero
      have hmem : a / δ ∈ B := (h.mem_iff _).2 fun y hy ↦ by
        rw [haδ, ← ha ⟨y, hy⟩]
        exact (f ⟨y, hy⟩).property
      exact ⟨⟨a / δ, hmem⟩, LinearMap.ext fun y ↦ Subtype.ext <| by
        rw [coe_skewIdealForm_apply, haδ, ha]⟩

/-- A functional `φ` on a skew-hermitian line `X` with `φ x₀ ≠ 0` identifies the pairing of `X` with
`δ * φ x * conj (φ y)`, where `δ` is determined by the value at `x₀`. -/
private theorem coe_form_eq (X : SkewHermitianCMLine K) (φ : Dual (𝓞 K) X) {x₀ : X}
    (hφ : (φ x₀ : K) ≠ 0) (x y : X) :
    (X.form x y : K) =
      X.form x₀ x₀ / (φ x₀ * complexConj K (φ x₀)) * φ x * complexConj K (φ y) := by
  have h := congrArg ((↑) : inverseDifferent K → K) (X.apply_mul_star_smul_form φ x₀ x y)
  simp only [Submodule.coe_smul, Algebra.smul_def, map_mul, coe_star_ringOfIntegers,
    star_eq_complexConj] at h
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero hφ ((_root_.map_ne_zero _).2 hφ))]
  linear_combination h

/-- If a linear map `φ` from a skew-hermitian line `X` to `K` has image `B` and identifies the
pairing of `X` with `δ * x * conj y`, then `(B, δ)` is a skew CM line of the CM type of `X`. -/
private theorem isSkewCMLine_of_form_eq (X : SkewHermitianCMLine K) (φ : X →ₗ[𝓞 K] K)
    {B : FractionalIdeal (𝓞 K)⁰ K} {δ : K} (hB : ∀ z, z ∈ B ↔ ∃ x, φ x = z)
    (hform : ∀ x y, (X.form x y : K) = δ * φ x * complexConj K (φ y)) :
    IsSkewCMLine (X.cmType : Set (K →+* ℂ)) B δ := by
  have := Module.Invertible.nontrivial (𝓞 K) X
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have h0 := X.coe_form_self_ne_zero hx₀
  rw [hform] at h0
  have hφ' : complexConj K (φ x₀) ≠ 0 := right_ne_zero_of_mul h0
  have hδ : δ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
  have hφ : φ x₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
  refine ⟨?_, spanSingleton_mul_mul_conjugateFractionalIdeal_eq_dual_one_iff.2 fun z ↦ ⟨?_, ?_⟩,
    fun τ ↦ ?_⟩
  · have h := X.complexConj_form_self x₀
    rw [hform, map_mul, map_mul, complexConj_apply_apply] at h
    exact mul_right_cancel₀ (mul_ne_zero hφ hφ') (by linear_combination h)
  · intro hz y hy
    obtain ⟨x, rfl⟩ := (hB z).1 hz
    obtain ⟨y, rfl⟩ := (hB y).1 hy
    exact hform x y ▸ (X.form x y).property
  · intro hz
    -- The semilinear map `y ↦ δ * z * conj y` is `b x` for some `x`, and then `z = φ x`.
    let f : X →ₗ⋆[𝓞 K] inverseDifferent K :=
      { toFun y := ⟨δ * z * complexConj K (φ y), hz _ ((hB _).2 ⟨y, rfl⟩)⟩
        map_add' _ _ := by ext; simp; ring
        map_smul' _ _ := by ext; simp [Algebra.smul_def, starRingEnd_apply]; ring }
    obtain ⟨x, hx⟩ := X.bijective_form.2 f
    refine (hB z).2 ⟨x, mul_left_cancel₀ hδ (mul_right_cancel₀ hφ' ?_)⟩
    rw [← hform, hx]
    rfl
  · rw [SetLike.mem_coe, mem_cmType_iff hx₀, hform, im_pos_iff τ hφ]

/-- **Skew-hermitian lines are skew CM lines.** Every skew-hermitian line `X` over a CM field is
isometric to a fractional ideal `B` with the pairing `δ * x * conj y`, where `(B, δ)` is a skew CM
line whose type is the CM type of `X`. -/
theorem exists_nonempty_iso_ofIsSkewCMLine (X : SkewHermitianCMLine K) :
    ∃ (B : FractionalIdeal (𝓞 K)⁰ K) (δ : K)
      (h : IsSkewCMLine (X.cmType : Set (K →+* ℂ)) B δ), Nonempty (X ≅ ofIsSkewCMLine h) := by
  obtain ⟨I, ⟨e⟩⟩ := Module.Invertible.exists_linearEquiv_nonZeroDivisors (A := 𝓞 K) X
  have := Module.Invertible.nontrivial (𝓞 K) X
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  let φ : Dual (𝓞 K) X := (I : Ideal (𝓞 K)).subtype.comp e.toLinearMap
  have hform := coe_form_eq X φ (x₀ := x₀) (by simpa [φ] using hx₀)
  -- `e` followed by the inclusion of the ideal `I` in `K` as a fractional ideal.
  let e' : X ≃ₗ[𝓞 K] ((I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
    e.trans (coeIdealEquiv _).symm
  have he' (x : X) : (e' x : K) = φ x := coe_coeIdealEquiv_symm_apply _ _
  have h := isSkewCMLine_of_form_eq X ((Algebra.linearMap (𝓞 K) K).comp φ)
    (B := (I : Ideal (𝓞 K))) (fun z ↦ ⟨fun hz ↦ ?_, ?_⟩) hform
  · refine ⟨_, _, h, ⟨HermitianLine.isoMk e' fun x y ↦ Subtype.ext ?_⟩⟩
    refine (coe_skewIdealForm_apply _ _ (fun x hx y hy ↦ (h.mem_iff x).1 hx y hy) _ _).trans ?_
    rw [he', he']
    exact (hform x y).symm
  · exact ⟨e'.symm ⟨z, hz⟩, (he' _).symm.trans (congrArg Subtype.val (e'.apply_symm_apply _))⟩
  · rintro ⟨x, rfl⟩
    have h := (e' x).property
    rwa [he'] at h

/-- The CM type of the skew-hermitian line given by a skew CM line `(B, δ)` is the type of
`(B, δ)`. -/
@[simp]
theorem cmType_ofIsSkewCMLine {Φ : Set (K →+* ℂ)} {B : FractionalIdeal (𝓞 K)⁰ K} {δ : K}
    (h : IsSkewCMLine Φ B δ) : (ofIsSkewCMLine h).cmType = h.toCMType := by
  obtain ⟨x, hx, hxB⟩ := exists_ne_zero_mem_isInteger h.ne_zero
  have hx' : algebraMap (𝓞 K) K x ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hx
  let y : ofIsSkewCMLine h := ⟨_, hxB⟩
  ext τ
  rw [mem_cmType_iff (x := y) fun hy ↦ hx' congr(($hy : K)), h.mem_toCMType, h.mem_iff_im_pos,
    coe_skewIdealForm_apply, im_pos_iff τ hx']

end SkewHermitianCMLine

end TauCeti.NumberField.IsCMField
