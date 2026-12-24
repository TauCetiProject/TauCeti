/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.HermitianLine.Tensor
public import TauCeti.NumberTheory.NumberField.CMField.Basic
public import TauCeti.NumberTheory.NumberField.CMField.Different
public import TauCeti.NumberTheory.NumberField.CMType.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.PicardGroup.Contraction

/-!
# Hermitian and skew-hermitian lines over a CM field

Let `K` be a CM field with complex conjugation `conj`, and let `𝔡⁻¹ = dual ℤ ℚ 1` be its inverse
different. Two groupoids of hermitian lines (`TauCeti.HermitianLine`) over `𝓞 K` are considered:

* `TauCeti.NumberField.IsCMField.HermitianCMLine K`, the groupoid `P⁺` of invertible modules `X`
  with a perfect pairing `h` with values in `𝓞 K`, linear in the first argument, such that
  `h y x = conj (h x y)`;
* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine K`, the groupoid `P⁻` of invertible modules `L`
  with a perfect pairing `b` with values in `𝔡⁻¹`, linear in the first argument, such that
  `b y x = -conj (b x y)`.

The first is a monoidal category under tensor product, and it acts on the second. The automorphism
group of an object of either groupoid is the group `unitary (𝓞 K)` of units `u` with
`u * conj u = 1` (`TauCeti.HermitianLine.autEquivUnitary`).

If `(L, b)` is a skew-hermitian line and `τ` a complex embedding, then `τ (b x x)` is purely
imaginary and nonzero for `x ≠ 0`, and the sign of its imaginary part does not depend on `x`. The
embeddings at which it is positive form a CM type. Likewise `τ (h x x)` is real for a hermitian line
`(X, h)`, of constant sign, and tensoring with `X` changes the CM type exactly at the embeddings at
which this sign is negative.

## Main definitions

* `TauCeti.NumberField.IsCMField.HermitianCMLine`,
  `TauCeti.NumberField.IsCMField.SkewHermitianCMLine`: the two groupoids.
* `TauCeti.NumberField.IsCMField.HermitianCMLine.IsPositiveAt`: positivity of a hermitian line at a
  complex embedding.
* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.cmType`: the CM type of a skew-hermitian line.

## Main results

* `TauCeti.NumberField.IsCMField.HermitianCMLine.isPositiveAt_tensorObj_iff`: the signs of a tensor
  product of hermitian lines.
* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.mem_cmType_actionObj_iff`: the CM type of a
  tensor product.
* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.cmType_actionObj_of_forall_isPositiveAt`:
  totally positive hermitian lines preserve the CM type.
* `TauCeti.NumberField.IsCMField.SkewHermitianCMLine.cmType_ofUnit_neg_one_actionObj`: the hermitian
  line `(𝓞 K, -1)` conjugates the CM type.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), §4.2, Definitions 4.3 and 4.4.
-/

public section

open CategoryTheory Module MonoidalCategory NumberField TensorProduct
open scoped MonoidalLeftAction

universe u

namespace TauCeti.NumberField.IsCMField

open _root_.NumberField.IsCMField

section Sign

variable {K : Type*} [Field K] [CharZero K] [IsCMField K] [Algebra.IsIntegral ℚ K]
  {ω : Type*} [AddCommGroup ω] [Module (𝓞 K) ω] {ι : ω →ₗ⋆[𝓞 K] ω}

/-- For nonzero vectors `x` and `y` of a hermitian line whose coefficient line is mapped to `K` by
`j`, the values `b x x` and `b y y` differ by a positive real factor at every complex embedding. -/
private theorem exists_pos_mul_eq (X : HermitianLine ι) (j : ω →ₗ[𝓞 K] K) (τ : K →+* ℂ) {x y : X}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ τ (j (X.form y y)) = c * τ (j (X.form x x)) := by
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_ne_zero (𝓞 K) hx
  have hφy : φ y ≠ 0 :=
    (map_ne_zero_iff φ (Module.Invertible.injective_of_ne_zero fun h ↦ hφ (by simp [h]))).2 hy
  -- `τ (a * conj a)` is the positive real number `|τ a|²`.
  have hpos {a : 𝓞 K} (ha : a ≠ 0) : 0 < Complex.normSq (τ a) :=
    Complex.normSq_pos.2 ((map_ne_zero τ).2 (RingOfIntegers.coe_ne_zero_iff.2 ha))
  have key := congr(τ (j $(X.apply_mul_star_smul_form φ x y y)))
  simp only [map_smul, Algebra.smul_def, map_mul, coe_star_ringOfIntegers, star_eq_complexConj,
    complexEmbedding_complexConj, Complex.mul_conj] at key
  refine ⟨Complex.normSq (τ (φ y)) / Complex.normSq (τ (φ x)), div_pos (hpos hφy) (hpos hφ), ?_⟩
  have := Complex.ofReal_ne_zero.2 (hpos hφ).ne'
  push_cast
  field_simp
  linear_combination key

end Sign

section Hermitian

variable (K : Type u) [Field K] [CharZero K] [IsCMField K] [Algebra.IsIntegral ℚ K]

/-- The *hermitian lines* over a CM field `K`: invertible `𝓞 K`-modules with a perfect hermitian
pairing with values in `𝓞 K`. -/
abbrev HermitianCMLine := ScalarHermitianLine (𝓞 K)

variable {K}

namespace HermitianCMLine

variable (X : HermitianCMLine K)

/-- The values `h x x` of a hermitian line over a CM field are fixed by complex conjugation. -/
theorem complexConj_form_self (x : X) : complexConj K (X.form x x : 𝓞 K) = (X.form x x : 𝓞 K) := by
  have h := congrArg ((↑) : 𝓞 K → K) (X.form_swap x x)
  simpa [coe_star_ringOfIntegers, star_eq_complexConj] using h.symm

/-- A hermitian line `(X, h)` over a CM field is *positive at* a complex embedding `τ` if
`τ (h x x) > 0` for some vector `x`, or equivalently for every nonzero vector `x`
(`TauCeti.NumberField.IsCMField.HermitianCMLine.isPositiveAt_iff`). -/
def IsPositiveAt (τ : K →+* ℂ) : Prop :=
  ∃ x : X, 0 < (τ (X.form x x : 𝓞 K)).re

variable {X} in
/-- Positivity of a hermitian line at a complex embedding is tested by any nonzero vector. -/
theorem isPositiveAt_iff {τ : K →+* ℂ} {x : X} (hx : x ≠ 0) :
    X.IsPositiveAt τ ↔ 0 < (τ (X.form x x : 𝓞 K)).re := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun h ↦ ⟨x, h⟩⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  obtain ⟨c, hc, h⟩ := exists_pos_mul_eq X (Algebra.linearMap (𝓞 K) K) τ hy0 hx
  rw [Algebra.linearMap_apply, Algebra.linearMap_apply] at h
  rw [h, Complex.re_ofReal_mul]
  exact mul_pos hc hy

/-- Isometric hermitian lines are positive at the same embeddings. -/
theorem isPositiveAt_congr {X Y : HermitianCMLine K} (f : X ⟶ Y) (τ : K →+* ℂ) :
    X.IsPositiveAt τ ↔ Y.IsPositiveAt τ :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨f.toLinearEquiv x, by simpa using hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨(Groupoid.inv f).toLinearEquiv y, by
      rwa [HermitianLine.Hom.form_map (Groupoid.inv f)]⟩⟩

/-- The hermitian line `(𝓞 K, r)`, for a unit `r` fixed by complex conjugation, is positive at `τ`
if and only if `τ r` is positive. -/
theorem isPositiveAt_ofUnit (r : (𝓞 K)ˣ) (hr : star (r : 𝓞 K) = r) (τ : K →+* ℂ) :
    IsPositiveAt (ScalarHermitianLine.ofUnit r hr) τ ↔ 0 < (τ (r : 𝓞 K)).re := by
  rw [isPositiveAt_iff (x := (1 : 𝓞 K)) one_ne_zero]
  simp

/-- The unit `(𝓞 K, 1)` of the tensor product of hermitian lines is positive at every complex
embedding. -/
@[simp]
theorem isPositiveAt_tensorUnit (τ : K →+* ℂ) : IsPositiveAt (𝟙_ (HermitianCMLine K)) τ :=
  ⟨(1 : 𝓞 K), by simp⟩

/-- The tensor product of two hermitian lines is positive at a complex embedding if and only if both
are positive there or neither is. -/
theorem isPositiveAt_tensorObj_iff (X Y : HermitianCMLine K) (τ : K →+* ℂ) :
    IsPositiveAt (X ⊗ Y) τ ↔ (X.IsPositiveAt τ ↔ Y.IsPositiveAt τ) := by
  have := Module.Invertible.nontrivial (𝓞 K) X
  have := Module.Invertible.nontrivial (𝓞 K) Y
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  have hX := re_complexEmbedding_ne_zero_of_complexConj_eq (X.complexConj_form_self x)
    (RingOfIntegers.coe_ne_zero_iff.2 (X.form_self_ne_zero hx)) τ
  have hY := re_complexEmbedding_ne_zero_of_complexConj_eq (Y.complexConj_form_self y)
    (RingOfIntegers.coe_ne_zero_iff.2 (Y.form_self_ne_zero hy)) τ
  have hmul : ((X.form x x * Y.form y y : 𝓞 K) : K) = X.form x x * Y.form y y :=
    map_mul (algebraMap (𝓞 K) K) _ _
  rw [isPositiveAt_iff (X := X ⊗ Y) (tmul_ne_zero hx hy),
    ScalarHermitianLine.tensorObj_form_tmul_tmul, isPositiveAt_iff hx, isPositiveAt_iff hy,
    hmul, map_mul, Complex.mul_re,
    im_complexEmbedding_eq_zero_of_complexConj_eq (X.complexConj_form_self x), zero_mul, sub_zero,
    mul_pos_iff]
  grind

end HermitianCMLine

end Hermitian

variable (K : Type u) [Field K] [NumberField K] [IsCMField K]

/-- The *skew-hermitian lines* over a CM field `K`: invertible `𝓞 K`-modules `L` with a perfect
pairing `b` with values in the inverse different `𝔡⁻¹`, linear in the first argument, such that
`b y x = -conj (b x y)`. -/
abbrev SkewHermitianCMLine := HermitianLine.{u} (-conjInverseDifferent K)

variable {K}

namespace SkewHermitianCMLine

variable (X : SkewHermitianCMLine K)

/-- The pairing of a skew-hermitian line over a CM field satisfies `b y x = -conj (b x y)`. -/
theorem coe_form_swap (x y : X) : (X.form y x : K) = -complexConj K (X.form x y) := by
  rw [X.form_swap x y, LinearMap.neg_apply, Submodule.coe_neg,
    coe_conjInverseDifferent_apply]

/-- The values `b x x` of a skew-hermitian line over a CM field are negated by complex
conjugation. -/
theorem complexConj_form_self (x : X) :
    complexConj K (X.form x x) = -(X.form x x : K) := by
  exact (neg_eq_iff_eq_neg.2 (X.coe_form_swap x x)).symm

/-- The values `b x x` of a skew-hermitian line at nonzero vectors are not zero. -/
theorem coe_form_self_ne_zero {x : X} (hx : x ≠ 0) : (X.form x x : K) ≠ 0 := by
  simpa using X.form_self_ne_zero hx

variable {X} in
/-- The sign of the imaginary part of `τ (b x x)` is the same for all nonzero vectors `x`. -/
private theorem im_pos_of_im_pos {τ : K →+* ℂ} {x y : X} (hx : x ≠ 0)
    (hy : 0 < (τ (X.form y y)).im) : 0 < (τ (X.form x x)).im := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  obtain ⟨c, hc, h⟩ := exists_pos_mul_eq X (inverseDifferent K).subtype τ hy0 hx
  rw [Submodule.subtype_apply, Submodule.subtype_apply] at h
  rw [h, Complex.im_ofReal_mul]
  exact mul_pos hc hy

/-- The *CM type* of a skew-hermitian line `(X, b)` over a CM field: the set of complex embeddings
`τ` with `Im τ (b x x) > 0` for some vector `x`, or equivalently for every nonzero vector `x`
(`TauCeti.NumberField.IsCMField.SkewHermitianCMLine.mem_cmType_iff`). -/
def cmType : CMType K where
  carrier := {τ | ∃ x : X, 0 < (τ (X.form x x)).im}
  star_mem_iff' τ := by
    have := Module.Invertible.nontrivial (𝓞 K) X
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have him := im_complexEmbedding_ne_zero_of_complexConj_eq_neg (X.complexConj_form_self x)
      (X.coe_form_self_ne_zero hx) τ
    have hiff (σ : K →+* ℂ) : σ ∈ {τ | ∃ x : X, 0 < (τ (X.form x x)).im} ↔
        0 < (σ (X.form x x)).im :=
      ⟨fun ⟨_, hy⟩ ↦ im_pos_of_im_pos hx hy, fun h ↦ ⟨x, h⟩⟩
    rw [hiff, hiff, RingHom.star_apply, Complex.star_def, Complex.conj_im, neg_pos, not_lt]
    exact him.le_iff_lt.symm

variable {X} in
/-- The CM type of a skew-hermitian line is tested by any nonzero vector. -/
theorem mem_cmType_iff {τ : K →+* ℂ} {x : X} (hx : x ≠ 0) :
    τ ∈ X.cmType ↔ 0 < (τ (X.form x x)).im :=
  ⟨fun ⟨_, hy⟩ ↦ im_pos_of_im_pos hx hy, fun h ↦ ⟨x, h⟩⟩

/-- Isometric skew-hermitian lines have the same CM type. -/
theorem cmType_congr {X Y : SkewHermitianCMLine K} (f : X ⟶ Y) : X.cmType = Y.cmType := by
  have := Module.Invertible.nontrivial (𝓞 K) X
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  ext τ
  rw [mem_cmType_iff hx, mem_cmType_iff (f.toLinearEquiv.map_ne_zero_iff.2 hx),
    HermitianLine.Hom.form_map]

/-- **Tensoring with a hermitian line.** The CM type of `X ⊗ Y`, for a hermitian line `X` and a
skew-hermitian line `Y`, agrees with the CM type of `Y` exactly at the embeddings at which `X` is
positive. -/
theorem mem_cmType_actionObj_iff (X : HermitianCMLine K) (Y : SkewHermitianCMLine K)
    (τ : K →+* ℂ) :
    τ ∈ cmType (X ⊙ₗ Y) ↔ (τ ∈ Y.cmType ↔ X.IsPositiveAt τ) := by
  have := Module.Invertible.nontrivial (𝓞 K) X
  have := Module.Invertible.nontrivial (𝓞 K) Y
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  have hre := re_complexEmbedding_ne_zero_of_complexConj_eq (X.complexConj_form_self x)
    (RingOfIntegers.coe_ne_zero_iff.2 (X.form_self_ne_zero hx)) τ
  have him := im_complexEmbedding_ne_zero_of_complexConj_eq_neg (Y.complexConj_form_self y)
    (Y.coe_form_self_ne_zero hy) τ
  rw [mem_cmType_iff (X := X ⊙ₗ Y) (tmul_ne_zero hx hy),
    ScalarHermitianLine.actionObj_form_tmul_tmul, mem_cmType_iff hy,
    HermitianCMLine.isPositiveAt_iff hx, Submodule.coe_smul, Algebra.smul_def, map_mul,
    Complex.mul_im,
    im_complexEmbedding_eq_zero_of_complexConj_eq (X.complexConj_form_self x), zero_mul, add_zero,
    mul_pos_iff]
  grind

/-- Tensoring with a totally positive hermitian line preserves the CM type. -/
theorem cmType_actionObj_of_forall_isPositiveAt {X : HermitianCMLine K}
    (hX : ∀ τ, X.IsPositiveAt τ) (Y : SkewHermitianCMLine K) : cmType (X ⊙ₗ Y) = Y.cmType := by
  ext τ
  simp [mem_cmType_actionObj_iff, hX τ]

/-- Tensoring with the hermitian line `(𝓞 K, -1)` replaces the CM type by its conjugate. -/
theorem cmType_ofUnit_neg_one_actionObj (Y : SkewHermitianCMLine K) :
    cmType (ScalarHermitianLine.ofUnit (-1 : (𝓞 K)ˣ) (by simp) ⊙ₗ Y) = star Y.cmType := by
  ext τ
  simp [mem_cmType_actionObj_iff, HermitianCMLine.isPositiveAt_ofUnit, zero_le_one.not_gt]

end SkewHermitianCMLine

end TauCeti.NumberField.IsCMField
