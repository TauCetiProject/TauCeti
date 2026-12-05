/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.NumberTheory.NumberField.CMField.FractionalIdeal
public import TauCeti.NumberTheory.NumberField.CMType.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.RingTheory.FractionalIdeal.Basic

/-!
# Skew-Hermitian CM lines

Let `K` be a CM field with complex conjugation `x ↦ conj x`, and let `𝔡⁻¹ = dual ℤ ℚ 1` be its
inverse different, the trace dual of `𝓞 K`. For a fractional ideal `B` of `𝓞 K` and `δ ∈ K` with
`conj δ = -δ`, the form `b(x, y) = δ x conj y` on `B` is skew-Hermitian. Following
Feng–Galatius–Venkatesh, `(B, δ)` is a *skew CM line* of type `Φ`
(`TauCeti.NumberField.IsCMField.IsSkewCMLine Φ B δ`) when `b` is perfect with values in `𝔡⁻¹`,
that is `(δ) B conj B = 𝔡⁻¹`, and `Φ` is the set of complex embeddings `τ` with `Im τ(δ) > 0`.

Perfection is stronger than `b` taking values in `𝔡⁻¹`: the equation `(δ) B conj B = 𝔡⁻¹` says
that `B` is exactly the set of `x ∈ K` with `δ x conj y ∈ 𝔡⁻¹` for all `y ∈ B`. For instance, in
`ℚ(i)` the inverse different is `(i/2)`, so `B = ℤ[i]` with `δ = i/2` is a skew CM line, while
`δ = i` gives a form with values in `𝔡⁻¹` that is not perfect.

The type of a skew CM line is a CM type, determined by the scalar. Tensoring with a Hermitian
line `(X, t)`, where `conj t = t` and `(t) X conj X = 𝓞 K`, gives the skew CM line `(B X, δ t)`,
whose type differs from `Φ` exactly at the embeddings at which `t` is negative. In particular,
replacing `(B, δ)` by `((a) B, δ / (a conj a))` for `a ≠ 0` preserves the type, and negating `δ`
replaces the type by its complement.

## Main definitions

* `TauCeti.NumberField.IsCMField.IsSkewCMLine Φ B δ`: `(B, δ)` is a skew CM line of type `Φ`.
* `TauCeti.NumberField.IsCMField.IsSkewCMLine.toCMType`: the type of a skew CM line, as a
  `TauCeti.CMType`.

## Main results

* `TauCeti.NumberField.IsCMField.spanSingleton_mul_mul_conjugateFractionalIdeal_eq_dual_one_iff`:
  `(δ) B conj B = 𝔡⁻¹` if and only if `b` is perfect with values in `𝔡⁻¹`.
* `TauCeti.NumberField.IsCMField.IsSkewCMLine.ne_zero`,
  `TauCeti.NumberField.IsCMField.IsSkewCMLine.scalar_ne_zero`: the ideal and the scalar of a skew
  CM line are nonzero, and `TauCeti.NumberField.IsCMField.IsSkewCMLine.im_ne_zero`: so is the
  imaginary part of the scalar at every embedding.
* `TauCeti.NumberField.IsCMField.IsSkewCMLine.mul`: tensoring with a Hermitian line, and its
  special cases `TauCeti.NumberField.IsCMField.IsSkewCMLine.mul_of_forall_pos` (totally positive
  lines preserve the type), `TauCeti.NumberField.IsCMField.IsSkewCMLine.spanSingleton_mul`
  (change of representative), and
  `TauCeti.NumberField.IsCMField.IsSkewCMLine.mul_mul_inv_conjugateFractionalIdeal`
  (twisting by `L (conj L)⁻¹`).
* `TauCeti.NumberField.IsCMField.IsSkewCMLine.neg`,
  `TauCeti.NumberField.IsCMField.IsSkewCMLine.toCMType_neg`: negating the scalar complements the
  type, that is, conjugates the CM type.
* `TauCeti.NumberField.IsCMField.isSkewCMLine_one`: if `𝔡⁻¹ = (δ)` with `conj δ = -δ`, then
  `(𝓞 K, δ)` is a skew CM line.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), §4.2, Definitions 4.3 and 4.4, and the proof of Proposition 4.7.
-/

public section

open NumberField FractionalIdeal
open scoped nonZeroDivisors

namespace TauCeti.NumberField.IsCMField

open _root_.NumberField.IsCMField

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

/-- The ideal equation of a skew CM line fails when the ideal or the scalar is zero, since the
inverse different is nonzero. -/
private theorem spanSingleton_mul_mul_conjugateFractionalIdeal_ne_dual_one
    {B : FractionalIdeal (𝓞 K)⁰ K} {δ : K} (h : B = 0 ∨ δ = 0) :
    spanSingleton (𝓞 K)⁰ δ * B * conjugateFractionalIdeal K B ≠ dual ℤ ℚ 1 := by
  have h1 : dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := dual_ne_zero ℤ ℚ one_ne_zero
  rcases h with rfl | rfl <;> simpa using h1.symm

/-- The form `b(x, y) = δ x conj y` on a fractional ideal `B` of a CM field is perfect with values
in the inverse different `𝔡⁻¹ = dual ℤ ℚ 1`, in the sense that `B` is exactly the set of `x` with
`δ x conj y ∈ 𝔡⁻¹` for all `y ∈ B`, if and only if `(δ) B conj B = 𝔡⁻¹`. -/
theorem spanSingleton_mul_mul_conjugateFractionalIdeal_eq_dual_one_iff
    {B : FractionalIdeal (𝓞 K)⁰ K} {δ : K} :
    spanSingleton (𝓞 K)⁰ δ * B * conjugateFractionalIdeal K B = dual ℤ ℚ 1 ↔
      ∀ x : K, x ∈ B ↔
        ∀ y ∈ B, δ * x * complexConj K y ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
  by_cases hB : B = 0
  · subst hB
    refine iff_of_false (spanSingleton_mul_mul_conjugateFractionalIdeal_ne_dual_one (.inl rfl))
      fun h ↦ one_ne_zero ((mem_zero_iff _).1 ((h 1).2 fun y hy ↦ ?_))
    rw [(mem_zero_iff _).1 hy, map_zero, mul_zero]
    exact FractionalIdeal.zero_mem _
  by_cases hδ : δ = 0
  · subst hδ
    obtain ⟨x, hx⟩ := exists_notMem_of_not_isField (RingOfIntegers.not_isField K) B
    refine iff_of_false (spanSingleton_mul_mul_conjugateFractionalIdeal_ne_dual_one (.inr rfl))
      fun h ↦ hx ((h x).2 fun y _ ↦ ?_)
    rw [zero_mul, zero_mul]
    exact FractionalIdeal.zero_mem _
  have hC : spanSingleton (𝓞 K)⁰ δ * conjugateFractionalIdeal K B ≠ 0 :=
    mul_ne_zero (spanSingleton_ne_zero_iff.2 hδ) ((_root_.map_ne_zero _).2 hB)
  -- The pairing condition on `x` says that `(x) * ((δ) conj B) ≤ 𝔡⁻¹`.
  have key (x : K) :
      (∀ y ∈ B, δ * x * complexConj K y ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) ↔
      x ∈ dual ℤ ℚ 1 / (spanSingleton (𝓞 K)⁰ δ * conjugateFractionalIdeal K B) := by
    rw [← spanSingleton_le_iff_mem, le_div_iff_mul_le hC, ← mul_assoc, ← map_mul, mul_comm x,
      spanSingleton_mul_le_iff]
    refine ⟨fun h z hz ↦ ?_, fun h y hy ↦ h _ ?_⟩
    · simpa using h _ (mem_conjugateFractionalIdeal_iff.1 hz)
    · rwa [mem_conjugateFractionalIdeal_iff, complexConj_apply_apply]
  simp_rw [key, ← FractionalIdeal.ext_iff, eq_div_iff hC]
  rw [mul_left_comm, mul_assoc]

/-- `(B, δ)` is a *skew CM line* of type `Φ` in the CM field `K`: the skew-Hermitian form
`b(x, y) = δ x conj y` on the fractional ideal `B` is perfect with values in the inverse
different `𝔡⁻¹ = dual ℤ ℚ 1`, and `Φ` is the set of complex embeddings `τ` with `Im τ(δ) > 0`.
Then `B ≠ 0` and `δ ≠ 0` (`IsSkewCMLine.ne_zero`, `IsSkewCMLine.scalar_ne_zero`), and `Φ` is a
CM type (`IsSkewCMLine.toCMType`). See Feng–Galatius–Venkatesh, Definitions 4.3 and 4.4. -/
structure IsSkewCMLine (Φ : Set (K →+* ℂ)) (B : FractionalIdeal (𝓞 K)⁰ K) (δ : K) : Prop where
  /-- The scalar is purely imaginary, so that the form is skew-Hermitian. -/
  complexConj_eq_neg : complexConj K δ = -δ
  /-- The form is perfect with values in the inverse different. -/
  spanSingleton_mul_mul_eq_dual :
    spanSingleton (𝓞 K)⁰ δ * B * conjugateFractionalIdeal K B = dual ℤ ℚ 1
  /-- The type consists of the embeddings at which the scalar has positive imaginary part. -/
  mem_iff_im_pos (τ : K →+* ℂ) : τ ∈ Φ ↔ 0 < (τ δ).im

namespace IsSkewCMLine

variable {Φ : Set (K →+* ℂ)} {B : FractionalIdeal (𝓞 K)⁰ K} {δ : K}

/-- The fractional ideal of a skew CM line is nonzero. -/
theorem ne_zero (h : IsSkewCMLine Φ B δ) : B ≠ 0 := fun hB ↦
  spanSingleton_mul_mul_conjugateFractionalIdeal_ne_dual_one (.inl hB)
    h.spanSingleton_mul_mul_eq_dual

/-- The scalar of a skew CM line is nonzero. -/
theorem scalar_ne_zero (h : IsSkewCMLine Φ B δ) : δ ≠ 0 := fun hδ ↦
  spanSingleton_mul_mul_conjugateFractionalIdeal_ne_dual_one (.inr hδ)
    h.spanSingleton_mul_mul_eq_dual

/-- The form of a skew CM line is perfect: `B` is exactly the set of `x` with `δ x conj y ∈ 𝔡⁻¹`
for all `y ∈ B`. -/
theorem mem_iff (h : IsSkewCMLine Φ B δ) (x : K) :
    x ∈ B ↔ ∀ y ∈ B, δ * x * complexConj K y ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) :=
  spanSingleton_mul_mul_conjugateFractionalIdeal_eq_dual_one_iff.1
    h.spanSingleton_mul_mul_eq_dual x

/-- The type of a skew CM line is determined by its scalar. -/
theorem eq_setOf_im_pos (h : IsSkewCMLine Φ B δ) : Φ = {τ : K →+* ℂ | 0 < (τ δ).im} :=
  Set.ext h.mem_iff_im_pos

/-- At every complex embedding, the scalar of a skew CM line is purely imaginary. -/
theorem re_eq_zero (h : IsSkewCMLine Φ B δ) (τ : K →+* ℂ) : (τ δ).re = 0 :=
  re_complexEmbedding_eq_zero_of_complexConj_eq_neg h.complexConj_eq_neg τ

/-- At every complex embedding, the scalar of a skew CM line has nonzero imaginary part. -/
theorem im_ne_zero (h : IsSkewCMLine Φ B δ) (τ : K →+* ℂ) : (τ δ).im ≠ 0 :=
  im_complexEmbedding_ne_zero_of_complexConj_eq_neg h.complexConj_eq_neg h.scalar_ne_zero τ

/-- The type of a skew CM line, as a CM type: it contains exactly one embedding from each
conjugate pair. -/
def toCMType (h : IsSkewCMLine Φ B δ) : CMType K where
  carrier := Φ
  star_mem_iff' τ := by
    rw [h.mem_iff_im_pos, h.mem_iff_im_pos, RingHom.star_apply, Complex.star_def,
      Complex.conj_im, neg_pos, not_lt]
    exact (h.im_ne_zero τ).le_iff_lt.symm

/-- The embeddings of the CM type of a skew CM line are those of its type. -/
@[simp]
theorem coe_toCMType (h : IsSkewCMLine Φ B δ) : (h.toCMType : Set (K →+* ℂ)) = Φ :=
  (rfl)

/-- An embedding lies in the CM type of a skew CM line exactly when it lies in its type. -/
@[simp]
theorem mem_toCMType (h : IsSkewCMLine Φ B δ) {τ : K →+* ℂ} : τ ∈ h.toCMType ↔ τ ∈ Φ :=
  Iff.rfl

/-- **Tensoring with a Hermitian line.** Let `t ∈ K` be fixed by conjugation and `X` a fractional
ideal with `(t) X conj X = 𝓞 K`, so that `(x, y) ↦ t x conj y` is a perfect Hermitian form on
`X`. Then `(B X, δ t)` is a skew CM line, whose type agrees with `Φ` exactly at the embeddings at
which `t` is positive. -/
theorem mul (h : IsSkewCMLine Φ B δ) {t : K} (ht : complexConj K t = t)
    {X : FractionalIdeal (𝓞 K)⁰ K}
    (hX : spanSingleton (𝓞 K)⁰ t * X * conjugateFractionalIdeal K X = 1) :
    IsSkewCMLine {τ | τ ∈ Φ ↔ 0 < (τ t).re} (B * X) (δ * t) where
  complexConj_eq_neg := by rw [map_mul, h.complexConj_eq_neg, ht, neg_mul]
  spanSingleton_mul_mul_eq_dual := by
    rw [← h.spanSingleton_mul_mul_eq_dual, ← mul_one (_ * B * _), ← hX, map_mul, map_mul]
    ring
  mem_iff_im_pos τ := by
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp at hX
    have hre := re_complexEmbedding_ne_zero_of_complexConj_eq ht ht0 τ
    rw [Set.mem_ofPred_eq, h.mem_iff_im_pos, map_mul, Complex.mul_im, h.re_eq_zero, zero_mul,
      zero_add, mul_pos_iff]
    rcases (h.im_ne_zero τ).lt_or_gt with h₁ | h₁ <;> rcases hre.lt_or_gt with h₂ | h₂ <;>
      simp [h₁, h₂, h₁.not_gt, h₂.not_gt]

/-- Tensoring a skew CM line with a totally positive Hermitian line preserves its type. -/
theorem mul_of_forall_pos (h : IsSkewCMLine Φ B δ) {t : K} (ht : complexConj K t = t)
    (hpos : ∀ τ : K →+* ℂ, 0 < (τ t).re) {X : FractionalIdeal (𝓞 K)⁰ K}
    (hX : spanSingleton (𝓞 K)⁰ t * X * conjugateFractionalIdeal K X = 1) :
    IsSkewCMLine Φ (B * X) (δ * t) := by
  simpa [hpos] using h.mul ht hX

/-- **Change of representative.** For `a ≠ 0`, replacing `B` by `(a) B` and `δ` by
`δ / (a conj a)` gives a skew CM line of the same type. -/
theorem spanSingleton_mul (h : IsSkewCMLine Φ B δ) {a : K} (ha : a ≠ 0) :
    IsSkewCMLine Φ (spanSingleton (𝓞 K)⁰ a * B) (δ / (a * complexConj K a)) := by
  have hconj : complexConj K a ≠ 0 := (_root_.map_ne_zero _).2 ha
  rw [mul_comm (spanSingleton _ a), div_eq_mul_inv]
  refine h.mul_of_forall_pos (by rw [map_inv₀, map_mul, complexConj_apply_apply, mul_comm])
    (fun τ ↦ ?_) ?_
  · rw [map_inv₀, map_mul, complexEmbedding_complexConj, Complex.mul_conj, ← Complex.ofReal_inv,
      Complex.ofReal_re]
    exact inv_pos.2 (Complex.normSq_pos.2 ((map_ne_zero τ).2 ha))
  · rw [conjugateFractionalIdeal_spanSingleton, ← map_mul, ← map_mul, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero ha hconj), map_one]

/-- Twisting a skew CM line by `L (conj L)⁻¹` for a nonzero fractional ideal `L` gives a skew CM
line with the same scalar and type. -/
theorem mul_mul_inv_conjugateFractionalIdeal (h : IsSkewCMLine Φ B δ)
    {L : FractionalIdeal (𝓞 K)⁰ K} (hL : L ≠ 0) :
    IsSkewCMLine Φ (B * (L * (conjugateFractionalIdeal K L)⁻¹)) δ := by
  have hL' : conjugateFractionalIdeal K L ≠ 0 := (_root_.map_ne_zero _).2 hL
  have h' := h.mul_of_forall_pos (t := 1) (by simp) (by simp)
    (X := L * (conjugateFractionalIdeal K L)⁻¹) (by
      rw [map_one, one_mul, map_mul, map_inv₀, conjugateFractionalIdeal_conjugateFractionalIdeal]
      field_simp)
  rwa [mul_one] at h'

/-- Negating the scalar of a skew CM line replaces its type by the complementary type. -/
theorem neg (h : IsSkewCMLine Φ B δ) : IsSkewCMLine Φᶜ B (-δ) where
  complexConj_eq_neg := by rw [map_neg, h.complexConj_eq_neg]
  spanSingleton_mul_mul_eq_dual := by
    have hneg : spanSingleton (𝓞 K)⁰ (-δ) = spanSingleton (𝓞 K)⁰ δ :=
      spanSingleton_eq_spanSingleton.2 ⟨-1, by simp⟩
    rw [hneg, h.spanSingleton_mul_mul_eq_dual]
  mem_iff_im_pos τ := by
    rw [Set.mem_compl_iff, h.mem_iff_im_pos, map_neg, Complex.neg_im, neg_pos, not_lt]
    exact (h.im_ne_zero τ).le_iff_lt

/-- Negating the scalar of a skew CM line conjugates its CM type. -/
@[simp]
theorem toCMType_neg (h : IsSkewCMLine Φ B δ) : h.neg.toCMType = star h.toCMType :=
  SetLike.coe_injective (by simp)

end IsSkewCMLine

/-- If the inverse different is generated by `δ` with `conj δ = -δ`, then `(𝓞 K, δ)` is a skew CM
line, whose type is determined by `δ`. -/
theorem isSkewCMLine_one {δ : K} (hδ : complexConj K δ = -δ)
    (hdual : spanSingleton (𝓞 K)⁰ δ = dual ℤ ℚ 1) :
    IsSkewCMLine {τ : K →+* ℂ | 0 < (τ δ).im} 1 δ where
  complexConj_eq_neg := hδ
  spanSingleton_mul_mul_eq_dual := by rw [map_one, mul_one, mul_one, hdual]
  mem_iff_im_pos _ := Iff.rfl

end TauCeti.NumberField.IsCMField
