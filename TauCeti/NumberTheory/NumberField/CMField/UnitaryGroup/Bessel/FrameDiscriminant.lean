/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Discriminant
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# Positivity of the Bessel frame discriminant over a CM field

Let `E` be a CM field, `n` a natural number, and let `γ` preserve the split form of `ϱ`
hyperbolic planes and the middle block `diag(1_κ, -n)`. Under every complex embedding `φ`,
`star v ⬝ᵥ v` is a sum of squared norms (`RingHom.map_star_dotProduct_self`), so for `n > 0` the
form `diag(1_κ, n)` is anisotropic. With `TauCeti.besselFrameDiscriminant_eq_mul_star_dotProduct`
this makes the frame discriminant of `γ` `n` times a sum of squared norms under `φ`; with
`TauCeti.besselFrameDiscriminant_eq_zero_of_det_eq_zero`, a nonzero discriminant forces an
invertible frame Gram matrix. In norms, `‖φ D(γ)‖ + (n ‖φ δ_ϱ‖)² = ‖φ δ_{ϱ+1}‖²`, where `D(γ)` is
the frame discriminant and `δ_ϱ`, `δ_{ϱ+1}` are the last two leading minors of the frame Gram
matrix.

## Main results

* `TauCeti.eq_zero_of_star_dotProduct_middleGram_neg_natCast_mulVec_eq_zero`: the form
  `diag(1_κ, n)` is anisotropic over `E`.
* `TauCeti.besselFrameDiscriminant_pos_or_eq_zero`: either the frame discriminant is positive
  under every complex embedding and the frame Gram matrix is invertible, or it vanishes.
* `TauCeti.norm_map_besselFrameDiscriminant_add_sq_eq_norm_det_sq`: the identity in norms.

Adapted from `New.Filling.eq_zero_of_ratMiddle_form_eq_zero`, `New.Filling.map_termDisc_eq_norm`,
`New.Filling.termDisc_eq_zero_of_det_eq_zero` and
`New.Filling.norm_map_termDisc_add_sq_eq_norm_det_sq` (`src/New/Spanning/Unfolding/Terms.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, Copyright
2026 Anthropic, PBC), which descends from lsernau/grh-lean. The source has no single statement of
`TauCeti.besselFrameDiscriminant_pos_or_eq_zero`: there the nonnegativity of the discriminant at
each infinite place is `map_termDisc_eq_norm`, and a nonzero discriminant gives an invertible frame
Gram matrix by `termDisc_eq_zero_of_det_eq_zero`. The anisotropy lemma extends
`eq_zero_of_ratMiddle_form_eq_zero`, stated there for vectors without `z`-coordinate, to all
vectors when `n > 0`.
-/

public section

open Matrix NumberField NumberField.IsCMField
open scoped ComplexOrder

namespace TauCeti

variable {E : Type*} [Field E] [CharZero E] [IsCMField E] [Algebra.IsIntegral ℚ E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Over a CM field, the form `diag(1_κ, n)` with `n` a positive integer is anisotropic. -/
theorem eq_zero_of_star_dotProduct_middleGram_neg_natCast_mulVec_eq_zero {n : ℕ} (hn : 0 < n)
    {v : κ ⊕ Unit → E} (hv : star v ⬝ᵥ middleGram (-(n : E)) *ᵥ v = 0) : v = 0 := by
  let φ : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
  have hsplit : star v ⬝ᵥ middleGram (-(n : E)) *ᵥ v =
      star (fun i ↦ v (.inl i)) ⬝ᵥ (fun i ↦ v (.inl i)) +
        n * (star (v (.inr ())) * v (.inr ())) := by
    simp [dotProduct, mulVec, Fintype.sum_sum_type, Matrix.one_apply]
    ring
  have h := congrArg φ hv
  rw [hsplit, map_add, RingHom.map_star_dotProduct_self, map_mul, map_natCast,
    RingHom.map_star_mul_self, map_zero] at h
  have hre : (∑ i, ‖φ (v (.inl i))‖ ^ 2) + n * ‖φ (v (.inr ()))‖ ^ 2 = 0 := by
    exact_mod_cast h
  have hs : 0 ≤ ∑ i, ‖φ (v (.inl i))‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ by positivity
  obtain ⟨hs0, hz0⟩ := (add_eq_zero_iff_of_nonneg_left hs (by positivity)).1 hre
  have hz : ‖φ (v (.inr ()))‖ ^ 2 = 0 :=
    (mul_eq_zero.1 hz0).resolve_left (by exact_mod_cast hn.ne')
  have hx (i : κ) : ‖φ (v (.inl i))‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity).1 hs0 i (Finset.mem_univ i)
  ext (i | u)
  · simpa using hx i
  · simpa using hz

/-- **Positivity of the frame discriminant over a CM field.** For an isometry `γ` of the split form
of `diag(1_κ, -n)`, `n` a natural number, either the frame discriminant is positive under every
complex embedding and the frame Gram matrix is invertible, or the discriminant vanishes. -/
theorem besselFrameDiscriminant_pos_or_eq_zero {n : ℕ}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E}
    (hγ : γᴴ * splitGram ϱ (middleGram (n : E)) * γ = splitGram ϱ (middleGram (n : E))) :
    ((∀ φ : E →+* ℂ, 0 < φ (besselFrameDiscriminant (n : E) γ)) ∧
        (frameGram (middleGram (n : E)) γ).det ≠ 0) ∨
      besselFrameDiscriminant (n : E) γ = 0 := by
  by_cases h : besselFrameDiscriminant (n : E) γ = 0
  · exact .inr h
  have hN : star (n : E) = n := star_natCast n
  -- The discriminant is `n` times a norm, so `n > 0`.
  have hdisc := besselFrameDiscriminant_eq_mul_star_dotProduct hN hγ
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ h (by rw [hdisc, h0, Nat.cast_zero, zero_mul])
  refine .inl ⟨fun φ ↦ lt_of_le_of_ne ?_ fun h0 ↦ h ((map_eq_zero φ).1 h0.symm), fun hZ ↦ h
    (besselFrameDiscriminant_eq_zero_of_det_eq_zero hN
      (fun v ↦ eq_zero_of_star_dotProduct_middleGram_neg_natCast_mulVec_eq_zero hn) hγ hZ)⟩
  rw [hdisc, map_mul, map_natCast, RingHom.map_star_dotProduct_self]
  exact mul_nonneg (by exact_mod_cast n.zero_le)
    (Complex.zero_le_real.2 (Finset.sum_nonneg fun i _ ↦ by positivity))

/-- **The frame discriminant at a complex embedding.** For an isometry `γ` of the split form of
`diag(1_κ, -n)` over a CM field, `‖φ D(γ)‖ + (n ‖φ δ_ϱ‖)² = ‖φ δ_{ϱ+1}‖²` for every complex
embedding `φ`, where `δ_ϱ` and `δ_{ϱ+1} = det Z` are the last two leading minors of the frame Gram
matrix. -/
theorem norm_map_besselFrameDiscriminant_add_sq_eq_norm_det_sq {n : ℕ}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E}
    (hγ : γᴴ * splitGram ϱ (middleGram (n : E)) * γ = splitGram ϱ (middleGram (n : E)))
    (φ : E →+* ℂ) :
    ‖φ (besselFrameDiscriminant (n : E) γ)‖ +
        ((n : ℝ) * ‖φ (frameMinor (middleGram (n : E)) γ (Fin.last ϱ).castSucc)‖) ^ 2 =
      ‖φ (frameGram (middleGram (n : E)) γ).det‖ ^ 2 := by
  -- Under `φ` the discriminant is the real number `‖φ δ_{ϱ+1}‖² - (n ‖φ δ_ϱ‖)²`.
  have h : φ (besselFrameDiscriminant (n : E) γ) =
      ((‖φ (frameGram (middleGram (n : E)) γ).det‖ ^ 2 - ((n : ℝ) *
        ‖φ (frameMinor (middleGram (n : E)) γ (Fin.last ϱ).castSucc)‖) ^ 2 : ℝ) : ℂ) := by
    rw [besselFrameDiscriminant_def, frameMinor_castSucc_last,
      mul_comm (frameGram (middleGram (n : E)) γ).det,
      mul_comm ((frameGram (middleGram (n : E)) γ).submatrix Fin.castSucc Fin.castSucc).det,
      map_sub, map_mul φ ((n : E) ^ 2), RingHom.map_star_mul_self, RingHom.map_star_mul_self,
      map_pow, map_natCast]
    push_cast
    ring
  -- It is nonnegative: positive, or zero.
  have h0 : 0 ≤ φ (besselFrameDiscriminant (n : E) γ) := by
    rcases besselFrameDiscriminant_pos_or_eq_zero hγ with ⟨hpos, -⟩ | hzero
    · exact (hpos φ).le
    · rw [hzero, map_zero]
  rw [h] at h0 ⊢
  rw [Complex.norm_real, Real.norm_of_nonneg (Complex.zero_le_real.1 h0)]
  ring

end TauCeti
