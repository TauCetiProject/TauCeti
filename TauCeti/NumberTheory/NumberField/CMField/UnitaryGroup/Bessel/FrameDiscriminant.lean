/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Discriminant
public import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# Positivity of the Bessel frame discriminant over a CM field

Let `E` be a CM field, `n` a natural number, and let `γ` preserve the split form of `ϱ`
hyperbolic planes and the middle block `diag(1_κ, -n)`. Under every complex embedding `φ`,
`star v ⬝ᵥ v` is a sum of squared norms, so for `n > 0` the form `diag(1_κ, n)` is anisotropic. With
`TauCeti.besselFrameDiscriminant_eq_mul_star_dotProduct` this makes the frame discriminant of `γ`
`n` times a sum of squared norms under `φ`; with
`TauCeti.besselFrameDiscriminant_eq_zero_of_det_eq_zero`, a nonzero discriminant forces an
invertible frame Gram matrix.

## Main results

* `TauCeti.map_star_dotProduct_self`: `φ (star v ⬝ᵥ v) = Σ |φ (v i)|²`.
* `TauCeti.eq_zero_of_star_dotProduct_middleGram_neg_natCast_mulVec_eq_zero`: the form
  `diag(1_κ, n)` is anisotropic over `E`.
* `TauCeti.besselFrameDiscriminant_pos_or_eq_zero`: either the frame discriminant is positive
  under every complex embedding and the frame Gram matrix is invertible, or it vanishes.

Adapted from `New.Filling.map_termDisc_eq_norm` and `New.Filling.termDisc_eq_zero_of_det_eq_zero`
(`src/New/Spanning/Unfolding/Terms.lean`) in
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, Copyright
2026 Anthropic, PBC), which descends from lsernau/grh-lean.
-/

public section

open Matrix NumberField NumberField.IsCMField ComplexConjugate
open scoped ComplexOrder

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- Under a complex embedding of a CM field, `star v ⬝ᵥ v` is the sum of the squared norms of the
images of the coordinates. -/
theorem map_star_dotProduct_self (φ : E →+* ℂ) {ι : Type*} [Fintype ι] (v : ι → E) :
    φ (star v ⬝ᵥ v) = ((∑ i, Complex.normSq (φ (v i)) : ℝ) : ℂ) := by
  simp [dotProduct, map_sum, Complex.normSq_eq_conj_mul_self]

/-- Over a CM field, the form `diag(1_κ, n)` with `n` a positive integer is anisotropic. -/
theorem eq_zero_of_star_dotProduct_middleGram_neg_natCast_mulVec_eq_zero {n : ℕ} (hn : 0 < n)
    {v : κ ⊕ Unit → E} (hv : star v ⬝ᵥ middleGram (-(n : E)) *ᵥ v = 0) : v = 0 := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (E →+* ℂ))
  have hsplit : star v ⬝ᵥ middleGram (-(n : E)) *ᵥ v =
      star (fun i ↦ v (.inl i)) ⬝ᵥ (fun i ↦ v (.inl i)) +
        n * (star (v (.inr ())) * v (.inr ())) := by
    simp [dotProduct, mulVec, Fintype.sum_sum_type, Matrix.one_apply]
    ring
  have h := congrArg φ hv
  rw [hsplit, map_add, map_star_dotProduct_self, map_mul, map_natCast, map_mul, map_zero] at h
  rw [show φ (star (v (.inr ()))) * φ (v (.inr ())) = (Complex.normSq (φ (v (.inr ()))) : ℂ) by
    simp [Complex.normSq_eq_conj_mul_self]] at h
  have hre : (∑ i, Complex.normSq (φ (v (.inl i)))) + n * Complex.normSq (φ (v (.inr ()))) = 0 := by
    exact_mod_cast h
  have hz : Complex.normSq (φ (v (.inr ()))) = 0 := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ Complex.normSq_nonneg (φ (v (.inl i)))
    have := Complex.normSq_nonneg (φ (v (.inr ())))
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  have hx : ∀ i, Complex.normSq (φ (v (.inl i))) = 0 := by
    have hsum : ∑ i, Complex.normSq (φ (v (.inl i))) = 0 := by
      rw [hz, mul_zero, add_zero] at hre
      exact hre
    exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg _).1 hsum i
      (Finset.mem_univ i)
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
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- For `n = 0` the discriminant is `det Z * star (det Z)`, a norm.
    rw [Nat.cast_zero] at h ⊢
    set d := (frameGram (middleGram (0 : E)) γ).det
    have h0 : besselFrameDiscriminant (0 : E) γ = star (fun _ : Unit ↦ d) ⬝ᵥ fun _ ↦ d := by
      rw [besselFrameDiscriminant_def]
      simp [d, dotProduct, mul_comm]
    refine .inl ⟨fun φ ↦ lt_of_le_of_ne ?_ fun h0' ↦ h ((map_eq_zero φ).1 h0'.symm),
      fun hd ↦ h (by rw [h0]; simp [hd])⟩
    rw [h0, map_star_dotProduct_self]
    exact Complex.zero_le_real.2 (Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _)
  refine .inl ⟨fun φ ↦ lt_of_le_of_ne ?_ fun h0 ↦ h ((map_eq_zero φ).1 h0.symm), fun hZ ↦ h
    (besselFrameDiscriminant_eq_zero_of_det_eq_zero hN
      (fun v ↦ eq_zero_of_star_dotProduct_middleGram_neg_natCast_mulVec_eq_zero hn) hγ hZ)⟩
  rw [besselFrameDiscriminant_eq_mul_star_dotProduct hN hγ, map_mul, map_natCast,
    map_star_dotProduct_self]
  exact mul_nonneg (by exact_mod_cast n.zero_le) (Complex.zero_le_real.2
    (Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _))

end TauCeti
