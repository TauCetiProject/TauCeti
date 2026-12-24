/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AddChar.Gram
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic

/-!
# Gram matrices under the adelic unitary group of the standard form

Let `E` be a CM field and `G = G_∞(1) × G_f` the adelic unitary group of the standard definite
form of rank `n′`. An element `h` of `G` preserves the Gram matrix `X* X` of every adelic
`n′ × p` matrix `X`, in both components, so it preserves the Gram phase `X ↦ ψ(½ tr(z X* X))`.
On a rational matrix `ξ` with Gram trace `α`, moved by `h`, the archimedean squared norms add up
to `∑_v Re Φ_v(α)`.

## Main results

* `TauCeti.conjTranspose_inv_mul_inv_mul`: `G` preserves `X* X`.
* `TauCeti.gramChar_inv_mul`: `G` preserves the Gram phase.
* `TauCeti.sum_sum_norm_sq_inv_mul_map_algebraMap`: the archimedean squared norms of `h⁻¹ ξ` add
  up to `∑_v Re Φ_v(tr(ξ* ξ))`.

## Attribution

Adapted from the Fourier coefficient computation of
`integral_gaussian_fourierCoeff_eq_mul_normDensity` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n' p : Type*} [Fintype n']
  [DecidableEq n']

/-- **The adelic unitary group of the standard definite form preserves `X* X`**, in both
components. -/
theorem conjTranspose_inv_mul_inv_mul (h : adelicUnitaryGroup E (1 : n' → ℤˣ))
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
          X.1)ᴴ * ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) :
            Matrix n' n' _) * X.1) = X.1ᴴ * X.1 ∧
      ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
          X.2)ᴴ * ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) :
            Matrix n' n' _) * X.2) = X.2ᴴ * X.2 := by
  have h₁ := unitaryGroupOf.conjTranspose_mul_mul_mul_self ⟨_, (h⁻¹).property.1⟩ X.1
  have h₂ := unitaryGroupOf.conjTranspose_mul_mul_mul_self
    ⟨_, unitaryGroupOf_one.ge (h⁻¹).property.2⟩ X.2
  simp only [Pi.one_apply, Units.val_one, Int.cast_one, diagonal_one, Matrix.mul_one,
    Subgroup.coe_inv, Prod.fst_inv, Prod.snd_inv] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The Gram phase is unchanged by the adelic unitary group of the standard form. -/
theorem gramChar_inv_mul [Fintype p] [DecidableEq p]
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) (h : adelicUnitaryGroup E (1 : n' → ℤˣ))
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    gramChar z ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) :
        Matrix n' n' _) * X.1,
      (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) * X.2) =
      gramChar z X := by
  obtain ⟨h₁, h₂⟩ := conjTranspose_inv_mul_inv_mul h X
  simp only [gramChar_def, h₁, h₂]

/-- On a rational matrix with Gram trace `α`, moved by the adelic unitary group of the standard
form, the archimedean squared norms add up to `∑_v Re Φ_v(α)`. -/
theorem sum_sum_norm_sq_inv_mul_map_algebraMap [Fintype p]
    (h : adelicUnitaryGroup E (1 : n' → ℤˣ)) (ξ : Matrix n' p E) {α : E}
    (hξ : (ξᴴ * ξ).trace = α) :
    ∑ i : n' × p, ∑ v, ‖((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) :
        Matrix n' n' _) * ξ.map (algebraMap E (InfiniteAdeleRing E)) :
          Matrix n' p (InfiniteAdeleRing E)) i.1 i.2 v‖ ^ 2 =
      ∑ v : InfinitePlace E, (v.embedding α).re := by
  set X := (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) :
    Matrix n' n' _) * ξ.map (algebraMap E (InfiniteAdeleRing E))
  have hX : (Xᴴ * X).trace = algebraMap E (InfiniteAdeleRing E) α := by
    rw [(conjTranspose_inv_mul_inv_mul h
      (ξ.map (algebraMap E _), ξ.map (algebraMap E 𝔸ᶠ[E]))).1, trace_conjTranspose_map_mul_map,
      hξ]
  have hv (v : InfinitePlace E) : ∑ i, ∑ j, ‖X i j v‖ ^ 2 = (v.embedding α).re := by
    have := congrArg (fun a ↦ (infiniteAdeleToComplex E v a).re) hX
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, map_sum,
      map_mul, infiniteAdeleToComplex_star, Complex.star_def, Complex.conj_mul',
      Complex.re_sum] at this
    rw [infiniteAdeleToComplex_apply, InfiniteAdeleRing.extensionEmbedding_algebraMap_apply]
      at this
    rw [← this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [infiniteAdeleToComplex_apply, InfinitePlace.Completion.norm_extensionEmbedding]
    norm_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.sum_prod_type, hv v]

end TauCeti
