/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.Prod
import TauCeti.Algebra.Lie.Killing.Prod

/-!
# Cartan involutions of a product of Lie algebras

The Killing form of `L × L'` is the sum of the Killing forms of the factors
(`LieAlgebra.killingForm_prod_apply`), so the product `θ × θ'` of Cartan involutions of
finite-dimensional factors is a Cartan involution of the product, with `𝔨 = 𝔨_θ × 𝔨_θ'` and
`𝔭 = 𝔭_θ × 𝔭_θ'`.

## Main results

* `LieEquiv.IsCartanInvolution.prodCongr`: the product of two Cartan involutions is a Cartan
  involution of the product.
* `LieEquiv.mem_fixedSubalgebra_prodCongr`, `LieEquiv.mem_cartanP_prodCongr`: the fixed
  subalgebra and the `-1`-eigenspace of a product are the products of those of the factors.

## References

* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*, §7.
-/

public section

open LieAlgebra

namespace LieEquiv

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L']
  [LieAlgebra R L'] {θ : L ≃ₗ⁅R⁆ L} {θ' : L' ≃ₗ⁅R⁆ L'}

/-- The fixed subalgebra of `θ × θ'` is the product of the fixed subalgebras. -/
theorem mem_fixedSubalgebra_prodCongr {p : L × L'} :
    p ∈ (θ.prodCongr θ').toLieHom.fixedSubalgebra ↔
      p.1 ∈ θ.toLieHom.fixedSubalgebra ∧ p.2 ∈ θ'.toLieHom.fixedSubalgebra := by
  simp only [LieHom.mem_fixedSubalgebra, coe_toLieHom, prodCongr_apply, Prod.ext_iff]

/-- The `-1`-eigenspace of `θ × θ'` is the product of the `-1`-eigenspaces. -/
theorem mem_cartanP_prodCongr {p : L × L'} :
    p ∈ (θ.prodCongr θ').cartanP ↔ p.1 ∈ θ.cartanP ∧ p.2 ∈ θ'.cartanP := by
  simp only [mem_cartanP, prodCongr_apply, Prod.ext_iff, Prod.fst_neg, Prod.snd_neg]

/-- **The product of two Cartan involutions is a Cartan involution** of the product of two
finite-dimensional Lie algebras over an ordered field. -/
theorem IsCartanInvolution.prodCongr {K L L' : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    [FiniteDimensional K L] [FiniteDimensional K L'] {θ : L ≃ₗ⁅K⁆ L} {θ' : L' ≃ₗ⁅K⁆ L'}
    (hθ : θ.IsCartanInvolution) (hθ' : θ'.IsCartanInvolution) :
    (θ.prodCongr θ').IsCartanInvolution := by
  rw [isCartanInvolution_iff] at hθ hθ' ⊢
  refine ⟨fun p ↦ by simp [hθ.1 p.1, hθ'.1 p.2], fun p hp ↦ ?_⟩
  rw [killingForm_prod_apply, prodCongr_apply]
  -- Each summand is nonpositive, and the summand of a nonzero component is negative.
  have h₁ : killingForm K L p.1 (θ p.1) ≤ 0 := by
    rcases eq_or_ne p.1 0 with h | h
    · simp [h]
    · exact (hθ.2 _ h).le
  have h₂ : killingForm K L' p.2 (θ' p.2) ≤ 0 := by
    rcases eq_or_ne p.2 0 with h | h
    · simp [h]
    · exact (hθ'.2 _ h).le
  rcases eq_or_ne p.1 0 with h | h
  · have h' : p.2 ≠ 0 := fun h' ↦ hp (Prod.ext h h')
    exact add_neg_of_nonpos_of_neg h₁ (hθ'.2 _ h')
  · exact add_neg_of_neg_of_nonpos (hθ.2 _ h) h₂

end LieEquiv
